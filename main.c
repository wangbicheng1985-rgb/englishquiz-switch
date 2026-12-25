#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <SDL2/SDL.h>
#include <SDL2/SDL_ttf.h>
#include "questions.h"

#define W 1280
#define H 720
#define MAX_Q 60
#define NMODES 5

#define TIME_LIMIT_MS 16000
#define MAX_LIVES 3
#define COST_HINT 30
#define COST_FREEZE 20
#define MOVE_DELAY 210

static const char *MODE_NAME[NMODES] = {
    "短语英译中", "短语中译英", "反义词配对", "易混短语辨析", "随机混合"
};
static const char *MODE_HINT[4] = {
    "选出对应的中文释义", "选出对应的英文", "选出它的反义词", "选出对应的英文短语"
};
static const char *OPT_LABEL[4] = { "1", "2", "3", "4" };
static const char *SAVE_PATH = "/switch/englishquiz/save.dat";

typedef struct {
    char q[600];
    char ans[256];
    char opts[4][256];
    char eg[256];
    int correct;
    int double_score;
} Question;

typedef enum { S_MENU, S_QUESTION, S_FEEDBACK, S_CHEST, S_RESULT, S_GAMEOVER } State;

static SDL_Window *win;
static SDL_Renderer *ren;
static TTF_Font *f_title, *f_q, *f_opt, *f_small, *f_big;
static SDL_GameController *pad;
static State state = S_MENU;
static int mode = 0, cursor = 0, idx = 0, total = 10, score = 0, streak = 0, best = 0, right = 0, picked = -1;
static int lives = MAX_LIVES, coins = 50, factor = 1, gain = 0, timed_out = 0, new_chest = 0;
static int hidden[4], hint_used = 0, bonus_ms = 0, double_next = 0;
static int chest_reward = 0, chests_opened = 0, stars = 0;
static int best_score[NMODES], best_stars[NMODES];
static Uint32 q_start = 0, last_move = 0, flash_until = 0;
static int flash_red = 0;
static Question qs[MAX_Q];
static int got[MAX_Q];
static unsigned int rng = 0;

static void seed_rng(void) {
    rng = (unsigned int)time(NULL) ^ 0x9e3779b9u;
    if (!rng) rng = 12345;
}
static unsigned int rnd(void) {
    rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
    return rng;
}
static void shuffle_int(int *a, int n) {
    for (int i = n - 1; i > 0; i--) {
        int j = (int)(rnd() % (unsigned int)(i + 1));
        int t = a[i]; a[i] = a[j]; a[j] = t;
    }
}

static void load_save(void) {
    for (int i = 0; i < NMODES; i++) { best_score[i] = 0; best_stars[i] = 0; }
    const char *paths[] = { SAVE_PATH, "save.dat" };
    for (unsigned p = 0; p < 2; p++) {
        FILE *f = fopen(paths[p], "r");
        if (!f) continue;
        for (int i = 0; i < NMODES; i++) {
            int s = 0, st = 0;
            if (fscanf(f, "%d %d", &s, &st) != 2) break;
            best_score[i] = s; best_stars[i] = st;
        }
        fclose(f);
        return;
    }
}
static void write_save(void) {
    FILE *f = fopen(SAVE_PATH, "w");
    if (!f) f = fopen("save.dat", "w");
    if (!f) return;
    for (int i = 0; i < NMODES; i++) fprintf(f, "%d %d\n", best_score[i], best_stars[i]);
    fclose(f);
}

static TTF_Font *load_font(int size) {
    const char *paths[] = {
        "font.ttf", "/switch/englishquiz/font.ttf",
        "./font.ttf", "/switch/font.ttf"
    };
    for (unsigned i = 0; i < sizeof(paths) / sizeof(paths[0]); i++) {
        TTF_Font *f = TTF_OpenFont(paths[i], size);
        if (f) return f;
    }
    return NULL;
}

static void fill(SDL_Rect r, Uint8 cr, Uint8 cg, Uint8 cb) {
    SDL_SetRenderDrawColor(ren, cr, cg, cb, 255);
    SDL_RenderFillRect(ren, &r);
}
static void stroke(SDL_Rect r, Uint8 cr, Uint8 cg, Uint8 cb) {
    SDL_SetRenderDrawColor(ren, cr, cg, cb, 255);
    SDL_RenderDrawRect(ren, &r);
}
static void disc(int cx, int cy, int r, Uint8 cr, Uint8 cg, Uint8 cb) {
    for (int dy = -r; dy <= r; dy++) {
        int v = r * r - dy * dy;
        int dx = v > 0 ? (int)sqrt((double)v) : 0;
        fill((SDL_Rect){ cx - dx, cy + dy, dx * 2 + 1, 1 }, cr, cg, cb);
    }
}
static void heart(int cx, int cy, int s, Uint8 cr, Uint8 cg, Uint8 cb) {
    disc(cx - s / 2, cy - s / 3, s / 2 + 1, cr, cg, cb);
    disc(cx + s / 2, cy - s / 3, s / 2 + 1, cr, cg, cb);
    for (int dy = 0; dy <= s; dy++) {
        int w = (s - dy) * 2 / 3 + 1;
        fill((SDL_Rect){ cx - w, cy + dy - s / 4, w * 2 + 1, 1 }, cr, cg, cb);
    }
}

/* 原创绿衣小勇者：pose 0=待机 1=举剑庆祝 2=受击 3=开宝箱 */
static void hero(int x, int y, int sc, int pose, int hurt) {
    int u = 5 * sc;
    Uint8 skin[3] = { 255, 216, 178 }, green[3] = { 62, 186, 108 };
    Uint8 dark[3] = { 34, 118, 68 }, brown[3] = { 138, 92, 52 };
    if (hurt) { green[0] = 235; green[1] = 110; green[2] = 110; dark[0] = 170; dark[1] = 60; dark[2] = 60; }
    int bob = (pose == 1) ? -u : (pose == 2) ? u : 0;
    int y0 = y + bob;

    /* 影子 */
    fill((SDL_Rect){ x + 2 * u, y + 19 * u, 12 * u, 2 * u }, 20, 30, 52);
    /* 靴子 */
    fill((SDL_Rect){ x + 4 * u, y0 + 16 * u, 4 * u, 3 * u }, brown[0], brown[1], brown[2]);
    fill((SDL_Rect){ x + 9 * u, y0 + 16 * u, 4 * u, 3 * u }, brown[0], brown[1], brown[2]);
    /* 绿衣身体 */
    fill((SDL_Rect){ x + 3 * u, y0 + 9 * u, 11 * u, 7 * u }, green[0], green[1], green[2]);
    fill((SDL_Rect){ x + 3 * u, y0 + 9 * u, 2 * u, 7 * u }, dark[0], dark[1], dark[2]);
    fill((SDL_Rect){ x + 3 * u, y0 + 13 * u, 11 * u, 2 * u }, brown[0], brown[1], brown[2]);
    fill((SDL_Rect){ x + 8 * u, y0 + 13 * u, 2 * u, 2 * u }, 255, 209, 102);
    /* 脸 */
    fill((SDL_Rect){ x + 4 * u, y0 + 4 * u, 9 * u, 5 * u }, skin[0], skin[1], skin[2]);
    fill((SDL_Rect){ x + 6 * u, y0 + 6 * u, u, u }, 30, 35, 50);
    fill((SDL_Rect){ x + 10 * u, y0 + 6 * u, u, u }, 30, 35, 50);
    if (pose == 2) fill((SDL_Rect){ x + 7 * u, y0 + 8 * u, 3 * u, u }, 170, 60, 60);
    else fill((SDL_Rect){ x + 7 * u, y0 + 8 * u, 3 * u, u / 2 + 1 }, 150, 90, 70);
    /* 绿尖帽 */
    for (int i = 0; i < 5; i++) {
        fill((SDL_Rect){ x + (6 - i) * u, y0 + (4 - i) * u, (9 + 2 * i) * u, u }, green[0], green[1], green[2]);
    }
    fill((SDL_Rect){ x + 2 * u, y0 + 4 * u, 13 * u, u }, dark[0], dark[1], dark[2]);
    /* 左手盾 */
    fill((SDL_Rect){ x + u, y0 + 10 * u, 3 * u, 6 * u }, 70, 130, 215);
    stroke((SDL_Rect){ x + u, y0 + 10 * u, 3 * u, 6 * u }, 255, 209, 102);
    fill((SDL_Rect){ x + 2 * u, y0 + 12 * u, u, 2 * u }, 255, 209, 102);
    /* 右手剑 */
    if (pose == 1 || pose == 3) {
        fill((SDL_Rect){ x + 14 * u, y0 + 2 * u, 2 * u, 9 * u }, 215, 230, 245);
        fill((SDL_Rect){ x + 13 * u, y0 + 10 * u, 4 * u, u }, 255, 209, 102);
        fill((SDL_Rect){ x + 14 * u, y0 + 11 * u, 2 * u, 3 * u }, brown[0], brown[1], brown[2]);
        if (pose == 1) {
            fill((SDL_Rect){ x + 17 * u, y0 + u, u, u }, 255, 235, 130);
            fill((SDL_Rect){ x + 11 * u, y0 + 4 * u, u, u }, 255, 235, 130);
        }
    } else {
        fill((SDL_Rect){ x + 14 * u, y0 + 8 * u, 2 * u, 8 * u }, 215, 230, 245);
        fill((SDL_Rect){ x + 13 * u, y0 + 10 * u, 4 * u, u }, 255, 209, 102);
        fill((SDL_Rect){ x + 14 * u, y0 + 15 * u, 2 * u, 3 * u }, brown[0], brown[1], brown[2]);
    }
}

static void chest_icon(int cx, int cy, int s, int open) {
    int x = cx - 4 * s, y = cy - 3 * s;
    fill((SDL_Rect){ x, y, 8 * s, 6 * s }, 150, 96, 48);
    stroke((SDL_Rect){ x, y, 8 * s, 6 * s }, 255, 209, 102);
    fill((SDL_Rect){ x, y + s, 8 * s, s }, 255, 209, 102);
    if (open) {
        fill((SDL_Rect){ x, y - 2 * s, 8 * s, 3 * s }, 185, 125, 62);
        stroke((SDL_Rect){ x, y - 2 * s, 8 * s, 3 * s }, 255, 209, 102);
        fill((SDL_Rect){ x + s, y - s, 6 * s, 2 * s }, 255, 225, 130);
    }
    fill((SDL_Rect){ cx - s, y + 2 * s, 2 * s, 2 * s }, 255, 215, 90);
}

/* 简单按像素宽度折行绘制，返回绘制的行数 */
static int draw_wrap(const char *text, TTF_Font *font, SDL_Color col, int x, int y, int maxw, int lineh) {
    if (!text || !*text) return 0;
    char line[1024];
    int n = 0, len = (int)strlen(text), i = 0;
    while (i < len) {
        int take = 0;
        while (i + take < len) {
            unsigned char c = (unsigned char)text[i + take];
            int step = (c < 0x80) ? 1 : (c < 0xE0 ? 2 : 3);
            if (i + take + step > len) break;
            char tmp[1024];
            memcpy(tmp, text + i, take + step);
            tmp[take + step] = 0;
            int w = 0;
            TTF_SizeUTF8(font, tmp, &w, NULL);
            if (w > maxw && take > 0) break;
            take += step;
            if (take >= 900) break;
        }
        if (take <= 0) take = 1;
        memcpy(line, text + i, take);
        line[take] = 0;
        SDL_Surface *s = TTF_RenderUTF8_Blended(font, line, col);
        if (s) {
            SDL_Texture *t = SDL_CreateTextureFromSurface(ren, s);
            SDL_Rect dst = { x, y + n * lineh, s->w, s->h };
            SDL_RenderCopy(ren, t, NULL, &dst);
            SDL_DestroyTexture(t);
            SDL_FreeSurface(s);
        }
        i += take;
        n++;
        if (n > 5) break;
    }
    return n;
}

static void text_at(const char *text, TTF_Font *font, SDL_Color col, int x, int y) {
    if (!text || !*text) return;
    SDL_Surface *s = TTF_RenderUTF8_Blended(font, text, col);
    if (!s) return;
    SDL_Texture *t = SDL_CreateTextureFromSurface(ren, s);
    SDL_Rect dst = { x, y, s->w, s->h };
    SDL_RenderCopy(ren, t, NULL, &dst);
    SDL_DestroyTexture(t);
    SDL_FreeSurface(s);
}

static void text_center(const char *text, TTF_Font *font, SDL_Color col, int cx, int y) {
    if (!text || !*text) return;
    SDL_Surface *s = TTF_RenderUTF8_Blended(font, text, col);
    if (!s) return;
    SDL_Texture *t = SDL_CreateTextureFromSurface(ren, s);
    SDL_Rect dst = { cx - s->w / 2, y, s->w, s->h };
    SDL_RenderCopy(ren, t, NULL, &dst);
    SDL_DestroyTexture(t);
    SDL_FreeSurface(s);
}

static void make_question(int m, Question *out) {
    int real = (m == 4) ? (int)(rnd() % 4) : m;
    memset(out, 0, sizeof(*out));
    out->double_score = ((rnd() % 100) < 15) ? 1 : 0;
    if (real == 0 || real == 1) {
        int id = (int)(rnd() % N_PHRASES);
        const char *q = (real == 0) ? PHRASES[id].q : PHRASES[id].a;
        const char *a = (real == 0) ? PHRASES[id].a : PHRASES[id].q;
        snprintf(out->q, sizeof(out->q), "%s", q);
        snprintf(out->ans, sizeof(out->ans), "%s", a);
        int chosen[4] = { id }, k = 1;
        while (k < 4) {
            int j = (int)(rnd() % N_PHRASES);
            int dup = 0;
            for (int t = 0; t < k; t++) if (chosen[t] == j) dup = 1;
            if (dup) continue;
            const char *cand = (real == 0) ? PHRASES[j].a : PHRASES[j].q;
            if (strcmp(cand, a) == 0) continue;
            chosen[k++] = j;
        }
        int order[4] = { 0, 1, 2, 3 };
        shuffle_int(order, 4);
        for (int i = 0; i < 4; i++) {
            int j = chosen[order[i]];
            const char *cand = (real == 0) ? PHRASES[j].a : PHRASES[j].q;
            snprintf(out->opts[i], sizeof(out->opts[i]), "%s", cand);
            if (j == id) out->correct = i;
        }
    } else if (real == 2) {
        int id = (int)(rnd() % N_ANTONYMS);
        snprintf(out->q, sizeof(out->q), "%s", ANTONYMS[id].q);
        snprintf(out->ans, sizeof(out->ans), "%s", ANTONYMS[id].a);
        int chosen[4] = { id }, k = 1;
        while (k < 4) {
            int j = (int)(rnd() % N_ANTONYMS);
            int dup = 0;
            for (int t = 0; t < k; t++) if (chosen[t] == j) dup = 1;
            if (dup) continue;
            if (strcmp(ANTONYMS[j].a, ANTONYMS[id].a) == 0) continue;
            chosen[k++] = j;
        }
        int order[4] = { 0, 1, 2, 3 };
        shuffle_int(order, 4);
        for (int i = 0; i < 4; i++) {
            snprintf(out->opts[i], sizeof(out->opts[i]), "%s", ANTONYMS[chosen[order[i]]].a);
            if (chosen[order[i]] == id) out->correct = i;
        }
    } else {
        int id = (int)(rnd() % N_CONTRASTS);
        snprintf(out->q, sizeof(out->q), "%s", CONTRASTS[id].zh);
        snprintf(out->ans, sizeof(out->ans), "%s", CONTRASTS[id].en);
        if (CONTRASTS[id].eg[0]) snprintf(out->eg, sizeof(out->eg), "例句: %s", CONTRASTS[id].eg);
        int chosen[4] = { id }, k = 1;
        while (k < 4) {
            int j = (int)(rnd() % N_CONTRASTS);
            int dup = 0;
            for (int t = 0; t < k; t++) if (chosen[t] == j) dup = 1;
            if (dup) continue;
            if (strcmp(CONTRASTS[j].en, CONTRASTS[id].en) == 0) continue;
            chosen[k++] = j;
        }
        int order[4] = { 0, 1, 2, 3 };
        shuffle_int(order, 4);
        for (int i = 0; i < 4; i++) {
            snprintf(out->opts[i], sizeof(out->opts[i]), "%s", CONTRASTS[chosen[order[i]]].en);
            if (chosen[order[i]] == id) out->correct = i;
        }
    }
}

static void start_question(void) {
    cursor = 0; picked = -1; timed_out = 0; gain = 0; new_chest = 0;
    hint_used = 0; bonus_ms = 0; double_next = 0;
    for (int i = 0; i < 4; i++) hidden[i] = 0;
    factor = (streak >= 5) ? 3 : (streak >= 2) ? 2 : 1;
    q_start = SDL_GetTicks();
    state = S_QUESTION;
}

static void start_round(int m) {
    mode = m; idx = 0; total = 10; score = 0; streak = 0; best = 0; right = 0;
    lives = MAX_LIVES; coins = 50; factor = 1; chests_opened = 0; chest_reward = 0;
    for (int i = 0; i < MAX_Q; i++) { memset(&qs[i], 0, sizeof(Question)); got[i] = 0; }
    for (int i = 0; i < total; i++) make_question(m, &qs[i]);
    start_question();
}

static void finish_round(void) {
    score = score;
    if (score > best_score[mode]) best_score[mode] = score;
    stars = (right >= total - 1 && lives >= 2) ? 3 : (right * 10 >= total * 7) ? 2 : 1;
    if (stars > best_stars[mode]) best_stars[mode] = stars;
    write_save();
    state = S_RESULT;
}

static int time_left_ms(void) {
    Uint32 now = SDL_GetTicks();
    int used = (int)(now - q_start);
    int left = TIME_LIMIT_MS - used + bonus_ms;
    return left > 0 ? left : 0;
}

static void on_timeout(void) {
    picked = -1; timed_out = 1; gain = 0; new_chest = 0;
    lives--; streak = 0; factor = 1;
    got[idx] = 0;
    flash_red = 1; flash_until = SDL_GetTicks() + 350;
    state = S_FEEDBACK;
}

static void choose(int i) {
    if (state != S_QUESTION || i < 0 || i > 3 || hidden[i]) return;
    picked = i; timed_out = 0; new_chest = 0; gain = 0;
    int left = time_left_ms();
    int ok = (i == qs[idx].correct);
    if (ok) {
        factor = (streak >= 5) ? 3 : (streak >= 2) ? 2 : 1;
        gain = (10 + left * 10 / TIME_LIMIT_MS) * factor;
        if (qs[idx].double_score) gain *= 2;
        if (double_next) { gain *= 2; double_next = 0; }
        score += gain; coins += gain;
        streak++; if (streak > best) best = streak; right++;
        flash_red = 0; flash_until = SDL_GetTicks() + 220;
        /* 答对后随机开宝箱：加题 / 加心 / 加金币 */
        if ((rnd() % 100) < 24 && idx + 1 < MAX_Q - 5) {
            int roll = (int)(rnd() % 100);
            chest_reward = (roll < 50) ? 1 : (roll < 78) ? 2 : 3;
            chests_opened++;
            state = S_CHEST;
        } else {
            state = S_FEEDBACK;
        }
    } else {
        lives--; streak = 0; factor = 1;
        flash_red = 1; flash_until = SDL_GetTicks() + 350;
        state = S_FEEDBACK;
    }
    got[idx] = ok;
}

static void use_hint(void) {
    if (state != S_QUESTION || coins < COST_HINT || hint_used) return;
    coins -= COST_HINT; hint_used = 1;
    int c = 0;
    for (int i = 0; i < 4; i++) {
        if (i != qs[idx].correct && c < 2) { hidden[i] = 1; c++; }
    }
    if (hidden[cursor]) {
        for (int i = 0; i < 4; i++) if (!hidden[i]) { cursor = i; break; }
    }
}
static void use_freeze(void) {
    if (state != S_QUESTION || coins < COST_FREEZE) return;
    coins -= COST_FREEZE;
    bonus_ms += 10000;
}

static void take_chest(void) {
    if (chest_reward == 1 && total < MAX_Q) {
        total += 3;
        for (int i = idx + 1; i < total; i++) make_question(mode, &qs[i]);
    } else if (chest_reward == 2) {
        if (lives < MAX_LIVES) lives++;
        else coins += 50;
    } else if (chest_reward == 3) {
        coins += 60;
        double_next = 1;
    }
    new_chest = 1;
    state = S_FEEDBACK;
}

static void advance(void) {
    if (lives <= 0) { state = S_GAMEOVER; return; }
    idx++;
    if (idx >= total) finish_round();
    else start_question();
}

static void move_cursor(int dx, int dy) {
    Uint32 now = SDL_GetTicks();
    if (now - last_move < MOVE_DELAY) return;
    last_move = now;
    if (state == S_MENU) {
        if (dy) cursor = (cursor + NMODES + (dy > 0 ? 1 : -1)) % NMODES;
    } else if (state == S_QUESTION) {
        if (dx && !dy) cursor ^= 1;
        else if (dy) cursor = (cursor + 2) % 4;
    }
}

static void render(void) {
    SDL_SetRenderDrawColor(ren, 13, 18, 32, 255);
    SDL_RenderClear(ren);
    SDL_Color cyan = { 126, 226, 255, 255 }, white = { 235, 242, 255, 255 };
    SDL_Color dim = { 150, 168, 204, 255 }, gold = { 255, 209, 102, 255 };
    SDL_Color green = { 74, 222, 128, 255 }, red = { 251, 113, 133, 255 };

    if (f_title) {
        text_at("英语闯关", f_title, cyan, 50, 28);
        text_at("勇者冒险 · 九年级短语 / 反义词 / 辨析", f_small, dim, 260, 46);
    }
    fill((SDL_Rect){ 0, 100, W, 2 }, 46, 61, 99);

    if (state == S_MENU) {
        hero(60, 165, 5, 0, 0);
        if (f_q) text_at("选择冒险路线", f_q, white, 320, 132);
        int y0 = 200;
        char line[160];
        for (int i = 0; i < NMODES; i++) {
            SDL_Rect box = { 320, y0 + i * 86, 900, 70 };
            int sel = (i == cursor);
            fill(box, sel ? 42 : 29, sel ? 59 : 40, sel ? 104 : 70);
            stroke(box, sel ? 126 : 58, sel ? 226 : 77, sel ? 255 : 122);
            snprintf(line, sizeof(line), "%s", MODE_NAME[i]);
            text_at(line, f_opt, sel ? cyan : white, 350, y0 + i * 86 + 16);
            const char *d = "";
            if (i == 0 || i == 1) snprintf(line, sizeof(line), "共 %d 条", N_PHRASES), d = line;
            else if (i == 2) snprintf(line, sizeof(line), "共 %d 组", N_ANTONYMS), d = line;
            else if (i == 3) snprintf(line, sizeof(line), "共 %d 条", N_CONTRASTS), d = line;
            else d = "四种题型混合抽题";
            text_at(d, f_small, dim, 620, y0 + i * 86 + 22);
            if (best_stars[i] > 0) {
                snprintf(line, sizeof(line), "最高 %d 分 · %d 星", best_score[i], best_stars[i]);
                text_at(line, f_small, gold, 920, y0 + i * 86 + 22);
            }
        }
        text_at("摇杆 / 十字键 移动    A 出发    B 返回", f_small, dim, 70, 668);
    } else if (state == S_QUESTION || state == S_FEEDBACK || state == S_CHEST) {
        char buf[160];
        snprintf(buf, sizeof(buf), "%s      第 %d / %d 题", MODE_NAME[mode], idx + 1, total);
        text_at(buf, f_opt, cyan, 50, 118);

        for (int i = 0; i < MAX_LIVES; i++) {
            heart(1100 + i * 40, 134, 16, i < lives ? 251 : 60, i < lives ? 113 : 72, i < lives ? 133 : 98);
        }
        snprintf(buf, sizeof(buf), "得分 %d    金币 %d    连击 %d", score, coins, streak);
        text_at(buf, f_small, gold, 50, 160);
        if (factor > 1) {
            snprintf(buf, sizeof(buf), "COMBO x%d!", factor);
            text_at(buf, f_opt, cyan, 660, 156);
        }
        if (double_next) text_at("下一题双倍分!", f_small, gold, 860, 160);

        Question *q = &qs[idx];
        int qy = 210;
        int used = draw_wrap(q->q, f_q, white, 60, qy, W - 240, 52);
        const char *hint = (mode == 4) ? "选出正确选项" : MODE_HINT[mode];
        text_at(hint, f_small, dim, 60, qy + (used > 1 ? used * 52 : 52) + 6);
        if (q->double_score) text_at("双倍奖励题!", f_small, gold, 1090, 208);

        int pose = 0, hurt = 0;
        if (state == S_FEEDBACK) {
            if (picked == q->correct || timed_out == 0 && picked == q->correct) pose = 1;
            else { pose = 2; hurt = 1; }
        } else if (state == S_CHEST) pose = 3;
        hero(1120, 195, 4, pose, hurt);

        int bx[2] = { 60, 660 }, by[2] = { 330, 465 };
        for (int i = 0; i < 4; i++) {
            SDL_Rect box = { bx[i % 2], by[i / 2], 560, 110 };
            Uint8 r = 29, g = 40, b = 70, br = 58, bg = 77, bb = 122;
            if (hidden[i]) { r = 22; g = 26; b = 40; br = 45; bg = 50; bb = 68; }
            if (state == S_FEEDBACK || state == S_CHEST) {
                if (i == q->correct) { r = 24; g = 70; b = 50; br = 74; bg = 222; bb = 128; }
                else if (i == picked) { r = 82; g = 36; b = 46; br = 251; bg = 113; bb = 133; }
            } else if (i == cursor && !hidden[i]) {
                r = 42; g = 59; b = 104; br = 126; bg = 226; bb = 255;
            }
            fill(box, r, g, b);
            stroke(box, br, bg, bb);
            text_at(OPT_LABEL[i], f_opt, hidden[i] ? dim : cyan, box.x + 20, box.y + 34);
            if (hidden[i]) text_at("已排除", f_small, dim, box.x + 90, box.y + 38);
            else draw_wrap(q->opts[i], f_opt, white, box.x + 76, box.y + 28, 455, 34);
        }

        /* 倒计时条 + 进度条 */
        int left = (state == S_QUESTION) ? time_left_ms() : TIME_LIMIT_MS;
        fill((SDL_Rect){ 60, 596, W - 120, 10 }, 37, 51, 90);
        Uint8 tr = left > 5000 ? 126 : 251, tg = left > 5000 ? 226 : 113, tb = left > 5000 ? 255 : 133;
        fill((SDL_Rect){ 60, 596, (W - 120) * left / TIME_LIMIT_MS, 10 }, tr, tg, tb);
        fill((SDL_Rect){ 60, 611, W - 120, 5 }, 37, 51, 90);
        fill((SDL_Rect){ 60, 611, (W - 120) * idx / total, 5 }, 90, 160, 210);

        if (state == S_CHEST) {
            chest_icon(280, 650, 4, 1);
            const char *msg = (chest_reward == 1) ? "宝箱！额外获得 3 道题，继续冒险" :
                              (chest_reward == 2) ? (lives < MAX_LIVES ? "宝箱！生命 +1" : "宝箱！金币 +50") :
                                                    "宝箱！金币 +60，下题双倍分";
            text_at(msg, f_opt, gold, 360, 630);
            text_at("A 打开宝箱", f_small, cyan, 1060, 660);
        } else if (state == S_FEEDBACK) {
            char msg[512];
            if (picked == q->correct) snprintf(msg, sizeof(msg), "答对！+ %d 分", gain);
            else if (timed_out) snprintf(msg, sizeof(msg), "时间到！正确答案：%s", q->ans);
            else snprintf(msg, sizeof(msg), "答错，正确答案：%s", q->ans);
            text_at(msg, f_opt, (picked == q->correct) ? green : red, 60, 630);
            if (new_chest) text_at("宝箱已开启!", f_small, gold, 760, 634);
            if (q->eg[0]) draw_wrap(q->eg, f_small, dim, 60, 668, W - 220, 24);
            text_at("A 继续", f_small, dim, 1130, 668);
        } else {
            text_at("摇杆 / 十字键 移动    A 选中    X 提示(30币)    Y 加时(20币)    B 菜单",
                    f_small, dim, 60, 664);
        }
        if (SDL_GetTicks() < flash_until) {
            Uint8 r = flash_red ? 251 : 255, g = flash_red ? 113 : 225, b = flash_red ? 133 : 130;
            stroke((SDL_Rect){ 3, 3, W - 6, H - 6 }, r, g, b);
            stroke((SDL_Rect){ 6, 6, W - 12, H - 12 }, r, g, b);
        }
    } else if (state == S_RESULT) {
        hero(120, 160, 6, 1, 0);
        char buf[128];
        snprintf(buf, sizeof(buf), "%s · 冒险通关!", MODE_NAME[mode]);
        text_at(buf, f_title, cyan, 330, 140);
        snprintf(buf, sizeof(buf), "%d", score);
        text_at("总得分", f_opt, dim, 400, 230);
        text_at(buf, f_big, gold, 520, 215);
        snprintf(buf, sizeof(buf), "答对 %d / %d      正确率 %d%%      最高连击 %d      宝箱 %d",
                 right, total, right * 100 / total, best, chests_opened);
        text_center(buf, f_q, white, W / 2 + 130, 350);
        for (int i = 0; i < 3; i++) heart(540 + i * 60, 430, 20, i < stars ? 255 : 60, i < stars ? 209 : 72, i < stars ? 102 : 98);
        SDL_Rect b1 = { 400, 500, 220, 72 }, b2 = { 660, 500, 220, 72 };
        fill(b1, 42, 59, 104); stroke(b1, 126, 226, 255);
        fill(b2, 29, 40, 70); stroke(b2, 58, 77, 122);
        text_center("A 再来一关", f_opt, white, 510, 520);
        text_center("B 返回菜单", f_opt, white, 770, 520);
    } else {
        hero(120, 160, 6, 2, 1);
        text_at("勇者倒下了…", f_title, red, 330, 140);
        char buf[128];
        snprintf(buf, sizeof(buf), "本关得分 %d      答对 %d / %d", score, right, idx);
        text_at(buf, f_q, white, 330, 250);
        text_at("吃一堑长一智，再来一次吧！", f_small, dim, 330, 320);
        SDL_Rect b1 = { 400, 460, 220, 72 }, b2 = { 660, 460, 220, 72 };
        fill(b1, 42, 59, 104); stroke(b1, 126, 226, 255);
        fill(b2, 29, 40, 70); stroke(b2, 58, 77, 122);
        text_center("A 重试本关", f_opt, white, 510, 480);
        text_center("B 返回菜单", f_opt, white, 770, 480);
    }
    SDL_RenderPresent(ren);
}

static int hit_option(float fx, float fy) {
    int x = (int)(fx * W), y = (int)(fy * H);
    int bx[2] = { 60, 660 }, by[2] = { 330, 465 };
    for (int i = 0; i < 4; i++) {
        if (x >= bx[i % 2] && x <= bx[i % 2] + 560 && y >= by[i / 2] && y <= by[i / 2] + 110)
            return i;
    }
    return -1;
}

int main(int argc, char **argv) {
    (void)argc; (void)argv;
    seed_rng();
    load_save();
    if (SDL_Init(SDL_INIT_VIDEO | SDL_INIT_GAMECONTROLLER | SDL_INIT_JOYSTICK | SDL_INIT_TIMER) < 0) {
        fprintf(stderr, "SDL_Init: %s\n", SDL_GetError()); return 1;
    }
    if (TTF_Init() < 0) { fprintf(stderr, "TTF_Init: %s\n", TTF_GetError()); return 1; }
    win = SDL_CreateWindow("English Quiz", SDL_WINDOWPOS_CENTERED, SDL_WINDOWPOS_CENTERED, W, H, 0);
    ren = SDL_CreateRenderer(win, -1, SDL_RENDERER_ACCELERATED | SDL_RENDERER_PRESENTVSYNC);
    f_title = load_font(40);
    f_q = load_font(38);
    f_opt = load_font(28);
    f_small = load_font(22);
    f_big = load_font(72);
    if (!f_title || !f_q || !f_opt || !f_small || !f_big) {
        fprintf(stderr, "Cannot load font.ttf (place it next to the .nro or in /switch/englishquiz/)\n");
        return 1;
    }
    for (int i = 0; i < SDL_NumJoysticks(); i++) {
        if (SDL_IsGameController(i)) { pad = SDL_GameControllerOpen(i); if (pad) break; }
    }
    SDL_Event ev;
    int running = 1;
    while (running) {
        while (SDL_PollEvent(&ev)) {
            if (ev.type == SDL_QUIT) { running = 0; break; }
            if (ev.type == SDL_CONTROLLERBUTTONDOWN) {
                SDL_GameControllerButton b = (SDL_GameControllerButton)ev.cbutton.button;
                if (b == SDL_CONTROLLER_BUTTON_DPAD_UP) move_cursor(0, -1);
                else if (b == SDL_CONTROLLER_BUTTON_DPAD_DOWN) move_cursor(0, 1);
                else if (b == SDL_CONTROLLER_BUTTON_DPAD_LEFT) move_cursor(-1, 0);
                else if (b == SDL_CONTROLLER_BUTTON_DPAD_RIGHT) move_cursor(1, 0);
                else if (b == SDL_CONTROLLER_BUTTON_A) {
                    if (state == S_MENU) start_round(cursor);
                    else if (state == S_QUESTION) choose(cursor);
                    else if (state == S_CHEST) take_chest();
                    else if (state == S_FEEDBACK) advance();
                    else if (state == S_RESULT) start_round(mode);
                    else if (state == S_GAMEOVER) start_round(mode);
                } else if (b == SDL_CONTROLLER_BUTTON_B) {
                    state = S_MENU; cursor = 0;
                } else if (b == SDL_CONTROLLER_BUTTON_X) {
                    use_hint();
                } else if (b == SDL_CONTROLLER_BUTTON_Y) {
                    use_freeze();
                }
            } else if (ev.type == SDL_FINGERDOWN) {
                float fx = ev.tfinger.x, fy = ev.tfinger.y;
                if (state == S_MENU) {
                    if (fy * H >= 200 && fy * H < 200 + NMODES * 86) {
                        int k = (int)((fy * H - 200) / 86);
                        if (k >= 0 && k < NMODES) start_round(k);
                    }
                } else if (state == S_QUESTION) {
                    int k = hit_option(fx, fy);
                    if (k >= 0) choose(k);
                } else if (state == S_CHEST) {
                    take_chest();
                } else if (state == S_FEEDBACK) {
                    if (fy * H > 600) advance();
                } else if (state == S_RESULT || state == S_GAMEOVER) {
                    if (fx > 0.3f) start_round(mode); else { state = S_MENU; cursor = 0; }
                }
            }
        }
        if (pad && (state == S_MENU || state == S_QUESTION)) {
            Sint16 ax = SDL_GameControllerGetAxis(pad, SDL_CONTROLLER_AXIS_LEFTX);
            Sint16 ay = SDL_GameControllerGetAxis(pad, SDL_CONTROLLER_AXIS_LEFTY);
            int dx = (ax > 8000) ? 1 : (ax < -8000 ? -1 : 0);
            int dy = (ay > 8000) ? 1 : (ay < -8000 ? -1 : 0);
            if (dx || dy) move_cursor(dx, dy);
        }
        if (state == S_QUESTION && time_left_ms() <= 0) on_timeout();
        render();
    }
    if (pad) SDL_GameControllerClose(pad);
    TTF_CloseFont(f_title); TTF_CloseFont(f_q); TTF_CloseFont(f_opt);
    TTF_CloseFont(f_small); TTF_CloseFont(f_big);
    TTF_Quit(); SDL_DestroyRenderer(ren); SDL_DestroyWindow(win); SDL_Quit();
    return 0;
}
