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
#define MAP_W 2560
#define MAP_H 1600
#define MAX_TEMPLES 40
#define INIT_TEMPLES 18
#define MAX_CHESTS 10
#define NMODES 4

#define TIME_LIMIT_MS 16000
#define MAX_LIVES 3
#define COST_HINT 30
#define COST_FREEZE 20
#define MOVE_DELAY 210
#define HERO_SPEED 290

static const char *MODE_NAME[NMODES] = { "短语英译中", "短语中译英", "反义词配对", "易混短语辨析" };
static const char *MODE_HINT[NMODES] = {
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

typedef struct {
    int x, y, kind, done, failed;
    Question q;
} Temple;

typedef struct { int x, y, taken; } MapChest;

typedef enum {
    S_TITLE, S_MAP, S_QUESTION, S_FEEDBACK, S_CHEST, S_RESULT, S_GAMEOVER
} State;

static SDL_Window *win;
static SDL_Renderer *ren;
static TTF_Font *f_title, *f_q, *f_opt, *f_small, *f_big;
static SDL_GameController *pad;
static State state = S_TITLE;

static Temple temples[MAX_TEMPLES];
static int n_temples = 0, done_count = 0, active_temple = -1;
static MapChest map_chests[MAX_CHESTS];
static int n_mapchests = 0;
static float hx = 1280.0f, hy = 800.0f;
static int hero_dir = 0, hero_step = 0;
static Uint32 last_step = 0;
static int cam_x = 0, cam_y = 0;

static int cursor = 0, score = 0, streak = 0, best = 0, right = 0, picked = -1;
static int lives = MAX_LIVES, coins = 50, factor = 1, gain = 0, timed_out = 0, new_chest = 0;
static int hidden[4], hint_used = 0, bonus_ms = 0, double_next = 0;
static int chest_reward = 0;
static int best_score = 0, best_temples = 0;
static Uint32 q_start = 0, last_move = 0, flash_until = 0;
static int flash_red = 0;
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
    best_score = 0; best_temples = 0;
    const char *paths[] = { SAVE_PATH, "save.dat" };
    for (unsigned p = 0; p < 2; p++) {
        FILE *f = fopen(paths[p], "r");
        if (!f) continue;
        if (fscanf(f, "%d %d", &best_score, &best_temples) != 2) best_score = best_temples = 0;
        fclose(f);
        return;
    }
}
static void write_save(void) {
    FILE *f = fopen(SAVE_PATH, "w");
    if (!f) f = fopen("save.dat", "w");
    if (!f) return;
    fprintf(f, "%d %d\n", best_score, best_temples);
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
static void mountain(int cx, int by, int h, int w, Uint8 cr, Uint8 cg, Uint8 cb) {
    for (int dy = 0; dy < h; dy++) {
        int half = (w * (h - dy)) / (2 * h);
        fill((SDL_Rect){ cx - half, by - h + dy, half * 2 + 1, 1 }, cr, cg, cb);
    }
}

/* 原创绿衣小勇者：pose 0=待机 1=举剑庆祝 2=受击 3=开宝箱 4=行走 */
static void hero(int x, int y, int sc, int pose, int hurt, int dir, int step) {
    int u = 5 * sc;
    Uint8 skin[3] = { 255, 216, 178 }, green[3] = { 62, 186, 108 };
    Uint8 dark[3] = { 34, 118, 68 }, brown[3] = { 138, 92, 52 };
    if (hurt) { green[0] = 235; green[1] = 110; green[2] = 110; dark[0] = 170; dark[1] = 60; dark[2] = 60; }
    int bob = (pose == 1) ? -u : (pose == 2) ? u : ((pose == 4 && step) ? -u / 2 : 0);
    int y0 = y + bob;
    int leg = (pose == 4 && step) ? u : 0;

    fill((SDL_Rect){ x + 2 * u, y + 19 * u, 12 * u, 2 * u }, 20, 30, 52);
    fill((SDL_Rect){ x + (4 - leg) * u, y0 + 16 * u, 4 * u, 3 * u }, brown[0], brown[1], brown[2]);
    fill((SDL_Rect){ x + (9 + leg) * u, y0 + 16 * u, 4 * u, 3 * u }, brown[0], brown[1], brown[2]);
    fill((SDL_Rect){ x + 3 * u, y0 + 9 * u, 11 * u, 7 * u }, green[0], green[1], green[2]);
    fill((SDL_Rect){ x + 3 * u, y0 + 9 * u, 2 * u, 7 * u }, dark[0], dark[1], dark[2]);
    fill((SDL_Rect){ x + 3 * u, y0 + 13 * u, 11 * u, 2 * u }, brown[0], brown[1], brown[2]);
    fill((SDL_Rect){ x + 8 * u, y0 + 13 * u, 2 * u, 2 * u }, 255, 209, 102);
    fill((SDL_Rect){ x + 4 * u, y0 + 4 * u, 9 * u, 5 * u }, skin[0], skin[1], skin[2]);
    if (dir != 1) {
        fill((SDL_Rect){ x + 6 * u, y0 + 6 * u, u, u }, 30, 35, 50);
        fill((SDL_Rect){ x + 10 * u, y0 + 6 * u, u, u }, 30, 35, 50);
    }
    if (pose == 2) fill((SDL_Rect){ x + 7 * u, y0 + 8 * u, 3 * u, u }, 170, 60, 60);
    else fill((SDL_Rect){ x + 7 * u, y0 + 8 * u, 3 * u, u / 2 + 1 }, 150, 90, 70);
    for (int i = 0; i < 5; i++) {
        fill((SDL_Rect){ x + (6 - i) * u, y0 + (4 - i) * u, (9 + 2 * i) * u, u }, green[0], green[1], green[2]);
    }
    fill((SDL_Rect){ x + 2 * u, y0 + 4 * u, 13 * u, u }, dark[0], dark[1], dark[2]);
    fill((SDL_Rect){ x + u, y0 + 10 * u, 3 * u, 6 * u }, 70, 130, 215);
    stroke((SDL_Rect){ x + u, y0 + 10 * u, 3 * u, 6 * u }, 255, 209, 102);
    fill((SDL_Rect){ x + 2 * u, y0 + 12 * u, u, 2 * u }, 255, 209, 102);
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

static void make_question(int real, Question *out) {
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

/* 生成地图上的神庙与宝箱 */
static void add_temple(int x, int y, int kind) {
    if (n_temples >= MAX_TEMPLES) return;
    Temple *t = &temples[n_temples++];
    t->x = x; t->y = y; t->kind = kind; t->done = 0; t->failed = 0;
    make_question(kind, &t->q);
}
static void build_world(void) {
    n_temples = 0; done_count = 0; active_temple = -1;
    static const int px[INIT_TEMPLES] = {
        260, 640, 1080, 1520, 1980, 2320,
        420, 900, 1360, 1820, 2240,
        300, 780, 1220, 1680, 2100,
        560, 1460
    };
    static const int py[INIT_TEMPLES] = {
        230, 190, 280, 220, 260, 400,
        610, 560, 640, 590, 680,
        1030, 980, 1100, 1040, 1120,
        1380, 1360
    };
    for (int i = 0; i < INIT_TEMPLES; i++) {
        int kind = (i + (int)(rnd() % 4)) % NMODES;
        add_temple(px[i], py[i], kind);
    }
    n_mapchests = 0;
    static const int cx[MAX_CHESTS] = { 480, 1250, 1960, 700, 1620, 2250, 1000, 1850 };
    static const int cy[MAX_CHESTS] = { 430, 450, 500, 840, 850, 900, 1280, 1250 };
    for (int i = 0; i < MAX_CHESTS; i++) {
        map_chests[i].x = cx[i]; map_chests[i].y = cy[i]; map_chests[i].taken = 0;
    }
}
static void summon_temples(int count) {
    for (int k = 0; k < count && n_temples < MAX_TEMPLES; k++) {
        for (int tries = 0; tries < 40; tries++) {
            int x = 160 + (int)(rnd() % (MAP_W - 320));
            int y = 160 + (int)(rnd() % (MAP_H - 320));
            int ok = 1;
            for (int i = 0; i < n_temples; i++) {
                int dx = temples[i].x - x, dy = temples[i].y - y;
                if (dx * dx + dy * dy < 190 * 190) { ok = 0; break; }
            }
            if (ok) { add_temple(x, y, (int)(rnd() % NMODES)); break; }
        }
    }
}

static void start_question(int ti) {
    active_temple = ti;
    cursor = 0; picked = -1; timed_out = 0; gain = 0; new_chest = 0;
    hint_used = 0; bonus_ms = 0; double_next = 0;
    for (int i = 0; i < 4; i++) hidden[i] = 0;
    factor = (streak >= 5) ? 3 : (streak >= 2) ? 2 : 1;
    q_start = SDL_GetTicks();
    state = S_QUESTION;
}
static void start_adventure(void) {
    score = 0; streak = 0; best = 0; right = 0;
    lives = MAX_LIVES; coins = 50; factor = 1;
    hx = 1280.0f; hy = 800.0f;
    build_world();
    state = S_MAP;
}
static int time_left_ms(void) {
    int used = (int)(SDL_GetTicks() - q_start);
    int left = TIME_LIMIT_MS - used + bonus_ms;
    return left > 0 ? left : 0;
}
static void on_timeout(void) {
    picked = -1; timed_out = 1; gain = 0; new_chest = 0;
    lives--; streak = 0; factor = 1;
    if (active_temple >= 0) temples[active_temple].failed = 1;
    flash_red = 1; flash_until = SDL_GetTicks() + 350;
    state = S_FEEDBACK;
}
static void choose(int i) {
    if (state != S_QUESTION || i < 0 || i > 3 || hidden[i]) return;
    Question *q = (active_temple >= 0) ? &temples[active_temple].q : NULL;
    if (!q) return;
    picked = i; timed_out = 0; new_chest = 0; gain = 0;
    int left = time_left_ms();
    int ok = (i == q->correct);
    if (ok) {
        factor = (streak >= 5) ? 3 : (streak >= 2) ? 2 : 1;
        gain = (10 + left * 10 / TIME_LIMIT_MS) * factor;
        if (q->double_score) gain *= 2;
        if (double_next) { gain *= 2; double_next = 0; }
        score += gain; coins += gain;
        streak++; if (streak > best) best = streak; right++;
        if (active_temple >= 0 && !temples[active_temple].done) {
            temples[active_temple].done = 1; temples[active_temple].failed = 0; done_count++;
        }
        flash_red = 0; flash_until = SDL_GetTicks() + 220;
        if ((rnd() % 100) < 25 && n_temples < MAX_TEMPLES) {
            int roll = (int)(rnd() % 100);
            chest_reward = (roll < 55) ? 1 : (roll < 80) ? 2 : 3;
            state = S_CHEST;
        } else state = S_FEEDBACK;
    } else {
        lives--; streak = 0; factor = 1;
        if (active_temple >= 0) temples[active_temple].failed = 1;
        flash_red = 1; flash_until = SDL_GetTicks() + 350;
        state = S_FEEDBACK;
    }
}
static void use_hint(void) {
    if (state != S_QUESTION || coins < COST_HINT || hint_used || active_temple < 0) return;
    coins -= COST_HINT; hint_used = 1;
    int correct = temples[active_temple].q.correct, c = 0;
    for (int i = 0; i < 4; i++) {
        if (i != correct && c < 2) { hidden[i] = 1; c++; }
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
    if (chest_reward == 1) summon_temples(3);
    else if (chest_reward == 2) { if (lives < MAX_LIVES) lives++; else coins += 50; }
    else { coins += 60; double_next = 1; }
    new_chest = 1;
    state = S_FEEDBACK;
}
static void advance(void) {
    if (lives <= 0) { state = S_GAMEOVER; return; }
    if (done_count >= INIT_TEMPLES) {
        if (score > best_score) best_score = score;
        if (done_count > best_temples) best_temples = done_count;
        write_save();
        state = S_RESULT;
        return;
    }
    state = S_MAP;
}
static void move_cursor(int dx, int dy) {
    Uint32 now = SDL_GetTicks();
    if (now - last_move < MOVE_DELAY) return;
    last_move = now;
    if (state == S_QUESTION) {
        if (dx && !dy) cursor ^= 1;
        else if (dy) cursor = (cursor + 2) % 4;
    }
}

static void draw_terrain(void) {
    fill((SDL_Rect){ 0, 0, W, H }, 58, 112, 68);
    /* 草地纹理（确定性，固定坐标，随摄像机滚动） */
    unsigned int s = 0x13579bdfu;
    for (int i = 0; i < 420; i++) {
        s ^= s << 13; s ^= s >> 17; s ^= s << 5;
        int gx = (int)(s % MAP_W) - cam_x;
        s ^= s << 13; s ^= s >> 17; s ^= s << 5;
        int gy = (int)(s % MAP_H) - cam_y;
        if (gx < -80 || gx > W + 80 || gy < -80 || gy > H + 80) continue;
        int shade = (int)(s % 3);
        fill((SDL_Rect){ gx, gy, 64, 40 }, shade ? 64 : 52, shade ? 124 : 104, shade ? 74 : 62);
    }
    /* 河流 */
    for (int y = 0; y < MAP_H; y += 12) {
        int rx = 1160 + (int)(90.0 * sin(y * 0.004)) - cam_x;
        int ry = y - cam_y;
        if (ry < -20 || ry > H + 20) continue;
        fill((SDL_Rect){ rx, ry, 90, 14 }, 54, 126, 198);
        fill((SDL_Rect){ rx + 12, ry, 66, 14 }, 72, 154, 224);
    }
    /* 湖泊 */
    disc(420 - cam_x, 800 - cam_y, 95, 54, 126, 198);
    disc(420 - cam_x, 800 - cam_y, 80, 72, 154, 224);
    disc(2080 - cam_x, 760 - cam_y, 70, 54, 126, 198);
    disc(2080 - cam_x, 760 - cam_y, 56, 72, 154, 224);
    /* 山脉 */
    static const int mx[8] = { 180, 760, 1480, 2200, 340, 1120, 1860, 2380 };
    static const int my[8] = { 480, 380, 470, 520, 1250, 1340, 1180, 1280 };
    for (int i = 0; i < 8; i++) {
        int x = mx[i] - cam_x, y = my[i] - cam_y;
        if (x < -120 || x > W + 120 || y < -120 || y > H + 120) continue;
        mountain(x, y, 110, 160, 118, 112, 104);
        mountain(x + 28, y + 6, 80, 110, 145, 140, 132);
    }
    /* 树林 */
    for (int i = 0; i < 46; i++) {
        int tx = (int)((i * 397 + 110) % (MAP_W - 120)) + 60;
        int ty = (int)((i * 823 + 90) % (MAP_H - 120)) + 60;
        int x = tx - cam_x, y = ty - cam_y;
        if (x < -50 || x > W + 50 || y < -50 || y > H + 50) continue;
        fill((SDL_Rect){ x - 5, y, 10, 26 }, 110, 76, 44);
        disc(x, y - 8, 26, 28, 96, 52);
        disc(x - 10, y - 16, 18, 36, 118, 62);
    }
    /* 神庙之间的道路 */
    SDL_SetRenderDrawColor(ren, 178, 148, 96, 255);
    for (int i = 1; i < n_temples; i++) {
        int x1 = temples[i - 1].x - cam_x, y1 = temples[i - 1].y - cam_y;
        int x2 = temples[i].x - cam_x, y2 = temples[i].y - cam_y;
        for (int k = -3; k <= 3; k++) SDL_RenderDrawLine(ren, x1, y1 + k, x2, y2 + k);
    }
}

static int nearest_target(int *dist) {
    int best_i = -1, best_d = 105 * 105;
    for (int i = 0; i < n_temples; i++) {
        if (temples[i].done) continue;
        int dx = temples[i].x - (int)hx, dy = temples[i].y - (int)hy;
        int d = dx * dx + dy * dy;
        if (d < best_d) { best_d = d; best_i = i; }
    }
    for (int i = 0; i < MAX_CHESTS; i++) {
        if (map_chests[i].taken) continue;
        int dx = map_chests[i].x - (int)hx, dy = map_chests[i].y - (int)hy;
        int d = dx * dx + dy * dy;
        if (d < best_d) { best_d = d; best_i = 1000 + i; }
    }
    *dist = best_d;
    return best_i;
}

static void render_map(void) {
    cam_x = (int)hx - W / 2;
    cam_y = (int)hy - H / 2;
    if (cam_x < 0) cam_x = 0;
    if (cam_y < 0) cam_y = 0;
    if (cam_x > MAP_W - W) cam_x = MAP_W - W;
    if (cam_y > MAP_H - H) cam_y = MAP_H - H;
    draw_terrain();

    SDL_Color white = { 235, 242, 255, 255 }, cyan = { 126, 226, 255, 255 };
    SDL_Color gold = { 255, 209, 102, 255 }, dim = { 180, 196, 224, 255 };

    for (int i = 0; i < n_temples; i++) {
        int x = temples[i].x - cam_x, y = temples[i].y - cam_y;
        if (x < -90 || x > W + 90 || y < -90 || y > H + 90) continue;
        int done = temples[i].done;
        fill((SDL_Rect){ x - 42, y + 18, 84, 18 }, 130, 126, 118);
        fill((SDL_Rect){ x - 34, y - 14, 68, 34 }, done ? 150 : 112, done ? 138 : 118, done ? 96 : 112);
        stroke((SDL_Rect){ x - 34, y - 14, 68, 34 }, done ? 255 : 175, done ? 209 : 185, done ? 102 : 195);
        fill((SDL_Rect){ x - 14, y - 4, 28, 24 }, 36, 42, 62);
        if (done) {
            disc(x, y - 28, 10, 255, 215, 90);
            text_center("已点亮", f_small, gold, x, y + 40);
        } else {
            disc(x, y - 28, 9, 100, 210, 255);
            text_center(MODE_NAME[temples[i].kind], f_small, white, x, y + 40);
        }
    }
    for (int i = 0; i < MAX_CHESTS; i++) {
        if (map_chests[i].taken) continue;
        int x = map_chests[i].x - cam_x, y = map_chests[i].y - cam_y;
        if (x < -60 || x > W + 60 || y < -60 || y > H + 60) continue;
        chest_icon(x, y, 3, 0);
    }

    int walking = (SDL_GetTicks() - last_step < 140) ? 1 : 0;
    hero(hx - cam_x - 40, hy - cam_y - 70, 4, walking ? 4 : 0, 0, hero_dir, hero_step);

    /* 顶部 HUD */
    fill((SDL_Rect){ 0, 0, W, 76 }, 16, 22, 40);
    text_at("勇者大冒险", f_opt, cyan, 30, 18);
    char buf[160];
    snprintf(buf, sizeof(buf), "神庙 %d / %d     得分 %d     金币 %d     连击 %d",
             done_count, INIT_TEMPLES, score, coins, streak);
    text_at(buf, f_small, white, 240, 26);
    for (int i = 0; i < MAX_LIVES; i++) {
        heart(1030 + i * 40, 36, 16, i < lives ? 251 : 60, i < lives ? 113 : 72, i < lives ? 133 : 98);
    }
    text_at("摇杆行走 · 靠近神庙按 A 挑战", f_small, dim, 30, 682);

    int d = 0, target = nearest_target(&d);
    if (target >= 0) {
        const char *msg = (target >= 1000) ? "按 A 开启宝箱" : "按 A 进入神庙挑战";
        fill((SDL_Rect){ 420, 620, 440, 50 }, 32, 46, 82);
        stroke((SDL_Rect){ 420, 620, 440, 50 }, 126, 226, 255);
        text_center(msg, f_opt, gold, 640, 630);
    }
}

static void render_quiz(void) {
    SDL_Color cyan = { 126, 226, 255, 255 }, white = { 235, 242, 255, 255 };
    SDL_Color dim = { 150, 168, 204, 255 }, gold = { 255, 209, 102, 255 };
    SDL_Color green = { 74, 222, 128, 255 }, red = { 251, 113, 133, 255 };
    Question *q = &temples[active_temple].q;
    char buf[160];

    fill((SDL_Rect){ 0, 0, W, 100 }, 16, 22, 40);
    snprintf(buf, sizeof(buf), "%s · 神庙挑战", MODE_NAME[temples[active_temple].kind]);
    text_at(buf, f_opt, cyan, 40, 20);
    for (int i = 0; i < MAX_LIVES; i++) {
        heart(1100 + i * 40, 40, 16, i < lives ? 251 : 60, i < lives ? 113 : 72, i < lives ? 133 : 98);
    }
    snprintf(buf, sizeof(buf), "得分 %d    金币 %d    连击 %d    已点亮 %d/%d",
             score, coins, streak, done_count, INIT_TEMPLES);
    text_at(buf, f_small, gold, 40, 62);

    int qy = 150;
    int used = draw_wrap(q->q, f_q, white, 60, qy, W - 240, 52);
    text_at(MODE_HINT[temples[active_temple].kind], f_small, dim, 60, qy + (used > 1 ? used * 52 : 52) + 6);
    if (q->double_score) text_at("双倍奖励题!", f_small, gold, 1080, 150);
    if (factor > 1) {
        snprintf(buf, sizeof(buf), "COMBO x%d!", factor);
        text_at(buf, f_opt, cyan, 1020, 185);
    }
    if (double_next) text_at("下题双倍分!", f_small, gold, 1020, 220);

    int pose = 0, hurt = 0;
    if (state == S_CHEST) {
        pose = 3;
    } else if (state == S_FEEDBACK) {
        if (picked == q->correct) pose = 1;
        else { pose = 2; hurt = 1; }
    }
    hero(1120, 190, 4, pose, hurt, 0, 0);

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

    int left = (state == S_QUESTION) ? time_left_ms() : TIME_LIMIT_MS;
    fill((SDL_Rect){ 60, 596, W - 120, 10 }, 37, 51, 90);
    Uint8 tr = left > 5000 ? 126 : 251, tg = left > 5000 ? 226 : 113, tb = left > 5000 ? 255 : 133;
    fill((SDL_Rect){ 60, 596, (W - 120) * left / TIME_LIMIT_MS, 10 }, tr, tg, tb);

    if (state == S_CHEST) {
        chest_icon(280, 650, 4, 1);
        const char *msg = (chest_reward == 1) ? "宝箱！地图上新增 3 座神庙" :
                          (chest_reward == 2) ? (lives < MAX_LIVES ? "宝箱！生命 +1" : "宝箱！金币 +50") :
                                                "宝箱！金币 +60，下题双倍分";
        text_at(msg, f_opt, gold, 360, 630);
        text_at("A 收下", f_small, cyan, 1080, 660);
    } else if (state == S_FEEDBACK) {
        char msg[512];
        if (picked == q->correct) snprintf(msg, sizeof(msg), "神庙点亮！+ %d 分", gain);
        else if (timed_out) snprintf(msg, sizeof(msg), "时间到！正确答案：%s", q->ans);
        else snprintf(msg, sizeof(msg), "答错，正确答案：%s", q->ans);
        text_at(msg, f_opt, (picked == q->correct) ? green : red, 60, 630);
        if (new_chest) text_at("宝箱已开启!", f_small, gold, 760, 634);
        if (q->eg[0]) draw_wrap(q->eg, f_small, dim, 60, 668, W - 220, 24);
        text_at("A 返回地图", f_small, dim, 1060, 668);
    } else {
        text_at("摇杆 / 十字键 移动    A 选中    X 提示(30币)    Y 加时(20币)    B 回地图",
                f_small, dim, 60, 664);
    }
    if (SDL_GetTicks() < flash_until) {
        Uint8 r = flash_red ? 251 : 255, g = flash_red ? 113 : 225, b = flash_red ? 133 : 130;
        stroke((SDL_Rect){ 3, 3, W - 6, H - 6 }, r, g, b);
        stroke((SDL_Rect){ 6, 6, W - 12, H - 12 }, r, g, b);
    }
}

static void render(void) {
    if (state == S_MAP) { render_map(); SDL_RenderPresent(ren); return; }
    if (state == S_QUESTION || state == S_FEEDBACK || state == S_CHEST) {
        SDL_SetRenderDrawColor(ren, 13, 18, 32, 255);
        SDL_RenderClear(ren);
        render_quiz(); SDL_RenderPresent(ren); return;
    }
    SDL_SetRenderDrawColor(ren, 13, 18, 32, 255);
    SDL_RenderClear(ren);
    SDL_Color cyan = { 126, 226, 255, 255 }, white = { 235, 242, 255, 255 };
    SDL_Color dim = { 150, 168, 204, 255 }, gold = { 255, 209, 102, 255 };
    SDL_Color red = { 251, 113, 133, 255 };
    if (state == S_TITLE) {
        hero(110, 150, 6, 0, 0, 0, 0);
        text_at("英语闯关 · 勇者大冒险", f_title, cyan, 340, 150);
        text_at("在广袤的地图上自由行走，点亮每一座英语神庙", f_q, white, 340, 230);
        text_at("摇杆移动 · 靠近神庙按 A 挑战 · 只按 A 选定答案", f_opt, gold, 340, 320);
        text_at("答对点亮神庙、攒连击、开宝箱；宝箱会召唤更多神庙", f_small, dim, 340, 390);
        if (best_score > 0) {
            char buf[128];
            snprintf(buf, sizeof(buf), "历史最高 %d 分    最多点亮 %d 座神庙", best_score, best_temples);
            text_at(buf, f_small, dim, 340, 450);
        }
        fill((SDL_Rect){ 340, 520, 260, 72 }, 42, 59, 104);
        stroke((SDL_Rect){ 340, 520, 260, 72 }, 126, 226, 255);
        text_center("A 开始冒险", f_opt, white, 470, 540);
    } else if (state == S_RESULT) {
        hero(120, 160, 6, 1, 0, 0, 0);
        text_at("所有神庙已点亮！", f_title, cyan, 330, 150);
        char buf[160];
        snprintf(buf, sizeof(buf), "总得分 %d      答对 %d 题      最高连击 %d", score, right, best);
        text_at(buf, f_q, white, 330, 240);
        for (int i = 0; i < 3; i++) heart(370 + i * 60, 340, 20, 251, 209, 102);
        SDL_Rect b1 = { 380, 440, 240, 72 }, b2 = { 670, 440, 240, 72 };
        fill(b1, 42, 59, 104); stroke(b1, 126, 226, 255);
        fill(b2, 29, 40, 70); stroke(b2, 58, 77, 122);
        text_center("A 继续冒险", f_opt, white, 500, 460);
        text_center("B 返回标题", f_opt, white, 790, 460);
    } else {
        hero(120, 160, 6, 2, 1, 0, 0);
        text_at("勇者倒下了…", f_title, red, 330, 150);
        char buf[160];
        snprintf(buf, sizeof(buf), "本局得分 %d      已点亮 %d 座神庙", score, done_count);
        text_at(buf, f_q, white, 330, 250);
        text_at("已点亮的神庙会保留，复活后继续冒险", f_small, dim, 330, 320);
        SDL_Rect b1 = { 380, 440, 240, 72 }, b2 = { 670, 440, 240, 72 };
        fill(b1, 42, 59, 104); stroke(b1, 126, 226, 255);
        fill(b2, 29, 40, 70); stroke(b2, 58, 77, 122);
        text_center("A 复活继续", f_opt, white, 500, 460);
        text_center("B 返回标题", f_opt, white, 790, 460);
    }
    SDL_RenderPresent(ren);
}

int main(int argc, char **argv) {
    (void)argc; (void)argv;
    seed_rng();
    load_save();
    build_world();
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

    /* 地图输入状态 */
    int dpad[4] = { 0, 0, 0, 0 };
    SDL_Event ev;
    int running = 1;
    while (running) {
        while (SDL_PollEvent(&ev)) {
            if (ev.type == SDL_QUIT) { running = 0; break; }
            if (ev.type == SDL_CONTROLLERBUTTONDOWN || ev.type == SDL_CONTROLLERBUTTONUP) {
                SDL_GameControllerButton b = (SDL_GameControllerButton)ev.cbutton.button;
                int down = (ev.type == SDL_CONTROLLERBUTTONDOWN);
                if (b == SDL_CONTROLLER_BUTTON_DPAD_UP) dpad[0] = down;
                else if (b == SDL_CONTROLLER_BUTTON_DPAD_DOWN) dpad[1] = down;
                else if (b == SDL_CONTROLLER_BUTTON_DPAD_LEFT) dpad[2] = down;
                else if (b == SDL_CONTROLLER_BUTTON_DPAD_RIGHT) dpad[3] = down;
                if (!down) continue;
                if (state == S_MAP) {
                    if (b == SDL_CONTROLLER_BUTTON_A) {
                        int d = 0, t = nearest_target(&d);
                        if (t >= 1000) { map_chests[t - 1000].taken = 1; coins += 40; }
                        else if (t >= 0) start_question(t);
                    } else if (b == SDL_CONTROLLER_BUTTON_B) state = S_TITLE;
                } else if (state == S_TITLE) {
                    if (b == SDL_CONTROLLER_BUTTON_A) start_adventure();
                } else if (state == S_QUESTION) {
                    if (b == SDL_CONTROLLER_BUTTON_DPAD_UP) move_cursor(0, -1);
                    else if (b == SDL_CONTROLLER_BUTTON_DPAD_DOWN) move_cursor(0, 1);
                    else if (b == SDL_CONTROLLER_BUTTON_DPAD_LEFT) move_cursor(-1, 0);
                    else if (b == SDL_CONTROLLER_BUTTON_DPAD_RIGHT) move_cursor(1, 0);
                    else if (b == SDL_CONTROLLER_BUTTON_A) choose(cursor);
                    else if (b == SDL_CONTROLLER_BUTTON_X) use_hint();
                    else if (b == SDL_CONTROLLER_BUTTON_Y) use_freeze();
                    else if (b == SDL_CONTROLLER_BUTTON_B) state = S_MAP;
                } else if (state == S_CHEST) {
                    if (b == SDL_CONTROLLER_BUTTON_A) take_chest();
                } else if (state == S_FEEDBACK) {
                    if (b == SDL_CONTROLLER_BUTTON_A) advance();
                    else if (b == SDL_CONTROLLER_BUTTON_B) state = S_MAP;
                } else if (state == S_RESULT || state == S_GAMEOVER) {
                    if (b == SDL_CONTROLLER_BUTTON_A) {
                        if (state == S_GAMEOVER) lives = MAX_LIVES;
                        state = S_MAP;
                    } else if (b == SDL_CONTROLLER_BUTTON_B) state = S_TITLE;
                }
            } else if (ev.type == SDL_FINGERDOWN) {
                if (state == S_TITLE) start_adventure();
                else if (state == S_MAP) {
                    int d = 0, t = nearest_target(&d);
                    if (t >= 1000) { map_chests[t - 1000].taken = 1; coins += 40; }
                    else if (t >= 0) start_question(t);
                } else if (state == S_QUESTION) choose(cursor);
                else if (state == S_CHEST) take_chest();
                else if (state == S_FEEDBACK) advance();
                else if (state == S_RESULT || state == S_GAMEOVER) {
                    if (state == S_GAMEOVER) lives = MAX_LIVES;
                    state = S_MAP;
                }
            }
        }

        if (state == S_MAP) {
            float ax = 0, ay = 0;
            if (pad) {
                Sint16 lx = SDL_GameControllerGetAxis(pad, SDL_CONTROLLER_AXIS_LEFTX);
                Sint16 ly = SDL_GameControllerGetAxis(pad, SDL_CONTROLLER_AXIS_LEFTY);
                if (lx > 5000 || lx < -5000) ax = lx / 32767.0f;
                if (ly > 5000 || ly < -5000) ay = ly / 32767.0f;
            }
            if (dpad[3]) ax = 1.0f;
            if (dpad[2]) ax = -1.0f;
            if (dpad[1]) ay = 1.0f;
            if (dpad[0]) ay = -1.0f;
            if (ax != 0 || ay != 0) {
                float len = sqrtf(ax * ax + ay * ay);
                if (len > 1.0f) { ax /= len; ay /= len; }
                hx += ax * HERO_SPEED * 0.016f;
                hy += ay * HERO_SPEED * 0.016f;
                if (hx < 50) hx = 50;
                if (hx > MAP_W - 50) hx = MAP_W - 50;
                if (hy < 80) hy = 80;
                if (hy > MAP_H - 50) hy = MAP_H - 50;
                if (fabsf(ax) > fabsf(ay)) hero_dir = ax > 0 ? 3 : 2;
                else hero_dir = ay > 0 ? 0 : 1;
                Uint32 now = SDL_GetTicks();
                if (now - last_step > 140) { last_step = now; hero_step ^= 1; }
            }
        } else if (state == S_QUESTION) {
            if (pad && !dpad[0] && !dpad[1] && !dpad[2] && !dpad[3]) {
                Sint16 lx = SDL_GameControllerGetAxis(pad, SDL_CONTROLLER_AXIS_LEFTX);
                Sint16 ly = SDL_GameControllerGetAxis(pad, SDL_CONTROLLER_AXIS_LEFTY);
                int dx = (lx > 8000) ? 1 : (lx < -8000 ? -1 : 0);
                int dy = (ly > 8000) ? 1 : (ly < -8000 ? -1 : 0);
                if (dx || dy) move_cursor(dx, dy);
            }
            if (time_left_ms() <= 0) on_timeout();
        }
        render();
    }
    if (pad) SDL_GameControllerClose(pad);
    TTF_CloseFont(f_title); TTF_CloseFont(f_q); TTF_CloseFont(f_opt);
    TTF_CloseFont(f_small); TTF_CloseFont(f_big);
    TTF_Quit(); SDL_DestroyRenderer(ren); SDL_DestroyWindow(win); SDL_Quit();
    return 0;
}
