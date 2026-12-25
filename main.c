#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <SDL2/SDL.h>
#include <SDL2/SDL_ttf.h>
#include "questions.h"

#define W 1280
#define H 720
#define ROUND 10
#define NMODES 5

static const char *MODE_NAME[NMODES] = {
    "短语英译中", "短语中译英", "反义词配对", "易混短语辨析", "随机混合"
};
static const char *MODE_HINT[4] = {
    "选出对应的中文释义", "选出对应的英文", "选出它的反义词", "选出对应的英文短语"
};
static const char *KEY_LABEL[4] = { "A", "B", "X", "Y" };

typedef struct {
    char q[600];
    char ans[256];
    char opts[4][256];
    char eg[256];
    int correct;
} Question;

typedef enum { S_MENU, S_QUESTION, S_FEEDBACK, S_RESULT } State;

static SDL_Window *win;
static SDL_Renderer *ren;
static TTF_Font *f_title, *f_q, *f_opt, *f_small, *f_big;
static SDL_GameController *pad;
static State state = S_MENU;
static int mode = 0, cursor = 0, idx = 0, score = 0, streak = 0, best = 0, right = 0, picked = -1;
static Question qs[ROUND];
static int got[ROUND];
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

static void start_round(int m) {
    mode = m; idx = 0; score = 0; streak = 0; best = 0; right = 0; picked = -1;
    for (int i = 0; i < ROUND; i++) { make_question(m, &qs[i]); got[i] = 0; }
    state = S_QUESTION;
}

static void choose(int i) {
    if (state != S_QUESTION || i < 0 || i > 3) return;
    picked = i;
    int ok = (i == qs[idx].correct);
    got[idx] = ok;
    if (ok) { score += 10 + streak * 2; streak++; if (streak > best) best = streak; right++; }
    else streak = 0;
    state = S_FEEDBACK;
}

static void render(void) {
    SDL_SetRenderDrawColor(ren, 13, 18, 32, 255);
    SDL_RenderClear(ren);
    SDL_Color cyan = { 126, 226, 255, 255 }, white = { 235, 242, 255, 255 };
    SDL_Color dim = { 150, 168, 204, 255 }, gold = { 255, 209, 102, 255 };
    SDL_Color green = { 74, 222, 128, 255 }, red = { 251, 113, 133, 255 };

    if (f_title) {
        text_at("英语闯关", f_title, cyan, 50, 28);
        text_at("九年级 · 短语 / 反义词 / 辨析", f_small, dim, 260, 46);
    }
    fill((SDL_Rect){ 0, 100, W, 2 }, 46, 61, 99);

    if (state == S_MENU) {
        if (f_q) text_at("选择题型", f_q, white, 70, 140);
        int y0 = 210;
        char line[160];
        for (int i = 0; i < NMODES; i++) {
            SDL_Rect box = { 70, y0 + i * 86, 1140, 70 };
            int sel = (i == cursor);
            fill(box, sel ? 42 : 29, sel ? 59 : 40, sel ? 104 : 70);
            stroke(box, sel ? 126 : 58, sel ? 226 : 77, sel ? 255 : 122);
            snprintf(line, sizeof(line), "%s", MODE_NAME[i]);
            text_at(line, f_opt, sel ? cyan : white, 100, y0 + i * 86 + 16);
            const char *d = "";
            if (i == 0 || i == 1) snprintf(line, sizeof(line), "共 %d 条", N_PHRASES), d = line;
            else if (i == 2) snprintf(line, sizeof(line), "共 %d 组", N_ANTONYMS), d = line;
            else if (i == 3) snprintf(line, sizeof(line), "共 %d 条", N_CONTRASTS), d = line;
            else d = "四种题型混合抽题";
            text_at(d, f_small, dim, 420, y0 + i * 86 + 22);
        }
        text_at("十字键 上下 选择    A 确认", f_small, dim, 70, 668);
    } else if (state == S_QUESTION || state == S_FEEDBACK) {
        char buf[128];
        snprintf(buf, sizeof(buf), "%s      第 %d / %d 题", MODE_NAME[mode], idx + 1, ROUND);
        text_at(buf, f_opt, cyan, 50, 122);
        snprintf(buf, sizeof(buf), "得分 %d    连击 %d    最高连击 %d    答对 %d", score, streak, best, right);
        text_at(buf, f_small, gold, 50, 166);

        Question *q = &qs[idx];
        int qy = 215;
        int used = draw_wrap(q->q, f_q, white, 60, qy, W - 120, 52);
        if (mode != 4 && q->eg[0]) {
            /* 辨析题提示用下方小字 */
        }
        const char *hint = (mode == 4) ? "选出正确选项" : MODE_HINT[mode];
        text_at(hint, f_small, dim, 60, qy + (used > 1 ? used * 52 : 52) + 6);

        int bx[2] = { 60, 660 }, by[2] = { 330, 465 };
        for (int i = 0; i < 4; i++) {
            SDL_Rect box = { bx[i % 2], by[i / 2], 560, 110 };
            Uint8 r = 29, g = 40, b = 70, br = 58, bg = 77, bb = 122;
            if (state == S_FEEDBACK) {
                if (i == q->correct) { r = 24; g = 70; b = 50; br = 74; bg = 222; bb = 128; }
                else if (i == picked) { r = 82; g = 36; b = 46; br = 251; bg = 113; bb = 133; }
            } else if (i == cursor) {
                r = 42; g = 59; b = 104; br = 126; bg = 226; bb = 255;
            }
            fill(box, r, g, b);
            stroke(box, br, bg, bb);
            text_at(KEY_LABEL[i], f_opt, cyan, box.x + 20, box.y + 34);
            draw_wrap(q->opts[i], f_opt, white, box.x + 76, box.y + 28, 455, 34);
        }

        /* 进度条 */
        fill((SDL_Rect){ 60, 606, W - 120, 8 }, 37, 51, 90);
        fill((SDL_Rect){ 60, 606, (W - 120) * idx / ROUND, 8 }, 126, 226, 255);

        if (state == S_FEEDBACK) {
            char msg[512];
            if (picked == q->correct) snprintf(msg, sizeof(msg), "答对！+ %d 分", 10 + (streak - 1) * 2);
            else snprintf(msg, sizeof(msg), "答错，正确答案：%s", q->ans);
            text_at(msg, f_opt, (picked == q->correct) ? green : red, 60, 625);
            if (q->eg[0]) draw_wrap(q->eg, f_small, dim, 60, 664, W - 160, 24);
            text_at("A 继续", f_small, dim, 1130, 668);
        } else {
            text_at("十字键 / A B X Y 选择       B 返回菜单", f_small, dim, 60, 664);
        }
    } else {
        char buf[128];
        snprintf(buf, sizeof(buf), "%s · 本轮结束", MODE_NAME[mode]);
        text_at(buf, f_title, cyan, 50, 140);
        snprintf(buf, sizeof(buf), "%d", score);
        text_at("总得分", f_opt, dim, 480, 230);
        text_at(buf, f_big, gold, 600, 215);
        snprintf(buf, sizeof(buf), "答对 %d / %d      正确率 %d%%      最高连击 %d",
                 right, ROUND, right * 100 / ROUND, best);
        text_center(buf, f_q, white, W / 2, 350);
        SDL_Rect b1 = { 400, 460, 220, 72 }, b2 = { 660, 460, 220, 72 };
        fill(b1, 42, 59, 104); stroke(b1, 126, 226, 255);
        fill(b2, 29, 40, 70); stroke(b2, 58, 77, 122);
        text_center("A 再来一轮", f_opt, white, 510, 480);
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
                if (b == SDL_CONTROLLER_BUTTON_DPAD_UP) {
                    if (state == S_MENU) cursor = (cursor + NMODES - 1) % NMODES;
                    else if (state == S_QUESTION) cursor = (cursor + 2) % 4;
                } else if (b == SDL_CONTROLLER_BUTTON_DPAD_DOWN) {
                    if (state == S_MENU) cursor = (cursor + 1) % NMODES;
                    else if (state == S_QUESTION) cursor = (cursor + 2) % 4;
                } else if (b == SDL_CONTROLLER_BUTTON_DPAD_LEFT || b == SDL_CONTROLLER_BUTTON_DPAD_RIGHT) {
                    if (state == S_QUESTION) cursor ^= 1;
                } else if (b == SDL_CONTROLLER_BUTTON_A) {
                    if (state == S_MENU) start_round(cursor);
                    else if (state == S_QUESTION) choose(cursor);
                    else if (state == S_FEEDBACK) { idx++; state = (idx >= ROUND) ? S_RESULT : S_QUESTION; cursor = 0; }
                    else if (state == S_RESULT) start_round(mode);
                } else if (b == SDL_CONTROLLER_BUTTON_B) {
                    state = S_MENU; cursor = 0;
                } else if (b == SDL_CONTROLLER_BUTTON_X || b == SDL_CONTROLLER_BUTTON_Y) {
                    if (state == S_QUESTION) choose((b == SDL_CONTROLLER_BUTTON_X) ? 2 : 3);
                }
            } else if (ev.type == SDL_FINGERDOWN) {
                float fx = ev.tfinger.x, fy = ev.tfinger.y;
                if (state == S_MENU) {
                    if (fy * H >= 210 && fy * H < 210 + NMODES * 86) {
                        int k = (int)((fy * H - 210) / 86);
                        if (k >= 0 && k < NMODES) start_round(k);
                    }
                } else if (state == S_QUESTION) {
                    int k = hit_option(fx, fy);
                    if (k >= 0) choose(k);
                } else if (state == S_FEEDBACK) {
                    if (fy * H > 600) { idx++; state = (idx >= ROUND) ? S_RESULT : S_QUESTION; cursor = 0; }
                } else if (state == S_RESULT) {
                    if (fx > 0.3f) start_round(mode); else { state = S_MENU; cursor = 0; }
                }
            }
        }
        render();
    }
    if (pad) SDL_GameControllerClose(pad);
    TTF_CloseFont(f_title); TTF_CloseFont(f_q); TTF_CloseFont(f_opt);
    TTF_CloseFont(f_small); TTF_CloseFont(f_big);
    TTF_Quit(); SDL_DestroyRenderer(ren); SDL_DestroyWindow(win); SDL_Quit();
    return 0;
}
