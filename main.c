#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <png.h>
#include <SDL2/SDL.h>
#include <SDL2/SDL_ttf.h>
#include "questions.h"

#define W 1280
#define H 720
#define MAP_W 2688
#define MAP_H 1536
#define MAX_TEMPLES 40
#define INIT_TEMPLES 18
#define MAX_CHESTS 8
#define NMODES 4
#define NZOOM 4

#define TIME_LIMIT_MS 16000
#define MAX_LIVES 3
#define COST_HINT 30
#define COST_FREEZE 20
#define MOVE_DELAY 140
#define INTERACT_R 135
#define HOP_MS 165
#define HOP_DIST 52
#define AXIS_DEAD 4200
#define AXIS_REPEAT 190

#define BTN_A 0
#define BTN_B 1
#define BTN_X 2
#define BTN_Y 3
#define BTN_UP 4
#define BTN_DOWN 5
#define BTN_LEFT 6
#define BTN_RIGHT 7

static const float ZOOM_LEVEL[NZOOM] = { 0.45f, 0.70f, 1.0f, 1.40f };
static const char *MODE_NAME[NMODES] = { "短语英译中", "短语中译英", "反义词配对", "易混短语辨析" };
static const char *MODE_HINT[NMODES] = {
    "选出对应的中文释义", "选出对应的英文", "选出它的反义词", "选出对应的英文短语"
};
static const char *OPT_LABEL[4] = { "1", "2", "3", "4" };
static const char *SAVE_PATH = "/switch/englishquiz/save.dat";
static const char *ASSET_DIR = "/switch/englishquiz/assets/";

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
    S_TITLE, S_MAP, S_QUESTION, S_FEEDBACK, S_CHEST, S_RESULT, S_GAMEOVER, S_STUDY
} State;

static SDL_Window *win;
static SDL_Renderer *ren;
static TTF_Font *f_title, *f_q, *f_opt, *f_small, *f_big;
static SDL_Texture *tex_map, *tex_temple, *tex_hero;
static SDL_GameController *pad;
static SDL_Joystick *joy;
static State state = S_TITLE;
static int menu_sel = 0, study_cat = 0, study_idx = 0, study_show = 0;
static Uint32 last_study_move = 0;

static int btn_prev[8];
static int confirm_raw = -1, raw_prev_a = 0, raw_prev_b = 0;
static int prev_l = 0, prev_r = 0;
static int axis_dir_prev[4] = { 0, 0, 0, 0 };
static Uint32 axis_dir_at[4] = { 0, 0, 0, 0 };
static float joy_ax = 0, joy_ay = 0;

static Temple temples[MAX_TEMPLES];
static Uint32 lit_at[MAX_TEMPLES];
static int n_temples = 0, done_count = 0, active_temple = -1;
static MapChest map_chests[MAX_CHESTS];
static float hx = 900.0f, hy = 768.0f;
static int hero_step = 0, hero_dir = 0;
static Uint32 last_hop = 0;
static int cam_x = 0, cam_y = 0;
static float zoom = 1.0f;
static int zoom_idx = 2;

static Uint32 chest_fx_at = 0;
static int chest_fx_x = 0, chest_fx_y = 0;
static char chest_fx_msg[96];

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
    int px = size * 3 / 2; /* 1080p 原生光栅化，显示时缩回逻辑尺寸 */
    for (unsigned i = 0; i < sizeof(paths) / sizeof(paths[0]); i++) {
        TTF_Font *f = TTF_OpenFont(paths[i], px);
        if (f) return f;
    }
    return NULL;
}

static SDL_Texture *load_png(const char *name) {
    const char *dirs[] = { ASSET_DIR, "./assets/", "./", "/switch/englishquiz/" };
    char path[320];
    FILE *f = NULL;
    for (unsigned i = 0; i < sizeof(dirs) / sizeof(dirs[0]); i++) {
        snprintf(path, sizeof(path), "%s%s", dirs[i], name);
        f = fopen(path, "rb");
        if (f) break;
    }
    if (!f) { fprintf(stderr, "Cannot open asset %s\n", name); return NULL; }
    png_structp png = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
    if (!png) { fclose(f); return NULL; }
    png_infop info = png_create_info_struct(png);
    if (!info) { png_destroy_read_struct(&png, NULL, NULL); fclose(f); return NULL; }
    if (setjmp(png_jmpbuf(png))) {
        png_destroy_read_struct(&png, &info, NULL); fclose(f); return NULL;
    }
    png_init_io(png, f);
    png_read_info(png, info);
    png_uint_32 pw = png_get_image_width(png, info);
    png_uint_32 ph = png_get_image_height(png, info);
    int depth = png_get_bit_depth(png, info);
    int ctype = png_get_color_type(png, info);
    if (depth == 16) png_set_strip_16(png);
    if (ctype == PNG_COLOR_TYPE_PALETTE) png_set_palette_to_rgb(png);
    if (ctype == PNG_COLOR_TYPE_GRAY && depth < 8) png_set_expand_gray_1_2_4_to_8(png);
    if (png_get_valid(png, info, PNG_INFO_tRNS)) png_set_tRNS_to_alpha(png);
    if (ctype == PNG_COLOR_TYPE_GRAY || ctype == PNG_COLOR_TYPE_GRAY_ALPHA) png_set_gray_to_rgb(png);
    if (ctype != PNG_COLOR_TYPE_RGB_ALPHA) png_set_add_alpha(png, 255, PNG_FILLER_AFTER);
    png_read_update_info(png, info);
    int stride = (int)png_get_rowbytes(png, info);
    Uint8 *buf = (Uint8 *)malloc((size_t)stride * ph);
    png_bytep *rows = (png_bytep *)malloc(sizeof(png_bytep) * ph);
    if (!buf || !rows) { free(buf); free(rows); png_destroy_read_struct(&png, &info, NULL); fclose(f); return NULL; }
    for (png_uint_32 y = 0; y < ph; y++) rows[y] = buf + y * stride;
    png_read_image(png, rows);
    png_read_end(png, NULL);
    fclose(f);
    free(rows);
    png_destroy_read_struct(&png, &info, NULL);
    SDL_Surface *s = SDL_CreateRGBSurfaceFrom(buf, (int)pw, (int)ph, 32, stride,
                                             0x00FF0000, 0x0000FF00, 0x000000FF, 0xFF000000);
    SDL_Texture *t = NULL;
    if (s) { t = SDL_CreateTextureFromSurface(ren, s); SDL_FreeSurface(s); }
    free(buf);
    return t;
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
static void glow_disc(int cx, int cy, int r, Uint8 cr, Uint8 cg, Uint8 cb, Uint8 a) {
    if (r <= 0 || a == 0) return;
    SDL_SetRenderDrawBlendMode(ren, SDL_BLENDMODE_BLEND);
    SDL_SetRenderDrawColor(ren, cr, cg, cb, a);
    for (int dy = -r; dy <= r; dy++) {
        int v = r * r - dy * dy;
        int dx = v > 0 ? (int)sqrt((double)v) : 0;
        SDL_Rect line = { cx - dx, cy + dy, dx * 2 + 1, 1 };
        SDL_RenderFillRect(ren, &line);
    }
    SDL_SetRenderDrawBlendMode(ren, SDL_BLENDMODE_NONE);
}

/* 神庙点亮特效：持续金色光晕 + 扩散光环 + 上升光柱 + 迸发粒子 */
static void draw_lit_fx(int x, int y, Uint32 lit_time, float z) {
    int el = lit_time ? (int)(SDL_GetTicks() - lit_time) : 99999;
    float t = el < 1400 ? el / 1400.0f : 1.0f;
    int cy = y - (int)(40 * z);

    glow_disc(x, cy, (int)(80 * z), 255, 190, 70, 50);
    glow_disc(x, cy, (int)(58 * z), 255, 225, 120, 65);
    if (t >= 1.0f) return;

    float fade = 1.0f - t;
    int rr = (int)((55 + t * 175) * z);
    glow_disc(x, cy, rr, 255, 220, 110, (Uint8)(105 * fade));
    glow_disc(x, cy, (int)(rr * 0.72f), 255, 245, 180, (Uint8)(95 * fade));

    SDL_SetRenderDrawBlendMode(ren, SDL_BLENDMODE_BLEND);
    int bw = (int)((54 + 24 * fade) * z);
    for (int k = 0; k < 14; k++) {
        SDL_Rect beam = { x - bw / 2, cy - (int)(k * 18 * z) - (int)(18 * z), bw, (int)(10 * z) + 1 };
        SDL_SetRenderDrawColor(ren, 255, 236, 160, (Uint8)(125 * fade * (1.0f - k / 14.0f)));
        SDL_RenderFillRect(ren, &beam);
    }
    SDL_SetRenderDrawBlendMode(ren, SDL_BLENDMODE_NONE);

    for (int i = 0; i < 14; i++) {
        double ang = i * (6.2831853 / 14) + (x % 17) * 0.03;
        double dist = (36 + t * (160 + (i % 4) * 28)) * z;
        int px = x + (int)(cos(ang) * dist);
        int py = cy + (int)(sin(ang) * dist * 0.75) - (int)(t * t * 70 * z);
        int pr = (int)((2 + 6 * fade + (i % 3)) * z) + 1;
        if (i % 2) glow_disc(px, py, pr, 255, 245, 190, (Uint8)(235 * fade));
        else glow_disc(px, py, pr, 126, 226, 255, (Uint8)(220 * fade));
    }
}

static void text_center(const char *text, TTF_Font *font, SDL_Color col, int cx, int y);

/* 宝箱开启特效：金光扩散 + 金币粒子 + 上浮文字 */
static void draw_chest_fx(int x, int y) {
    int el = chest_fx_at ? (int)(SDL_GetTicks() - chest_fx_at) : 99999;
    if (el < 0 || el > 1500) return;
    float t = el / 1500.0f, fade = 1.0f - t;
    int cy = y - 24 - (int)(t * 70);
    glow_disc(x, y - 24, (int)(40 + t * 120), 255, 215, 90, (Uint8)(150 * fade));
    glow_disc(x, y - 24, (int)(20 + t * 65), 255, 248, 190, (Uint8)(180 * fade));
    for (int i = 0; i < 10; i++) {
        double ang = i * (6.2831853 / 10) + 0.4;
        double dist = (20 + t * (90 + (i % 3) * 25)) * zoom;
        int px = x + (int)(cos(ang) * dist);
        int py = y - 24 + (int)(sin(ang) * dist * 0.7) - (int)(t * t * 90);
        glow_disc(px, py, (int)((3 + 3 * fade) * zoom) + 1, 255, 230, 120, (Uint8)(240 * fade));
    }
    SDL_Color col = { 255, 232, 130, (Uint8)(255 * fade) };
    text_center(chest_fx_msg, f_opt, col, x, cy - 40);
}

static void heart(int cx, int cy, int s, Uint8 cr, Uint8 cg, Uint8 cb) {
    disc(cx - s / 2, cy - s / 3, s / 2 + 1, cr, cg, cb);
    disc(cx + s / 2, cy - s / 3, s / 2 + 1, cr, cg, cb);
    for (int dy = 0; dy <= s; dy++) {
        int w = (s - dy) * 2 / 3 + 1;
        fill((SDL_Rect){ cx - w, cy + dy - s / 4, w * 2 + 1, 1 }, cr, cg, cb);
    }
}
static void draw_chest(int x, int y, float z) {
    int s = z < 0.5f ? 1 : 0;
    fill((SDL_Rect){ x - 34 * s, y - 8 * s, 68 * s, 10 * s }, 24, 32, 30);
    fill((SDL_Rect){ x - 30 * s, y - 40 * s, 60 * s, 34 * s }, 148, 94, 48);
    stroke((SDL_Rect){ x - 30 * s, y - 40 * s, 60 * s, 34 * s }, 255, 209, 102);
    fill((SDL_Rect){ x - 30 * s, y - 28 * s, 60 * s, 5 * s }, 255, 209, 102);
    fill((SDL_Rect){ x - 34 * s, y - 48 * s, 68 * s, 12 * s }, 168, 110, 56);
    stroke((SDL_Rect){ x - 34 * s, y - 48 * s, 68 * s, 12 * s }, 255, 209, 102);
    fill((SDL_Rect){ x - 6 * s, y - 32 * s, 12 * s, 14 * s }, 255, 224, 110);
    stroke((SDL_Rect){ x - 6 * s, y - 32 * s, 12 * s, 14 * s }, 130, 80, 30);
    disc(x, y - 54 * s, 5 > s ? 5 : 3, 126, 226, 255);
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
            if (w > maxw * 3 / 2 && take > 0) break;
            take += step;
            if (take >= 900) break;
        }
        if (take <= 0) take = 1;
        memcpy(line, text + i, take);
        line[take] = 0;
        SDL_Surface *s = TTF_RenderUTF8_Blended(font, line, col);
        if (s) {
            SDL_Texture *t = SDL_CreateTextureFromSurface(ren, s);
            SDL_Rect dst = { x, y + n * lineh, s->w * 2 / 3, s->h * 2 / 3 };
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
    SDL_Rect dst = { x, y, s->w * 2 / 3, s->h * 2 / 3 };
    SDL_RenderCopy(ren, t, NULL, &dst);
    SDL_DestroyTexture(t);
    SDL_FreeSurface(s);
}
static void text_center(const char *text, TTF_Font *font, SDL_Color col, int cx, int y) {
    if (!text || !*text) return;
    SDL_Surface *s = TTF_RenderUTF8_Blended(font, text, col);
    if (!s) return;
    SDL_Texture *t = SDL_CreateTextureFromSurface(ren, s);
    int dw = s->w * 2 / 3, dh = s->h * 2 / 3;
    SDL_Rect dst = { cx - dw / 2, y, dw, dh };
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

static void add_temple(int x, int y, int kind) {
    if (n_temples >= MAX_TEMPLES) return;
    Temple *t = &temples[n_temples++];
    t->x = x; t->y = y; t->kind = kind; t->done = 0; t->failed = 0;
    lit_at[n_temples - 1] = 0;
    make_question(kind, &t->q);
}
static void build_world(void) {
    n_temples = 0; done_count = 0; active_temple = -1;
    static const int gx[6] = { 250, 700, 1150, 1600, 2050, 2450 };
    static const int gy[3] = { 260, 780, 1300 };
    for (int r = 0; r < 3; r++) {
        for (int c = 0; c < 6; c++) {
            int i = r * 6 + c;
            int x = gx[c] + (int)(rnd() % 90) - 45;
            int y = gy[r] + (int)(rnd() % 80) - 40;
            add_temple(x, y, (i + (int)(rnd() % 4)) % NMODES);
        }
    }
    static const int cx[MAX_CHESTS] = { 470, 940, 1380, 1820, 2260, 620, 1500, 2320 };
    static const int cy[MAX_CHESTS] = { 520, 500, 540, 520, 560, 1040, 1060, 1040 };
    for (int i = 0; i < MAX_CHESTS; i++) {
        map_chests[i].x = cx[i]; map_chests[i].y = cy[i]; map_chests[i].taken = 0;
    }
}
static void summon_temples(int count) {
    for (int k = 0; k < count && n_temples < MAX_TEMPLES; k++) {
        for (int tries = 0; tries < 40; tries++) {
            int x = 180 + (int)(rnd() % (MAP_W - 360));
            int y = 220 + (int)(rnd() % (MAP_H - 380));
            int ok = 1;
            for (int i = 0; i < n_temples; i++) {
                int dx = temples[i].x - x, dy = temples[i].y - y;
                if (dx * dx + dy * dy < 240 * 240) { ok = 0; break; }
            }
            if (ok) { add_temple(x, y, (int)(rnd() % NMODES)); break; }
        }
    }
}

static int nearest_target(int *dist);
static void start_question(int ti) {
    active_temple = ti;
    cursor = 0; picked = -1; timed_out = 0; gain = 0; new_chest = 0;
    hint_used = 0; bonus_ms = 0; double_next = 0; last_move = 0;
    for (int i = 0; i < 4; i++) hidden[i] = 0;
    factor = (streak >= 5) ? 3 : (streak >= 2) ? 2 : 1;
    q_start = SDL_GetTicks();
    state = S_QUESTION;
}
static void start_adventure(void) {
    score = 0; streak = 0; best = 0; right = 0;
    lives = MAX_LIVES; coins = 50; factor = 1;
    hx = 900.0f; hy = 768.0f;
    cam_x = -1; cam_y = -1;
    zoom_idx = 2; zoom = ZOOM_LEVEL[zoom_idx];
    chest_fx_at = 0;
    build_world();
    state = S_MAP;
}
static int study_count(void) {
    if (study_cat == 0 || study_cat == 1) return N_PHRASES;
    if (study_cat == 2) return N_ANTONYMS;
    return N_CONTRASTS;
}
static void start_study(void) {
    study_idx = 0; study_show = 0;
    state = S_STUDY;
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
            temples[active_temple].done = 1; temples[active_temple].failed = 0;
            lit_at[active_temple] = SDL_GetTicks();
            done_count++;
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
static void handle_button(int b) {
    if (state == S_MAP) {
        if (b == BTN_A) {
            int d = 0, t = nearest_target(&d);
            if (t >= 1000) {
                map_chests[t - 1000].taken = 1;
                coins += 40;
                chest_fx_at = SDL_GetTicks();
                chest_fx_x = (int)((map_chests[t - 1000].x - cam_x) * zoom);
                chest_fx_y = (int)((map_chests[t - 1000].y - cam_y) * zoom);
                snprintf(chest_fx_msg, sizeof(chest_fx_msg), "+40 金币!");
            } else if (t >= 0) start_question(t);
        } else if (b == BTN_B) state = S_TITLE;
    } else if (state == S_TITLE) {
        if (b == BTN_UP || b == BTN_DOWN || b == BTN_LEFT || b == BTN_RIGHT) menu_sel ^= 1;
        else if (b == BTN_A) { if (menu_sel == 0) start_adventure(); else start_study(); }
    } else if (state == S_STUDY) {
        int n = study_count();
        if (b == BTN_UP) { study_idx = (study_idx + n - 1) % n; study_show = 0; }
        else if (b == BTN_DOWN) { study_idx = (study_idx + 1) % n; study_show = 0; }
        else if (b == BTN_LEFT) { study_cat = (study_cat + NMODES - 1) % NMODES; study_idx = 0; study_show = 0; }
        else if (b == BTN_RIGHT) { study_cat = (study_cat + 1) % NMODES; study_idx = 0; study_show = 0; }
        else if (b == BTN_A) study_show = !study_show;
        else if (b == BTN_Y) start_adventure();
        else if (b == BTN_B) state = S_TITLE;
    } else if (state == S_QUESTION) {
        if (b == BTN_UP) move_cursor(0, -1);
        else if (b == BTN_DOWN) move_cursor(0, 1);
        else if (b == BTN_LEFT) move_cursor(-1, 0);
        else if (b == BTN_RIGHT) move_cursor(1, 0);
        else if (b == BTN_A) choose(cursor);
        else if (b == BTN_X) use_hint();
        else if (b == BTN_Y) use_freeze();
        else if (b == BTN_B) state = S_MAP;
    } else if (state == S_CHEST) {
        if (b == BTN_A) take_chest();
    } else if (state == S_FEEDBACK) {
        if (b == BTN_A) advance();
        else if (b == BTN_B) state = S_MAP;
    } else if (state == S_RESULT || state == S_GAMEOVER) {
        if (b == BTN_A) {
            if (state == S_GAMEOVER) lives = MAX_LIVES;
            state = S_MAP;
        } else if (b == BTN_B) state = S_TITLE;
    }
}

static int nearest_target(int *dist) {
    int best_i = -1, best_d = INTERACT_R * INTERACT_R;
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

/* 镜头整块切换：平时完全静止，人物接近视口内侧边缘时才一次移动半屏，避免连续滚动导致头晕 */
static void update_camera(void) {
    int vw = (int)(W / zoom), vh = (int)(H / zoom);
    int max_cx = MAP_W - vw, max_cy = MAP_H - vh;
    if (max_cx < 0) max_cx = 0;
    if (max_cy < 0) max_cy = 0;
    int ex = 120, ey = 100;
    if (cam_x < 0 || cam_x > max_cx || (int)hx < cam_x || (int)hx > cam_x + vw)
        cam_x = (int)hx - vw / 2;
    else if ((int)hx < cam_x + ex) cam_x -= vw / 2;
    else if ((int)hx > cam_x + vw - ex) cam_x += vw / 2;
    if (cam_y < 0 || cam_y > max_cy || (int)hy < cam_y || (int)hy > cam_y + vh)
        cam_y = (int)hy - vh / 2;
    else if ((int)hy < cam_y + ey) cam_y -= vh / 2;
    else if ((int)hy > cam_y + vh - ey) cam_y += vh / 2;
    if (cam_x < 0) cam_x = 0;
    if (cam_x > max_cx) cam_x = max_cx;
    if (cam_y < 0) cam_y = 0;
    if (cam_y > max_cy) cam_y = max_cy;
}

static void render_map(void) {
    int vw = (int)(W / zoom), vh = (int)(H / zoom);
    update_camera();
    SDL_Rect src = { cam_x, cam_y, vw, vh };
    SDL_Rect dst = { 0, 0, W, H };
    if (tex_map) SDL_RenderCopy(ren, tex_map, &src, &dst);
    else fill(dst, 58, 112, 68);

    SDL_Color white = { 255, 255, 255, 255 }, cyan = { 126, 226, 255, 255 };
    SDL_Color gold = { 255, 215, 100, 255 }, dim = { 230, 240, 255, 255 };
    int d = 0, target = nearest_target(&d);

    for (int i = 0; i < n_temples; i++) {
        int x = (int)((temples[i].x - cam_x) * zoom);
        int y = (int)((temples[i].y - cam_y) * zoom);
        if (x < -200 || x > W + 200 || y < -200 || y > H + 200) continue;
        int done = temples[i].done;
        int size = (int)((i == target) ? 164 * zoom : 150 * zoom);
        if (size < 42) size = 42;
        if (i == target && !done) {
            glow_disc(x, y - (int)(24 * zoom), (int)(84 * zoom), 255, 225, 120, 105);
            glow_disc(x, y - (int)(24 * zoom), (int)(70 * zoom), 126, 226, 255, 130);
        }
        fill((SDL_Rect){ x - (int)(56 * zoom), y - (int)(10 * zoom), (int)(112 * zoom), (int)(14 * zoom) }, 30, 40, 40);
        if (tex_temple) {
            SDL_Rect tr = { x - size / 2, y - size + (int)(14 * zoom), size, size };
            SDL_RenderCopy(ren, tex_temple, NULL, &tr);
        }
        if (done) draw_lit_fx(x, y, lit_at[i], zoom);
        if (done) {
            fill((SDL_Rect){ x - 54, y + (int)(6 * zoom), 108, 26 }, 30, 60, 42);
            stroke((SDL_Rect){ x - 54, y + (int)(6 * zoom), 108, 26 }, 255, 209, 102);
            text_center("已点亮", f_small, gold, x, y + (int)(8 * zoom));
        } else {
            char label[64];
            snprintf(label, sizeof(label), "%s", MODE_NAME[temples[i].kind]);
            int ly = y + (int)(14 * zoom);
            fill((SDL_Rect){ x - 72, ly, 144, 26 }, 18, 28, 48);
            stroke((SDL_Rect){ x - 72, ly, 144, 26 }, 126, 226, 255);
            text_center(label, f_small, white, x, ly + 2);
        }
    }
    for (int i = 0; i < MAX_CHESTS; i++) {
        if (map_chests[i].taken) continue;
        int x = (int)((map_chests[i].x - cam_x) * zoom);
        int y = (int)((map_chests[i].y - cam_y) * zoom);
        if (x < -80 || x > W + 80 || y < -80 || y > H + 80) continue;
        if (1000 + i == target) glow_disc(x, y - (int)(20 * zoom), (int)(52 * zoom), 255, 225, 120, 130);
        draw_chest(x, y, zoom);
    }
    draw_chest_fx(chest_fx_x, chest_fx_y);

    /* 勇者脚底对齐逻辑坐标，节拍式迈步 + 朝向 */
    int hx_s = (int)((hx - cam_x) * zoom), hy_s = (int)((hy - cam_y) * zoom);
    int uw = (int)(96 * zoom), uh = (int)(114 * zoom);
    if (uw < 40) uw = 40;
    if (uh < 48) uh = 48;
    int step_bob = hero_step ? (int)(4 * zoom) : 0;
    glow_disc(hx_s, hy_s - 2, (int)(26 * zoom), 18, 28, 40, 95);
    if (SDL_GetTicks() - last_hop < 170) {
        glow_disc(hx_s, hy_s, (int)(10 * zoom), 205, 195, 160, 90);
    }
    if (tex_hero) {
        SDL_Rect hr = { hx_s - uw / 2 + (hero_step ? 2 : -2), hy_s - uh - step_bob, uw, uh };
        SDL_RendererFlip flip = (hero_dir == 2) ? SDL_FLIP_HORIZONTAL : SDL_FLIP_NONE;
        SDL_RenderCopyEx(ren, tex_hero, NULL, &hr, 0, NULL, flip);
    } else {
        fill((SDL_Rect){ hx_s - uw / 4, hy_s - uh / 2, uw / 2, uh / 2 }, 62, 186, 108);
    }

    fill((SDL_Rect){ 0, 0, W, 76 }, 16, 22, 40);
    text_at("勇者大冒险", f_opt, cyan, 30, 18);
    char buf[200];
    snprintf(buf, sizeof(buf), "神庙 %d/%d  得分 %d  金币 %d  连击 %d  缩放 %d%%",
             done_count, INIT_TEMPLES, score, coins, streak, (int)(zoom * 100));
    text_at(buf, f_small, white, 240, 26);
    for (int i = 0; i < MAX_LIVES; i++) {
        heart(1030 + i * 40, 36, 16, i < lives ? 251 : 60, i < lives ? 113 : 72, i < lives ? 133 : 98);
    }
    fill((SDL_Rect){ 0, H - 44, W, 44 }, 16, 22, 40);
    text_at("摇杆行走 · L/R 缩放 · 靠近发光神庙按 A 挑战", f_small, dim, 30, H - 34);

    if (target >= 0) {
        const char *msg = (target >= 1000) ? "按 A 开启宝箱" : "按 A 进入神庙挑战";
        fill((SDL_Rect){ 420, H - 104, 440, 50 }, 32, 46, 82);
        stroke((SDL_Rect){ 420, H - 104, 440, 50 }, 126, 226, 255);
        text_center(msg, f_opt, gold, 640, H - 94);
    }
}

static void render_quiz(void) {
    SDL_Color cyan = { 126, 226, 255, 255 }, white = { 235, 242, 255, 255 };
    SDL_Color dim = { 170, 188, 220, 255 }, gold = { 255, 209, 102, 255 };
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

    /* 题干区避开右侧人物，不叠加任何神庙小图标 */
    int qy = 150;
    int used = draw_wrap(q->q, f_q, white, 60, qy, W - 380, 52);
    text_at(MODE_HINT[temples[active_temple].kind], f_small, dim, 60, qy + (used > 1 ? used * 52 : 52) + 6);
    if (q->double_score) text_at("双倍奖励题!", f_small, gold, 1080, 150);
    if (factor > 1) {
        snprintf(buf, sizeof(buf), "COMBO x%d!", factor);
        text_at(buf, f_opt, cyan, 1020, 185);
    }
    if (double_next) text_at("下题双倍分!", f_small, gold, 1020, 220);

    if (tex_hero) {
        SDL_Rect hr = { 1120, 190, 110, 130 };
        SDL_RenderCopy(ren, tex_hero, NULL, &hr);
    }
    if ((state == S_FEEDBACK || state == S_CHEST) && picked == q->correct && active_temple >= 0) {
        int el = (int)(SDL_GetTicks() - lit_at[active_temple]);
        if (el >= 0 && el < 1200) {
            float fade = 1.0f - el / 1200.0f;
            glow_disc(1175, 255, (int)(45 + (1 - fade) * 105), 255, 225, 120, (Uint8)(130 * fade));
        }
    }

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
        if (!hidden[i] && i == cursor && state == S_QUESTION) stroke((SDL_Rect){ box.x + 3, box.y + 3, box.w - 6, box.h - 6 }, 126, 226, 255);
        text_at(OPT_LABEL[i], f_opt, hidden[i] ? dim : cyan, box.x + 20, box.y + 34);
        if (hidden[i]) text_at("已排除", f_small, dim, box.x + 90, box.y + 38);
        else draw_wrap(q->opts[i], f_opt, white, box.x + 76, box.y + 28, 455, 34);
    }

    int left = (state == S_QUESTION) ? time_left_ms() : TIME_LIMIT_MS;
    fill((SDL_Rect){ 60, 596, W - 120, 10 }, 37, 51, 90);
    Uint8 tr = left > 5000 ? 126 : 251, tg = left > 5000 ? 226 : 113, tb = left > 5000 ? 255 : 133;
    fill((SDL_Rect){ 60, 596, (W - 120) * left / TIME_LIMIT_MS, 10 }, tr, tg, tb);

    if (state == S_CHEST) {
        int bounce = (int)(fabs(sin(SDL_GetTicks() / 130.0)) * 12);
        draw_chest(280, 670 - bounce, 1.0f);
        glow_disc(280, 620, 70 + bounce, 255, 220, 110, 120);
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
        if (new_chest) {
            glow_disc(720, 645, 46, 255, 220, 110, 150);
            text_at("宝箱已开启!", f_small, gold, 760, 634);
        }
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

static void render_study(void) {
    SDL_Color cyan = { 126, 226, 255, 255 }, white = { 235, 242, 255, 255 };
    SDL_Color dim = { 170, 188, 220, 255 }, gold = { 255, 209, 102, 255 };
    SDL_Color green = { 74, 222, 128, 255 };
    int n = study_count();
    char buf[200];

    fill((SDL_Rect){ 0, 0, W, 100 }, 16, 22, 40);
    text_at("整体学习", f_opt, cyan, 40, 20);
    for (int i = 0; i < NMODES; i++) {
        int x = 230 + i * 250;
        SDL_Rect box = { x, 18, 235, 62 };
        int sel = (i == study_cat);
        fill(box, sel ? 42 : 29, sel ? 59 : 40, sel ? 104 : 70);
        stroke(box, sel ? 126 : 58, sel ? 226 : 77, sel ? 255 : 122);
        text_center(MODE_NAME[i], f_small, sel ? cyan : white, x + 117, 36);
    }

    const char *q = NULL, *a = NULL, *eg = NULL;
    if (study_cat == 0 || study_cat == 1) {
        q = (study_cat == 0) ? PHRASES[study_idx].q : PHRASES[study_idx].a;
        a = (study_cat == 0) ? PHRASES[study_idx].a : PHRASES[study_idx].q;
    } else if (study_cat == 2) {
        q = ANTONYMS[study_idx].q; a = ANTONYMS[study_idx].a;
    } else {
        q = CONTRASTS[study_idx].zh; a = CONTRASTS[study_idx].en; eg = CONTRASTS[study_idx].eg;
    }

    snprintf(buf, sizeof(buf), "第 %d / %d 条", study_idx + 1, n);
    text_at(buf, f_small, gold, 40, 120);
    if (tex_hero) { SDL_Rect hr = { 1080, 120, 140, 170 }; SDL_RenderCopy(ren, tex_hero, NULL, &hr); }

    fill((SDL_Rect){ 40, 170, W - 80, 190 }, 26, 36, 64);
    stroke((SDL_Rect){ 40, 170, W - 80, 190 }, 58, 77, 122);
    draw_wrap(q, f_q, white, 70, 200, W - 340, 56);

    fill((SDL_Rect){ 40, 385, W - 80, 140 }, 24, 52, 44);
    stroke((SDL_Rect){ 40, 385, W - 80, 140 }, 74, 222, 128);
    if (study_show) draw_wrap(a, f_opt, green, 70, 415, W - 340, 42);
    else text_center("按 A 显示答案", f_opt, dim, 640, 430);

    if (study_show && eg && eg[0]) {
        char ebuf[600];
        snprintf(ebuf, sizeof(ebuf), "例句: %s", eg);
        draw_wrap(ebuf, f_small, dim, 70, 545, W - 140, 30);
    }

    fill((SDL_Rect){ 0, H - 54, W, 54 }, 16, 22, 40);
    text_at("上下翻条 · 左右切换分类 · A 显示/隐藏答案 · Y 切到冒险学习 · B 返回标题",
            f_small, dim, 40, H - 40);
}

static void render(void) {
    if (state == S_STUDY) { render_study(); SDL_RenderPresent(ren); return; }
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
        if (tex_hero) { SDL_Rect hr = { 80, 140, 220, 260 }; SDL_RenderCopy(ren, tex_hero, NULL, &hr); }
        if (tex_temple) { SDL_Rect tr = { 980, 160, 220, 220 }; SDL_RenderCopy(ren, tex_temple, NULL, &tr); }
        text_at("英语闯关 · 勇者大冒险", f_title, cyan, 330, 150);
        text_at("在广袤的地图上自由行走，点亮每一座英语神庙", f_q, white, 330, 230);
        text_at("摇杆移动 · 靠近神庙按 A 挑战 · 只按 A 选定答案", f_opt, gold, 330, 320);
        text_at("L / R 缩放地图 · 答对点亮神庙、开宝箱；宝箱会召唤更多神庙", f_small, dim, 330, 390);
        if (best_score > 0) {
            char buf[128];
            snprintf(buf, sizeof(buf), "历史最高 %d 分    最多点亮 %d 座神庙", best_score, best_temples);
            text_at(buf, f_small, dim, 330, 450);
        }
        SDL_Rect b1 = { 330, 500, 280, 76 }, b2 = { 660, 500, 280, 76 };
        int s1 = (menu_sel == 0), s2 = (menu_sel == 1);
        fill(b1, s1 ? 42 : 29, s1 ? 59 : 40, s1 ? 104 : 70);
        stroke(b1, s1 ? 126 : 58, s1 ? 226 : 77, s1 ? 255 : 122);
        fill(b2, s2 ? 42 : 29, s2 ? 59 : 40, s2 ? 104 : 70);
        stroke(b2, s2 ? 126 : 58, s2 ? 226 : 77, s2 ? 255 : 122);
        text_center("冒险学习", f_opt, s1 ? cyan : white, 470, 520);
        text_center("整体学习", f_opt, s2 ? cyan : white, 800, 520);
        text_at("摇杆左右 / 上下选择 · A 进入（首次按 A 自动校准手柄按键）", f_small, dim, 330, 600);
        text_at(pad ? "手柄已识别" : "手柄未识别，请确认 Joy-Con / Pro 手柄已连接",
                f_small, pad ? gold : red, 330, 640);
    } else if (state == S_RESULT) {
        if (tex_hero) { SDL_Rect hr = { 100, 150, 220, 260 }; SDL_RenderCopy(ren, tex_hero, NULL, &hr); }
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
        if (tex_hero) { SDL_Rect hr = { 100, 150, 220, 260 }; SDL_RenderCopy(ren, tex_hero, NULL, &hr); }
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

static void try_open_pad(void) {
    if (pad) return;
    for (int i = 0; i < SDL_NumJoysticks(); i++) {
        if (!joy) joy = SDL_JoystickOpen(i);
        if (SDL_IsGameController(i)) {
            pad = SDL_GameControllerOpen(i);
            if (pad) break;
        }
    }
}

int main(int argc, char **argv) {
    (void)argc; (void)argv;
    seed_rng();
    load_save();
    if (SDL_Init(SDL_INIT_VIDEO | SDL_INIT_GAMECONTROLLER | SDL_INIT_JOYSTICK | SDL_INIT_TIMER) < 0) {
        fprintf(stderr, "SDL_Init: %s\n", SDL_GetError()); return 1;
    }
    if (TTF_Init() < 0) { fprintf(stderr, "TTF_Init: %s\n", TTF_GetError()); return 1; }
    SDL_SetHint(SDL_HINT_RENDER_SCALE_QUALITY, "linear");
    win = SDL_CreateWindow("English Quiz", SDL_WINDOWPOS_CENTERED, SDL_WINDOWPOS_CENTERED, 1920, 1080, 0);
    ren = SDL_CreateRenderer(win, -1, SDL_RENDERER_ACCELERATED | SDL_RENDERER_PRESENTVSYNC);
    SDL_RenderSetLogicalSize(ren, W, H);
    f_title = load_font(40);
    f_q = load_font(38);
    f_opt = load_font(30);
    f_small = load_font(22);
    f_big = load_font(72);
    tex_map = load_png("game_map.png");
    tex_temple = load_png("game_temple.png");
    tex_hero = load_png("game_hero.png");
    if (!f_title || !f_q || !f_opt || !f_small || !f_big) {
        fprintf(stderr, "Cannot load font.ttf\n"); return 1;
    }
    try_open_pad();
    memset(btn_prev, 0, sizeof(btn_prev));
    build_world();
    Uint32 last_frame = SDL_GetTicks(), boot_at = SDL_GetTicks();
    int dpad[4] = { 0, 0, 0, 0 };
    SDL_Event ev;
    int running = 1;
    while (running) {
        Uint32 now = SDL_GetTicks();
        float dt = (now - last_frame) / 1000.0f;
        last_frame = now;
        if (dt > 0.05f) dt = 0.05f;
        while (SDL_PollEvent(&ev)) {
            if (ev.type == SDL_QUIT) { running = 0; break; }
            else if (ev.type == SDL_FINGERDOWN) {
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

        /* 每帧读取按键状态，避免 Switch 上按键事件丢失 */
        try_open_pad();
        SDL_GameControllerUpdate();
        if (joy) SDL_JoystickUpdate();
        {
            int cur[8] = { 0, 0, 0, 0, 0, 0, 0, 0 };
            int raw_a = 0, raw_b = 0;
            int zin = 0, zout = 0;
            if (pad) {
                raw_a = SDL_GameControllerGetButton(pad, SDL_CONTROLLER_BUTTON_A) != 0;
                raw_b = SDL_GameControllerGetButton(pad, SDL_CONTROLLER_BUTTON_B) != 0;
                cur[BTN_X] = SDL_GameControllerGetButton(pad, SDL_CONTROLLER_BUTTON_X) != 0;
                cur[BTN_Y] = SDL_GameControllerGetButton(pad, SDL_CONTROLLER_BUTTON_Y) != 0;
                cur[BTN_UP] = SDL_GameControllerGetButton(pad, SDL_CONTROLLER_BUTTON_DPAD_UP) != 0;
                cur[BTN_DOWN] = SDL_GameControllerGetButton(pad, SDL_CONTROLLER_BUTTON_DPAD_DOWN) != 0;
                cur[BTN_LEFT] = SDL_GameControllerGetButton(pad, SDL_CONTROLLER_BUTTON_DPAD_LEFT) != 0;
                cur[BTN_RIGHT] = SDL_GameControllerGetButton(pad, SDL_CONTROLLER_BUTTON_DPAD_RIGHT) != 0;
                zin = SDL_GameControllerGetButton(pad, SDL_CONTROLLER_BUTTON_RIGHTSHOULDER) != 0
                   || SDL_GameControllerGetButton(pad, SDL_CONTROLLER_BUTTON_RIGHTSTICK) != 0;
                zout = SDL_GameControllerGetButton(pad, SDL_CONTROLLER_BUTTON_LEFTSHOULDER) != 0
                    || SDL_GameControllerGetButton(pad, SDL_CONTROLLER_BUTTON_LEFTSTICK) != 0;
            } else if (joy) {
                raw_a = SDL_JoystickGetButton(joy, 0) != 0;
                raw_b = SDL_JoystickGetButton(joy, 1) != 0;
                cur[BTN_X] = SDL_JoystickGetButton(joy, 2) != 0;
                cur[BTN_Y] = SDL_JoystickGetButton(joy, 3) != 0;
            }
            /* Switch 的 A/B 在 SDL 映射里常与 Xbox 相反，标题页按确认键自动校准 */
            if (confirm_raw < 0 && state == S_TITLE) {
                if (raw_a && !raw_prev_a) confirm_raw = 0;
                else if (raw_b && !raw_prev_b) confirm_raw = 1;
            }
            if (confirm_raw == 0) { cur[BTN_A] = raw_a; cur[BTN_B] = raw_b; }
            else if (confirm_raw == 1) { cur[BTN_A] = raw_b; cur[BTN_B] = raw_a; }
            else { cur[BTN_A] = raw_a || raw_b; cur[BTN_B] = 0; }
            const Uint8 *ks = SDL_GetKeyboardState(NULL);
            if (ks) {
                cur[BTN_A] |= ks[SDL_SCANCODE_SPACE] || ks[SDL_SCANCODE_RETURN] || ks[SDL_SCANCODE_Z];
                cur[BTN_B] |= ks[SDL_SCANCODE_ESCAPE] || ks[SDL_SCANCODE_X];
                zin |= ks[SDL_SCANCODE_EQUALS];
                zout |= ks[SDL_SCANCODE_MINUS];
            }
            /* 左摇杆 / 键盘方向键统一转为方向按钮（首击 + 连发），所有菜单通用 */
            joy_ax = 0; joy_ay = 0;
            if (pad) {
                Sint16 lx = SDL_GameControllerGetAxis(pad, SDL_CONTROLLER_AXIS_LEFTX);
                Sint16 ly = SDL_GameControllerGetAxis(pad, SDL_CONTROLLER_AXIS_LEFTY);
                if (lx > AXIS_DEAD || lx < -AXIS_DEAD) joy_ax = lx / 32767.0f;
                if (ly > AXIS_DEAD || ly < -AXIS_DEAD) joy_ay = ly / 32767.0f;
            } else if (joy) {
                Sint16 lx = SDL_JoystickGetAxis(joy, 0);
                Sint16 ly = SDL_JoystickGetAxis(joy, 1);
                if (lx > AXIS_DEAD || lx < -AXIS_DEAD) joy_ax = lx / 32767.0f;
                if (ly > AXIS_DEAD || ly < -AXIS_DEAD) joy_ay = ly / 32767.0f;
            }
            if (ks) {
                if (ks[SDL_SCANCODE_LEFT]) joy_ax = -1.0f;
                if (ks[SDL_SCANCODE_RIGHT]) joy_ax = 1.0f;
                if (ks[SDL_SCANCODE_UP]) joy_ay = -1.0f;
                if (ks[SDL_SCANCODE_DOWN]) joy_ay = 1.0f;
            }
            int adir[4] = { joy_ay < 0, joy_ay > 0, joy_ax < 0, joy_ax > 0 };
            if (state != S_MAP) {
                for (int i = 0; i < 4; i++) {
                    int fire = 0;
                    if (adir[i]) {
                        if (!axis_dir_prev[i] || now - axis_dir_at[i] >= AXIS_REPEAT) {
                            fire = 1; axis_dir_at[i] = now;
                        }
                    }
                    axis_dir_prev[i] = adir[i];
                    if (fire) cur[BTN_UP + i] = 1;
                }
            } else {
                for (int i = 0; i < 4; i++) axis_dir_prev[i] = 0;
            }
            dpad[0] = cur[BTN_UP]; dpad[1] = cur[BTN_DOWN];
            dpad[2] = cur[BTN_LEFT]; dpad[3] = cur[BTN_RIGHT];
            int ready = (SDL_GetTicks() - boot_at) >= 350;
            if (ready && state == S_MAP) {
                if (zin && !prev_r) { if (zoom_idx < NZOOM - 1) { zoom_idx++; zoom = ZOOM_LEVEL[zoom_idx]; cam_x = -1; cam_y = -1; } }
                if (zout && !prev_l) { if (zoom_idx > 0) { zoom_idx--; zoom = ZOOM_LEVEL[zoom_idx]; cam_x = -1; cam_y = -1; } }
            }
            prev_r = zin; prev_l = zout;
            for (int i = 0; i < 8; i++) {
                if (ready && cur[i] && !btn_prev[i]) handle_button(i);
                btn_prev[i] = cur[i];
            }
            raw_prev_a = raw_a; raw_prev_b = raw_b;
        }

        if (state == S_MAP) {
            /* 四方向量化格步：只取主轴，一步一格、落地即停，无斜向漂移 */
            float ax = joy_ax, ay = joy_ay;
            if (dpad[3]) ax = 1.0f;
            if (dpad[2]) ax = -1.0f;
            if (dpad[1]) ay = 1.0f;
            if (dpad[0]) ay = -1.0f;
            int dir = -1;
            if (fabsf(ax) >= fabsf(ay) && fabsf(ax) > 0.01f) dir = ax > 0 ? 3 : 2;
            else if (fabsf(ay) > 0.01f) dir = ay > 0 ? 0 : 1;
            if (dir >= 0) {
                hero_dir = dir;
                if (now - last_hop >= HOP_MS) {
                    last_hop = now;
                    float step = HOP_DIST / zoom;
                    if (dir == 0) hy -= step;
                    else if (dir == 1) hy += step;
                    else if (dir == 2) hx -= step;
                    else hx += step;
                    hero_step ^= 1;
                }
                if (hx < 60) hx = 60;
                if (hx > MAP_W - 60) hx = MAP_W - 60;
                if (hy < 90) hy = 90;
                if (hy > MAP_H - 60) hy = MAP_H - 60;
            } else {
                hero_step = 0;
            }
        } else if (state == S_QUESTION) {
            if (time_left_ms() <= 0) on_timeout();
        }
        render();
    }
    if (pad) SDL_GameControllerClose(pad);
    if (joy) SDL_JoystickClose(joy);
    if (tex_map) SDL_DestroyTexture(tex_map);
    if (tex_temple) SDL_DestroyTexture(tex_temple);
    if (tex_hero) SDL_DestroyTexture(tex_hero);
    TTF_CloseFont(f_title); TTF_CloseFont(f_q); TTF_CloseFont(f_opt);
    TTF_CloseFont(f_small); TTF_CloseFont(f_big);
    TTF_Quit(); SDL_DestroyRenderer(ren); SDL_DestroyWindow(win); SDL_Quit();
    return 0;
}
