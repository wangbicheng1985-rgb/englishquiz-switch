/* English Quiz - minimal 2D version for Nintendo Switch (libnx / EGL+GLES2 / FreeType)
   Only: question bank, joystick option selection, A to confirm.
   No map, no chests, no camera, no 3D, no alpha blending. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <switch.h>
#include <EGL/egl.h>
#include <GLES2/gl2.h>
#include <ft2build.h>
#include FT_FREETYPE_H
#include "questions.h"

#define UIW 1920
#define UIH 1080
#define NMODES 4

static const char *MODE_NAME[NMODES] = {
    "短语英译中", "短语中译英", "反义词配对", "易混短语辨析"
};
static const char *FONT_PATH = "sdmc:/switch/englishquiz/font.ttf";

typedef struct {
    char q[600], ans[256], opts[4][256], gloss[4][256], eg[256];
    int correct;
} Question;

typedef enum { S_TITLE, S_QUESTION, S_FEEDBACK } State;

static EGLDisplay dpy;
static EGLSurface surf;
static EGLContext ctx;
static GLuint prog, ui_tex, ui_vbo;
static int a_pos, a_uv;
static EGLint fbw = UIW, fbh = UIH;
/* physical canvas = real EGL surface; all drawing uses logical 1920x1080 coords */
static int CW = UIW, CH = UIH;
static float SC = 1.0f;
static int OX = 0, OY = 0;
static int sx(int v) { return OX + (int)(v * SC); }
static int sy(int v) { return OY + (int)(v * SC); }
static int ss(int v) { int r = (int)(v * SC); return r < 1 ? 1 : r; }
static FT_Library ft;
static FT_Face face;
static unsigned char *ui_buf;
static PadState pad;

static State state = S_TITLE;
static int ui_dirty = 1;
static Question q;
static int cursor = 0, picked = -1, score = 0, streak = 0, best = 0, qno = 0;
static int mode = 0;
static int btn_prev[16];
static int dir_prev[4];
static u32 dir_at[4];

/* ---------- util ---------- */
static u32 now_ms(void) { return (u64)svcGetSystemTick() * 1000ULL / 19200000ULL; }
static unsigned rng = 0x1234abcd;
static unsigned rnd(void) { rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5; return rng; }
static int rnd_int(int n) { return n > 0 ? (int)(rnd() % (unsigned)n) : 0; }

/* ---------- GL ---------- */
static GLuint compile_shader(int type, const char *src) {
    GLuint s = glCreateShader(type);
    glShaderSource(s, 1, &src, NULL);
    glCompileShader(s);
    GLint ok = 0; glGetShaderiv(s, GL_COMPILE_STATUS, &ok);
    if (!ok) { char log[512]; glGetShaderInfoLog(s, 512, NULL, log); fprintf(stderr, "shader: %s\n", log); }
    return s;
}
static GLuint link_prog(const char *vs, const char *fs) {
    GLuint p = glCreateProgram();
    glAttachShader(p, compile_shader(GL_VERTEX_SHADER, vs));
    glAttachShader(p, compile_shader(GL_FRAGMENT_SHADER, fs));
    glLinkProgram(p);
    GLint ok = 0; glGetProgramiv(p, GL_LINK_STATUS, &ok);
    if (!ok) { char log[512]; glGetProgramInfoLog(p, 512, NULL, log); fprintf(stderr, "link: %s\n", log); }
    return p;
}
static const char *VS =
    "attribute vec2 a_pos; attribute vec2 a_uv; varying vec2 v_uv;"
    "void main(){ v_uv=a_uv; gl_Position=vec4(a_pos,0.0,1.0); }";
static const char *FS =
    "precision mediump float; varying vec2 v_uv; uniform sampler2D u_tex;"
    "void main(){ gl_FragColor=texture2D(u_tex,v_uv); }";

static int init_gl(void) {
    dpy = eglGetDisplay(EGL_DEFAULT_DISPLAY);
    if (dpy == EGL_NO_DISPLAY || !eglInitialize(dpy, NULL, NULL)) return 0;
    eglBindAPI(EGL_OPENGL_ES_API);
    const EGLint cattr[] = { EGL_SURFACE_TYPE, EGL_WINDOW_BIT,
        EGL_RENDERABLE_TYPE, EGL_OPENGL_ES2_BIT,
        EGL_RED_SIZE, 8, EGL_GREEN_SIZE, 8, EGL_BLUE_SIZE, 8,
        EGL_DEPTH_SIZE, 24, EGL_NONE };
    EGLConfig cfg; EGLint ncfg = 0;
    if (!eglChooseConfig(dpy, cattr, &cfg, 1, &ncfg) || ncfg < 1) return 0;
    NWindow *win = nwindowGetDefault();
    surf = eglCreateWindowSurface(dpy, cfg, win, NULL);
    const EGLint ctxattr[] = { EGL_CONTEXT_CLIENT_VERSION, 2, EGL_NONE };
    ctx = eglCreateContext(dpy, cfg, EGL_NO_CONTEXT, ctxattr);
    if (surf == EGL_NO_SURFACE || ctx == EGL_NO_CONTEXT || !eglMakeCurrent(dpy, surf, surf, ctx)) return 0;
    if (!eglQuerySurface(dpy, surf, EGL_WIDTH, &fbw) || fbw <= 0) fbw = 1280;
    if (!eglQuerySurface(dpy, surf, EGL_HEIGHT, &fbh) || fbh <= 0) fbh = 720;
    CW = (int)fbw; CH = (int)fbh;
    SC = (float)CW / (float)UIW;
    if ((float)CH / (float)UIH < SC) SC = (float)CH / (float)UIH;
    OX = (CW - (int)(UIW * SC)) / 2;
    OY = (CH - (int)(UIH * SC)) / 2;
    if (OX < 0) OX = 0;
    if (OY < 0) OY = 0;
    glViewport(0, 0, CW, CH);
    glDisable(GL_BLEND);
    glDisable(GL_DEPTH_TEST);
    prog = link_prog(VS, FS);
    a_pos = glGetAttribLocation(prog, "a_pos");
    a_uv = glGetAttribLocation(prog, "a_uv");
    static const float quad[16] = {
        -1,-1, 0,1,  1,-1, 1,1,  -1,1, 0,0,  1,1, 1,0
    };
    glGenBuffers(1, &ui_vbo);
    glBindBuffer(GL_ARRAY_BUFFER, ui_vbo);
    glBufferData(GL_ARRAY_BUFFER, sizeof(quad), quad, GL_STATIC_DRAW);
    glGenTextures(1, &ui_tex);
    glBindTexture(GL_TEXTURE_2D, ui_tex);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, GL_LINEAR);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, GL_LINEAR);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_S, GL_CLAMP_TO_EDGE);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_T, GL_CLAMP_TO_EDGE);
    ui_buf = (unsigned char*)malloc((size_t)CW * CH * 4);
    return ui_buf != NULL;
}

/* ---------- 2D raster: fully opaque, no blending ---------- */
static void ui_clear(int r, int g, int b) {
    for (int i = 0; i < CW * CH * 4; i += 4) {
        ui_buf[i] = (unsigned char)r; ui_buf[i+1] = (unsigned char)g;
        ui_buf[i+2] = (unsigned char)b; ui_buf[i+3] = 255;
    }
}
static void ui_rect(int x, int y, int w, int h, int r, int g, int b) {
    int x0 = sx(x), y0 = sy(y), x1 = sx(x + w), y1 = sy(y + h);
    if (x0 < 0) x0 = 0;
    if (y0 < 0) y0 = 0;
    if (x1 > CW) x1 = CW;
    if (y1 > CH) y1 = CH;
    if (x1 <= x0 || y1 <= y0) return;
    for (int py = y0; py < y1; py++) {
        int o = (py * CW + x0) * 4;
        for (int px = x0; px < x1; px++, o += 4) {
            ui_buf[o] = (unsigned char)r; ui_buf[o+1] = (unsigned char)g;
            ui_buf[o+2] = (unsigned char)b; ui_buf[o+3] = 255;
        }
    }
}
static void ui_border(int x, int y, int w, int h, int r, int g, int b, int t) {
    ui_rect(x, y, w, t, r, g, b);
    ui_rect(x, y + h - t, w, t, r, g, b);
    ui_rect(x, y, t, h, r, g, b);
    ui_rect(x + w - t, y, t, h, r, g, b);
}
static int utf8_step(const char *s) {
    unsigned char c = (unsigned char)*s;
    if (c < 0x80) return 1;
    if (c < 0xE0) return 2;
    if (c < 0xF0) return 3;
    return 4;
}
static int utf8_codepoint(const char *s) {
    unsigned char c0 = (unsigned char)s[0];
    if (c0 < 0x80) return c0;
    if ((c0 & 0xE0) == 0xC0) return ((c0 & 0x1F) << 6) | ((unsigned char)s[1] & 0x3F);
    if ((c0 & 0xF0) == 0xE0) return ((c0 & 0x0F) << 12) | (((unsigned char)s[1] & 0x3F) << 6)
                                   | ((unsigned char)s[2] & 0x3F);
    if ((c0 & 0xF8) == 0xF0) return ((c0 & 0x07) << 18) | (((unsigned char)s[1] & 0x3F) << 12)
                                   | (((unsigned char)s[2] & 0x3F) << 6) | ((unsigned char)s[3] & 0x3F);
    return 0xFFFD;
}
static void ui_char(int ch, int x, int y, int r, int g, int b) {
    if (FT_Load_Char(face, (FT_ULong)ch, FT_LOAD_RENDER) != 0) return;
    FT_GlyphSlot sl = face->glyph;
    FT_Bitmap *bm = &sl->bitmap;
    int asc = (int)(face->size->metrics.ascender / 64);
    int bx = x + sl->bitmap_left, by = y + asc - sl->bitmap_top;
    for (unsigned row = 0; row < bm->rows; row++) {
        int py = by + (int)row;
        if (py < 0 || py >= CH) continue;
        for (unsigned col = 0; col < bm->width; col++) {
            int px = bx + (int)col;
            if (px < 0 || px >= CW) continue;
            unsigned char a = bm->buffer[row * bm->pitch + col];
            if (!a) continue;
            int o = (py * CW + px) * 4;
            float al = a / 255.0f, inv = 1.0f - al;
            ui_buf[o]   = (unsigned char)(r * al + ui_buf[o]   * inv);
            ui_buf[o+1] = (unsigned char)(g * al + ui_buf[o+1] * inv);
            ui_buf[o+2] = (unsigned char)(b * al + ui_buf[o+2] * inv);
        }
    }
}
static int ui_char_w(const char *s, int size) {
    FT_Set_Pixel_Sizes(face, 0, (FT_UInt)ss(size));
    if (FT_Load_Char(face, (FT_ULong)utf8_codepoint(s), FT_LOAD_DEFAULT) != 0) return 0;
    return face->glyph->advance.x / 64;
}
static int ui_text_w(const char *s, int size) {
    FT_Set_Pixel_Sizes(face, 0, (FT_UInt)ss(size));
    int w = 0;
    for (const char *p = s; *p; ) {
        int st = utf8_step(p);
        if (FT_Load_Char(face, (FT_ULong)utf8_codepoint(p), FT_LOAD_RENDER) == 0)
            w += face->glyph->advance.x / 64;
        p += st;
    }
    return w;
}
/* physical-coordinate text; size is logical */
static void ui_text_px(const char *s, int x, int y, int size, int r, int g, int b) {
    if (!s || !*s) return;
    FT_Set_Pixel_Sizes(face, 0, (FT_UInt)ss(size));
    int pen = x, line = 0, lh = ss((int)(size * 1.25f));
    for (const char *p = s; *p; ) {
        if (*p == '\n') { pen = x; line += lh; p++; continue; }
        int st = utf8_step(p);
        int ch = utf8_codepoint(p);
        if (FT_Load_Char(face, (FT_ULong)ch, FT_LOAD_RENDER) == 0) {
            ui_char(ch, pen, y + line, r, g, b);
            pen += face->glyph->advance.x / 64;
        }
        p += st;
    }
}
static void ui_text(const char *s, int x, int y, int size, int r, int g, int b) {
    ui_text_px(s, sx(x), sy(y), size, r, g, b);
}
static void ui_center(const char *s, int cx, int y, int size, int r, int g, int b) {
    ui_text_px(s, sx(cx) - ui_text_w(s, size) / 2, sy(y), size, r, g, b);
}
static void ui_wrap(const char *s, int x, int y, int maxw, int size, int r, int g, int b) {
    int line = 0, lh = ss((int)(size * 1.28f));
    int limit = ss(maxw);
    int px0 = sx(x), py0 = sy(y);
    char buf[1024];
    const char *p = s;
    while (*p) {
        int take = 0, w = 0;
        while (p[take] && p[take] != '\n') {
            int st = utf8_step(p + take);
            char tmp[8]; memcpy(tmp, p + take, st); tmp[st] = 0;
            int cw = ui_char_w(tmp, size);
            if (take > 0 && w + cw > limit) break;
            w += cw;
            memcpy(buf + take, p + take, st);
            take += st;
            buf[take] = 0;
            if (take > 900) break;
        }
        buf[take] = 0;
        ui_text_px(buf, px0, py0 + line * lh, size, r, g, b);
        line++;
        p += take;
        if (*p == '\n') p++;
        if (line > 6) break;
    }
}
static void ui_upload(void) {
    glBindTexture(GL_TEXTURE_2D, ui_tex);
    glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA, CW, CH, 0, GL_RGBA, GL_UNSIGNED_BYTE, ui_buf);
}
static void ui_draw(void) {
    glUseProgram(prog);
    glBindTexture(GL_TEXTURE_2D, ui_tex);
    glBindBuffer(GL_ARRAY_BUFFER, ui_vbo);
    glEnableVertexAttribArray(a_pos);
    glEnableVertexAttribArray(a_uv);
    glVertexAttribPointer(a_pos, 2, GL_FLOAT, GL_FALSE, 16, (void*)0);
    glVertexAttribPointer(a_uv, 2, GL_FLOAT, GL_FALSE, 16, (void*)8);
    glDrawArrays(GL_TRIANGLE_STRIP, 0, 4);
}

/* ---------- Questions ---------- */
static void make_question(int kind) {
    memset(&q, 0, sizeof(q));
    if (kind == 0 || kind == 1) {
        int id = rnd_int(N_PHRASES);
        const char *qq = kind == 0 ? PHRASES[id].q : PHRASES[id].a;
        const char *aa = kind == 0 ? PHRASES[id].a : PHRASES[id].q;
        snprintf(q.q, sizeof(q.q), "%s", qq);
        snprintf(q.ans, sizeof(q.ans), "%s", aa);
        int ch[4] = { id };
        for (int k = 1; k < 4; ) {
            int j = rnd_int(N_PHRASES), dup = 0;
            for (int t = 0; t < k; t++) if (ch[t] == j) dup = 1;
            if (dup) continue;
            const char *cand = kind == 0 ? PHRASES[j].a : PHRASES[j].q;
            if (strcmp(cand, aa) == 0) continue;
            ch[k++] = j;
        }
        for (int i = 0; i < 4; i++) {
            int j = i + rnd_int(4 - i); int t = ch[i]; ch[i] = ch[j]; ch[j] = t;
        }
        for (int i = 0; i < 4; i++) {
            snprintf(q.opts[i], sizeof(q.opts[i]), "%s", kind == 0 ? PHRASES[ch[i]].a : PHRASES[ch[i]].q);
            snprintf(q.gloss[i], sizeof(q.gloss[i]), "%s", kind == 0 ? PHRASES[ch[i]].q : PHRASES[ch[i]].a);
            if (ch[i] == id) q.correct = i;
        }
    } else if (kind == 2) {
        int id = rnd_int(N_ANTONYMS);
        snprintf(q.q, sizeof(q.q), "%s", ANTONYMS[id].q);
        snprintf(q.ans, sizeof(q.ans), "%s", ANTONYMS[id].a);
        int ch[4] = { id };
        for (int k = 1; k < 4; ) {
            int j = rnd_int(N_ANTONYMS), dup = 0;
            for (int t = 0; t < k; t++) if (ch[t] == j) dup = 1;
            if (dup || strcmp(ANTONYMS[j].a, ANTONYMS[id].a) == 0) continue;
            ch[k++] = j;
        }
        for (int i = 0; i < 4; i++) {
            int j = i + rnd_int(4 - i); int t = ch[i]; ch[i] = ch[j]; ch[j] = t;
        }
        for (int i = 0; i < 4; i++) {
            snprintf(q.opts[i], sizeof(q.opts[i]), "%s", ANTONYMS[ch[i]].a);
            snprintf(q.gloss[i], sizeof(q.gloss[i]), "原词: %s", ANTONYMS[ch[i]].q);
            if (ch[i] == id) q.correct = i;
        }
    } else {
        int id = rnd_int(N_CONTRASTS);
        snprintf(q.q, sizeof(q.q), "%s", CONTRASTS[id].zh);
        snprintf(q.ans, sizeof(q.ans), "%s", CONTRASTS[id].en);
        if (CONTRASTS[id].eg[0]) snprintf(q.eg, sizeof(q.eg), "例句: %s", CONTRASTS[id].eg);
        int ch[4] = { id };
        for (int k = 1; k < 4; ) {
            int j = rnd_int(N_CONTRASTS), dup = 0;
            for (int t = 0; t < k; t++) if (ch[t] == j) dup = 1;
            if (dup || strcmp(CONTRASTS[j].en, CONTRASTS[id].en) == 0) continue;
            ch[k++] = j;
        }
        for (int i = 0; i < 4; i++) {
            int j = i + rnd_int(4 - i); int t = ch[i]; ch[i] = ch[j]; ch[j] = t;
        }
        for (int i = 0; i < 4; i++) {
            snprintf(q.opts[i], sizeof(q.opts[i]), "%s", CONTRASTS[ch[i]].en);
            snprintf(q.gloss[i], sizeof(q.gloss[i]), "释义: %s", CONTRASTS[ch[i]].zh);
            if (ch[i] == id) q.correct = i;
        }
    }
}
static void next_question(void) {
    mode = (mode + 1) % NMODES;
    make_question(mode);
    cursor = 0; picked = -1; qno++;
    state = S_QUESTION;
}

/* ---------- UI ---------- */
static void draw_title(void) {
    ui_clear(16, 24, 44);
    ui_rect(0, 0, UIW, 100, 22, 32, 58);
    ui_text("英语闯关 · 极简版", 40, 26, 42, 126, 226, 255);
    ui_center("短语 · 反义词 · 易混短语辨析", UIW / 2, 250, 44, 235, 242, 255);
    ui_center("摇杆选答案 · A 确认", UIW / 2, 380, 36, 255, 209, 102);
    ui_rect(660, 520, 600, 120, 42, 62, 116);
    ui_border(660, 520, 600, 120, 126, 226, 255, 4);
    ui_center("A 开始答题", UIW / 2, 554, 46, 235, 242, 255);
    char b[160]; snprintf(b, sizeof(b), "共 %d 条短语 · %d 组反义词 · %d 组辨析",
                          N_PHRASES, N_ANTONYMS, N_CONTRASTS);
    ui_center(b, UIW / 2, 720, 30, 170, 188, 220);
    ui_rect(0, UIH - 70, UIW, 70, 22, 32, 58);
    ui_text("A 开始 · B 退出到主界面", 40, UIH - 52, 28, 170, 188, 220);
}
static void draw_quiz(void) {
    ui_clear(16, 24, 44);
    ui_rect(0, 0, UIW, 100, 22, 32, 58);
    char hdr[200];
    snprintf(hdr, sizeof(hdr), "%s      第 %d 题      得分 %d      连击 %d      最高连击 %d",
             MODE_NAME[mode], qno, score, streak, best);
    ui_text(hdr, 40, 28, 32, 126, 226, 255);

    ui_rect(90, 140, UIW - 180, 260, 24, 36, 66);
    ui_border(90, 140, UIW - 180, 260, 58, 77, 122, 3);
    ui_wrap(q.q, 130, 205, UIW - 260, 48, 235, 242, 255);

    for (int i = 0; i < 4; i++) {
        int col = i % 2, row = i / 2;
        int bx = 90 + col * 890, by = 460 + row * 160;
        int sel = (i == cursor);
        int is_ans = (state == S_FEEDBACK && i == q.correct);
        int is_bad = (state == S_FEEDBACK && i == picked && !is_ans);
        int rr = is_ans ? 34 : is_bad ? 78 : sel ? 42 : 26;
        int gg = is_ans ? 110 : is_bad ? 34 : sel ? 60 : 38;
        int bb = is_ans ? 60 : is_bad ? 44 : sel ? 108 : 68;
        ui_rect(bx, by, 850, 126, rr, gg, bb);
        ui_border(bx, by, 850, 126, is_ans ? 74 : is_bad ? 251 : sel ? 126 : 58,
                  is_ans ? 222 : is_bad ? 113 : sel ? 226 : 77,
                  is_ans ? 128 : is_bad ? 133 : sel ? 255 : 122, sel || is_ans || is_bad ? 4 : 2);
        ui_wrap(q.opts[i], bx + 30, by + 34, 790, 36, 235, 242, 255);
        if (state == S_FEEDBACK && picked != q.correct && q.gloss[i][0])
            ui_wrap(q.gloss[i], bx + 30, by + 84, 790, 26, 190, 210, 235);
    }
    if (state == S_FEEDBACK) {
        ui_rect(0, UIH - 300, UIW, 300, 22, 32, 58);
        char tip[400];
        if (picked == q.correct)
            snprintf(tip, sizeof(tip), "答对！+%d 分   连击 %d", 10 + streak * 2, streak);
        else
            snprintf(tip, sizeof(tip), "答错了  正确答案：%s", q.ans);
        ui_text(tip, 100, UIH - 285, 36, 255, 225, 140);
        if (q.eg[0]) ui_wrap(q.eg, 100, UIH - 220, UIW - 200, 42, 235, 242, 255);
        ui_text("A 下一题    B 返回标题", UIW - 520, UIH - 72, 30, 126, 226, 255);
    } else {
        ui_rect(0, UIH - 150, UIW, 150, 22, 32, 58);
        ui_text("摇杆选答案 · A 确认 · B 返回标题", 100, UIH - 108, 32, 170, 188, 220);
    }
}

/* ---------- Input ---------- */
/* bmap: 0=A 1=B 2=X 3=Y 4=Up 5=Down 6=Left 7=Right */
static void handle_button(int b) {
    if (state == S_TITLE) {
        if (b == 0) next_question();
    } else if (state == S_QUESTION) {
        if (b == 4) cursor = cursor % 2;
        else if (b == 5) cursor = 2 + (cursor % 2);
        else if (b == 6) cursor = (cursor / 2) * 2;
        else if (b == 7) cursor = (cursor / 2) * 2 + 1;
        else if (b == 0) {
            picked = cursor;
            if (picked == q.correct) {
                streak++; if (streak > best) best = streak;
                score += 10 + (streak - 1) * 2;
            } else streak = 0;
            state = S_FEEDBACK;
        }
        else if (b == 1) state = S_TITLE;
    } else if (state == S_FEEDBACK) {
        if (b == 0) next_question();
        else if (b == 1) state = S_TITLE;
    }
    ui_dirty = 1;
}

int main(int argc, char **argv) {
    (void)argc; (void)argv;
    rng ^= (unsigned)svcGetSystemTick();
    if (FT_Init_FreeType(&ft) != 0) return 1;
    const char *fonts[] = { FONT_PATH, "sdmc:/font.ttf", "font.ttf" };
    for (int i = 0; i < 3; i++) if (FT_New_Face(ft, fonts[i], 0, &face) == 0) break;
    if (!face) return 1;
    if (!init_gl()) return 1;
    padConfigureInput(1, HidNpadStyleSet_NpadStandard);
    padInitializeDefault(&pad);
    u32 boot_at = now_ms();
    while (appletMainLoop()) {
        u32 t = now_ms();
        padUpdate(&pad);
        u64 down = padGetButtonsDown(&pad);
        u64 held = padGetButtons(&pad);
        HidAnalogStickState ls = padGetStickPos(&pad, 0);
        int ax = (ls.x > 2600 || ls.x < -2600) ? ls.x : 0;
        int ay = (ls.y > 2600 || ls.y < -2600) ? ls.y : 0;
        int dpad[4] = {
            (held & HidNpadButton_Up) != 0, (held & HidNpadButton_Down) != 0,
            (held & HidNpadButton_Left) != 0, (held & HidNpadButton_Right) != 0
        };
        int take[4] = { ay < 0 || dpad[0], ay > 0 || dpad[1], ax < 0 || dpad[2], ax > 0 || dpad[3] };
        int btn[16] = {0};
        static const u64 bmap[8] = {
            HidNpadButton_A, HidNpadButton_B, HidNpadButton_X, HidNpadButton_Y,
            HidNpadButton_Up, HidNpadButton_Down, HidNpadButton_Left, HidNpadButton_Right
        };
        for (int i = 0; i < 8; i++) if (down & bmap[i]) btn[i] = 1;
        for (int i = 0; i < 4; i++) {
            int fire = 0;
            if (take[i]) {
                if (!dir_prev[i] || t - dir_at[i] >= 150) { fire = 1; dir_at[i] = t; }
            }
            dir_prev[i] = take[i];
            if (fire) btn[4 + i] = 1;
        }
        int ready = (t - boot_at) >= 300;
        for (int i = 0; i < 16; i++) {
            if (ready && btn[i] && !btn_prev[i]) handle_button(i);
            btn_prev[i] = btn[i];
        }
        if (ui_dirty) {
            if (state == S_TITLE) draw_title(); else draw_quiz();
            ui_upload();
            ui_dirty = 0;
        }
        ui_draw();
        eglSwapBuffers(dpy, surf);
    }
    free(ui_buf);
    FT_Done_Face(face); FT_Done_FreeType(ft);
    eglDestroyContext(dpy, ctx); eglDestroySurface(dpy, surf); eglTerminate(dpy);
    return 0;
}
