#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <switch.h>
#include <EGL/egl.h>
#include <GLES2/gl2.h>
#include <ft2build.h>
#include FT_FREETYPE_H
#include "questions.h"
#include "models3d.h"

#define UIW 1920
#define UIH 1080
#define WORLD 150.0f
#define GRID 80
#define INIT_TEMPLES 18
#define MAX_TEMPLES 40
#define MAX_CHESTS 8
#define MAX_DECOR 260
#define MAX_LIVES 3
#define TIME_LIMIT_MS 16000
#define ROUND_TIME 0

#define NMODES 4
static const char *MODE_NAME[NMODES] = {
    "短语英译中", "短语中译英", "反义词配对", "易混短语辨析"
};
static const char *MODE_HINT[NMODES] = {
    "选出对应的中文释义", "选出对应的英文", "选出它的反义词", "选出对应的英文短语"
};
static const char *SAVE_PATH = "sdmc:/switch/englishquiz/save.dat";
static const char *FONT_PATH = "sdmc:/switch/englishquiz/font.ttf";

typedef struct { float x, y, z, nx, ny, nz, r, g, b; } Vert;
typedef struct { Vert *v; GLuint buf; int nv; } Mesh;

typedef struct {
    char q[600], ans[256], opts[4][256], eg[256];
    int correct, dbl;
} Question;

typedef struct {
    float x, z, y;
    int kind, done, failed;
    u32 lit_at;
    Question q;
} Temple;

typedef struct { float x, z, y; int taken; } Chest;
typedef struct { float x, z, y, yaw, scale; int model; } Decor;

typedef enum { S_TITLE, S_MAP, S_QUESTION, S_FEEDBACK, S_CHEST, S_RESULT, S_GAMEOVER, S_STUDY } State;

/* ---------- GL / FT ---------- */
static EGLDisplay dpy;
static EGLSurface surf;
static EGLContext ctx;
static GLuint prog3, prog2, ui_tex, ui_vbo, terrain_buf;
static GLuint vbo[N_MODELS];
static int terrain_nv = 0;
static int a3_pos, a3_norm, a3_col, u3_mvp, u3_model, u3_tint, u3_sky;
static int a2_pos, a2_uv, u2_tex;
static FT_Library ft;
static FT_Face face;
static unsigned char *ui_buf;
static PadState pad;
static EGLint fbw = UIW, fbh = UIH;

/* ---------- Game state ---------- */
static State state = S_TITLE;
static int menu_sel = 0, study_cat = 0, study_idx = 0, study_show = 0;
static int cursor = 0, score = 0, streak = 0, best = 0, right = 0, picked = -1;
static int lives = MAX_LIVES, coins = 50, gain = 0, timed_out = 0, hidden[4];
static int hint_used = 0, bonus_ms = 0, chest_reward = 0, factor = 1;
static u32 q_start = 0, last_move = 0, fx_at = 0;
static int best_score[NMODES], best_temples;
static Temple temples[MAX_TEMPLES];
static int n_temples = 0, done_count = 0, active_temple = -1;
static Chest chests[MAX_CHESTS];
static Decor decor[MAX_DECOR];
static int n_decor = 0;
static float hx = 0.0f, hz = 0.0f, hy = 0.0f, hero_yaw = 0.0f;
static float cam_d = 24.0f, cam_x = 0, cam_y = 20, cam_z = 26;
static int hero_step = 0;
static u32 last_hop = 0;
static unsigned int rng = 0;
static int btn_prev[16];
static int dir_prev[4] = { 0, 0, 0, 0 };
static u32 dir_at[4] = { 0, 0, 0, 0 };
static int confirm_map = -1;

/* ---------- Utility ---------- */
static void seed_rng(void) {
    rng = (unsigned int)time(NULL) ^ 0x9e3779b9u;
    if (!rng) rng = 777;
}
static unsigned int rnd(void) {
    rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
    return rng;
}
static int rnd_int(int n) { return (int)(rnd() % (unsigned int)n); }
static float frnd(void) { return (float)(rnd() % 100000) / 100000.0f; }
static u32 now_ms(void) { return (u64)svcGetSystemTick() * 1000ULL / 19200000ULL; }

static float clampf(float v, float a, float b) { return v < a ? a : (v > b ? b : v); }
static float terrain_h(float x, float z) {
    float h = 1.6f + 2.4f * sinf(x * 0.042f) * cosf(z * 0.048f)
            + 1.4f * sinf(x * 0.105f + z * 0.072f)
            + 0.55f * cosf(x * 0.21f - z * 0.16f);
    float rz = 20.0f * sinf(x * 0.032f);
    float d = fabsf(z - rz);
    if (d < 9.0f) h -= (9.0f - d) * 0.42f;
    float r = sqrtf(x * x + z * z);
    if (r > 105.0f) h += (r - 105.0f) * 0.14f;
    return h;
}

/* ---------- Mat4 (column-major) ---------- */
typedef struct { float m[16]; } Mat;
static Mat m_ident(void) {
    Mat r = {{1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1}};
    return r;
}
static Mat m_mul(Mat a, Mat b) {
    Mat r;
    for (int c = 0; c < 4; c++)
        for (int row = 0; row < 4; row++) {
            float s = 0;
            for (int k = 0; k < 4; k++) s += a.m[k * 4 + row] * b.m[c * 4 + k];
            r.m[c * 4 + row] = s;
        }
    return r;
}
static Mat m_persp(float fovy, float aspect, float nearp, float farp) {
    Mat r = m_ident();
    float f = 1.0f / tanf(fovy * 0.5f);
    r.m[0] = f / aspect; r.m[5] = f;
    r.m[10] = (farp + nearp) / (nearp - farp);
    r.m[11] = -1.0f;
    r.m[14] = 2.0f * farp * nearp / (nearp - farp);
    r.m[15] = 0;
    return r;
}
static Mat m_look(float ex, float ey, float ez, float cx, float cy, float cz) {
    float zx = ex - cx, zy = ey - cy, zz = ez - cz;
    float l = sqrtf(zx*zx + zy*zy + zz*zz); if (l < 1e-6f) l = 1;
    zx /= l; zy /= l; zz /= l;
    float xx = zz, xy = 0, xz = -zx;   /* cross(up=(0,1,0), z) */
    l = sqrtf(xx*xx + xz*xz); if (l < 1e-6f) { xx = 1; xz = 0; } else { xx /= l; xz /= l; }
    float yx = zy*xz - zz*xy, yy = zz*xx - zx*xz, yz = zx*xy - zy*xx;
    Mat r = m_ident();
    r.m[0]=xx; r.m[1]=yx; r.m[2]=zx;
    r.m[4]=xy; r.m[5]=yy; r.m[6]=zy;
    r.m[8]=xz; r.m[9]=yz; r.m[10]=zz;
    r.m[12]=-(xx*ex + xy*ey + xz*ez);
    r.m[13]=-(yx*ex + yy*ey + yz*ez);
    r.m[14]=-(zx*ex + zy*ey + zz*ez);
    return r;
}
static Mat m_model(float x, float y, float z, float yaw, float sx, float sy, float sz) {
    float c = cosf(yaw), s = sinf(yaw);
    Mat r = m_ident();
    r.m[0] = c * sx;  r.m[1] = 0;     r.m[2] = -s * sx;
    r.m[4] = 0;       r.m[5] = sy;    r.m[6] = 0;
    r.m[8] = s * sz;  r.m[9] = 0;     r.m[10] = c * sz;
    r.m[12] = x; r.m[13] = y; r.m[14] = z;
    return r;
}

/* ---------- Shaders ---------- */
static GLuint compile_shader(int type, const char *src) {
    GLuint sh = glCreateShader(type);
    glShaderSource(sh, 1, &src, NULL);
    glCompileShader(sh);
    GLint ok = 0; glGetShaderiv(sh, GL_COMPILE_STATUS, &ok);
    if (!ok) { char log[512]; glGetShaderInfoLog(sh, 512, NULL, log); fprintf(stderr, "shader: %s\n", log); }
    return sh;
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
static const char *VS3 =
    "attribute vec3 a_pos; attribute vec3 a_norm; attribute vec3 a_col;"
    "uniform mat4 u_mvp; uniform mat4 u_model; uniform vec3 u_tint;"
    "varying vec3 v_col; varying float v_fog;"
    "void main(){ vec4 wp=u_model*vec4(a_pos,1.0);"
    " vec3 n=(u_model*vec4(a_norm,0.0)).xyz;"
    " float sun=max(dot(normalize(n),normalize(vec3(0.45,0.85,0.30))),0.0);"
    " float amb=0.50+0.55*sun;"
    " v_col=a_col*u_tint*amb;"
    " vec4 cp=u_mvp*vec4(a_pos,1.0); gl_Position=cp;"
    " v_fog=clamp((cp.w-75.0)/175.0,0.0,0.82); }";
static const char *FS3 =
    "precision mediump float; varying vec3 v_col; varying float v_fog; uniform vec3 u_sky;"
    "void main(){ gl_FragColor=vec4(mix(v_col,u_sky,v_fog),1.0); }";
static const char *VS2 =
    "attribute vec2 a_pos; attribute vec2 a_uv; varying vec2 v_uv;"
    "void main(){ v_uv=a_uv; gl_Position=vec4(a_pos,0.0,1.0); }";
static const char *FS2 =
    "precision mediump float; varying vec2 v_uv; uniform sampler2D u_tex;"
    "void main(){ gl_FragColor=texture2D(u_tex,v_uv); }";

/* ---------- 2D UI raster buffer ---------- */
static void ui_clear(unsigned char r, unsigned char g, unsigned char b, unsigned char a) {
    for (int i = 0; i < UIW * UIH; i += 4) {
        ui_buf[i] = r; ui_buf[i+1] = g; ui_buf[i+2] = b; ui_buf[i+3] = a;
    }
}
static void ui_rect(int x, int y, int w, int h, int r, int g, int b, int a) {
    int x0 = x < 0 ? 0 : x, y0 = y < 0 ? 0 : y;
    int x1 = x + w > UIW ? UIW : x + w, y1 = y + h > UIH ? UIH : y + h;
    if (x1 <= x0 || y1 <= y0) return;
    for (int py = y0; py < y1; py++) {
        int o = (py * UIW + x0) * 4;
        for (int px = x0; px < x1; px++, o += 4) {
            if (a >= 255) { ui_buf[o] = r; ui_buf[o+1] = g; ui_buf[o+2] = b; ui_buf[o+3] = 255; }
            else {
                float al = a / 255.0f, inv = 1.0f - al;
                float oa = ui_buf[o+3] / 255.0f;
                float na = al + oa * inv;
                if (na > 0.0f) {
                    ui_buf[o]   = (unsigned char)((r * al + ui_buf[o]   * oa * inv) / na);
                    ui_buf[o+1] = (unsigned char)((g * al + ui_buf[o+1] * oa * inv) / na);
                    ui_buf[o+2] = (unsigned char)((b * al + ui_buf[o+2] * oa * inv) / na);
                }
                ui_buf[o+3] = (unsigned char)(na * 255.0f);
            }
        }
    }
}
static void ui_border(int x, int y, int w, int h, int r, int g, int b, int t) {
    ui_rect(x, y, w, t, r, g, b, 255);
    ui_rect(x, y + h - t, w, t, r, g, b, 255);
    ui_rect(x, y, t, h, r, g, b, 255);
    ui_rect(x + w - t, y, t, h, r, g, b, 255);
}
static int utf8_step(const char *s) {
    unsigned char c = (unsigned char)*s;
    if (c < 0x80) return 1;
    if (c < 0xE0) return 2;
    if (c < 0xF0) return 3;
    return 4;
}
static void ui_char(int ch, int x, int y, int r, int g, int b) {
    if (FT_Load_Char(face, (FT_ULong)ch, FT_LOAD_RENDER) != 0) return;
    FT_GlyphSlot sl = face->glyph;
    FT_Bitmap *bm = &sl->bitmap;
    int asc = (int)(face->size->metrics.ascender / 64);
    int bx = x + sl->bitmap_left, by = y + asc - sl->bitmap_top;
    for (unsigned row = 0; row < bm->rows; row++) {
        int py = by + (int)row;
        if (py < 0 || py >= UIH) continue;
        for (unsigned col = 0; col < bm->width; col++) {
            int px = bx + (int)col;
            if (px < 0 || px >= UIW) continue;
            unsigned char a = bm->buffer[row * bm->pitch + col];
            if (!a) continue;
            int o = (py * UIW + px) * 4;
            float al = a / 255.0f, inv = 1.0f - al;
            float oa = ui_buf[o+3] / 255.0f;
            float na = al + oa * inv;
            if (na > 0.0f) {
                ui_buf[o]   = (unsigned char)((r * al + ui_buf[o]   * oa * inv) / na);
                ui_buf[o+1] = (unsigned char)((g * al + ui_buf[o+1] * oa * inv) / na);
                ui_buf[o+2] = (unsigned char)((b * al + ui_buf[o+2] * oa * inv) / na);
            }
            ui_buf[o+3] = (unsigned char)(na * 255.0f);
        }
    }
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
static int ui_text_w(const char *s, int size) {
    FT_Set_Pixel_Sizes(face, 0, (FT_UInt)size);
    int w = 0;
    for (const char *p = s; *p; ) {
        int st = utf8_step(p);
        int ch = utf8_codepoint(p);
        if (FT_Load_Char(face, (FT_ULong)ch, FT_LOAD_RENDER) != 0) { p += st; continue; }
        w += face->glyph->advance.x / 64;
        p += st;
    }
    return w;
}
static int ui_text(const char *s, int x, int y, int size, int r, int g, int b) {
    if (!s || !*s) return 0;
    FT_Set_Pixel_Sizes(face, 0, (FT_UInt)size);
    int pen = x, line = 0;
    for (const char *p = s; *p; ) {
        if (*p == '\n') { pen = x; line += (int)(size * 1.25f); p++; continue; }
        int st = utf8_step(p);
        int ch = utf8_codepoint(p);
        if (FT_Load_Char(face, (FT_ULong)ch, FT_LOAD_RENDER) != 0) { p += st; continue; }
        ui_char(ch, pen, y + line, r, g, b);
        pen += face->glyph->advance.x / 64;
        p += st;
    }
    return line;
}
static int ui_wrap(const char *s, int x, int y, int maxw, int size, int r, int g, int b) {
    int line = 0, lh = (int)(size * 1.28f);
    char buf[1024];
    const char *p = s;
    while (*p) {
        int take = 0;
        while (p[take] && p[take] != '\n') {
            int st = utf8_step(p + take);
            char tmp[8]; memcpy(tmp, p + take, st); tmp[st] = 0;
            if (take > 0 && ui_text_w(buf, size) + ui_text_w(tmp, size) > maxw) break;
            memcpy(buf + take, p + take, st);
            take += st;
            buf[take] = 0;
            if (take > 900) break;
        }
        buf[take] = 0;
        ui_text(buf, x, y + line * lh, size, r, g, b);
        line++;
        p += take;
        if (*p == '\n') p++;
        if (line > 8) break;
    }
    return line;
}
static void ui_center(const char *s, int cx, int y, int size, int r, int g, int b) {
    int w = ui_text_w(s, size);
    ui_text(s, cx - w / 2, y, size, r, g, b);
}
static void ui_flush(void) {
    glUseProgram(prog2);
    glBindTexture(GL_TEXTURE_2D, ui_tex);
    glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA, UIW, UIH, 0, GL_RGBA, GL_UNSIGNED_BYTE, ui_buf);
    glBindBuffer(GL_ARRAY_BUFFER, ui_vbo);
    glEnableVertexAttribArray(a2_pos);
    glEnableVertexAttribArray(a2_uv);
    glVertexAttribPointer(a2_pos, 2, GL_FLOAT, GL_FALSE, 16, (void*)0);
    glVertexAttribPointer(a2_uv, 2, GL_FLOAT, GL_FALSE, 16, (void*)8);
    glEnable(GL_BLEND);
    glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
    glDrawArrays(GL_TRIANGLE_STRIP, 0, 4);
    glDisable(GL_BLEND);
}

/* ---------- 3D render helpers ---------- */
static Mat VP;
static void draw_mesh(int mid, float x, float y, float z, float yaw, float sx, float sy, float sz, float tr, float tg, float tb) {
    if (mid < 0 || mid >= N_MODELS) return;
    Mat mo = m_model(x, y, z, yaw, sx, sy, sz);
    Mat mvp = m_mul(VP, mo);
    glUseProgram(prog3);
    glUniformMatrix4fv(u3_mvp, 1, GL_FALSE, mvp.m);
    glUniformMatrix4fv(u3_model, 1, GL_FALSE, mo.m);
    glUniform3f(u3_tint, tr, tg, tb);
    glBindBuffer(GL_ARRAY_BUFFER, vbo[mid]);
    glEnableVertexAttribArray(a3_pos);
    glEnableVertexAttribArray(a3_norm);
    glEnableVertexAttribArray(a3_col);
    glVertexAttribPointer(a3_pos, 3, GL_FLOAT, GL_FALSE, sizeof(Vert), (void*)0);
    glVertexAttribPointer(a3_norm, 3, GL_FLOAT, GL_FALSE, sizeof(Vert), (void*)12);
    glVertexAttribPointer(a3_col, 3, GL_FLOAT, GL_FALSE, sizeof(Vert), (void*)24);
    glDrawArrays(GL_TRIANGLES, 0, MODELS[mid].nv);
}
static void draw_terrain(void) {
    Mat mo = m_ident();
    Mat mvp = m_mul(VP, mo);
    glUseProgram(prog3);
    glUniformMatrix4fv(u3_mvp, 1, GL_FALSE, mvp.m);
    glUniformMatrix4fv(u3_model, 1, GL_FALSE, mo.m);
    glUniform3f(u3_tint, 1, 1, 1);
    glBindBuffer(GL_ARRAY_BUFFER, terrain_buf);
    glEnableVertexAttribArray(a3_pos);
    glEnableVertexAttribArray(a3_norm);
    glEnableVertexAttribArray(a3_col);
    glVertexAttribPointer(a3_pos, 3, GL_FLOAT, GL_FALSE, sizeof(Vert), (void*)0);
    glVertexAttribPointer(a3_norm, 3, GL_FLOAT, GL_FALSE, sizeof(Vert), (void*)12);
    glVertexAttribPointer(a3_col, 3, GL_FLOAT, GL_FALSE, sizeof(Vert), (void*)24);
    glDrawArrays(GL_TRIANGLES, 0, terrain_nv);
}
static void build_terrain(void) {
    float step = (WORLD * 2.0f) / GRID;
    int nv = GRID * GRID * 6;
    Vert *v = (Vert*)malloc((size_t)nv * sizeof(Vert));
    int k = 0;
    for (int iz = 0; iz < GRID; iz++) {
        for (int ix = 0; ix < GRID; ix++) {
            float x0 = -WORLD + ix * step, z0 = -WORLD + iz * step;
            float x1 = x0 + step, z1 = z0 + step;
            float pts[2][2];
            for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) {
                float xx = a ? x1 : x0, zz = b ? z1 : z0;
                pts[a][b] = terrain_h(xx, zz);
            }
            float dx = (pts[1][0] - pts[0][0] + pts[1][1] - pts[0][1]) * 0.5f / step;
            float dz = (pts[0][1] - pts[0][0] + pts[1][1] - pts[1][0]) * 0.5f / step;
            float nl = sqrtf(dx*dx + dz*dz + 1.0f);
            float nx = -dx / nl, ny = 1.0f / nl, nz = -dz / nl;
            for (int t = 0; t < 6; t++) {
                int a = (t == 0 || t == 3 || t == 5) ? 0 : 1;
                int b = (t == 0 || t == 1 || t == 3) ? 0 : 1;
                float xx = a ? x1 : x0, zz = b ? z1 : z0;
                float hh = pts[a][b];
                float r, g, bl;
                if (hh < 0.35f)      { r = 0.18f; g = 0.48f; bl = 0.78f; }
                else if (hh < 3.6f)  { r = 0.30f; g = 0.66f; bl = 0.30f; }
                else if (hh < 7.0f)  { r = 0.45f; g = 0.65f; bl = 0.33f; }
                else if (hh < 11.0f) { r = 0.55f; g = 0.52f; bl = 0.47f; }
                else                 { r = 0.90f; g = 0.93f; bl = 0.96f; }
                float var = 0.92f + 0.16f * (float)(((ix * 37 + iz * 17) % 13) / 13.0f);
                v[k].x = xx; v[k].y = hh; v[k].z = zz;
                v[k].nx = nx; v[k].ny = ny; v[k].nz = nz;
                v[k].r = r * var; v[k].g = g * var; v[k].b = bl * var;
                k++;
            }
        }
    }
    terrain_nv = nv;
    glGenBuffers(1, &terrain_buf);
    glBindBuffer(GL_ARRAY_BUFFER, terrain_buf);
    glBufferData(GL_ARRAY_BUFFER, (GLsizeiptr)nv * sizeof(Vert), v, GL_STATIC_DRAW);
    free(v);
}

/* ---------- Save ---------- */
static void load_save(void) {
    for (int i = 0; i < NMODES; i++) best_score[i] = 0;
    best_temples = 0;
    FILE *f = fopen(SAVE_PATH, "r");
    if (!f) return;
    for (int i = 0; i < NMODES; i++) {
        int s = 0;
        if (fscanf(f, "%d", &s) == 1) best_score[i] = s;
    }
    if (fscanf(f, "%d", &best_temples) != 1) best_temples = 0;
    fclose(f);
}
static void write_save(void) {
    FILE *f = fopen(SAVE_PATH, "w");
    if (!f) return;
    for (int i = 0; i < NMODES; i++) fprintf(f, "%d\n", best_score[i]);
    fprintf(f, "%d\n", best_temples);
    fclose(f);
}

/* ---------- Questions ---------- */
static void make_question(int kind, Question *o) {
    memset(o, 0, sizeof(*o));
    o->dbl = (rnd_int(100) < 15) ? 1 : 0;
    if (kind == 0 || kind == 1) {
        int id = rnd_int(N_PHRASES);
        const char *q = kind == 0 ? PHRASES[id].q : PHRASES[id].a;
        const char *a = kind == 0 ? PHRASES[id].a : PHRASES[id].q;
        snprintf(o->q, sizeof(o->q), "%s", q);
        snprintf(o->ans, sizeof(o->ans), "%s", a);
        int ch[4] = { id };
        for (int k = 1; k < 4; ) {
            int j = rnd_int(N_PHRASES), dup = 0;
            for (int t = 0; t < k; t++) if (ch[t] == j) dup = 1;
            if (dup) continue;
            const char *cand = kind == 0 ? PHRASES[j].a : PHRASES[j].q;
            if (strcmp(cand, a) == 0) continue;
            ch[k++] = j;
        }
        for (int i = 0; i < 4; i++) {
            int p = i, j = i + rnd_int(4 - i); int t = ch[p]; ch[p] = ch[j]; ch[j] = t;
        }
        for (int i = 0; i < 4; i++) {
            snprintf(o->opts[i], sizeof(o->opts[i]), "%s",
                     kind == 0 ? PHRASES[ch[i]].a : PHRASES[ch[i]].q);
            if (ch[i] == id) o->correct = i;
        }
    } else if (kind == 2) {
        int id = rnd_int(N_ANTONYMS);
        snprintf(o->q, sizeof(o->q), "%s", ANTONYMS[id].q);
        snprintf(o->ans, sizeof(o->ans), "%s", ANTONYMS[id].a);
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
            snprintf(o->opts[i], sizeof(o->opts[i]), "%s", ANTONYMS[ch[i]].a);
            if (ch[i] == id) o->correct = i;
        }
    } else {
        int id = rnd_int(N_CONTRASTS);
        snprintf(o->q, sizeof(o->q), "%s", CONTRASTS[id].zh);
        snprintf(o->ans, sizeof(o->ans), "%s", CONTRASTS[id].en);
        if (CONTRASTS[id].eg[0]) snprintf(o->eg, sizeof(o->eg), "例句: %s", CONTRASTS[id].eg);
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
            snprintf(o->opts[i], sizeof(o->opts[i]), "%s", CONTRASTS[ch[i]].en);
            if (ch[i] == id) o->correct = i;
        }
    }
}

/* ---------- World ---------- */
static void add_temple(float x, float z, int kind) {
    if (n_temples >= MAX_TEMPLES) return;
    Temple *t = &temples[n_temples++];
    t->x = x; t->z = z; t->y = terrain_h(x, z);
    t->kind = kind; t->done = 0; t->failed = 0; t->lit_at = 0;
    make_question(kind, &t->q);
}
static void add_chest(float x, float z) {
    for (int i = 0; i < MAX_CHESTS; i++) {
        if (chests[i].taken) {
            chests[i].x = x; chests[i].z = z; chests[i].y = terrain_h(x, z);
            chests[i].taken = 0;
            return;
        }
    }
}
static void build_world(void) {
    n_temples = 0; done_count = 0; active_temple = -1;
    memset(chests, 0, sizeof(chests));
    for (int i = 0; i < INIT_TEMPLES; i++) {
        int gx = i % 6, gz = i / 6;
        float x = -72.0f + gx * 28.0f + (frnd() - 0.5f) * 9.0f;
        float z = -46.0f + gz * 42.0f + (frnd() - 0.5f) * 12.0f;
        float rz = 20.0f * sinf(x * 0.032f);
        if (fabsf(z - rz) < 11.0f) z += (z > rz ? 12.0f : -12.0f);
        add_temple(x, z, i % NMODES);
    }
    for (int i = 0; i < 6; i++) {
        float a = (float)i * 1.047f + 0.4f;
        add_chest(58.0f * cosf(a), 52.0f * sinf(a));
    }
    n_decor = 0;
    for (int i = 0; i < MAX_DECOR * 3 && n_decor < MAX_DECOR; i++) {
        float x = (frnd() - 0.5f) * 250.0f, z = (frnd() - 0.5f) * 250.0f;
        float y = terrain_h(x, z);
        if (y < 0.5f || y > 12.0f) continue;
        int far = 1;
        for (int t = 0; t < n_temples; t++) {
            float dx = x - temples[t].x, dz = z - temples[t].z;
            if (dx*dx + dz*dz < 100.0f) { far = 0; break; }
        }
        if (!far) continue;
        Decor *d = &decor[n_decor++];
        d->x = x; d->z = z; d->y = y; d->yaw = frnd() * 6.283f;
        int pick = rnd_int(10);
        if (pick < 3) d->model = M_TREE_OAK;
        else if (pick < 5) d->model = M_TREE_PINE;
        else if (pick < 6) d->model = M_TREE_DETAIL;
        else if (pick < 7) d->model = M_ROCK_BIG;
        else if (pick < 8) d->model = M_ROCK_SMALL;
        else if (pick < 9) d->model = M_BUSH;
        else d->model = M_LOG;
        d->scale = (d->model == M_ROCK_SMALL || d->model == M_BUSH) ? 1.2f + frnd() * 0.8f : 1.6f + frnd() * 1.4f;
    }
}

/* ---------- Game flow ---------- */
static int time_left_ms(void) {
    int l = TIME_LIMIT_MS - (int)(now_ms() - q_start) + bonus_ms;
    return l > 0 ? l : 0;
}
static void start_adventure(void) {
    score = 0; streak = 0; best = 0; right = 0;
    lives = MAX_LIVES; coins = 50;
    hx = 0.0f; hz = 0.0f; hy = terrain_h(0, 0);
    cam_x = hx; cam_y = hy + 18.0f; cam_z = hz + cam_d;
    cam_d = 24.0f;
    build_world();
    state = S_MAP;
}
static int study_count(void) {
    if (study_cat == 0 || study_cat == 1) return N_PHRASES;
    if (study_cat == 2) return N_ANTONYMS;
    return N_CONTRASTS;
}
static void start_study(void) { study_idx = 0; study_show = 0; state = S_STUDY; }
static void start_question(int ti) {
    active_temple = ti;
    cursor = 0; picked = -1; timed_out = 0; gain = 0; chest_reward = 0;
    hint_used = 0; bonus_ms = 0; last_move = 0;
    for (int i = 0; i < 4; i++) hidden[i] = 0;
    factor = (streak >= 5) ? 3 : (streak >= 2) ? 2 : 1;
    q_start = now_ms();
    state = S_QUESTION;
}
static void finish_round(void) {
    int stars = (right >= done_count && lives == MAX_LIVES) ? 3 : (right >= 7 ? 2 : 1);
    (void)stars;
    if (score > best_score[0]) best_score[0] = score;
    if (done_count > best_temples) best_temples = done_count;
    write_save();
    state = S_RESULT;
}
static void choose(int i) {
    if (state != S_QUESTION || i < 0 || i > 3 || hidden[i]) return;
    picked = i;
    Question *q = &temples[active_temple].q;
    int ok = (i == q->correct);
    int left = time_left_ms();
    gain = 0; chest_reward = 0;
    if (ok) {
        gain = (10 + left * 10 / TIME_LIMIT_MS) * factor;
        if (q->dbl) gain *= 2;
        score += gain; coins += gain;
        streak++; if (streak > best) best = streak; right++;
        if (!temples[active_temple].done) {
            temples[active_temple].done = 1;
            temples[active_temple].lit_at = now_ms();
            done_count++;
            if (rnd_int(100) < 35) {
                float a = frnd() * 6.283f, r = 22.0f + frnd() * 20.0f;
                float nx = clampf(temples[active_temple].x + cosf(a) * r, -125.0f, 125.0f);
                float nz = clampf(temples[active_temple].z + sinf(a) * r, -125.0f, 125.0f);
                if (n_temples < MAX_TEMPLES) { add_temple(nx, nz, rnd_int(NMODES)); chest_reward = 3; }
                else { coins += 40; chest_reward = 1; }
            }
        }
        fx_at = now_ms();
    } else {
        lives--; streak = 0; factor = 1;
        temples[active_temple].failed = 1;
    }
    state = S_FEEDBACK;
}
static void on_timeout(void) {
    if (state != S_QUESTION) return;
    picked = -1; timed_out = 1; lives--; streak = 0; factor = 1;
    temples[active_temple].failed = 1;
    state = S_FEEDBACK;
}
static void advance(void) {
    if (lives <= 0) { state = S_GAMEOVER; return; }
    if (done_count >= INIT_TEMPLES) finish_round();
    else state = S_MAP;
}
static void use_hint(void) {
    if (state != S_QUESTION || coins < 30 || hint_used) return;
    coins -= 30; hint_used = 1;
    int c = 0, corr = temples[active_temple].q.correct;
    for (int i = 0; i < 4; i++) if (i != corr && c < 2) { hidden[i] = 1; c++; }
    if (hidden[cursor]) for (int i = 0; i < 4; i++) if (!hidden[i]) { cursor = i; break; }
}
static void use_freeze(void) {
    if (state != S_QUESTION || coins < 20) return;
    coins -= 20; bonus_ms += 10000;
}
static void take_chest(int idx) {
    if (idx >= 0 && idx < MAX_CHESTS) chests[idx].taken = 1;
    coins += 50;
    if (rnd_int(2)) {
        float a = frnd() * 6.283f;
        float nx = clampf(hx + cosf(a) * 28.0f, -120.0f, 120.0f);
        float nz = clampf(hz + sinf(a) * 28.0f, -120.0f, 120.0f);
        if (n_temples < MAX_TEMPLES) { add_temple(nx, nz, rnd_int(NMODES)); chest_reward = 3; }
        else chest_reward = 1;
    } else if (lives < MAX_LIVES) { lives++; chest_reward = 2; }
    else chest_reward = 1;
    fx_at = now_ms();
    state = S_CHEST;
}
static int nearest_target(float *dist) {
    int best = -1; float bd = 8.5f * 8.5f;
    for (int i = 0; i < n_temples; i++) {
        if (temples[i].done) continue;
        float dx = temples[i].x - hx, dz = temples[i].z - hz;
        float d = dx*dx + dz*dz;
        if (d < bd) { bd = d; best = i; }
    }
    for (int i = 0; i < MAX_CHESTS; i++) {
        if (chests[i].taken) continue;
        float dx = chests[i].x - hx, dz = chests[i].z - hz;
        float d = dx*dx + dz*dz;
        if (d < bd) { bd = d; best = 1000 + i; }
    }
    *dist = sqrtf(bd);
    return best;
}
/* bmap: 0=A 1=B 2=X 3=Y 4=Up 5=Down 6=Left 7=Right */
static void handle_button(int b) {
    if (state == S_TITLE) {
        if (b == 6 || b == 4) menu_sel = 0;
        else if (b == 7 || b == 5) menu_sel = 1;
        else if (b == 0) { if (menu_sel == 0) start_adventure(); else start_study(); }
    } else if (state == S_MAP) {
        if (b == 0) {
            float d = 0; int t = nearest_target(&d);
            if (t >= 1000) take_chest(t - 1000);
            else if (t >= 0) start_question(t);
        } else if (b == 1) state = S_TITLE;
    } else if (state == S_QUESTION) {
        if (b == 4) cursor = cursor % 2;
        else if (b == 5) cursor = 2 + (cursor % 2);
        else if (b == 6) cursor = (cursor / 2) * 2;
        else if (b == 7) cursor = (cursor / 2) * 2 + 1;
        else if (b == 0) choose(cursor);
        else if (b == 2) use_hint();
        else if (b == 3) use_freeze();
        else if (b == 1) state = S_MAP;
    } else if (state == S_CHEST) {
        if (b == 0) state = S_MAP;
    } else if (state == S_FEEDBACK) {
        if (b == 0) advance();
        else if (b == 1) state = S_MAP;
    } else if (state == S_RESULT || state == S_GAMEOVER) {
        if (b == 0) { if (state == S_GAMEOVER) lives = MAX_LIVES; state = S_MAP; }
        else if (b == 1) state = S_TITLE;
    } else if (state == S_STUDY) {
        int n = study_count();
        if (b == 4) { study_idx = (study_idx + n - 1) % n; study_show = 0; }
        else if (b == 5) { study_idx = (study_idx + 1) % n; study_show = 0; }
        else if (b == 6) { study_cat = (study_cat + NMODES - 1) % NMODES; study_idx = 0; study_show = 0; }
        else if (b == 7) { study_cat = (study_cat + 1) % NMODES; study_idx = 0; study_show = 0; }
        else if (b == 0) study_show = !study_show;
        else if (b == 3) start_adventure();
        else if (b == 1) state = S_TITLE;
    }
}

/* ---------- 3D scene ---------- */
static void render_scene(u32 t) {
    float sky_r = 0.52f, sky_g = 0.74f, sky_b = 0.95f;
    glClearColor(sky_r, sky_g, sky_b, 1.0f);
    glClear(GL_COLOR_BUFFER_BIT | GL_DEPTH_BUFFER_BIT);
    glEnable(GL_DEPTH_TEST);
    glUseProgram(prog3);
    glUniform3f(u3_sky, sky_r, sky_g, sky_b);

    /* 固定俯角第三人称镜头：不自动旋转，平滑跟随，避免眩晕 */
    float tx = hx, ty = hy + 2.2f, tz = hz;
    float ex = tx, ey = ty + cam_d * 0.72f, ez = tz + cam_d;
    cam_x += (ex - cam_x) * 0.22f;
    cam_y += (ey - cam_y) * 0.22f;
    cam_z += (ez - cam_z) * 0.22f;
    Mat proj = m_persp(0.87f, (float)fbw / (float)fbh, 0.5f, 380.0f);
    Mat view = m_look(cam_x, cam_y, cam_z, tx, ty, tz);
    VP = m_mul(proj, view);

    draw_terrain();

    for (int i = 0; i < n_decor; i++) {
        Decor *d = &decor[i];
        float dx = d->x - hx, dz = d->z - hz;
        if (dx*dx + dz*dz > 115.0f * 115.0f) continue;
        draw_mesh(d->model, d->x, d->y - 0.15f, d->z, d->yaw,
                  d->scale, d->scale, d->scale, 1, 1, 1);
    }

    for (int i = 0; i < n_temples; i++) {
        Temple *tp = &temples[i];
        float dx = tp->x - hx, dz = tp->z - hz;
        if (dx*dx + dz*dz > 135.0f * 135.0f) continue;
        float lit = tp->done ? 1.0f : 0.0f;
        float tr = lit ? 1.10f : 1.0f, tg = lit ? 1.02f : 1.0f, tb = lit ? 0.85f : 1.0f;
        draw_mesh(M_TOWER, tp->x, tp->y, tp->z, 0, 2.8f, 2.8f, 2.8f, tr, tg, tb);
        draw_mesh(M_TOWER_ROOF, tp->x, tp->y + 3.7f, tp->z, 0, 2.8f, 2.4f, 2.8f, tr, tg, tb);
        draw_mesh(M_OBELISK, tp->x, tp->y, tp->z + 3.3f, 0, 1.6f, 1.6f, 1.6f, tr, tg, tb);
        draw_mesh(M_STATUE_RING, tp->x, tp->y + 5.1f, tp->z, t * 0.0012f,
                  0.9f, 0.9f, 0.9f, lit ? 1.3f : 0.85f, lit ? 1.15f : 0.95f, lit ? 0.6f : 1.2f);
        if (lit) {
            u32 el = t - tp->lit_at;
            if (el < 1600) {
                float f = 1.0f - el / 1600.0f;
                draw_mesh(M_COIN, tp->x, tp->y + 2.0f + (1.0f - f) * 8.0f, tp->z,
                          t * 0.006f, 1.2f * f + 0.3f, 1.2f * f + 0.3f, 1.2f * f + 0.3f,
                          1.4f, 1.2f, 0.5f);
            }
            draw_mesh(M_COIN, tp->x, tp->y + 6.4f, tp->z, t * 0.003f,
                      0.7f, 0.7f, 0.7f, 1.4f, 1.15f, 0.45f);
        }
    }
    for (int i = 0; i < MAX_CHESTS; i++) {
        if (chests[i].taken) continue;
        float dx = chests[i].x - hx, dz = chests[i].z - hz;
        if (dx*dx + dz*dz > 100.0f * 100.0f) continue;
        draw_mesh(M_CHEST, chests[i].x, chests[i].y, chests[i].z, 0, 1.5f, 1.5f, 1.5f, 1.1f, 1.05f, 0.9f);
        draw_mesh(M_COIN, chests[i].x, chests[i].y + 2.1f + 0.25f * sinf(t * 0.004f + i),
                  chests[i].z, t * 0.004f, 0.55f, 0.55f, 0.55f, 1.3f, 1.2f, 0.6f);
    }

    /* 勇者：角色 + 盾 + 剑，朝向随移动旋转，脚步轻起伏 */
    float bob = hero_step ? 0.16f : 0.0f;
    float cs = cosf(hero_yaw), sn = sinf(hero_yaw);
    draw_mesh(M_HERO, hx, hy + bob, hz, hero_yaw, 2.3f, 2.3f, 2.3f, 1.0f, 1.0f, 1.0f);
    draw_mesh(M_SHIELD, hx + (-0.7f * cs + 0.55f * sn) * 2.3f, hy + bob + 1.1f,
              hz + (0.7f * sn + 0.55f * cs) * 2.3f, hero_yaw, 1.1f, 1.1f, 1.1f, 1, 1, 1);
    draw_mesh(M_SWORD, hx + (0.7f * cs + 0.35f * sn) * 2.3f, hy + bob + 1.2f,
              hz + (-0.7f * sn + 0.35f * cs) * 2.3f, hero_yaw, 1.1f, 1.1f, 1.1f, 1, 1, 1);
}

/* ---------- UI ---------- */
static void draw_hud(u32 t) {
    ui_rect(0, 0, UIW, 82, 14, 22, 42, 225);
    ui_text("勇者大冒险", 36, 20, 42, 126, 226, 255);
    char buf[200];
    snprintf(buf, sizeof(buf), "神庙 %d/%d   得分 %d   金币 %d   连击 %d   镜头距离 %d%%",
             done_count, INIT_TEMPLES, score, coins, streak, (int)(cam_d / 24.0f * 100.0f));
    ui_text(buf, 300, 28, 28, 235, 242, 255);
    for (int i = 0; i < MAX_LIVES; i++) {
        int x = 1560 + i * 70;
        int on = i < lives;
        ui_rect(x, 22, 48, 38, on ? 240 : 60, on ? 80 : 70, on ? 100 : 80, 255);
    }
    float d = 0; int tg = nearest_target(&d);
    if (tg >= 0) {
        const char *msg = tg >= 1000 ? "按 A 开启宝箱" : "按 A 进入神庙挑战";
        int w = ui_text_w(msg, 34) + 60;
        ui_rect(UIW / 2 - w / 2, UIH - 130, w, 62, 20, 32, 58, 230);
        ui_border(UIW / 2 - w / 2, UIH - 130, w, 62, 255, 209, 102, 3);
        ui_center(msg, UIW / 2, UIH - 118, 34, 255, 225, 140);
    }
    if (t - fx_at < 1600) {
        const char *m = chest_reward == 3 ? "宝箱：+3 座新神庙！" :
                        chest_reward == 2 ? "宝箱：+1 颗心！" : "宝箱：+50 金币！";
        int a = (int)(255 * (1.0f - (t - fx_at) / 1600.0f));
        ui_rect(UIW / 2 - 260, 180, 520, 76, 40, 32, 14, a);
        ui_center(m, UIW / 2, 198, 38, 255, 220, 120);
    }
}
static void draw_title(void) {
    ui_rect(0, 0, UIW, UIH, 12, 20, 38, 110);
    ui_center("英语闯关 · 勇者大冒险", UIW / 2, 210, 72, 126, 226, 255);
    ui_center("在 3D 奇幻大陆上自由探索，点亮每一座英语神庙", UIW / 2, 310, 38, 235, 242, 255);
    ui_center("左摇杆移动 · 靠近神庙按 A 答题 · L / R 调整镜头远近", UIW / 2, 370, 30, 255, 209, 102);
    ui_rect(500, 490, 420, 110, menu_sel == 0 ? 42 : 28, menu_sel == 0 ? 62 : 40,
            menu_sel == 0 ? 116 : 72, 240);
    ui_border(500, 490, 420, 110, menu_sel == 0 ? 126 : 58, menu_sel == 0 ? 226 : 77,
              menu_sel == 0 ? 255 : 122, 4);
    ui_center("冒险学习", 710, 526, 46, menu_sel == 0 ? 126 : 235, menu_sel == 0 ? 226 : 242, 255);
    ui_rect(1000, 490, 420, 110, menu_sel == 1 ? 42 : 28, menu_sel == 1 ? 62 : 40,
            menu_sel == 1 ? 116 : 72, 240);
    ui_border(1000, 490, 420, 110, menu_sel == 1 ? 126 : 58, menu_sel == 1 ? 226 : 77,
              menu_sel == 1 ? 255 : 122, 4);
    ui_center("整体学习", 1210, 526, 46, menu_sel == 1 ? 126 : 235, menu_sel == 1 ? 226 : 242, 255);
    ui_center("摇杆 / 十字键左右选择 · A 进入", UIW / 2, 660, 30, 170, 188, 220);
    if (best_temples > 0) {
        char b[128]; snprintf(b, sizeof(b), "历史最高 %d 分 · 最多点亮 %d 座神庙", best_score[0], best_temples);
        ui_center(b, UIW / 2, 720, 28, 170, 188, 220);
    }
}
static void draw_quiz(u32 t) {
    Question *q = &temples[active_temple].q;
    ui_rect(0, 0, UIW, UIH, 10, 16, 30, 175);
    ui_rect(90, 80, UIW - 180, 110, 22, 34, 62, 240);
    ui_border(90, 80, UIW - 180, 110, 126, 226, 255, 3);
    char hdr[160];
    snprintf(hdr, sizeof(hdr), "%s      第 %d 座神庙      %s",
             MODE_NAME[temples[active_temple].kind], active_temple + 1,
             q->dbl ? "★ 双倍奖励" : "");
    ui_text(hdr, 120, 114, 34, 126, 226, 255);
    int tl = time_left_ms();
    ui_rect(120, 162, UIW - 240, 14, 40, 52, 80, 255);
    ui_rect(120, 162, (UIW - 240) * tl / TIME_LIMIT_MS, 14,
            tl < 4000 ? 251 : 74, tl < 4000 ? 113 : 222, tl < 4000 ? 133 : 128, 255);

    ui_rect(90, 220, UIW - 180, 250, 20, 30, 56, 242);
    ui_border(90, 220, UIW - 180, 250, 58, 77, 122, 3);
    ui_wrap(q->q, 130, 275, UIW - 260, 48, 235, 242, 255);

    for (int i = 0; i < 4; i++) {
        int col = i % 2, row = i / 2;
        int bx = 90 + col * 890, by = 500 + row * 150;
        int sel = (i == cursor);
        int is_ans = (state == S_FEEDBACK && i == q->correct);
        int is_bad = (state == S_FEEDBACK && i == picked && !is_ans);
        int rr = is_ans ? 34 : is_bad ? 78 : sel ? 42 : 26;
        int gg = is_ans ? 110 : is_bad ? 34 : sel ? 60 : 38;
        int bb = is_ans ? 60 : is_bad ? 44 : sel ? 108 : 68;
        if (hidden[i]) { rr = 22; gg = 28; bb = 42; }
        ui_rect(bx, by, 850, 126, rr, gg, bb, 240);
        ui_border(bx, by, 850, 126, is_ans ? 74 : is_bad ? 251 : sel ? 126 : 58,
                  is_ans ? 222 : is_bad ? 113 : sel ? 226 : 77,
                  is_ans ? 128 : is_bad ? 133 : sel ? 255 : 122, sel || is_ans || is_bad ? 4 : 2);
        if (!hidden[i]) ui_wrap(q->opts[i], bx + 30, by + 34, 790, 36, 235, 242, 255);
        else ui_text("已排除", bx + 30, by + 40, 32, 120, 136, 168);
    }
    char tip[200];
    if (state == S_FEEDBACK) {
        if (timed_out) snprintf(tip, sizeof(tip), "时间到！正确答案是：%s", q->ans);
        else if (picked == q->correct) snprintf(tip, sizeof(tip), "答对！+%d 分   连击 %d%s",
                 gain, streak, chest_reward == 3 ? "   宝箱召唤了 3 座新神庙！" : "");
        else snprintf(tip, sizeof(tip), "答错了，正确答案是：%s", q->ans);
        ui_rect(90, 830, UIW - 180, 90, 24, 36, 66, 245);
        ui_text(tip, 130, 856, 34, 255, 225, 140);
        ui_text("A 返回地图", UIW - 340, 856, 34, 126, 226, 255);
    } else {
        snprintf(tip, sizeof(tip), "摇杆选答案 · A 确认 · X 排除两项(30金币) · Y 加时(20金币) · B 返回地图   金币 %d", coins);
        ui_text(tip, 100, 970, 26, 150, 168, 204);
    }
    if (q->eg[0] && state == S_FEEDBACK) ui_text(q->eg, 120, 950, 26, 150, 168, 204);
    (void)t;
}
static void draw_study(void) {
    int n = study_count();
    ui_rect(0, 0, UIW, 110, 16, 22, 40, 245);
    ui_text("整体学习", 40, 30, 42, 126, 226, 255);
    for (int i = 0; i < NMODES; i++) {
        int x = 320 + i * 390;
        int sel = (i == study_cat);
        ui_rect(x, 22, 360, 68, sel ? 42 : 28, sel ? 60 : 38, sel ? 112 : 68, 255);
        ui_border(x, 22, 360, 68, sel ? 126 : 58, sel ? 226 : 77, sel ? 255 : 122, 3);
        ui_center(MODE_NAME[i], x + 180, 38, 30, sel ? 126 : 235, sel ? 226 : 242, 255);
    }
    const char *q = NULL, *a = NULL, *eg = NULL;
    if (study_cat == 0 || study_cat == 1) {
        q = study_cat == 0 ? PHRASES[study_idx].q : PHRASES[study_idx].a;
        a = study_cat == 0 ? PHRASES[study_idx].a : PHRASES[study_idx].q;
    } else if (study_cat == 2) {
        q = ANTONYMS[study_idx].q; a = ANTONYMS[study_idx].a;
    } else {
        q = CONTRASTS[study_idx].zh; a = CONTRASTS[study_idx].en; eg = CONTRASTS[study_idx].eg;
    }
    char buf[120]; snprintf(buf, sizeof(buf), "第 %d / %d 条", study_idx + 1, n);
    ui_text(buf, 40, 145, 30, 255, 209, 102);
    ui_rect(40, 205, UIW - 80, 260, 24, 34, 64, 245);
    ui_border(40, 205, UIW - 80, 260, 58, 77, 122, 3);
    ui_wrap(q, 80, 270, UIW - 160, 52, 235, 242, 255);
    ui_rect(40, 500, UIW - 80, 220, 20, 54, 44, 245);
    ui_border(40, 500, UIW - 80, 220, 74, 222, 128, 3);
    if (study_show) ui_wrap(a, 80, 560, UIW - 160, 48, 74, 222, 128);
    else ui_center("按 A 显示答案", UIW / 2, 580, 42, 170, 188, 220);
    if (study_show && eg && eg[0]) ui_wrap(eg, 80, 760, UIW - 160, 32, 170, 188, 220);
    ui_rect(0, UIH - 70, UIW, 70, 16, 22, 40, 245);
    ui_text("上下翻条 · 左右切换分类 · A 显示/隐藏答案 · Y 切到冒险学习 · B 返回标题",
            40, UIH - 52, 28, 170, 188, 220);
}
static void draw_overlay(void) {
    if (state == S_TITLE) { draw_title(); return; }
    if (state == S_STUDY) { draw_study(); return; }
    if (state == S_MAP) { draw_hud(now_ms()); return; }
    if (state == S_QUESTION || state == S_FEEDBACK) { draw_quiz(now_ms()); return; }
    ui_rect(0, 0, UIW, UIH, 10, 16, 30, 190);
    if (state == S_CHEST) {
        ui_center("开启宝箱！", UIW / 2, 380, 68, 255, 215, 100);
        const char *m = chest_reward == 3 ? "获得 3 座新神庙，继续冒险吧！" :
                        chest_reward == 2 ? "恢复 1 颗心！" : "获得 50 金币！";
        ui_center(m, UIW / 2, 490, 40, 235, 242, 255);
        ui_center("A 继续", UIW / 2, 600, 34, 126, 226, 255);
    } else if (state == S_RESULT) {
        ui_center("所有神庙已点亮！", UIW / 2, 280, 72, 126, 226, 255);
        char b[160]; snprintf(b, sizeof(b), "总得分 %d   答对 %d 题   最高连击 %d", score, right, best);
        ui_center(b, UIW / 2, 420, 42, 235, 242, 255);
        ui_center("A 继续冒险 · B 返回标题", UIW / 2, 560, 34, 255, 209, 102);
    } else if (state == S_GAMEOVER) {
        ui_center("爱心用完了", UIW / 2, 360, 72, 251, 113, 133);
        ui_center("A 复活继续 · B 返回标题", UIW / 2, 500, 38, 235, 242, 255);
    }
}

/* ---------- Init ---------- */
static int init_gl(void) {
    dpy = eglGetDisplay(EGL_DEFAULT_DISPLAY);
    if (dpy == EGL_NO_DISPLAY || !eglInitialize(dpy, NULL, NULL)) { fprintf(stderr, "EGL display failed\n"); return 0; }
    eglBindAPI(EGL_OPENGL_ES_API);
    const EGLint cattr[] = { EGL_SURFACE_TYPE, EGL_WINDOW_BIT,
        EGL_RENDERABLE_TYPE, EGL_OPENGL_ES2_BIT,
        EGL_RED_SIZE, 8, EGL_GREEN_SIZE, 8, EGL_BLUE_SIZE, 8, EGL_ALPHA_SIZE, 8,
        EGL_DEPTH_SIZE, 24, EGL_NONE };
    EGLConfig cfg; EGLint ncfg = 0;
    if (!eglChooseConfig(dpy, cattr, &cfg, 1, &ncfg) || ncfg < 1) { fprintf(stderr, "EGL config failed\n"); return 0; }
    NWindow *win = nwindowGetDefault();
    /* VI layer 必须与实际显示输出匹配：掌机 720p，底座 1080p。
       固定写 1920x1080 在非 1080p 输出下会只显示左上角，其余为黑。 */
    u32 op = appletGetOperationMode();
    u32 want_w = (op == 0) ? 1280 : 1920;
    u32 want_h = (op == 0) ? 720 : 1080;
    Result rc = nwindowSetDimensions(win, want_w, want_h);
    u32 real_w = want_w, real_h = want_h;
    if (R_FAILED(rc) || !nwindowGetDimensions(win, &real_w, &real_h)) {
        real_w = want_w; real_h = want_h;
    }
    nwindowSetCrop(win, 0, 0, (s32)real_w, (s32)real_h);
    surf = eglCreateWindowSurface(dpy, cfg, win, NULL);
    const EGLint ctxattr[] = { EGL_CONTEXT_CLIENT_VERSION, 2, EGL_NONE };
    ctx = eglCreateContext(dpy, cfg, EGL_NO_CONTEXT, ctxattr);
    if (surf == EGL_NO_SURFACE || ctx == EGL_NO_CONTEXT || !eglMakeCurrent(dpy, surf, surf, ctx)) {
        fprintf(stderr, "EGL context failed 0x%x\n", eglGetError()); return 0;
    }
    if (!eglQuerySurface(dpy, surf, EGL_WIDTH, &fbw) || fbw <= 0) fbw = UIW;
    if (!eglQuerySurface(dpy, surf, EGL_HEIGHT, &fbh) || fbh <= 0) fbh = UIH;
    glViewport(0, 0, fbw, fbh);
    prog3 = link_prog(VS3, FS3);
    prog2 = link_prog(VS2, FS2);
    a3_pos = glGetAttribLocation(prog3, "a_pos");
    a3_norm = glGetAttribLocation(prog3, "a_norm");
    a3_col = glGetAttribLocation(prog3, "a_col");
    u3_mvp = glGetUniformLocation(prog3, "u_mvp");
    u3_model = glGetUniformLocation(prog3, "u_model");
    u3_tint = glGetUniformLocation(prog3, "u_tint");
    u3_sky = glGetUniformLocation(prog3, "u_sky");
    a2_pos = glGetAttribLocation(prog2, "a_pos");
    a2_uv = glGetAttribLocation(prog2, "a_uv");
    u2_tex = glGetUniformLocation(prog2, "u_tex");

    glGenBuffers(N_MODELS, vbo);
    for (int i = 0; i < N_MODELS; i++) {
        glBindBuffer(GL_ARRAY_BUFFER, vbo[i]);
        glBufferData(GL_ARRAY_BUFFER, (GLsizeiptr)MODELS[i].nv * sizeof(Vert), MODELS[i].v, GL_STATIC_DRAW);
    }
    build_terrain();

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
    ui_buf = (unsigned char*)malloc((size_t)UIW * UIH * 4);
    return 1;
}

int main(int argc, char **argv) {
    (void)argc; (void)argv;
    seed_rng(); load_save();
    if (FT_Init_FreeType(&ft) != 0) { fprintf(stderr, "FT init failed\n"); return 1; }
    const char *fonts[] = { FONT_PATH, "sdmc:/font.ttf", "font.ttf" };
    for (int i = 0; i < 3; i++) {
        if (FT_New_Face(ft, fonts[i], 0, &face) == 0) break;
    }
    if (!face) { fprintf(stderr, "Cannot load font.ttf\n"); return 1; }
    if (!init_gl()) return 1;

    padConfigureInput(1, HidNpadStyleSet_NpadStandard);
    padInitializeDefault(&pad);
    build_world();
    u32 boot_at = now_ms();
    int dir_h[4] = { 0, 0, 0, 0 };
    int prev_l = 0, prev_r = 0;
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
        int take[4] = {
            ay < 0 || dpad[0], ay > 0 || dpad[1], ax < 0 || dpad[2], ax > 0 || dpad[3]
        };

        /* 方向键事件 + 摇杆首击/连发，所有界面统一 */
        int btn[16] = {0};
        static const u64 bmap[8] = {
            HidNpadButton_A, HidNpadButton_B, HidNpadButton_X, HidNpadButton_Y,
            HidNpadButton_Up, HidNpadButton_Down, HidNpadButton_Left, HidNpadButton_Right
        };
        for (int i = 0; i < 8; i++) if (down & bmap[i]) btn[i] = 1;
        if (state != S_MAP) {
            for (int i = 0; i < 4; i++) {
                int fire = 0;
                if (take[i]) {
                    if (!dir_prev[i] || t - dir_at[i] >= 190) { fire = 1; dir_at[i] = t; }
                }
                dir_prev[i] = take[i];
                if (fire) btn[4 + i] = 1;
            }
        } else for (int i = 0; i < 4; i++) dir_prev[i] = 0;
        int L = (held & (HidNpadButton_L | HidNpadButton_ZL)) != 0;
        int R = (held & (HidNpadButton_R | HidNpadButton_ZR)) != 0;
        if (state == S_MAP) {
            if (R && !prev_r) cam_d = cam_d > 32.0f ? 24.0f : cam_d + 8.0f;
            if (L && !prev_l) cam_d = cam_d < 16.0f ? 32.0f : cam_d - 8.0f;
        }
        prev_l = L; prev_r = R;
        int ready = (t - boot_at) >= 300;
        for (int i = 0; i < 16; i++) {
            if (ready && btn[i] && !btn_prev[i]) handle_button(i);
            btn_prev[i] = btn[i];
        }

        /* 地图移动：摇杆/十字键四方向格步，脚底贴地形 */
        if (state == S_MAP) {
            int dir = -1;
            if (fabsf((float)ax) >= fabsf((float)ay) && ax) dir = ax > 0 ? 1 : 3;
            else if (ay) dir = ay > 0 ? 2 : 0;
            if (dir >= 0) {
                float target_yaw[4] = { 3.14159f, 1.5708f, 0.0f, -1.5708f };
                hero_yaw = target_yaw[dir];
                if (t - last_hop >= 110) {
                    last_hop = t;
                    float step = 2.0f;
                    if (dir == 0) hz -= step;
                    else if (dir == 1) hx += step;
                    else if (dir == 2) hz += step;
                    else hx -= step;
                    hero_step ^= 1;
                }
                hx = clampf(hx, -WORLD + 12.0f, WORLD - 12.0f);
                hz = clampf(hz, -WORLD + 12.0f, WORLD - 12.0f);
                hy = terrain_h(hx, hz);
                if (hy < 0.3f) hy = 0.3f;
            } else { hero_step = 0; hy = terrain_h(hx, hz); if (hy < 0.3f) hy = 0.3f; }
        }
        if (state == S_QUESTION && time_left_ms() <= 0) on_timeout();

        render_scene(t);
        ui_clear(0, 0, 0, 0);
        draw_overlay();
        ui_flush();
        eglSwapBuffers(dpy, surf);
    }
    free(ui_buf);
    FT_Done_Face(face); FT_Done_FreeType(ft);
    eglDestroyContext(dpy, ctx); eglDestroySurface(dpy, surf); eglTerminate(dpy);
    return 0;
}
