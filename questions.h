#ifndef QUESTIONS_H
#define QUESTIONS_H

typedef struct { const char *q; const char *a; } QPair;
typedef struct { const char *zh; const char *en; const char *eg; } QDis;
extern const QPair PHRASES[];
#define N_PHRASES 302
extern const QPair ANTONYMS[];
#define N_ANTONYMS 160
extern const QDis CONTRASTS[];
#define N_CONTRASTS 260
#endif
