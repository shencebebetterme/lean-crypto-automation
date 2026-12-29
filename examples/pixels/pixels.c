// A 4x4 tile. The four output pointers must designate distinct, aligned vectors.
typedef unsigned char V __attribute__((vector_size(16)));

#define SHUF __builtin_shufflevector
#define ZIP1L(a,b) SHUF(a,b,0,16,1,17,2,18,3,19,4,20,5,21,6,22,7,23)
#define ZIP1H(a,b) SHUF(a,b,8,24,9,25,10,26,11,27,12,28,13,29,14,30,15,31)
#define ZIP2L(a,b) SHUF(a,b,0,1,16,17,2,3,18,19,4,5,20,21,6,7,22,23)
#define ZIP2H(a,b) SHUF(a,b,8,9,24,25,10,11,26,27,12,13,28,29,14,15,30,31)

#define EVENS(a,b) SHUF(a,b,0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30)
#define ODDS(a,b)  SHUF(a,b,1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31)

// Use the same wiring on both sides. SWAPPED reproduces a producer and
// consumer that agree with each other but disagree with top-down RGBA.
#if defined(BOTTOM_UP)
#define ROWS(a,b,c,d) d,c,b,a
#elif defined(SWAPPED)
#define ROWS(a,b,c,d) a,c,b,d
#else
#define ROWS(a,b,c,d) a,b,c,d
#endif

void pack(V r, V g, V b, V a, ROWS(V *row0, V *row1, V *row2, V *row3)) {
    V rg0 = ZIP1L(r,g), rg1 = ZIP1H(r,g);
    V ba0 = ZIP1L(b,a), ba1 = ZIP1H(b,a);
    *row0 = ZIP2L(rg0,ba0);
    *row1 = ZIP2H(rg0,ba0);
    *row2 = ZIP2L(rg1,ba1);
    *row3 = ZIP2H(rg1,ba1);
}

void unpack(ROWS(V row0, V row1, V row2, V row3), V *r, V *g, V *b, V *a) {
    V rb0 = EVENS(row0,row1), rb1 = EVENS(row2,row3);
    V ga0 = ODDS(row0,row1), ga1 = ODDS(row2,row3);
    *r = EVENS(rb0,rb1);
    *g = EVENS(ga0,ga1);
    *b = ODDS(rb0,rb1);
    *a = ODDS(ga0,ga1);
}
