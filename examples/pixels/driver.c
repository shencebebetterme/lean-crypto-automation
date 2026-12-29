// Each request contains the four source planes and independently packed rows.
#include <stdio.h>

typedef unsigned char V __attribute__((vector_size(16)));
extern void pack(V, V, V, V, V *, V *, V *, V *);
extern void unpack(V, V, V, V, V *, V *, V *, V *);

int main(void) {
    V src[4], rows[4], packed[4], decoded[4], restored[4];
    for (;;) {
        size_t n = fread(src, 1, sizeof src, stdin);
        if (!n && feof(stdin)) return ferror(stdin) || fflush(stdout);
        if (n != sizeof src || fread(rows, sizeof rows, 1, stdin) != 1) return 1;
        pack(src[0], src[1], src[2], src[3],
             &packed[0], &packed[1], &packed[2], &packed[3]);
        unpack(rows[0], rows[1], rows[2], rows[3],
               &decoded[0], &decoded[1], &decoded[2], &decoded[3]);
        unpack(packed[0], packed[1], packed[2], packed[3],
               &restored[0], &restored[1], &restored[2], &restored[3]);
        if (fwrite(packed, sizeof packed, 1, stdout) != 1 ||
            fwrite(decoded, sizeof decoded, 1, stdout) != 1 ||
            fwrite(restored, sizeof restored, 1, stdout) != 1) return 1;
    }
}
