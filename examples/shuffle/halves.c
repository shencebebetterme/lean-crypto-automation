// Build this translation unit separately from the caller in the differential test.
typedef unsigned char Bytes16 __attribute__((vector_size(16)));

Bytes16 exchange(Bytes16 x) {
#ifdef WRONG
    return __builtin_shufflevector(x, x, 8,9,10,11,12,13,14,15, 1,1,2,3,4,5,6,7);
#else
    return __builtin_shufflevector(x, x, 8,9,10,11,12,13,14,15, 0,1,2,3,4,5,6,7);
#endif
}
