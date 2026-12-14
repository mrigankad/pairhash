/* Checks pairhash.h against tests/vectors.txt: cc -O2 c/test.c -o test && ./test tests/vectors.txt */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#include "pairhash.h"

/* Decimal digits of up to 128 bits */
static pairhash_u128 parse(const char *s) {
    pairhash_u128 r = {0, 0};
    for (; *s >= '0' && *s <= '9'; s++) {
        uint64_t hi = r.hi;
        r = pairhash__mul(r.lo, 10);
        r.hi += hi * 10;
        r = pairhash__add64(r, (uint64_t)(*s - '0'));
    }
    return r;
}

int main(int argc, char **argv) {
    static pairhash_table table;
    static uint8_t zeros[5000];
    uint8_t *data = (uint8_t *)malloc(8000);
    uint64_t state = 99;
    char line[4096];
    int i, j, lines = 0, bad = 0;
    FILE *f = fopen(argc > 1 ? argv[1] : "tests/vectors.txt", "r");
    if (!f || !data) return perror("vectors"), 2;
    for (i = 0; i < 1000; i++) {
        uint64_t x = pairhash__splitmix(&state);
        for (j = 0; j < 8; j++) data[i * 8 + j] = (uint8_t)(x >> (8 * j));
    }
    pairhash_table_fixed(&table);
    while (fgets(line, sizeof line, f)) {
        pairhash_keys keys;
        pairhash_state s;
        uint64_t want = 0;
        char *part, *next;
        if (line[0] == '#') continue;
        pairhash_keys_from_seed(&keys, parse(strtok(line, " \r\n")).lo);
        pairhash_start(&s, &table, &keys);
        for (part = strtok(NULL, " \r\n"); part; part = next) {
            const char *star = strchr(part, '*');
            pairhash_u128 x = parse(part + 1);
            uint64_t times = star ? parse(star + 1).lo : 1;
            next = strtok(NULL, " \r\n");
            if (!next) {
                want = strtoull(part, NULL, 16);
                break;
            }
            while (times--) switch (part[0]) {
                case 'u': pairhash_write_int(&s, x.lo); break;
                case 'w': pairhash_write_u128(&s, x.lo, x.hi); break;
                case 'b': pairhash_write(&s, data, (size_t)x.lo); break;
                case 'z': pairhash_write(&s, zeros, (size_t)x.lo); break;
                default: return fprintf(stderr, "what is %s?\n", part), 2;
            }
        }
        lines++;
        if (pairhash_finish(&s) != want) {
            bad++;
            printf("line %d: got %016" PRIx64 ", want %016" PRIx64 "\n", lines, pairhash_finish(&s), want);
        }
    }
    printf("%d of %d hashes match\n", lines - bad, lines);
    fclose(f);
    free(data);
    return bad || lines < 161;
}
