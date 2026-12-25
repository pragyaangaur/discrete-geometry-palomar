"""Check the seed and its spread lifts using literal binary arithmetic."""
from itertools import product

COLUMNS = [(1, 2, 12, 6), (5, 11, 27, 45), (7, 8, 19, 32),
           (16, 33, 34, 48), (21, 42, 43, 61), (24, 44, 47, 53),
           (28, 37, 39, 58)]


def rank_one(a):
    x, y, z, w = [(a >> j) & 1 for j in range(4)]
    return a != 0 and x*w == y*z


def image(a, columns):
    out = 0
    for j, column in enumerate(columns):
        if a >> j & 1:
            out ^= column
    return out


def multiply(a, b):
    # The irreducible polynomial X^6+X+1.
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 64:
            a ^= 67
    return out


def check(m):
    mult = [[multiply(a, b) for b in range(64)] for a in range(64)]
    assert all(len(set(mult[a])) == 64 for a in range(1, 64))
    blocks = [{image(a, cols) for a in range(16) if rank_one(a)}
              for cols in COLUMNS]
    assert all(len({image(a, cols) for a in range(16)}) == 16
               for cols in COLUMNS)
    assert len(set.union(*blocks)) == 63
    assert blocks[1] & {image(a, COLUMNS[2]) for a in range(16)} == {27}
    seen = set()
    count = 0
    for pivot in range(m):
        for tail in product(range(64), repeat=m-pivot-1):
            representative = (0,)*pivot + (1,) + tail
            for block in blocks:
                lifted = {tuple(mult[a][z] for z in representative) for a in block}
                assert len(lifted) == 9 and not (lifted & seen)
                seen.update(lifted)
                count += 1
    assert len(seen) == 64**m-1
    assert count == (64**m-1)//9
    print(f"m={m}: {count} blocks, {len(seen)} distinct nonzero syndromes")


if __name__ == "__main__":
    for m in (1, 2, 3):
        check(m)
