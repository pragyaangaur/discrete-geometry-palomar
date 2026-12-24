"""Enumerate all binary affine flats and avoiders in dimensions 1 through 4."""
from collections import Counter


def affine_flats(n, k):
    spaces = {frozenset({0})}
    points = range(1 << n)
    for _ in range(k):
        spaces = {
            s | frozenset(x ^ v for x in s)
            for s in spaces
            for v in points
            if v not in s
        }
    return {
        sum(1 << (x ^ v) for x in s)
        for s in spaces
        for v in points
    }


def check(n, k):
    flats = affine_flats(n, k)
    r = 1 << (n - k)
    counts = Counter()
    for mask in range(1, 1 << (1 << n)):
        size = mask.bit_count()
        if size >= 4 * r:
            continue
        if all((mask & flat).bit_count() != 1 for flat in flats):
            counts[size] += 1
    expected = {4 * r - (1 << j) for j in range(n - k + 2)}
    assert set(counts) == expected, (n, k, counts, expected)
    return len(flats), dict(sorted(counts.items()))


for n in range(2, 5):
    for k in range(2, n + 1):
        flats, sizes = check(n, k)
        print(f"n={n}, k={k}: {flats} affine flats; sizes and counts {sizes}")
