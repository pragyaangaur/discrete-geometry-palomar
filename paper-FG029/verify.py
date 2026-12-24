"""Independent binary affine-spanning and hyperplane-avoidance checks."""
from itertools import combinations


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length() - 1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def spans(points, n):
    return rank(x | (1 << n) for x in points) == n + 1


def avoids(points, n):
    for a in range(1, 1 << n):
        ones = sum((a & x).bit_count() % 2 for x in points)
        if ones == 1 or len(points) - ones == 1:
            return False
    return True


def construction(n):
    frame = {0} | {1 << i for i in range(n)}
    all_ones = (1 << n) - 1
    if n % 2 == 0:
        return frame | {all_ones}
    return frame | {all_ones ^ 1, all_ones ^ 2}


for n in range(2, 5):
    minimum = n + 2 + n % 2
    for size in range(n + 1, minimum):
        assert not any(spans(points, n) and avoids(points, n)
                       for points in combinations(range(1 << n), size))
    assert any(spans(points, n) and avoids(points, n)
               for points in combinations(range(1 << n), minimum))
    print(f"Dimension {n}: exhaustive spanning minimum {minimum}")

for n in range(2, 13):
    points = construction(n)
    assert len(points) == n + 2 + n % 2
    assert spans(points, n) and avoids(points, n)
print("Explicit constructions verified through dimension 12.")
