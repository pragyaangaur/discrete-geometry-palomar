"""Independent verification of the profile tables and the two sharp witnesses."""
from itertools import product
from collections import defaultdict

P = 13
W26 = [1,3,13,14,15,20,27,29,31,37,41,43,52,55,69,79,83,85,86,107,
       111,113,124,125,134,141]
W39 = [0,3,10,13,15,23,26,29,38,41,42,51,52,55,57,67,70,74,80,85,89,
       93,97,102,108,112,115,117,125,127,131,140,141,143,144,153,156,159,167]


def values(a, b, c, d, e):
    return [(a+b*t+c*t*t+d*t**3+e*t**4) % P for t in range(P)]


def profiles():
    for a,b,c in product(range(P), repeat=3):
        if b or c:
            assert sum(values(a,b,c,0,0)) > 39
    cubic = []
    for a,b,d in product(range(P), repeat=3):
        if d == 0:
            continue
        v = values(a,b,0,d,0)
        if sum(v) <= 39:
            assert sum(v) == 39 and sum(t*t for t in v) == 195
            assert b == 0 and a in (3,9)
            cubic.append((a,b,d))
    quartic = []
    for a,b,c,e in product(range(P), repeat=4):
        if e == 0:
            continue
        v = values(a,b,c,0,e)
        if sum(v) <= 26:
            assert sum(v) == 26 and sum(t*t for t in v) == 104
            quartic.append((a,b,c,e))
    print(f"centered cubic profiles at size 39: {len(cubic)}")
    print(f"centered quartic profiles at size 26: {len(quartic)}")


def check(S, n, expected):
    S = set(S)
    assert len(S) == 13*n
    directions = []
    for d in range(14):  # 13 denotes the vertical direction.
        counts = [0]*13
        for z in S:
            x,y = divmod(z,13)
            b = x if d == 13 else (y-d*x)%13
            counts[b] += 1
        assert any(0 < x < 13 for x in counts)
        if counts != [n]*13:
            directions.append(d)
    assert len(directions) == expected
    print(f"size {len(S)}: {expected} special directions {directions}")


if __name__ == "__main__":
    profiles()
    check(W26,2,7)
    check(W39,3,6)
