"""Independent exact verification of supports, ranks and integer weight-profile bounds."""
from math import comb

WORDS = {
    3: [6, 7],
    4: [3, 14, 15],
    5: [7, 24, 26, 29, 31],
    6: [10, 13, 23, 39, 56, 59, 62, 63],
    7: [6, 47, 49, 53, 59, 75, 87, 92, 103, 104, 114, 125, 126, 127],
    8: [31, 41, 46, 66, 79, 101, 111, 115, 124, 143, 147, 148, 189, 190, 216, 221, 222, 227, 236, 240, 247, 251, 255],
    9: [55, 57, 75, 103, 115, 126, 133, 136, 155, 166, 175, 212, 221, 246, 247, 248, 269, 274, 302, 315, 348, 352, 374, 379, 383, 396, 415, 423, 433, 445, 451, 463, 469, 474, 489, 493, 506, 507, 510, 511],
}
for n, words in WORDS.items():
    assert len(set(words)) == len(words)
    supports = [{i for i in range(n) if (c >> i) & 1} for c in words]
    for t in range(1 << n):
        target = {i for i in range(n) if (t >> i) & 1}
        assert any(target <= c and len(c - target) <= 2 for c in supports)
    print(f"Length {n}: {len(words)} words cover all {1 << n} targets")


def admissible_profiles(n, budget, bounds):
    constraints = [([comb(i, r) if r <= i <= r + 2 else 0 for i in range(n + 1)], comb(n, r))
                   for r in range(n + 1)]
    for j, d in bounds.items():
        constraints.append(([comb(i, j) if i >= j else 0 for i in range(n + 1)], comb(n, j) * d))
    maxima = [[max(coefs[:i + 1]) for i in range(n + 1)] for coefs, _ in constraints]
    profile = [0] * n + [1]
    results = []

    def dfs(i, left, residual):
        if any(r > left * mx[i] for r, mx in zip(residual, maxima)):
            return
        for x in range(min(comb(n, i), left) + 1):
            profile[i] = x
            rest = [r - x * c[i] for r, (c, _) in zip(residual, constraints)]
            if i == 0:
                if max(rest) <= 0:
                    results.append(tuple(profile))
            else:
                dfs(i - 1, left - x, rest)

    dfs(n - 1, budget - 1, [rhs - c[n] for c, rhs in constraints])
    return results


unconditional = {3: 2, 4: 3, 5: 5, 6: 8, 7: 13, 8: 20, 9: 33}
for n, d in unconditional.items():
    bounds = {n - k: v for k, v in unconditional.items() if k < n}
    assert not admissible_profiles(n, d - 1, bounds)
    print(f"Length {n}: weight-profile lower bound {d}")

assert not admissible_profiles(8, 21, {1: 14, 2: 8, 3: 5, 4: 3, 5: 2})
assert not admissible_profiles(9, 34, {1: 22, 2: 14, 3: 8, 4: 5, 5: 3, 6: 2})
assert not admissible_profiles(9, 35, {1: 23, 2: 14, 3: 8, 4: 5, 5: 3})
print("Conditional profile exclusions independently verified.")
