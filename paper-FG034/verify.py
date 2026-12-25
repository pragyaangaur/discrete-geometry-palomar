"""Independent literal projective plane checks for optimal regulus completions."""
from itertools import product


def norm(x, q):
    a = next(c for c in x if c)
    inv = pow(a, -1, q)
    return tuple(c * inv % q for c in x)


def outer(u, v, q):
    return tuple(a * b % q for a in u for b in v)


def rank(rows, q):
    basis = {}
    for row in rows:
        a = list(row)
        for i, b in sorted(basis.items()):
            c = a[i]
            a = [(x-c*y) % q for x, y in zip(a, b)]
        if any(a):
            i = next(i for i, x in enumerate(a) if x)
            inv = pow(a[i], -1, q)
            basis[i] = [x*inv % q for x in a]
            if len(basis) == 3:
                return 3
    return len(basis)


for q in (3, 5, 7):
    projective = sorted({norm(x, q) for x in product(range(q), repeat=4) if any(x)})
    indices = [(1, a) for a in range(q)] + [(0, 1)]
    exterior = [x for x in projective if (x[0]*x[3]-x[1]*x[2]) % q]
    assert len(exterior) == q*(q*q-1)
    # Precompute plane incidence; the same normalized coordinates enumerate plane normals.
    incidence = {p: {x for x in projective if sum(a*b for a,b in zip(p,x)) % q == 0}
                 for p in projective}
    for r in range(3, q+1):
        R = indices[:r]
        base = {outer(u, v, q) for u in R for v in indices}
        seen = set()
        for X in exterior:
            B = set(base) | {X}
            for u in indices[r:]:
                a, b = u
                left = ((-b*X[0]+a*X[2]) % q, (-b*X[1]+a*X[3]) % q)
                assert any(left)
                B.add(outer(u, norm(left, q), q))
            assert len(B) == r*q+q+2
            assert frozenset(B) not in seen
            seen.add(frozenset(B))
            for pts in incidence.values():
                assert rank(B & pts, q) == 3
        assert len(seen) == q*(q*q-1)
        print(f'q={q}, r={r}: {len(seen)} exterior-induced distinct cutting sets, size {r*q+q+2}', flush=True)
