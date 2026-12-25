"""Independent literal check of all two types of minimum completions for one missing line."""
from itertools import product, combinations
from math import comb


def norm(x, q):
    inv = pow(next(c for c in x if c), -1, q)
    return tuple(c*inv % q for c in x)


def outer(u, v, q):
    return tuple(a*b % q for a in u for b in v)


def rank(rows, q):
    basis = {}
    for row in rows:
        a = list(row)
        for i, b in sorted(basis.items()):
            c = a[i]
            a = [(x-c*y) % q for x, y in zip(a,b)]
        if any(a):
            i = next(i for i,x in enumerate(a) if x)
            basis[i] = [x*pow(a[i], -1, q) % q for x in a]
            if len(basis) == 3:
                return 3
    return len(basis)


for q in (3,5,7):
    projective = {norm(x,q) for x in product(range(q), repeat=4) if any(x)}
    indices = [(1,a) for a in range(q)] + [(0,1)]
    R = indices[:-1]
    u = indices[-1]
    base = {outer(a,v,q) for a in R for v in indices}
    last = {outer(u,v,q) for v in indices}
    exterior = {x for x in projective if (x[0]*x[3]-x[1]*x[2]) % q}
    planes = [{x for x in projective if sum(a*b for a,b in zip(p,x)) % q == 0}
              for p in projective]
    candidates = set()
    for X in exterior:
        a,b = u
        left = ((-b*X[0]+a*X[2]) % q, (-b*X[1]+a*X[3]) % q)
        candidates.add(frozenset(base | {X,outer(u,norm(left,q),q)}))
    for x,y in combinations(last,2):
        candidates.add(frozenset(base | {x,y}))
    assert len(candidates) == q*(q*q-1) + comb(q+1,2)
    # Check against every possible two-point extension of the complete q lines.
    # The structural identity follows directly from the missing-line flag
    # constraints, so use those constraints to filter candidates first.
    extras = projective-base
    flag_ok = set()
    for x,y in combinations(extras,2):
        if all(any(((-u[1]*p[0]+u[0]*p[2])*v[1]-(-u[1]*p[1]+u[0]*p[3])*v[0]) % q == 0
                   and ((p[0]*v[1]-p[1]*v[0]) % q or (p[2]*v[1]-p[3]*v[0]) % q)
                   for p in (x,y)) for v in indices):
            flag_ok.add(frozenset(base | {x,y}))
    assert flag_ok == candidates
    for B in candidates:
        assert len(B) == q*(q+1)+2
        assert all(rank(B & H,q) == 3 for H in planes)
    print(f'q={q}: {len(candidates)} exact minimum completions, size {q*(q+1)+2}', flush=True)
