"""Independent polynomial arithmetic check of the construction at q=2 and q=3."""
from itertools import product


def digits(value, q, length):
    result = []
    for _ in range(length):
        result.append(value % q)
        value //= q
    return result


def encode(coeffs, q):
    return sum(c * q**i for i, c in enumerate(coeffs))


def irreducible(q, modulus):
    for degree in (1, 2):
        for coefficients in product(range(q), repeat=degree):
            divisor = list(coefficients) + [1]
            remainder = modulus[:]
            for i in range(5, degree-1, -1):
                factor = remainder[i]
                for j, c in enumerate(divisor):
                    remainder[i-degree+j] = (remainder[i-degree+j]-factor*c) % q
            if not any(remainder):
                return False
    return True


def verify(q):
    size = q**5
    modulus = next(digits(n, q, 5)+[1] for n in range(1, size)
                   if irreducible(q, digits(n, q, 5)+[1]))
    coords = [digits(n, q, 5) for n in range(size)]

    def add(a, b):
        return encode([(x+y) % q for x, y in zip(coords[a], coords[b])], q)

    def mul(a, b):
        coefficients = [0]*9
        for i, x in enumerate(coords[a]):
            for j, y in enumerate(coords[b]):
                coefficients[i+j] = (coefficients[i+j]+x*y) % q
        for i in range(8, 4, -1):
            factor = coefficients[i]
            for j in range(6):
                coefficients[i-5+j] = (coefficients[i-5+j]-factor*modulus[j]) % q
        return encode(coefficients[:5], q)

    w = range(q*q)
    covered = set()
    subspaces = set()
    for z in range(size):
        zw = [mul(z, y) for y in w]
        space = frozenset(add(x, y) for x in w for y in zw)
        if len(space) == q**4:
            subspaces.add(space)
        covered.update(product(space, repeat=2))
    assert len(covered) == size*size
    assert q*q < size  # (a,0,1) with a outside W is not rank-one saturated.
    print(f"q={q}, modulus={modulus}, normalized pairs={len(covered)}, "
          f"four-dimensional spaces={len(subspaces)}")


if __name__ == "__main__":
    for q in (2, 3):
        verify(q)
