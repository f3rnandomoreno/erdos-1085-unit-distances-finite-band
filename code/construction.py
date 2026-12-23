"""Exact checks of the extremal sets.  Integers and the field Q(sqrt 5) only; no floating point.

  python3 construction.py            lower bound for 3 <= d <= 25, the example, the table, comparison with
                                     Swanepoel's formula, and the two sets outside the range of the theorem
  python3 construction.py --controls inputs that must be rejected
"""
import sys
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def vectors(d, n):
    """n vectors of length 5 in Z^d: 4, 5 or 6 in each of [d/2] orthogonal planes, and +-e in the odd direction."""
    planes, extra = d // 2, n - 2 * d
    if not 0 <= extra <= 2 * planes:
        raise ValueError("n out of range")
    base = [(5, 0), (-5, 0), (0, 5), (0, -5), (3, 4), (-4, 3)]
    out = []
    for i in range(planes):
        size = 4 + extra // planes + (1 if i < extra % planes else 0)
        for a, b in base[:size]:
            v = [0] * d
            v[2 * i], v[2 * i + 1] = a, b
            out.append(tuple(v))
    if d % 2:
        for s in (5, -5):
            out.append((0,) * (d - 1) + (s,))
    return out


def count(vs):
    """Number of pairs that are not orthogonal.  Points v/(5 sqrt 2) are at distance 1 iff the vectors are orthogonal."""
    if len(set(vs)) != len(vs):
        raise ValueError("repeated vector")
    if any(dot(v, v) != 25 for v in vs):
        raise ValueError("wrong length")
    e = 0
    for v, w in combinations(vs, 2):
        dist2 = Q(sum((x - y) ** 2 for x, y in zip(v, w)), 50)
        assert (dist2 == 1) == (dot(v, w) == 0)
        e += dist2 != 1
    return e


class S5:
    """a + b sqrt 5 with a, b rational."""
    def __init__(s, a, b=0): s.a, s.b = Q(a), Q(b)
    def __add__(s, o): return S5(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return S5(s.a - o.a, s.b - o.b)
    def __mul__(s, o): return S5(s.a * o.a + 5 * s.b * o.b, s.a * o.b + s.b * o.a)
    def __eq__(s, o): return s.a == o.a and s.b == o.b


ONE, TWO, ZERO = S5(1), S5(2), S5(0)
R2, H2 = S5(Q(1, 2), Q(1, 10)), S5(Q(1, 2), Q(-1, 10))      # (5+sqrt5)/10 and (5-sqrt5)/10
COS = [ONE, S5(Q(-1, 4), Q(1, 4)), S5(Q(-1, 4), Q(-1, 4))]   # cos(72 k degrees), k = 0, 1, 2


def pentagon(r2):
    """Squared distances in a regular pentagon with squared circumradius r2: 2 r2 (1 - cos(72 k))."""
    k = lambda i, j: min((i - j) % 5, (j - i) % 5)
    return [[TWO * r2 * (ONE - COS[k(i, j)]) for j in range(5)] for i in range(5)]


def nonunit(D):
    return sum(not D[i][j] == ONE for i, j in combinations(range(len(D)), 2))


def bipyramid():
    """Unit pentagon in a plane and the two points at height +-h, with R^2 + h^2 = 1.  7 points of R^3."""
    D = [row + [R2 + H2] * 2 for row in pentagon(R2)]
    D += [[R2 + H2] * 5 + [ZERO, S5(4) * H2], [R2 + H2] * 5 + [S5(4) * H2, ZERO]]
    return D


def two_pentagons():
    """Pentagons with unit side and with unit diagonal in orthogonal planes, same centre.  10 points of R^4."""
    A, B = pentagon(R2), pentagon(H2)
    return [A[i] + [R2 + H2] * 5 for i in range(5)] + [[R2 + H2] * 5 + B[i] for i in range(5)]


def main():
    total = 0
    for d in range(3, 26):
        for n in range(2 * d, 2 * d + 2 * (d // 2) + 1):
            assert count(vectors(d, n)) == 4 * n - 7 * d
            total += 1
    print("lower bound: exactly 4n-7d pairs at distance other than 1 in", total, "cases, 3 <= d <= 25, 2d <= n <= 2d+2[d/2]")
    V = vectors(5, 11)
    print("example d=5, n=11:", count(V), "pairs at distance other than 1,", comb(11, 2) - count(V), "unit distances")
    print("values C(n,2)-4n+7d for 2d <= n <= (5d-3)/2:")
    for d in range(3, 13):
        print("  d=%-2d" % d, " ".join("f(%d)=%d" % (n, comb(n, 2) - 4 * n + 7 * d) for n in range(2 * d, (5 * d - 3) // 2 + 1)))
    c = 0
    for p in range(3, 201):
        for n in range(4 * p, 6 * p + 1):
            q, s = divmod(n, p)
            turan = comb(n, 2) - s * comb(q + 1, 2) - (p - s) * comb(q, 2)
            r = n % (4 * p)
            sw = turan + n - (r if r <= p - 1 else p if r <= 3 * p - 1 else 4 * p - r)
            assert sw == comb(n, 2) - 4 * n + 14 * p
            c += 1
    print("Swanepoel's formula (even d >= 6, n large) equals C(n,2)-4n+7d in", c, "cases, d = 6..400 even, 2d <= n <= 3d")
    for name, D, d in (("pentagonal bipyramid", bipyramid(), 3), ("two pentagons", two_pentagons(), 4)):
        n = len(D)
        e = nonunit(D)
        assert e < 4 * n - 7 * d and 2 * n > 5 * d - 3
        print("outside the range: %s, d=%d, n=%d: %d < %d = 4n-7d, so %d unit distances" % (name, d, n, e, 4 * n - 7 * d, comb(n, 2) - e))
    print("OK")


def controls():
    def rejected(name, f):
        try:
            ok = not f()
        except ValueError as err:
            ok, name = True, name + " (" + str(err) + ")"
        print("rejected:" if ok else "NOT REJECTED:", name)
        return ok
    V = vectors(6, 13)
    good = [
        rejected("a repeated vector", lambda: count(V[:-1] + [V[0]]) == 4 * 13 - 42),
        rejected("a vector of another length", lambda: count(V[:-1] + [(3, 0, 0, 0, 0, 0)]) == 4 * 13 - 42),
        rejected("a 13th vector outside the planes", lambda: count(vectors(6, 12) + [(1, 2, 2, 4, 0, 0)]) == 4 * 13 - 42),
        rejected("the count 4n-7d+1", lambda: count(V) == 4 * 13 - 42 + 1),
        rejected("seven vectors in a plane", lambda: count(vectors(2, 6) + [(4, -3)]) == 4 * 7 - 14),
        rejected("n = 3d+1", lambda: count(vectors(6, 19)) == 4 * 19 - 42),
    ]
    print("OK" if all(good) else "FAILED")
    return all(good)


if __name__ == "__main__":
    if "--controls" in sys.argv:
        sys.exit(0 if controls() else 1)
    main()
