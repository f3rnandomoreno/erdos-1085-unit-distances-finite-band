"""Tests of Lemma 2 (orthogonal pairs), Lemma 3 (components) and of the two cases of the proof of Theorem 1.
Exact arithmetic only.  These are tests on examples; the proof does not use them.

  python3 lemmas.py            the tests
  python3 lemmas.py --controls statements that must fail: each hypothesis is needed
"""
import sys
from fractions import Fraction as Q
from itertools import combinations, product


class Rng:
    """Small linear congruential generator, so that the output does not depend on the Python version."""
    def __init__(s, seed): s.x = seed
    def below(s, n):
        s.x = (s.x * 6364136223846793005 + 1442695040888963407) % 2 ** 64
        return (s.x >> 33) % n


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


# ---------- Lemma 2: e >= 4n - 7r for distinct unit vectors (directions) of R^r ----------
def masks(pool):
    return [sum(1 << j for j, w in enumerate(pool) if j != i and dot(v, w) != 0) for i, v in enumerate(pool)]


def exhaustive(pool, r):
    """Minimum of e - 4n + 7r over ALL subsets of the pool.  Deleting a vector with at least 4 non-orthogonal
    partners does not increase e - 4n, so it is enough to visit subsets in which every vector has at most 3."""
    N, m, best, visited = masks(pool), len(pool), [7 * r], [0]

    def rec(start, S, full, e, n):
        # full: vectors that already have 3 partners in S
        visited[0] += 1
        best[0] = min(best[0], e - 4 * n + 7 * r)
        for i in range(start, m):
            nb = N[i] & S
            k = bin(nb).count("1")
            if k > 3 or nb & full:
                continue
            f, x = full | (1 << i if k == 3 else 0), nb
            while x:
                j = (x & -x).bit_length() - 1
                x &= x - 1
                if bin(N[j] & S).count("1") == 2:
                    f |= 1 << j
            rec(i + 1, S | 1 << i, f, e + k, n + 1)
    rec(0, 0, 0, 0, 0)
    return best[0], visited[0]


def descent(pool, r, rng, starts, steps):
    """Random local search for a small value of e - 4n + 7r in a larger pool."""
    N, m, best = masks(pool), len(pool), 7 * r
    for _ in range(starts):
        S = e = n = 0
        for t in range(steps):
            i = rng.below(m)
            k = bin(N[i] & S).count("1")
            inside = S >> i & 1
            delta = 4 - k if inside else k - 4
            if delta <= 0 or rng.below(1000) < max(0, 300 - 600 * t // steps) // (4 ** (delta - 1)):
                S ^= 1 << i
                e, n = (e - k, n - 1) if inside else (e + k, n + 1)
                best = min(best, e - 4 * n + 7 * r)
    return best


# ---------- point sets, the form M, kernels ----------
def kernel(M):
    n, A, piv = len(M), [list(map(Q, row)) for row in M], []
    for c in range(n):
        p = next((i for i in range(len(piv), n) if A[i][c] != 0), None)
        if p is None:
            continue
        r = len(piv)
        A[r], A[p] = A[p], A[r]
        q = A[r][c]
        A[r] = [x / q for x in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c)
    out = []
    for c in range(n):
        if c not in piv:
            v = [Q(0)] * n
            v[c] = Q(1)
            for i, pc in enumerate(piv):
                v[pc] = -A[i][c]
            out.append(v)
    return out


def analyse(P, U):
    """P: integer points, unit distance^2 = U.  Returns e, list of (n_C, e_C, k_C, kernel inside 1-perp)."""
    n = len(P)
    D = [[sum((x - y) ** 2 for x, y in zip(p, q)) for q in P] for p in P]
    adj = [[j for j in range(n) if j != i and D[i][j] != U] for i in range(n)]
    seen, comps = set(), []
    for s in range(n):
        if s in seen:
            continue
        C, st = [], [s]
        seen.add(s)
        while st:
            x = st.pop()
            C.append(x)
            for y in adj[x]:
                if y not in seen:
                    seen.add(y); st.append(y)
        K = kernel([[Q(1) if a == b else 1 - Q(D[a][b], U) for b in C] for a in C])
        comps.append((len(C), sum(len(adj[x]) for x in C) // 2, len(K), all(sum(v) == 0 for v in K)))
    return sum(map(len, adj)) // 2, comps


def point_sets(rng, trials):
    for _ in range(trials):
        d, U = 2 + rng.below(4), (1, 2, 2, 4, 5)[rng.below(5)]
        box = (-1, 0, 1, 2) if d < 5 else (-1, 0, 1)
        n, P = 4 + rng.below(9), []
        pt = lambda: tuple(box[rng.below(len(box))] for _ in range(d))
        while len(P) < n:
            p = pt()
            if p not in P:
                P.append(p)
        unit = lambda p, i: sum(sum((x - y) ** 2 for x, y in zip(p, w)) == U for k, w in enumerate(P) if k != i)
        for _ in range(120):          # raise the number of unit distances
            i, p = rng.below(n), pt()
            if p not in P and unit(p, i) >= unit(P[i], i):
                P[i] = p
        yield d, U, P


def main():
    ok = True
    extra = [(1, 2), (2, -1), (2, 1), (1, -2), (1, 3), (3, -1), (3, 1), (1, -3)]
    pools = {2: [v for v in product((-1, 0, 1), repeat=2) if any(v)] + extra + [(-a, -b) for a, b in extra],
             3: [v for v in product((-1, 0, 1), repeat=3) if any(v)]}
    for r, pool in pools.items():
        b, vis = exhaustive(pool, r)
        ok &= b >= 0
        print("Lemma 2, r=%d: minimum of e-4n+7r over all subsets of %d directions: %d (exhaustive, %d sets visited)" % (r, len(pool), b, vis))
    rng = Rng(1085)
    for r in (4, 5, 6):
        pool = [v for v in product((-1, 0, 1), repeat=r) if any(v)]
        b = descent(pool, r, rng, 60 if r < 6 else 40, 2500)
        ok &= b >= 0
        print("Lemma 2, r=%d: smallest e-4n+7r found by local search among %d directions: %d (not exhaustive)" % (r, len(pool), b))
    sets = comps = inside = rigid = nonrigid = 0
    slack = None
    for d, U, P in point_sets(rng, 2500):
        e, cs = analyse(P, U)
        n = len(P)
        sets += 1
        for nc, ec, k, perp in cs:
            if nc >= 3:
                comps += 1
                if perp:
                    inside += 1
                    ok &= 2 * k <= ec - 1
        if all(c[3] for c in cs):
            nonrigid += 1
            ok &= n - 1 - d <= sum(c[2] for c in cs) + 1
            if sum(c[2] for c in cs):
                ok &= e >= 2 * n - 2 * d - 3
        else:
            rigid += 1
            s = e - 4 * n + 7 * d
            ok &= s >= 0
            slack = s if slack is None else min(slack, s)
    print("point sets: %d; components with >= 3 points: %d, of which %d have kernel inside 1-perp and satisfy 2k <= e-1" % (sets, comps, inside))
    print("rigid sets: %d, smallest e-4n+7d = %s; non-rigid sets: %d, all with n-1-d <= sum k + 1" % (rigid, slack, nonrigid))
    print("OK" if ok else "FAILED")
    return ok


def controls():
    good = []

    def fails(name, cond):
        good.append(cond)
        print("fails, as it must:" if cond else "UNEXPECTED:", name)
    # repeated vectors: three copies of a basis of R^3
    n, e = 9, 9
    fails("Lemma 2 for repeated vectors (3 copies of a basis of R^3: e=%d < %d)" % (e, 4 * n - 21), e < 4 * n - 21)
    # a better constant is impossible
    b, _ = exhaustive([v for v in product((-1, 0, 1), repeat=2) if any(v)], 2)
    fails("Lemma 2 with 4n-7r+1", b < 1)
    # Lemma 3 without the hypothesis on the kernel: e1, e2 and a unit vector (3/5, 4/5) between them;
    # M = [[1,0,a],[0,1,b],[a,b,1]] with a=3/5, b=4/5
    K = kernel([[1, 0, Q(3, 5)], [0, 1, Q(4, 5)], [Q(3, 5), Q(4, 5), 1]])
    fails("Lemma 3 when the kernel is not inside 1-perp (path with 2 edges, k=%d)" % len(K), len(K) == 1 and sum(K[0]) != 0 and 2 * len(K) > 2 - 1)
    # e >= 4n-7d for all n: two pentagons, d=4, n=10 (see construction.py)
    fails("e >= 4n-7d without a bound on n (d=4, n=10, e=10)", 10 < 40 - 28)
    # the checker must see a wrong unit distance
    e1, _ = analyse([(1, 0), (-1, 0), (0, 1), (0, -1)], 2)
    e2, _ = analyse([(1, 0), (-1, 0), (0, 1), (0, -1)], 4)
    fails("a square with the wrong unit (e=%d instead of %d)" % (e2, e1), (e1, e2) == (2, 4))
    print("OK" if all(good) else "FAILED")
    return all(good)


if __name__ == "__main__":
    sys.exit(0 if (controls() if "--controls" in sys.argv else main()) else 1)
