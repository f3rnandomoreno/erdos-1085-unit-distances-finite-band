"""Independent supplementary checks; standard library and integer arithmetic.
Run with python3 code/independent_check.py. This is not a formal proof.
"""
from itertools import combinations


def scalar(a, b):
    return sum(x * y for x, y in zip(a, b))


def configuration(d, n):
    """Five times the unit vectors; fill extra directions sequentially."""
    assert 2 * d <= n <= 2 * d + 2 * (d // 2)
    vectors = []
    for i in range(d):
        for sign in (-1, 1):
            v = [0] * d
            v[i] = 5 * sign
            vectors.append(tuple(v))
    extra = n - 2 * d
    for i in range(d // 2):
        for a, b in ((3, 4), (-4, 3)):
            if not extra:
                return vectors
            v = [0] * d
            v[2 * i], v[2 * i + 1] = a, b
            vectors.append(tuple(v))
            extra -= 1
    assert extra == 0
    return vectors


def exceptional(vectors):
    assert len(set(vectors)) == len(vectors), "repeated vector"
    assert all(scalar(v, v) == 25 for v in vectors), "wrong norm"
    total = 0
    for a, b in combinations(vectors, 2):
        squared = sum((x - y) ** 2 for x, y in zip(a, b))
        assert (squared == 50) == (scalar(a, b) == 0)
        total += squared != 50
    return total


def cover_checks():
    total = 0
    for n in range(1, 7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            adj, edges = [0] * n, 0
            for k, (i, j) in enumerate(pairs):
                if mask >> k & 1:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
                    edges += 1
            seen = 1
            while True:
                expanded = seen
                for i in range(n):
                    if seen >> i & 1:
                        expanded |= adj[i]
                if expanded == seen:
                    break
                seen = expanded
            if seen != (1 << n) - 1:
                continue
            alpha = 0
            for subset in range(1 << n):
                size = bin(subset).count("1")
                if size > alpha and all(
                    not (subset >> i & 1 and adj[i] & subset)
                    for i in range(n)
                ):
                    alpha = size
            assert n - alpha <= (edges + 1) // 2
            total += 1
    return total


def main():
    constructions = 0
    for d in range(51):
        for n in range(2 * d, 2 * d + 2 * (d // 2) + 1):
            v = configuration(d, n)
            assert len(v) == n
            assert exceptional(v) == 4 * n - 7 * d
            constructions += 1
    print("Independent exact constructions:", constructions)
    for d, n, value in ((7, 16, 105), (8, 18, 137), (9, 21, 189),
                        (10, 23, 231), (11, 26, 298)):
        assert n * (n - 1) // 2 - exceptional(configuration(d, n)) == value
        assert 2 * d <= n <= (5 * d - 3) // 2
        gap = (2 * n - 2 * d - 3) - (4 * n - 7 * d)
        assert gap == 5 * d - 2 * n - 3 >= 0
    print("Five endpoint values and kernel-case gaps: OK")
    for altered in ([(5,)] * 3, [(3,)]):
        try:
            exceptional(altered)
        except AssertionError:
            continue
        raise AssertionError("hypothesis control was not detected")
    assert 3 < 4 * 3 - 7  # repeated unit vectors violate the lemma
    assert 0 < 4 * 2 - 7  # two zero vectors violate the lemma
    print("Hypothesis controls: OK")
    graphs = cover_checks()
    assert graphs == 27476
    print("Connected labelled graphs n<=6:", graphs, "cover bound: OK")
    print("OK")


if __name__ == "__main__":
    main()
