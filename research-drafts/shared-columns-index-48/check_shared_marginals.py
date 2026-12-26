"""Check the finite arithmetic in the signed-marginal and cubic-slice arguments."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def dot(u, v):
    return (u & v).bit_count() % 2


def sign(u, v):
    return 1 - 2*dot(u, v)


def rank(vectors):
    pivots = {}
    for x in vectors:
        while x:
            b = x.bit_length()
            if b not in pivots:
                pivots[b] = x
                break
            x ^= pivots[b]
    return len(pivots)


def quadratic_profiles():
    # Essential coordinates only. A free tail averages to half the set size.
    N = lambda a, b: a ^ b ^ (a & b)
    forms = [
        (2, N, (3, 2, 3)),
        (3, lambda a, b, c: (a & b) ^ c, (4, 3, 3)),
        (4, lambda a, b, c, d: (a & b) ^ N(c, d), (10, 6, 10)),
        (4, lambda a, b, c, d: N(a, b) ^ N(c, d), (6, 4, 9)),
        (5, lambda a, b, c, d, e: (a & b) ^ (c & d) ^ e, (16, 10, 10)),
    ]
    for r, form, expected in forms:
        U = range(1 << r)
        X = [x for x in U if form(*[(x >> i) & 1 for i in range(r)])]
        sizes = Counter(sum(dot(x, y) for x in X) for y in U)
        m = max(sizes)
        assert (len(X), m, sizes[m]) == expected
        if r == 3:
            assert rank(x ^ X[0] for x in X) == 3
        if r == 5 or len(X) == 6:
            minimum = min(sum(sign(x, p) == sign(x, q) for x in X)
                          for p in U for q in U)
            assert minimum == (6 if r == 5 else 2)
    checks = 0
    for cols in product(range(4), repeat=5):
        if rank(cols) != 2:
            continue
        checks += 1
        assert len({1, 2, 3} - set(cols)) <= 1
    assert checks == 930
    print("Five core profiles and 930 binary parity checks passed.")


def cubic_slice():
    columns = [1, 2, 4]
    for p in [8, 16, 32, 64, 128, 24, 96]:
        columns.extend([p, p ^ 7])
    assert len(set(columns)) == 17 and rank(columns) == 8
    B = {x for x in range(256) if x & 7 == 7}
    x, y = 3 | 8 | 32, 5 | 16 | 64
    A = B | {x, y, x ^ y}
    assert rank(A) == 8 and len(A) == 35
    for u in range(256):
        w = sum(dot(u, v) for v in columns)
        assert w % 2 == 0
        if u in A:
            assert w == 10
        if (u & 7).bit_count() == 1:
            assert w == 8
    for a, b, c in combinations(A, 3):
        assert not {a ^ b, b ^ c, a ^ c, a ^ b ^ c} <= A
    table = [int(u >> 4 in (0, 1, 2)) + (sign(u, 7) if u < 8 else 0)
             for u in range(256)]
    assert min(table) == 0 and sum(table) == 48
    W = [sum(v*sign(u, x) for x, v in enumerate(table)) for u in range(256)]
    assert all(v % 8 == 0 for v in W)
    assert {u for u, v in enumerate(W) if v % 16} == B
    assert all(W[u] for u in range(16, 256, 16))
    R = [Fraction((2*h-3)**3-(2*h-3), 12) + 2-h for h in range(49)]
    assert R[:6] == [0, 1, 0, 1, 8, 25] and R[5:] == sorted(R[5:])
    for a, b in combinations(range(32), 2):
        assert {sign(a, z)*sign(b, z) for z in range(32)} == {1, -1}
    print("The column witness, independent table and cubic-slice arithmetic passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    quadratic_profiles()
    cubic_slice()
