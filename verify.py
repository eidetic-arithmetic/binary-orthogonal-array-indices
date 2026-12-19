"""Recompute the numerical bounds and both arrays with integer arithmetic.

The Lean library proves the universal statements. This independent, finite
calculation uses only the Python standard library and writes no files.
"""

from fractions import Fraction as Q
from math import comb


WEIGHTS = (10, 12, 14, 16)
# n, index, face dimension, three coefficients, right side, upper bound, max D
ROWS = (
    (16, 26, 2, (6, 4, 0), 1440, 52, None),
    (16, 28, 2, (6, 4, 0), 1920, 336, 16),
    (16, 30, 3, (4, 0, 0), 2240, 660, 100),
    (17, 40, 2, (10, 12, 0), 8704, 320, None),
    (17, 42, 4, (5, 0, 0), 9520, 756, None),
    (17, 44, 3, (10, 4, 0), 10880, 1232, 96),
    (17, 46, 4, (5, 0, 0), 9520, 1748, None),
)


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def integer_variance(m):
    frac = m % 1
    return frac * (1 - frac)


def check_shells(n):
    for w in WEIGHTS:
        fixed = sum((-1) ** j * comb(w, j) for j in range(10))
        check(fixed == -comb(w - 1, 9) and fixed % 2, "moment parity")
    odd_cost = sum((2 * w - n) * comb(n, w) for w in WEIGHTS)
    check(odd_cost > n * (31 if n == 16 else 80) ** 2, "odd indices")
    if n == 17:
        check(odd_cost == 109395, "seventeen-coordinate odd cost")
    for i in WEIGHTS:
        for j in WEIGHTS:
            for overlap in range(max(0, i + j - n), min(i, j) + 1):
                check(i + j - 2 * overlap <= 2 * n - 20, "product weight")
    # The integral operator G is g0 I + g1 A + A_2.
    g0, g1 = (24, 6) if n == 16 else (19, 5)
    for w in range(n + 1):
        z = n - 2 * w
        k2 = comb(w, 2) + comb(n - w, 2) - w * (n - w)
        check(z * z == n + 2 * k2, "two-step adjacency")
        check(2 * (g0 + g1 * z + k2) == (z + 20 - n) * (z + 24 - n),
              "integral divided operator")
    # Account for every index below the claimed bound.
    q = 1 << (n - 9)
    pending = [k for k in range(1, 32 if n == 16 else 48)
               if k % 2 == 0 and 20 * k >= (20 - n) * q]
    check(pending == [row[1] for row in ROWS if row[0] == n], "index list")


def check_row(n, index, r, expected_coeff, expected_rhs, expected_B, expected_D):
    q = 1 << (n - 9)
    mean = Q(20 * (1 << r) * index, q)
    rhs = comb(n, r) * Q(q, 4 << r) ** 2 * integer_variance(mean)
    coeff = tuple((j + 1) ** 2 * comb(n - w, r)
                  for j, w in enumerate(WEIGHTS[1:]))
    upper = index * (5 * index - Q((20 - n) * q, 4))
    loss = Q((20 - n) * q, 512)
    check((coeff, rhs, upper) == (expected_coeff, expected_rhs, expected_B),
          "table row")
    # Divide by the largest ratio of a face coefficient to its cost.
    scale = max(Q(c, j) for j, c in enumerate(coeff, 1))
    cap = (upper - rhs / scale) / loss
    print(f"n={n}, index={index}, r={r}, mean={mean}, coefficients={coeff}, "
          f"rhs={rhs}, B={upper}, D<={cap}")
    if expected_D is None:
        check(cap < 0, "negative collision cap")
        return
    check(cap == expected_D, "collision cap")
    smallest = abs(256 * (2 * Q(index, q) - 1)) * 2
    check(smallest > 2 * cap, "tail vanishing")
    gmean = Q(240 * index, q)
    if n == 16:
        check(gmean.denominator != 1, "constant integer obstruction")
        print(f"  Tail deleted. G mean = {gmean}.")
    else:
        # The only remaining weight above twelve is fourteen.
        cost14 = 2 * scale - coeff[1]
        y14_upper = (scale * upper - rhs) / cost14
        var = integer_variance(2 * gmean)
        multiplier = Q(2 * 16, q)
        rhs14 = n * var / multiplier ** 2
        check((y14_upper, rhs14) == (90, 272), "one-face bounds")
        check((n - 14) * y14_upper < rhs14, "index 44 contradiction")
        print(f"  Tail deleted. 3 Y14 <= {3 * y14_upper} and 3 Y14 >= {rhs14}.")


def walsh(table):
    values = table[:]
    step = 1
    while step < len(values):
        for start in range(0, len(values), 2 * step):
            for i in range(start, start + step):
                x, y = values[i], values[i + step]
                values[i], values[i + step] = x + y, x - y
        step *= 2
    return values


def check_construction(blocks, index):
    n = sum(blocks)
    masks = [((1 << k) - 1) << sum(blocks[:i]) for i, k in enumerate(blocks)]
    B, C = masks[0] | masks[1], masks[1] | masks[2]
    table = [int((x & B).bit_count() % 2 == (x & C).bit_count() % 2 == 0)
             for x in range(1 << n)]
    spectrum = walsh(table)
    support = {i: v for i, v in enumerate(spectrum) if v}
    check(support == {i: index * 256 for i in (0, B, C, B ^ C)}, "parity code")
    check(all(i.bit_count() >= 10 for i in support if i), "strength eight")
    extended = table + table[::-1]  # complement all n original coordinates
    ext_spectrum = walsh(extended)
    check(ext_spectrum[0] == index * 512, "extended size")
    check(all(i.bit_count() % 2 == 0 and i.bit_count() >= 10
              for i, z in enumerate(ext_spectrum) if z and i), "strength nine")
    check(walsh(ext_spectrum) == [len(extended) * x for x in extended],
          "Walsh inversion")
    print(f"Blocks {blocks}. {sum(table)} rows, {sum(extended)} after extension. "
          f"Index {index}.")


def main():
    for n in (16, 17):
        check_shells(n)
    for row in ROWS:
        check_row(*row)
    check_construction((5, 5, 5), 32)
    check_construction((5, 5, 6), 64)
    print("All seven exclusions and both upper constructions passed.")


if __name__ == "__main__":
    main()
