"""Exact arithmetic cross-check of the two examples in the accompanying paper."""

from fractions import Fraction
from itertools import product

N = 24
KNOWN = {i + j for i in (0, 1, 3) for j in (0, 8, 16)}
FULL = set(range(1, N, 4))
SOURCE = FULL | {0, 4, 12}
RIVAL = FULL | {0, 20, 12}


def autocorrelation(x):
    return [sum(x[j] * x[(j + k) % N] for j in range(N)) for k in range(N)]


def support(x):
    return {j for j, xj in enumerate(x) if xj}


def distances(s):
    return sorted({min((i-j) % N, (j-i) % N) for i in s for j in s})


def check_geometry():
    assert len(KNOWN) == len(SOURCE) == len(RIVAL) == 9
    assert distances(KNOWN) == [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11]
    assert distances(SOURCE) == distances(RIVAL) == [0, 1, 3, 4, 5, 7, 8, 9, 11, 12]
    for u, sign in product(range(N), (1, -1)):
        assert {(u+sign*i) % N for i in SOURCE} != RIVAL


def check_fixed():
    x = [int(j in KNOWN) for j in range(N)]
    x[8], x[16] = 2, 4
    y = [Fraction(-x[j]+2*x[(j+8) % N]+2*x[(j+16) % N], 3) for j in range(N)]
    assert (y[0], y[8], y[16]) == (Fraction(11, 3), Fraction(8, 3), Fraction(2, 3))
    assert support(x) == support(y) == KNOWN
    assert all(y[0] not in (xj, -xj) for xj in x)
    assert autocorrelation(x) == autocorrelation(y)


def apply_factor(a, b, c, v, reversed_factor=False):
    step = 1 if reversed_factor else -1
    return [a*v[i] + b*v[(i+step) % 6] + c*v[(i+3) % 6] for i in range(6)]


def assemble(a, b, c, row, reversed_factor=False):
    x = [0]*N
    x[0], x[20 if reversed_factor else 4], x[12] = a, b, c
    x[1::4] = row
    return x


def inverse_row(a, b, c, w):
    """Invert B independently by rational Gaussian elimination on its cyclic matrix."""
    columns = [apply_factor(a, b, c, [int(i == j) for i in range(6)]) for j in range(6)]
    rows = [[Fraction(col[i]) for col in columns] + [Fraction(w[i])] for i in range(6)]
    for j in range(6):
        pivot = next((i for i in range(j, 6) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [u/rows[j][j] for u in rows[j]]
        for i in range(6):
            if i != j:
                factor = rows[i][j]
                rows[i] = [u-factor*v for u, v in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def check_unknown():
    a, b, c = 4, 1, 2
    v = list(range(1, 7))
    x = assemble(a, b, c, apply_factor(a, b, c, v))
    y = assemble(a, b, c, apply_factor(a, b, c, v, True), True)
    assert support(x) == SOURCE and support(y) == RIVAL
    assert x[1::4] == [18, 19, 26, 21, 28, 35]
    assert y[1::4] == [14, 21, 28, 23, 30, 31]
    half = [3832, 133, 0, 210, 3584, 158, 0, 185, 3501, 195, 0, 148, 3656]
    assert autocorrelation(x) == autocorrelation(y) == half + half[-2:0:-1]

    # The input row is freely chosen before finding the factor, as in Conjecture 4.8.
    regular = singular = 0
    for a, b, c in product(range(-2, 3), repeat=3):
        w = [(-1)**i*(i*i+3) for i in range(6)]
        v = inverse_row(a, b, c, w)
        d = 2*((a+c)**3+b**3)*((a-c)**3-b**3)
        assert (v is not None) == bool(d)
        if v is None:
            singular += 1
            continue
        regular += 1
        assert apply_factor(a, b, c, v) == w
        x = assemble(a, b, c, w)
        y = assemble(a, b, c, apply_factor(a, b, c, v, True), True)
        assert autocorrelation(x) == autocorrelation(y)
    return regular, singular


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    check_geometry()
    check_fixed()
    regular, singular = check_unknown()
    print("Verified both exact witnesses, 24 lags, support counts, and all 48 dihedral maps.")
    print(f"Independent row inversion checked {regular} regular and {singular} singular triples.")
