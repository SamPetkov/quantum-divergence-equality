"""Exact verification of the noncommuting two-state example on page 2."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run without -O so that the checks are enabled.")


def inverse(m):
    (a, b), (c, d) = m
    det = a*d - b*c
    assert a > 0 and det > 0 and b == c
    return ((d/det, -b/det), (-c/det, a/det))


def multiply(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)


def trace(m):
    return m[0][0] + m[1][1]


def verify():
    rho = ((Q(1), Q(0)), (Q(0), Q(0)))
    sigma = ((Q(1, 2), Q(1, 4)), (Q(1, 4), Q(1, 2)))
    assert multiply(rho, sigma) != multiply(sigma, rho)
    delta = tuple(tuple(a-b for a, b in zip(x, y)) for x, y in zip(rho, sigma))
    # Each eigenvector of sigma has squared overlap 1/2 with either
    # coordinate vector. In particular the p = 0 terms are essential.
    for lam, expected in [(Q(1), (Q(5, 3), Q(5, 3))), (Q(1, 2), (Q(52, 35), Q(20, 11)))]:
        a = 1 - lam
        matrix = tuple(tuple(a*x + lam*y for x, y in zip(r, s)) for r, s in zip(rho, sigma))
        maximal = trace(multiply(delta, multiply(inverse(matrix), delta)))
        standard = sum((p-q)**2 / (2*(a*p + lam*q))
                       for p in (Q(1), Q(0)) for q in (Q(1, 4), Q(3, 4)))
        assert (standard, maximal) == expected
        print(f"lambda = {lam}, standard = {standard}, maximal = {maximal}, gap = {maximal-standard}")


if __name__ == "__main__":
    verify()
