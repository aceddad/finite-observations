"""Exact checks for the pair-versus-list note. Python 3.11+, standard library.

Checks constants and low-degree polynomial identities only. No data, no Monte
Carlo, no network. The arguments for arbitrary degrees are in the note.
"""
from fractions import Fraction as F
from math import comb
from itertools import product


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def exp_bounds(x, order=26):
    """Positive Taylor sum through order, then a geometric tail bound."""
    require(0 < x < order + 2, "tail assumption")
    total = term = F(1)
    for n in range(1, order + 1):
        term *= x / n
        total += term
    first = term * x / (order + 1)
    return total, total + first / (1 - x / (order + 2))


def constants():
    # L >= 1. With eta = 1/(65536 L^2), both eta and eta*L are <= a.
    a = F(1, 65536)
    rest = sum(comb(9, k) for k in range(2, 10))
    require(rest == 502 and rest * a < F(1, 100), "Taylor remainder / eta")
    require(9 * a + a / 100 < F(1, 100), "density perturbation")
    require(F(3, 4) * a < F(1, 4), "map perturbation")
    sqrt2_lo = F(1414, 1000)
    require(sqrt2_lo**2 < 2, "sqrt2")
    h_lo = (sqrt2_lo - F(2, 100))**2 / (8 * F(101, 100))
    require(h_lo > F(6, 25), "affinity gap")
    log_hi = F(406, 1000)
    require(exp_bounds(log_hi)[0] > F(3, 2), "log(3/2)")
    require(log_hi / F(6, 25) + a**2 < F(17, 10), "round up binary sample size")
    M = 100
    b = 1 + (F(2, 3) * M - 1)**2 / (M-1)
    require(b == F(39700, 891) and exp_bounds(F(379, 100))[1] < b, "B_100")
    require(F(379, 100) / (F(101, 100)**2 * F(17, 10)) > F(218, 100),
            "finite 100-way lower bound")
    print("M=100: rigorous lower bound > 2.18 times hardest pair")


def legendre(l):
    # Monomial coefficients from Rodrigues' formula.
    return {l - 2*j: F((-1)**j * comb(l, j) * comb(2*l-2*j, l), 2**l)
            for j in range(l//2 + 1)}


def averaged(l):
    # z,w are vertical coordinates. Average P_l(zw + sqrt(...)*cos(angle))
    # over the relative azimuth, retaining coefficients of z^a w^b.
    out = {}
    for t, c in legendre(l).items():
        for j in range(t//2 + 1):
            v = c * comb(t, 2*j) * F(comb(2*j, j), 4**j)
            for a, b in product(range(j+1), repeat=2):
                key = t-2*j+2*a, t-2*j+2*b
                out[key] = out.get(key, 0) + v * (-1)**(a+b) * comb(j, a) * comb(j, b)
    return {k:v for k,v in out.items() if v}


def scalar(l, j):
    return sum(x*y / (a+b+1) for a,x in legendre(l).items()
               for b,y in legendre(j).items() if (a+b)%2 == 0)


def harmonics(m=12):
    for l in range(m+1):
        p = legendre(l)
        require(sum(p.values()) == 1, ("normalization",l))
        require(averaged(l) == {(a,b):x*y for a,x in p.items() for b,y in p.items()},
                ("zonal projection",l))
        for j in range(m+1):
            require(scalar(l,j) == F(int(l==j), 2*l+1), ("orthogonality",l,j))
    u, v = F(1, 4), F(3, 4)
    # Verify both coefficients of the affine expression in the reference moment.
    require(u*(1-u)==v*(1-v) and 2*((1-u)**2-(1-v)**2)==1, "reference cancellation")
    print("Azimuth average and normalized inner products through degree", m, "OK")


if __name__ == "__main__":
    constants()
    harmonics()
