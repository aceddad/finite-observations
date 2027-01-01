"""Outward-rounded checks for Gaussian classification with 100 alternatives.

All certificate inequalities use integers or Fraction. NormalDist.inv_cdf
is only a proposal for narrow bisection intervals; no floating-point result
is accepted without an exact rational enclosing inequality.
"""
from fractions import Fraction as F
from math import factorial, isqrt
from statistics import NormalDist

UNIT = 10**36
J = 4096
ONE = (UNIT, UNIT)


def check(test, note):
    if not test:
        raise ArithmeticError(note)


def ceil(x):
    return -(-x.numerator // x.denominator)


def lohi(a, b):
    check(0 <= a <= b, "nonnegative range")
    return int(UNIT*a), ceil(UNIT*b)


def mul(a, b):
    return a[0]*b[0]//UNIT, -(-a[1]*b[1]//UNIT)


def power(x, n):
    out = ONE
    while n:
        if n%2:
            out = mul(out, x)
        x = mul(x,x)
        n //= 2
    return out


def inverse_sqrt_2pi():
    def at(q):
        s = sum(F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(50))
        return s, s+F(1,101*q**101)
    a,b = at(5)
    c,d = at(239)
    low,high = 16*a-4*d, 16*b-4*c
    return isqrt(int(UNIT**2/(2*high))), 1+isqrt(int(UNIT**2/(2*low)))


PHI0 = inverse_sqrt_2pi()


def exp_i(q):
    x = F(q,16)
    check(abs(x)<=F(1,2), "exponent range")
    s = sum(x**k/factorial(k) for k in range(35))
    e = 2*abs(x)**35/factorial(35)
    return power(lohi(s-e,s+e),16)


def density_grid(a, steps, count):
    # phi(jh-a) advances by an exponential factor in geometric progression.
    h = F(1,steps)
    v = mul(PHI0,exp_i(-a*a/2))
    factor, ratio = exp_i(a*h-h*h/2),exp_i(-h*h)
    for _ in range(count):
        yield v
        v = mul(v,factor)
        factor = mul(factor,ratio)


def cdf_grid():
    # Simpson on each interval of length 1/J using the midpoint as well.
    # |phi^(4)| <= E|G|^4/sqrt(2 pi) < 2 by Fourier inversion.
    f = density_grid(F(0), 2*J, 20*J+1)
    prev = next(f)
    total = [0,0]
    yield UNIT//2, UNIT//2
    err = ceil(F(20*UNIT,180*(2*J)**4))
    for _ in range(10*J):
        mid, end = next(f), next(f)
        for k in range(2):
            total[k] += prev[k]+4*mid[k]+end[k]
        # The derivative allowance is for the entire interval, not per step.
        yield (UNIT//2+total[0]//(6*J)-err,
               min(UNIT, UNIT//2-(-total[1]//(6*J))+err))
        prev=end


def orthogonal_success(a, cdf99):
    check(0 < a <= 3,"tail assumption")
    # Integrate phi(t-a) Phi(t)^99 on [0,10]. For a derivative of order
    # at most four, |phi^(j)| <= 2. For j <= 3 the stronger bound 1
    # follows from the corresponding absolute Gaussian moments.
    # Each of the 100^4 product-rule terms has absolute value <= 2.
    total = [0,0]
    for j,x in enumerate(density_grid(a,J,10*J+1)):
        v = mul(x,cdf99[j])
        weight = 1 if j in (0,10*J) else (4 if j%2 else 2)
        for k in range(2):
            total[k] += weight*v[k]
    error = F(20*100**4,180*J**4)
    # Below 0, Phi(t)^99 <= 2^-99. Above 10, Chernoff and e^2 > 7.
    check(sum(F(2**j,factorial(j)) for j in range(6))>7,"exp(2)")
    tails = F(1,2**99)+F(1,7**12)
    return F(total[0],3*J*UNIT)-error, F(total[1],3*J*UNIT)+error+tails


def cdf_small(x):
    if x<0:
        a,b=cdf_small(-x)
        return 1-b,1-a
    check(x<=2,"Taylor range")
    # Alternating integral of exp(-t^2/2). Successive absolute terms
    # are decreasing for 0 <= x <= 2.
    t=x
    s=F(0)
    for j in range(32):
        s+=t/(2*j+1)
        t*= -x*x/(2*(j+1))
    return F(PHI0[0],UNIT)*s+F(1,2), F(PHI0[1],UNIT)*(s+t/65)+F(1,2)


def inv(p):
    check(0<p<1,"quantile")
    guess=F(round(NormalDist().inv_cdf(float(p))*10**13),10**13)
    for r in [F(1,10**12), F(1,10**10), F(1,10**8)]:
        if cdf_small(guess-r)[1] < p < cdf_small(guess+r)[0]:
            return guess-r,guess+r
    raise ArithmeticError("quantile proposal did not enclose p")


def line_boundary(d,z):
    lo,hi = z
    for j in range(2,51):
        lo = inv(F(2,3)+cdf_small(lo-d)[0])[0]
        hi = inv(F(2,3)+cdf_small(hi-d)[1])[1]
    return lo-d/2, hi-d/2


def report(label, low, high):
    print(label, "between",f"{float(low):.9f}", "and", f"{float(high):.9f}",
          "(rounded for display)")


if __name__=="__main__":
    z=inv(F(2,3))
    cdf99=[power(v,99) for v in cdf_grid()]
    check(len(cdf99)==10*J+1,"grid")
    a,b=F(296613,100000),F(296614,100000)
    p=orthogonal_success(a,cdf99)
    q=orthogonal_success(b,cdf99)
    check(p[1]<F(2,3)<q[0],"orthogonal bracket")
    report("P(2.96613)",*p)
    report("P(2.96614)",*q)
    l,h=a*a/(2*z[1]**2), b*b/(2*z[0]**2)
    check(F(23710,1000)<l<h<F(23711,1000),"orthogonal ratio")
    report("simplex ratio",l,h)
    c,d=F(19338657,10**7), F(19338659,10**7)
    cval,dval=line_boundary(c,z),line_boundary(d,z)
    check(cval[0]>0>dval[1],"line bracket")
    l,h=c*c/(4*z[1]**2), d*d/(4*z[0]**2)
    check(F(5039,1000)<l<h<F(5040,1000),"line ratio")
    report("line ratio",l,h)
    print("Certified limiting brackets, M=100, p=2/3")
