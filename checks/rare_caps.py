"""Rational checks for the tent perturbation and the quadratic form identity."""
from fractions import Fraction as F
from itertools import product
from math import comb


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def tent_moment(k):
    # Divide by r^2. Chord-radius density on S^2 is s/2.
    return sum((-1)**j*comb(k,j)*F(1,2*(j+2)) for j in range(k+1))


def check_tents():
    check(tent_moment(1)==F(1,12) and tent_moment(2)==F(1,24),"tent")
    # Energy lower bound for J/m in [1,4] is a concave quadratic.
    for ratio in [1,4]:
        check(ratio*tent_moment(2)-ratio**2*tent_moment(1)**2>=F(1,72),"energy")
    check(F(9,16)*(F(1,72)-F(4,1000))>F(1,200),"close-pair event")


def check_form(n):
    # The matrix is not assumed symmetric.
    b = [[((7*i+3*j+2*i*j)%11)-5 for j in range(n)] for i in range(n)]
    trace = sum(b[i][i] for i in range(n))
    first=second=0
    for v in product([-1,1],repeat=n):
        c=sum(v[i]*v[j]*b[i][j] for i in range(n) for j in range(n))
        first+=c
        second+=c*c
    check(first==(1<<n)*trace,"signed mean")
    check(second==(1<<n)*(trace**2+sum((b[i][j]+b[j][i])**2
                                      for i in range(n) for j in range(i))),"second moment")


if __name__=="__main__":
    check_tents()
    for n in range(1,11):
        check_form(n)
    print("Cap moments, close-event constant, sign moments through size 10 OK")
