"""Finite algebra checks for beyond-gaussian.md, using rational arithmetic.

Does not prove the asymptotics or the existence of the spherical arrays.
"""
from fractions import Fraction as Q
from math import comb


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def product(p, q):
    out=[Q(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            out[i+j]+=x*y
    return out


def derivative_change():
    # For the cubic jet U(y), multiply F(x)=(1+x)U(-x/(1+x))
    # by (1+x)^2 and check the coefficients through order 3.
    for j in range(4):
        u=[Q(i==j) for i in range(4)]
        f=[u[0],u[0]-u[1],u[2],-u[2]-u[3]]
        num=product([1,2,1],f)[:4]
        want=[(-1)**j*comb(3-j,i-j) if i>=j else 0 for i in range(4)]
        check(num==want, ("orientation", j))


def lognormal_centered(k):
    # For lognormal factor L of mean 1, variance v, E L^j=(1+v)^(j(j-1)/2).
    coeff = [0]*(k*(k-1)//2+1)
    for j in range(k+1):
        t=j*(j-1)//2
        for i in range(t+1):
            coeff[i]+=(-1)**(k-j)*comb(k,j)*comb(t,i)
    return coeff


def proxy():
    check(lognormal_centered(1)==[0],"mean")
    check(lognormal_centered(2)==[0,1],"variance")
    check(lognormal_centered(3)==[0,0,3,1],"third")
    check(lognormal_centered(4)==[0,0,3,16,15,6,1],"fourth")


def third_margin():
    # G'_3(a)=exp(-a^2/4)*Phi(a/sqrt(6))/sqrt(pi).
    # At a=2, the union bound and Mills' inequality give
    # 1-G_3(2) <= 1/(e*sqrt(pi)) < 1/3. Hence 0<a_3<2.
    check(2*Q(3,2)==3 and Q(3,2)**2<3, "Mills margin using e>2, pi>3")
    # phi(a_3/sqrt(6)) > (3/8)*(1-1/3) = 1/4.
    check(2*Q(22,7)*Q(3,8)**2<1,"pi < 22/7")
    check(4*6<25,"2 sqrt(6) < 5")
    lo=Q(1,2)+Q(3,8)*Q(2,3)/(3*5)
    check(lo==Q(1,2)+Q(1,60),"q_3")
    xlo,xhi=Q(49,100),Q(51,100)
    check(xlo<Q(1,2)<xhi<lo,"opposite faces and full-list gap")
    # The normalized coefficient at the worst upper corner is negative.
    check((xhi-lo)/2==-Q(1,300),"third-order coefficient")


if __name__=="__main__":
    derivative_change()
    proxy()
    third_margin()
    print("Shared multiplier, matched moments, q2=1/2 < 0.51 < q3 OK")
