"""Exact finite checks for parity marks. No claim about the spherical limit."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def check(ok,reason):
    if not ok:
        raise ArithmeticError(reason)


def slots(m,parity):
    return [x for x in range(1<<m) if x.bit_count()%2==parity]


def value(m,mask,w,b,u):
    return max(w[j]*(b+u*((mask>>j)&1)) for j in range(m))


def restrictions(m):
    universe=(1<<m)-1
    odd,even=slots(m,1),slots(m,0)
    for allowed in range(1,universe):
        missing=universe^allowed
        bit=missing&-missing
        check(sorted(s^bit for s in odd)==even,"bijection")
        check(all((s&allowed)==((s^bit)&allowed) for s in odd),"proper restriction")
    for u in range(4):
        for b in range(4):
            for w in [list(range(1,m+1)),[8]*m,[0]*m,
                      [(j*j+2*m)%7 for j in range(m)],[8+(j%2) for j in range(m)]]:
                diff=sum((1 if s.bit_count()%2 else -1)*value(m,s,w,b,u)
                         for s in range(1<<m))
                check(diff==max(0,(b+u)*min(w)-b*max(w)),"alternating maximum")


def correct(m,odd,n,b=2,u=1):
    masks=slots(m,odd)
    den=(1<<(m-2))*(2*b+u)
    check(all(sum(b+u*((s>>j)&1) for s in masks)==den for j in range(m)),"column sum")
    # Group transcripts by the vector of likelihood numerators.
    state=Counter({(1,)*m:1})
    for _ in range(n):
        new=Counter()
        for v,count in state.items():
            for s in masks:
                next_v=tuple(x*(b+u*((s>>j)&1)) for j,x in enumerate(v))
                new[next_v]+=count
        state=new
    per_truth=[F(0)]*m
    for v,count in state.items():
        winner=max(v)
        share=F(count*winner,v.count(winner)*den**n)
        for j,x in enumerate(v):
            if x==winner:
                per_truth[j]+=share
    check(len(set(per_truth))==1,"equivariance")
    return per_truth[0]


if __name__=="__main__":
    for m in range(3,10):
        restrictions(m)
    for m in range(3,6):
        for n in range(1,6):
            left,right=correct(m,1,n),correct(m,0,n)
            check(left>=right,"repeated comparison")
            if n==1:
                check(left-right==F(1,m*(1<<(m-2))*5),"equal prior gap")
            if m==3 and n in (1,2,3):
                print("three labels,",n,"marks, odd vs even:",left,right)
    print("Proper subsets through M=9; weighted maxima and repetitions OK")
