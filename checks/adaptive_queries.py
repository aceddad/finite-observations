"""Exact adaptive vs fixed queries with matched pairwise testing budgets.

Small finite sanity checks for the written comparison and inverse results.
No simulation or third-party packages. Run this file without arguments.
"""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import prod


def need(b, where):
    if not b:
        raise ArithmeticError(where)


def parameters(m):
    # Ratios of the square roots under the two laws, for yes and no.
    a,b=1+Q(1,m),1-Q(1,2*m+1)
    v=(1-b*b)/(a*a-b*b)
    u=a*a*v
    need(0<v<u<1 and (1-u)==b*b*(1-v), "Bernoulli parameters")
    A=a*v+b*(1-v)
    H2=2*(1-A)
    xi=v*(a-1)**3/(a+1)+(1-v)*(1-b)**3/(1+b)
    need(H2==v*(a-1)**2+(1-v)*(1-b)**2,"Hellinger convention")
    return u,v,A,H2,xi


def best(n,m,reverse=False):
    u,v,A,_,_=parameters(m)
    if reverse:
        u,v=v,u
    names=range(3)
    probabilities=tuple(tuple(u if i==j else v for i in names) for j in names)
    start=(Q(1,3),)*3

    def branches(w,j):
        y=tuple(x*p for x,p in zip(w,probabilities[j]))
        return (y,tuple(x-z for x,z in zip(w,y)))

    @lru_cache(None)
    def opt(w,h):
        if h==0:
            return max(w),None
        return max((sum(opt(z,h-1)[0] for z in branches(w,j)),j) for j in names)

    def fixed(w,actions):
        if not actions:
            return max(w)
        return sum(fixed(z,actions[1:]) for z in branches(w,actions[0]))

    # A fixed sequence has the same score under any permutation.
    nonadapt=max(fixed(start,a) for a in combinations_with_replacement(names,n))
    value,_=opt(start,n)
    need(nonadapt<=value<=1,"adaptivity")

    # Sum the predictable Hellinger loss along the ACTUAL optimal policy.
    # At the root the sum of square-root cross masses over unordered pairs
    # is one. Track each remaining mass using exact branch affinities.
    def charge(w,h,i,j,root):
        if h==0:
            return Q(0),root
        _,a=opt(w,h)
        alpha=1 if a not in (i,j) else A
        charged=(1-alpha)*root
        remain=Q(0)
        if a not in (i,j):
            y=probabilities[a][i]
        else:
            hi,lo=max(u,v),min(u,v)
            y=(1+Q(1,m))*lo
            need(y*y==hi*lo and (alpha-y)**2==(1-hi)*(1-lo),"edge affinity")
        for z,b in zip(branches(w,a),(y,alpha-y)):
            need((root*b)**2==z[i]*z[j],"branch mass")
            c,r=charge(z,h-1,i,j,root*b)
            charged+=c
            remain+=r
        return charged,remain

    for i,j in ((0,1),(0,2),(1,2)):
        paid,left=charge(start,n,i,j,Q(1,3))
        need(paid+left==Q(1,3),"adaptive telescoping")
    return value,nonadapt


def rare():
    # Keep just one parity of signs, independent of the label.
    # With three names each proper restriction has the same report
    # after dropping the other sign(s). Regenerate the rest conditionally.
    def table(parity):
        return {row:tuple((1+Q(x,2))/4 for x in row)
                for row in product((-1,1),repeat=3) if prod(row)==parity}
    p,q=table(1),table(-1)
    def restrict(E,i,j):
        return {(x[i],x[j]):(w[i],w[j]) for x,w in E.items()}
    for E in p,q:
        for i in range(3):
            need(sum(w[i] for w in E.values())==1,"normalization")
    for i,j in ((0,1),(0,2),(1,2)):
        need(restrict(p,i,j)==restrict(q,i,j),"rare binary experiment")
    score=lambda E:sum(max(w) for w in E.values())/3
    need((score(p),score(q))==(Q(1,2),Q(5,12)),"rare score")
    t=Q(1,20)
    need(t*(1-t)*(score(p)-score(q))-t*t/2==Q(13,4800),"rare bound")


if __name__=="__main__":
    rare()
    for m in (1,4,16,64):
        u,v,A,H2,xi=parameters(m)
        x,y=best(4,m),best(4,m,True)
        need(x[0]>x[1] and y[0]>y[1], "strict gain on example")
        if m==1:
            need(x==(Q(2302081,3145728),Q(271817,393216)),"first tree")
            need(y==(Q(2291791,3145728),Q(135151,196608)),"second tree")
        print("m =",m,"h^2 =",H2,"xi/h^2 =",xi/H2,
              "adaptive / fixed:",*[f"{float(a):.6f} / {float(f):.6f}" for a,f in (x,y)])
    print("Adaptive charges and rare-signal identities OK")
