"""Rational check of a two-round causal comparison.

No optimizer is needed. Enumerate all deterministic client rules and
audit the actual early kernel, later kernel and a matching test.
"""
from fractions import Fraction as Q
from itertools import product

bits=(0,1)
r=Q(1,3)


def need(ok,where):
    if not ok:
        raise ArithmeticError(where)


def target(i,client):
    joint={}
    for y in bits:
        first=Q(3,4) if i==y else Q(1,4)
        hit=Q(2,3) if i==client[y] else 0
        joint[y,1]=first*hit
        joint[y,0]=first*(1-hit)
    return joint


def fixed_simulator(i,a):
    # The future query a is announced. On erasure pick the pair (y,z)
    # from the normalized common part; otherwise from the right residual.
    t=[target(j,(a,a)) for j in bits]
    shared={h:min(d[h] for d in t) for h in t[0]}
    need(sum(shared.values())==r,"scheduled common part")
    if_unknown={h:x/r for h,x in shared.items()}
    if_known={h:(t[i][h]-x)/(1-r) for h,x in shared.items()}
    for law in (if_unknown,if_known):
        need(sum(law.values())==1 and min(law.values())>=0,"fixed simulation")
    return {h:r*if_unknown[h]+(1-r)*if_known[h] for h in shared}


def causal_simulator(i,client):
    joint={(y,z):Q(0) for y,z in product(bits,repeat=2)}
    for seen,mass in ((None,r),(i,1-r)):
        for y in bits:
            first=Q(1,2) if seen is None else (Q(7,8) if y==seen else Q(1,8))
            a=client[y]  # first answer is locked by this point
            if a==y:
                hit=Q(6,7) if seen==a else Q(0)
            else:
                hit=Q(1,4) if seen is None else int(a==seen)
            joint[y,1]+=mass*first*hit
            joint[y,0]+=mass*first*(1-hit)
    return joint


def tv(d,e):
    for law in (d,e):
        need(sum(law.values())==1 and min(law.values())>=0,"distribution")
    return sum(abs(x-e[h]) for h,x in d.items())/2


def table():
    for i,a in product(bits,repeat=2):
        need(fixed_simulator(i,a)==target(i,(a,a)),"scheduled exact match")
    clients=list(product(bits,repeat=2))
    def overlap(c):
        return 1-tv(target(0,c),target(1,c))
    node_mass=[]
    for y in bits:
        node_mass.append(min(sum(min(target(i,(a,a))[y,z] for i in bits)
                                 for z in bits) for a in bits))
    B=sum(node_mass)
    need(B==min(map(overlap,clients))==Q(1,6),"causal common part")
    loss={c:max(tv(causal_simulator(i,c),target(i,c)) for i in bits) for c in clients}
    need(loss=={(0,0):Q(1,24),(0,1):0,(1,0):Q(1,12),(1,1):Q(1,24)},
         "all causal clients")
    lower=(r-B)/2
    need(lower==max(loss.values())==Q(1,12),"sharp simulation gap")
    need(1-B/2==Q(11,12) and 1-r/2==Q(5,6),"distinguishing test")
    print("Scheduled error 0, adaptive common mass",B,"and sharp causal error",lower)


if __name__=="__main__":
    table()
