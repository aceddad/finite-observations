"""Finite rational tests for the two-query stability estimates."""
from fractions import Fraction as Q
from random import Random
def need(b,name):
    if not b:
        raise ArithmeticError(name)


def test(p,q,menu):
    branches=list(zip(p,q))
    def overlap(pair,arm):
        a,b=pair
        return sum(min(a*u,b*v) for u,v in arm)
    fixed=[sum(overlap(z,w) for z in branches) for w in menu]
    r=min(fixed)
    if not 0<r<1:
        return 0
    decisions=[min(menu,key=lambda a:overlap(y,a)) for y in branches]
    A=sum(overlap(y,w) for y,w in zip(branches,decisions))
    eps=A-2*r*r/(1+r)
    b=(1-r)/r
    L=sum(min(x,y) for x,y in branches)
    def clip(x,y):
        return min(x-min(x,y),b*min(x,y))
    u=[clip(x,y) for x,y in branches]
    v=[clip(y,x) for x,y in branches]
    U,V=sum(u),sum(v)
    W=U+V
    C=b*L-W
    D=sum(abs(abs(x-y)-b*min(x,y)) for x,y in branches)
    need(D==C+2*(1-L)-W,"total defect")
    need(C<=4*(b+2)*eps/(r*r*min(b,2)),"clipping loss")
    need((U-V)**2<=2*b*eps/r,"balance loss")
    E=Q(0)
    for (x,y),query,ui,vi in zip(branches,decisions,u,v):
        d=sum((p0 for p0,q0 in query if x*p0<=y*q0),Q(0))
        f=sum((q0 for p0,q0 in query if x*p0>y*q0),Q(0))
        w=d+f
        for a,t,s in ((d,V,ui),(f,U,vi)):
            P=L+t
            cost=w+b*a-r/P
            need(cost>=0 and cost*P>=b*t*a,"branch slack")
            need(t*(w-r)<=r*(C+b*P*cost),"excess over fixed risk")
            need(t*(1-P)<=C+cost/r,"missing excess")
            E+=s*cost
    need(E<=b*eps,"budget")
    need(U*V*(D-C)<=W*C+b*eps/r,"stability certificate")
    if min(U,V)==0:
        return 1
    Lstar=Q(2)/(b+2)
    masses=[sum(min(x,y) for x,y in branches if (x>=y)==flag) for flag in (True,False)]
    need(abs(L-Lstar)<=D/(2+b),"total overlap rigidity")
    pstar=[min(x,y)*(1+b if x>=y else 1)/(b+2)/masses[int(x<y)] for x,y in branches]
    qstar=[min(x,y)*(1+b if x<y else 1)/(b+2)/masses[int(x<y)] for x,y in branches]
    tv=lambda v,w:sum(abs(a-c) for a,c in zip(v,w))/2
    err=max(tv(p,pstar),tv(q,qstar))
    need(err<=D*(1+(1+b)*(1+2/(b+2))/b)/2,"first experiment")
    def side(a,t,transpose):
        limit=eps/(U*V)+r*(C+b*b*eps/a)/t
        rates=[]
        for w in menu:
            k=[(v,u) if transpose else (u,v) for u,v in w]
            rev=sum(max(0,r*f-g) for f,g in k)
            forward=min(max(sum(f for j,(f,g) in enumerate(k) if mask>>j&1),
                            abs(sum(g for j,(f,g) in enumerate(k) if not mask>>j&1)-r))
                        for mask in range(2**len(k)))
            rates.append(max(forward,rev-2*(1+r)*err))
        need(min(rates)<=limit,"two-way comparison of a selected query")
    side(U,V,False)
    side(V,U,True)
    return 2



def unused_query():
    # Exact noisy name at R=1/3. The last action is a strictly worse erasure.
    r=Q(1,3)
    p=[Q(3,4),Q(1,4)]
    q=p[::-1]
    extra=[(Q(3,4),Q(3,4)),(Q(1,4),Q(0)),(Q(0),Q(1,4))]
    menu=[[(Q(1),r),(Q(0),1-r)],[(r,Q(1)),(1-r,Q(0))],extra]
    need(test(p,q,menu)==2,"unused erasure")
    need(sum(min(x*s,y*t) for x,y in zip(p,q) for s,t in extra)==Q(3,8),
         "unused option strictly worse")
    need(sum(max(Q(0),r*f-g) for f,g in extra)==Q(1,12),"reverse error for extra check")

    # The grid case that exposed the false all-options shortcut.
    r=Q(37,112)
    trial=[(Q(5,14),Q(1,3)),(Q(3,7),Q(0)),(Q(0),Q(1,4)),(Q(3,14),Q(5,12))]
    other=[(Q(1,6),Q(3,17)),(Q(0),Q(6,17)),(Q(0),Q(2,17)),(Q(5,6),Q(6,17))]
    need([sum(min(x*s,y*t) for x,y in zip(q,p) for s,t in a)
          for a in (other,trial)]==[Q(13,34),r],"specified grid optimum")
    need(test(q,p,[other,trial])==2,"selected-check bound on regression case")
    first_tv=abs(Q(1,4)-r/(1+r))
    need(sum(max(0,r*f-g) for f,g in trial)==Q(111,784)>2*(1+r)*first_tv,
         "all-options shortcut should fail")

def main():
    unused_query()
    rng=Random(1357)
    def law(k):
        row=[rng.randrange(7) for j in range(k)]
        if not sum(row):
            row[0]=1
        return [Q(j,sum(row)) for j in row]
    tally=[0,0,0]
    for _ in range(320):
        n,m=rng.randrange(2,8),rng.randrange(2,5)
        menu=[list(zip(law(m),law(m))) for _ in range(rng.randrange(1,5))]
        tally[test(law(n),law(n),menu)]+=1
    for r in (Q(1,100),Q(1,3),Q(3,7),Q(9,10)):
        for t in (Q(0),Q(1,10000),Q(1,8),Q(2,3)):
            p=[(1-t)/(1+r),r*(1-t)/(1+r),t]
            q=[p[1],p[0],t]
            menu=[[(r,Q(1)),(1-r,Q(0))],[(Q(1),r),(Q(0),1-r)]]
            need(test(p,q,menu)==2,"near equality example")
            D=t*(1-r)/r
            eps=t*r*(1-r)/(1+r)
            need(r*r*D==(1+r)*eps,"linear witness")
    print("Exact stability checks by case:",tally,"and 16 sharp-order examples OK")


if __name__=="__main__":
    main()
