"""Exact arithmetic for two unequal priors and a three-reply separation."""
from fractions import Fraction as Q
from itertools import product,combinations,combinations_with_replacement


def need(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def bound(P,Q0,r):
    need(0<=r<=min(P,Q0),"prior range")
    return r*(P-r)*(Q0-r)/(P*Q0-r*r) if r<min(P,Q0) else Q(0)


def risks(rows,errors):
    # A follow-up outputs a tentative answer. Its two conditional errors
    # are d,f. Re-optimize the final decision after both observations.
    return [[min(p*d,q*(1-f))+min(p*(1-d),q*f) for d,f in errors] for p,q in rows]


def witness(P,Q0,r):
    z=P*Q0-r*r
    m,n=r/P,r/Q0
    x,y=(P-r)*P*Q0/z,(Q0-r)*P*Q0/z
    rows=[(x,m*x),(n*y,y)]
    need(x+n*y==P and m*x+y==Q0,"prior row sums")
    vals=risks(rows,[(m,Q(0)),(Q(0),n)])
    need([sum(j) for j in zip(*vals)]==[r,r],"both commitments")
    a=sum(min(row) for row in vals)
    need(a==vals[0][1]+vals[1][0] and r-a==bound(P,Q0,r),"prior formula")
    need(r-a<=r*(1-2*r)/(1+2*r),"uniform envelope")


def three():
    rows=[(Q(a,11),Q(b,11)) for a,b in [(1,1),(3,1),(3,2)]]
    menu=[(Q(2,3),Q(0)),(Q(0),Q(11,12)),(Q(1,15),Q(4,5))]
    table=risks(rows,menu)
    r=Q(1,3)
    need([sum(j) for j in zip(*table)]==[r]*3,"three fixed scores")
    scores={act:sum(row[j] for row,j in zip(table,act)) for act in product(range(3),repeat=3)}
    best=min(scores.values())
    need(best==scores[0,1,2]==Q(203,660),"all 27 plans")
    h=bound(Q(7,11),Q(4,11),r)
    need((r-best,h,r-best-h)==(Q(17,660),Q(10,393),Q(9,28820)),"strict break")
    need(all(r-s<=h for a,s in scores.items() if len(set(a))<=2),"third choice needed")
    print("Three replies. Gains",r-best,"vs",h,"excess",r-best-h)


def two_rules():
    # Exhaust all triples of small nonnegative joint masses,
    # with any pair of binary follow-ups on the one-third grid.
    m=3
    tests=[(i,j) for i in range(m+1) for j in range(m+1-i)]
    count=0
    for cuts in combinations(range(1,13),5):
        # 13 ticks, split into 6 strictly positive pieces
        a,b,c,d,e,f=[v-u for u,v in zip((0,)+cuts,cuts+(13,))]
        p,q=a+c+e,b+d+f
        rows=[(a,b),(c,d),(e,f)]
        errors=[[min(x*i,y*(m-j))+min(x*(m-i),y*j) for i,j in tests] for x,y in rows]
        costs=[sum(column) for column in zip(*errors)]
        for i,j in combinations_with_replacement(range(len(tests)),2):
            r=min(costs[i],costs[j])
            a0=sum(min(row[i],row[j]) for row in errors)
            u=p*m-r
            v=q*m-r
            need((r-a0)*(r*(u+v)+u*v)<=r*u*v,"two effective rules")
            if not r*u*v:
                need(r==a0,"boundary")
            count+=1
    print(count,"three-reply two-binary-menu cases OK")


if __name__=="__main__":
    for k in range(1,16):
        a=Q(k,16)
        for l in range(1,12):
            witness(a,1-a,min(a,1-a)*Q(l,12))
    three()
    two_rules()
