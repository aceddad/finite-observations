"""Exact path and moment checks for fixed-separation.md, using Python 3.11+.

Use --hundred for a complete tour on 100 coordinates. It checks the compressed
endpoint statistics by their bit masks and sign translations; it does not
store the many latitude cells of the asymptotic proof.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter, defaultdict
import sys


def need(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def tour(arcs):
    graph = defaultdict(list)
    for (x,y),count in arcs.items():
        need((x^y).bit_count()==1, "edge changes multiple coordinates")
        graph[x].extend([y]*count)
    stack, out = [min(graph)], []
    while stack:
        x=stack[-1]
        if graph[x]:
            stack.append(graph[x].pop())
        else:
            out.append(stack.pop())
    out.reverse()
    need(out[0]==out[-1] and Counter(zip(out,out[1:]))==arcs,"closed Euler tour")
    return out


def mean_values(weights, m):
    need(sum(weights.values())==1 and min(weights.values())>=0,"weights")
    # A vertex bit is 1 for the bright endpoint. Along every edge, both
    # brightness and the absolute difference of two coordinates are affine.
    columns = [sum(t for v,t in weights.items() if v>>j&1) for j in range(m)]
    distances = [sum(t for v,t in weights.items() if ((v>>i)^(v>>j))&1)
                 for i,j in combinations(range(m),2)]
    return columns,distances


def walsh(m):
    bits=(m-1).bit_length()+1
    size=1<<bits
    cols=[(1<<(bits-1))+i for i in range(m)]
    need(len(set(cols))==m and all(0<i<size for i in cols),"distinct characters")
    # The common top bit also forces any three columns to have nonzero XOR.
    rows=[sum((1<<j) for j,c in enumerate(cols) if (a&c).bit_count()%2==0)
          for a in range(size)]
    need(len(set(rows))==size,"chosen characters span")
    arcs=Counter()
    for j in range(bits):
        flip=rows[0]^rows[1<<j]
        for a,start in enumerate(rows):
            here=start
            left=flip
            while left:
                step=left & -left
                left-=step
                end=here^step
                arcs[here,end]+=1
                arcs[end,here]+=1
                here=end
            need(here==rows[a^(1<<j)],"translated path")
    walk=tour(arcs)
    length=len(walk)-1
    need(length<=2*size*bits*m,"length")
    visits=Counter(walk[:-1])
    # All translates by the character group have the same weights. Check
    # this for the generators. A pair of columns is uniform in every coset.
    for j in range(bits):
        flip=rows[0]^rows[1<<j]
        need(all(visits[v^flip]==count for v,count in visits.items()),"cosets")
    need(set(rows)<=set(walk),"dwell vertices")
    # Test a nonconstant vector of cell averages in the allowed box.
    d=[F((1 if j%2 else -1)*(j+1),8*m*m) for j in range(m)]
    stay={v:(1+4*sum(x*(1 if v>>i&1 else -1) for i,x in enumerate(d)))/size
          for v in rows}
    if m<=12:
        w={v:(F(count,length)+stay.get(v,0))/2 for v,count in visits.items()}
        means,dist=mean_values(w,m)
        need(means==[F(1,2)+x for x in d] and set(dist)=={F(1,2)},"Walsh walk")
    else:
        # Direct scan of all dwells for all pairs on a common denominator.
        den=8*m*m*size
        ticks={v:int(x*den) for v,x in stay.items()}
        need(sum(ticks.values())==den and min(ticks.values())>0,"total dwell")
        for i in range(m):
            val=sum(t for v,t in ticks.items() if v>>i&1)
            need(F(val,den)==F(1,2)+2*d[i],"dwell mean")
            for j in range(i):
                diff=sum(t for v,t in ticks.items() if ((v>>i)^(v>>j))&1)
                need(2*diff==den,"dwell pair distance")
    return size,length


def common_distance(m, delta):
    dm=F((m*m)//4, m*(m-1)//2)
    need(0<delta<=dm and (m%2 or delta<dm),"admissible distance")
    cube=list(range(1<<m))
    bal=[v for v in cube if abs(2*v.bit_count()-m)<=1]
    if delta==dm:
        p={v:F(1,len(bal)) for v in bal}
    elif delta<=F(1,2):
        p={v:2*delta/len(cube) for v in cube}
        for v in (0,cube[-1]):
            p[v]+=F(1,2)-delta
    else:
        theta=(delta-F(1,2))/(dm-F(1,2))
        p={v:(1-theta)/len(cube) for v in cube}
        for v in bal:
            p[v]+=theta/len(bal)
    arcs=Counter((v,v^(1<<i)) for v in p for i in range(m) if v^(1<<i) in p)
    walk=tour(arcs)
    visits=Counter(walk[:-1])
    length=len(walk)-1
    tau=len(p)*min(p.values())/2
    d=[(-1)**i*min(p.values())/(4*m) for i in range(m)]
    avg=Counter()
    for sign in (1,-1):
        q=p.copy()
        for i in range(m):
            x,y=next((x,y) for x,y in arcs if y-x==(1<<i))
            q[x]-=sign*d[i]
            q[y]+=sign*d[i]
        move={v:tau*visits[v]/length for v in p}
        stay={v:q[v]-move[v] for v in p}
        need(min(stay.values())>=0,"nonnegative dwell")
        w={v:stay[v]+move[v] for v in p}
        means,_=mean_values(w,m)
        need(means==[F(1,2)+sign*x for x in d],"local mean")
        avg.update({v:t/2 for v,t in w.items()})
    means,ds=mean_values(avg,m)
    need(set(ds)=={delta} and set(means)=={F(1,2)},"prescribed distances")


def constants():
    a=F(1,65536)
    need(502*a<F(8,1000) and 9*a+502*a*a<F(1,1000),"small likelihood")
    need(F(1414,1000)**2<2,"sqrt2")
    lower=(F(1414,1000)-F(16,1000))/(2*F(1001,1000))-F(2,999)
    need(lower>F(695,1000) and F(695,1000)**2/2>F(6,25),"Hellinger transfer")
    need(1+F(8,1000)+F(1,1000)<F(101,100),"chi-square transfer")


if __name__=="__main__":
    constants()
    for m in range(2,9):
        dm=F(m*m//4,m*(m-1)//2)
        for d in [F(1,4),F(1,2),(dm+F(1,2))/2]+([dm] if m%2 else []):
            common_distance(m,d)
        walsh(m)
    print("Equidistant continuous paths: M=2..8, odd endpoints and transfer bounds OK")
    if "--hundred" in sys.argv:
        size,length=walsh(100)
        print("M=100:",size,"sign rows,",length,"edge steps, 4950 pairs at distance 1/2")
