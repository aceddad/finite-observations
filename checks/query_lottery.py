"""A prior-independent two-entry query lottery within (3 - 2 sqrt(2))/2 of optimal.

    python -IB checks/query_lottery.py --example
    python -IB checks/query_lottery.py --menu menu.json
    python -IB checks/query_lottery.py

The JSON file is a list of queries. Each query consists of two lists of
outcome probabilities, one list per state, for example
[[["1/2","1/2"],[1,0]], [[1,0],["1/2","1/2"]]].
Use integers or rational strings for exact input. Only standard Python.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
import json
from pathlib import Path
from random import Random


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


zero,one=F(0),F(1)
cut=F(3,35)


@dataclass
class Point:
    x: F
    z: F
    weights: dict


def mix(weights):
    out=Counter()
    for mass,portion in weights:
        for key,fraction in portion.items():
            out[key]+=mass*fraction
    return {k:w for k,w in out.items() if w}


def parse_menu(raw):
    need(raw,"empty menu")
    menu=[]
    for item in raw:
        need(len(item)==2,"need a row per state")
        p,q=item
        need(len(p)>0 and len(p)==len(q),"unequal or empty rows")
        need(all(isinstance(z,(str,int,F)) and not isinstance(z,bool) for z in [*p,*q]),
             "use fraction strings or integers")
        p,q=list(map(F,p)),list(map(F,q))
        need(min(p+q)>=0 and sum(p)==sum(q)==1,"invalid probabilities")
        menu.append((p,q))
    return menu


def upper_hull(menu):
    # Switch the terminal decision to state zero in likelihood order.
    # All optimal lines of a query occur on this path, including endpoints.
    points={zero:Point(zero,zero,{0:one})}
    for k,(p,q) in enumerate(menu):
        x=z=zero
        events=sorted(((b/(a+b),a,b) for a,b in zip(p,q) if a+b))
        for _,a,b in events:
            x+=(a+b)/2
            z+=(a-b)/2
            if x not in points or z>points[x].z:
                points[x]=Point(x,z,{k:one})
    H=[]
    for x,c in sorted(points.items()):
        while len(H)>=2:
            a,b=H[-2:]
            if (b.z-a.z)*(c.x-b.x)>(c.z-b.z)*(b.x-a.x):
                break
            H.pop()
        H.append(c)
    return H


def optimum(poly,s):
    t=max(poly,key=lambda h:(h.z-h.x*s,-h.x))
    return t,t.z-t.x*s


def tents(menu):
    H=upper_hull(menu)
    k=max(range(len(H)),key=lambda j:H[j].z)
    if H[k].z<=cut:
        return {0:one},"small"
    left=H[:k+1]
    right=[Point(1-t.x,t.z,t.weights) for t in H[k:][::-1]]
    # Only original hull vertices are used.
    XL=[t for t in left if not t.x or at_most_peak(optimum(left,t.z/t.x)[1])]
    XR=[t for t in right if not t.x or at_most_peak(optimum(right,t.z/t.x)[1])]
    p=XL[0]
    for _ in range(len(XL)+1):
        b=p.z/(1-p.x)
        q,_=optimum(XR,b)
        a=q.z/(1-q.x)
        p2,_=optimum(XL,a)
        if p2.x==p.x:
            break
        need(p2.x>p.x,"monotone iteration")
        p=p2
    else:
        raise ValueError("fixed point")
    L,R=p.z-p.x*a,q.z-q.x*b
    h=optimum(left,a)[1]
    j=optimum(right,b)[1]
    left_clip=h>L
    right_clip=j>R
    if not p.x:
        w,case=zero,"one"
    elif not q.x:
        w,case=one,"one"
    else:
        case=("both" if left_clip and right_clip else "left" if left_clip
              else "right" if right_clip else "inner")
        # Balance the two inner losses, clipping to [0,1] if necessary.
        w=max(zero,min(one,(h-j+R)/(L+R))) if L+R else one

    # Verify the effective two-tent mixture at all its linear breakpoints.
    grid={-one,zero,one,-a,b}
    if p.x:
        grid.add(-p.z/p.x)
    if q.x:
        grid.add(q.z/q.x)
    for x in grid:
        full=max(t.z+t.x*x for t in H)
        fixed=w*max(zero,x,p.z+p.x*x)+(1-w)*max(zero,x,q.z+(1-q.x)*x)
        need(at_most_peak(full-fixed),"tent certificate")
    return mix([(w,p.weights),(1-w,q.weights)]),case


def at_most_peak(loss):
    t=3-2*loss
    return 0<=loss and t>=0 and t*t>=8


def verify(menu,weights):
    """Independent certificate using true outcome tables, not the hull proof."""
    need(sum(weights.values())==1 and min(weights.values())>=0 and len(weights)<=2,
         "weights")
    points={zero,one}
    for p,q in menu:
        points.update(b/(a+b) for a,b in zip(p,q) if a+b)
    losses=[]
    for t in points:
        values=[sum(max(t*a,(1-t)*b) for a,b in zip(p,q)) for p,q in menu]
        losses.append(max(values)-sum(x*values[k] for k,x in weights.items()))
    gap=max(losses)
    need(at_most_peak(gap),"actual posterior certificate")
    return gap


def demo():
    # Detect state 0, detect state 1, or use a symmetric 82% report.
    return parse_menu([[["3/5","2/5"],[0,1]],
                       [[0,1],["3/5","2/5"]],
                       [["41/50","9/50"],["9/50","41/50"]]])


def edge_menu():
    return parse_menu([[["31/50","19/50"],[1,0]],
                       [["117/500","383/500"],["393/500","107/500"]],
                       [[0,1],["19/50","31/50"]]])


def regression():
    rng=Random(62021)
    counts=Counter()
    def law(n):
        row=[rng.choice([0,1,2,3,4,5,15]) for _ in range(n)]
        if not sum(row):
            row[0]=1
        return [F(x,sum(row)) for x in row]
    def check(menu):
        weights,case=tents(menu)
        counts[case]+=1
        return weights,verify(menu,weights)
    for _ in range(700):
        menu=[]
        for _ in range(rng.randrange(2,8)):
            n=rng.randrange(2,5)
            menu.append((law(n),law(n)))
        check(menu)
    weights,worst=check(demo())
    need(weights=={0:F(1,2),1:F(1,2)} and worst==F(3,35),"guide example")
    menus=[edge_menu(),[(y,x) for x,y in edge_menu()]]
    for m in menus:
        check(m)
    edge=parse_menu([[["97/250","153/250"],[0,1]],
                     [["73/100","27/100"],["21/100","79/100"]],
                     [[1,0],["31/50","19/50"]]])
    for m in (edge,[(q,p) for p,q in edge]):
        check(m)
    for j in range(101):
        p=F(j,100)
        check([([p,1-p],[1-p,p])])
        check([([p,1-p],[one,zero]),([one,zero],[p,1-p])])
    need(tents([([one],[one])])[1]=='small','one-symbol menu')
    check([([one,zero],[zero,one])])
    for d,z in ((F(19,100),F(27,100)),(F(2071,10000),F(2928,10000))):
        m=[([2*d,1-2*d],[zero,one]),
           ([F(1,2)+z,F(1,2)-z],[F(1,2)-z,F(1,2)+z]),
           ([one,zero],[1-2*d,2*d])]
        w,g=check(m)
        need(w=={0:F(1,2),2:F(1,2)},"two boundary contacts")
        need(g==z-d,"interior loss")
    need(set(counts)=={"small","one","left","right","both","inner"},"case coverage")
    print("Exact all-prior comparisons:",sum(counts.values()),dict(counts))


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    choice=cli.add_mutually_exclusive_group()
    choice.add_argument("--menu",type=Path)
    choice.add_argument("--example",action="store_true")
    opt=cli.parse_args()
    if opt.menu or opt.example:
        menu=parse_menu(json.loads(opt.menu.read_text(encoding="utf8"))) if opt.menu else demo()
        weights,case=tents(menu)
        gap=verify(menu,weights)
        print("case",case)
        for i,x in sorted(weights.items()):
            print("query",i+1,"probability",x,"approximately",round(float(x),8))
        print("worst loss over all posteriors:",gap,"or",round(100*float(gap),6),"points")
    else:
        regression()


if __name__=="__main__":
    main()
