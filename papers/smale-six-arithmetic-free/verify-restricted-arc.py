"""Dyadic verification of the ordered restricted discriminant arc."""
from collections import Counter
from pathlib import Path
from runpy import run_path

lib = run_path(str(Path(__file__).with_name("verify-restricted-cubic-site.py")))
I, J, R, Q, check, Impossible = (lib[k] for k in ("I", "J", "R", "Q", "check", "Impossible"))
zero = I(0)
third = I(1)/3
cut = I(7)/15
cusp = I(".2149", ".2151")
bary_bound = I(".03", ".64")
radius_bound = I(".10", ".71")


def val(x):
    return x.x if isinstance(x, J) else x


def clip(x, b):
    if isinstance(x, J):
        return J(x.x.clip(b), x.d0, x.d1)
    return x.clip(b)


def model(x, y, trim):
    coords = [1-x-y, x, y]
    if trim:
        coords = [clip(z, bary_bound) for z in coords]
    gs = [(x+y/2,y+x/2), (x-1+y/2,y+(x-1)/2),
          (x+(y-1)/2,y-1+x/2)]
    rs = [(1-coords[i]).sq()-coords[(i+1)%3]*coords[(i+2)%3] for i in range(3)]
    if trim:
        rs = [clip(r, radius_bound) for r in rs]
    r3 = [r*r.sqrt() for r in rs]
    mass = [z*rr/(1-rr) for z,rr in zip(coords,r3)]
    ws = [z/(1-rr)/r for z,rr,r in zip(coords,r3,rs)]
    h11 = -1+3*sum(w*g[0].sq() for w,g in zip(ws,gs))
    h12 = -J(".5")+3*sum(w*g[0]*g[1] for w,g in zip(ws,gs))
    h22 = -1+3*sum(w*g[1].sq() for w,g in zip(ws,gs))
    det = h11*h22-h12.sq()
    a,b = -h22-h12,h11+h12
    v = [g[0]*a+g[1]*b for g in gs]
    C = [(1/rr-1)*u for rr,u in zip(r3,v)]
    norm = a.sq()+a*b+b.sq()
    cubic = sum(w*(9*u*norm-15*u*u.sq()/r) for w,u,r in zip(ws,v,rs))
    return det,C,cubic,mass


def classify(x,y):
    if y.b<x.a or x.a+2*y.a>Q:
        return "order"
    U=(1-x-y).sq()+x.sq()+y.sq()
    if U.a>cut.b:
        return "outside"
    try:
        D,C,cubic,mass = model(J(x,1,0),J(y,0,1),True)
    except Impossible:
        return "clip"
    if U.b>=cut.a:
        return "boundary" if D.x.b<0 else None
    if not D.x.zero():
        return "det"
    if ((x-third)*D.d0+(y-third)*D.d1).b>=0:
        return None
    C0,C1,C2=C
    if min((C1-C0).x.a,(C1-C2).x.a)<=0:
        return None
    if cubic.x.zero():
        if not (cusp.a<=min(x.a,y.a) and max(x.b,y.b)<=cusp.b):
            return None
        # The existing local contraction gives uniqueness inside this box.
        total=sum(mass)
        if (min((z-I(".11")*total).x.a for z in mass)<=0 or
            max((z-I(".45")*total).x.b for z in mass)>=0 or
            max((z-I(".42")*total).x.a for z in mass)<=0):
            return None
    if (C1+C2-2*C0).x.a>0:
        return "strict"
    if y.a<=x.b and y.b-x.a < I(".006").a:
        try:
            _,C,_,_=model(J(x,0,0),J(R(x.a,y.b),0,1),False)
        except (Impossible,RuntimeError):
            return None
        if (C[1]+C[2]-2*C[0]).d1.a>0:
            return "diagonal"
    return None


def certify():
    centre,*_ = model(J(third),J(third),True)
    check(centre.x.a>0)
    box=I(".03",".64")
    todo=[(box,box,0)]
    counts=Counter()
    depth_max=0
    while todo:
        x,y,depth=todo.pop()
        why=classify(x,y)
        if why:
            counts[why]+=1
            depth_max=max(depth_max,depth)
            continue
        if depth>=46:
            raise RuntimeError(f"unresolved box at depth {depth}: {x}, {y}")
        if x.b-x.a>=y.b-y.a:
            m=(x.a+x.b)//2
            todo.extend([(R(x.a,m),y,depth+1),(R(m,x.b),y,depth+1)])
        else:
            m=(y.a+y.b)//2
            todo.extend([(x,R(y.a,m),depth+1),(x,R(m,y.b),depth+1)])
    print("ordered arc terminal boxes:",sum(counts.values()),"max depth:",depth_max)
    print(dict(counts))
    check(dict(counts)=={"order":759,"det":30523,"strict":22723,"boundary":341,
                         "outside":205,"diagonal":16})
    check(depth_max==40)
    return counts


if __name__=="__main__":
    certify()
