"""Independent integer Cramer elimination for dimension at most three."""
from fractions import Fraction
from itertools import combinations
from math import lcm

def intersect(rows, fixed=None):
    d=len(rows[0])-1 if rows else 0
    if d not in (2,3):raise ValueError('dimension',d)
    if d==2:
        for (a,b,c),(p,q,r) in combinations(rows,2):
            det=a*q-b*p
            if det:yield -c*q+b*r,-a*r+c*p,det
    else:
        for i,(a,b,c,r) in enumerate(rows):
            F=not fixed or (a,b,c,r) in fixed
            for j in range(i+1,len(rows)):
                u,v,w,s=rows[j]
                H=F or (u,v,w,s) in fixed
                A=b*w-c*v; B=c*u-a*w; C=a*v-b*u
                if not (A or B or C):continue
                for x,y,z,t in rows[j+1:]:
                    if not H and (x,y,z,t) not in fixed:continue
                    D=A*x+B*y+C*z
                    if D:
                        yield (-r*(v*z-w*y)+b*(s*z-w*t)-c*(s*y-v*t),
                               -a*(s*z-w*t)+r*(u*z-w*x)-c*(u*t-s*x),
                               -a*(v*t-s*y)+b*(u*t-s*x)-r*(u*y-v*x),D)

def positive_candidates(slopes,rows,fixed=None):
    scale=lcm(*(v.denominator for row in slopes for v in row))
    slopes=[tuple(int(v*scale) for v in row) for row in slopes]
    out=set()
    for vals in intersect(rows,fixed):
        dd=vals[-1]*scale
        if dd<0:
            vals=tuple(-v for v in vals)
            dd=-dd
        y=tuple(sum(a*b for a,b in zip(s,vals)) for s in slopes)
        if not all(0<v<dd for v in y):continue
        out.add((tuple(Fraction(v,vals[-1]) for v in vals[:-1]),tuple(Fraction(v,dd) for v in y)))
    return out
