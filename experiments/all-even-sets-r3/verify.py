import sys, itertools, math
from fractions import Fraction
def allvals_count(S,u): return len(set(sum(a*b for a,b in zip(p,u)) for p in S))
def check3(S):
    S=[tuple(p) for p in S]
    if len(S)%2: return ('size odd',len(S))
    diffs=set()
    for a in S:
        for b in S:
            if a!=b: diffs.add(tuple(y-x for x,y in zip(a,b)))
    diffs=list(diffs)
    # plane normals from pairs of differences
    bad=[]
    for a in diffs:
        for b in diffs:
            n=(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
            if n!=(0,0,0) and allvals_count(S,n)%2: bad.append(('plane',n)); return bad
    # line directions: generic u perpendicular to d: count lines parallel to d
    for d in diffs:
        lines=set()
        for p in S:
            c=(p[1]*d[2]-p[2]*d[1],p[2]*d[0]-p[0]*d[2],p[0]*d[1]-p[1]*d[0])
            g=0
            lines.add(c)
        if len(lines)%2: bad.append(('line',d)); return bad
    return 'OK'
