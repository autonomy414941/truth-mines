import itertools
GRIDS={'sq':[(1,0),(-1,0),(0,1),(0,-1)], 'tri':[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)]}
def ball(g,r):
    B={(0,0)}; fr={(0,0)}
    for _ in range(r):
        nf=set()
        for p in fr:
            for d in GRIDS[g]:
                q=(p[0]+d[0],p[1]+d[1])
                if q not in B: nf.add(q)
        B|=nf; fr=nf
    return B
def build(g,r,a,c,d):
    # lattice <(a,0),(c,d)>, domain [0,a)x[0,d)
    N=a*d
    def red(p):
        x,y=p; k=y//d; j0=y-k*d; x2=x-k*c; return (x2%a)*d+j0
    B=ball(g,r); B2=ball(g,2*r)
    clauses=set()
    for i in range(a):
        for j in range(d):
            Nv={(i+b[0],j+b[1]) for b in B}
            clauses.add(frozenset(red(w) for w in Nv))
            for t in B2:
                if t==(0,0): continue
                u=(i+t[0],j+t[1]); Nu={(u[0]+b[0],u[1]+b[1]) for b in B}
                clauses.add(frozenset(red(w) for w in (Nu^Nv)))
    return N,red,clauses
