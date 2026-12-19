# king grid (Chebyshev metric), radius-r locating-dominating codes on torus Z^2/<(a,0),(c,d)>
def ball(r): return {(x,y) for x in range(-r,r+1) for y in range(-r,r+1)}
def build(r,a,c,d,kind='LD'):
    N=a*d
    def red(p):
        x,y=p; k=y//d; j0=y-k*d; x2=x-k*c; return (x2%a)*d+j0
    B=ball(r); B2=ball(2*r)
    clauses=set()
    for i in range(a):
        for j in range(d):
            v=(i,j); Nv={(i+b[0],j+b[1]) for b in B}
            clauses.add(frozenset(red(w) for w in Nv))
            for t in B2:
                if t==(0,0): continue
                u=(i+t[0],j+t[1]); Nu={(u[0]+b[0],u[1]+b[1]) for b in B}
                S={red(w) for w in (Nu^Nv)}
                if kind=='LD': S|={red(u),red(v)}
                clauses.add(frozenset(S))
    return N,red,clauses
