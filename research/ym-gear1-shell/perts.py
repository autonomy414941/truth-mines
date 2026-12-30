"""Descriptive Wilson diagnostics for the thin contours and electric averages.
Run from the directory containing perim.cpp. No solver, no third-party imports.
"""
from collections import defaultdict
from statistics import fmean
from subprocess import run
import sys

def show(raw):
    bins=defaultdict(list)
    for line in raw.splitlines():
        w=line.split()
        if len(w)<=2: continue
        if len(w)!=12:raise ValueError(line)
        g,d,n,b,seed=w[:5]
        bins[g,int(d),int(n),int(b),int(seed)].append(list(map(float,w[6:])))
    for (g,d,n,b,seed),v in bins.items():
        a,c,q,l,p,r=map(fmean,zip(*v))
        upper=((1+(4 if g=='SU2' else 2)/b)**n-1)/n**(d-2)
        print(g,d,n,b,seed,len(v),*(f'{z:.7g}' for z in (a,c,q,l,p,r,upper)),flush=True)
if __name__=='__main__':
    if len(sys.argv)>1:
        for f in sys.argv[1:]:show(open(f).read())
    else:
        run(['g++','-O3','-std=c++17','perim.cpp','-o','perim'],check=True)
        for d in (0,1,2):
            for n in (6,8):
                z=run(['./perim',str(d),str(n),'72','36','817265'],check=True,text=True,capture_output=True)
                show(z.stdout)
