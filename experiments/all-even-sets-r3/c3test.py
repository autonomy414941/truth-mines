import random, itertools
from c3 import C3Search, rot, canon_dir
from cegar import cross, dot, prim
random.seed(5)
srch0=C3Search(2)
bad=0
for trial in range(40):
    srch=C3Search(2, threads=1)
    reps=list(range(1,srch.norb+1))
    chosen=set(random.sample(reps, random.randint(2,12)))
    S=[p for p in srch.pts if srch.orb[p] in chosen]
    # pick random directions
    dirs=[tuple(random.randint(-2,2) for _ in range(3)) for _ in range(6)]
    dirs=[d for d in dirs if d!=(0,0,0)]
    cons=[]
    for d in dirs:
        for kind in ('line','plane'):
            dd=canon_dir(d)
            if kind=='line': cnt=len(set(cross(p,dd) for p in S))
            else: cnt=len(set(dot(p,dd) for p in S))
            cons.append(((kind,d),cnt%2))
    ok=[c for c,par in cons if par==0]; badc=[c for c,par in cons if par==1]
    srch.s=__import__('pycryptosat').Solver(threads=1); srch.added=set()
    for c in ok: srch.add(c)
    assum=[v if v in chosen else -v for v in reps]
    sat,_=srch.s.solve(assum)
    if not sat: bad+=1; print('ERR: should be SAT', trial)
    if badc:
        srch.add(badc[0]); sat,_=srch.s.solve(assum)
        if sat: bad+=1; print('ERR: should be UNSAT',trial)
print('errors',bad)
