# enumerate 8-point cyclotomic planar all-even sets for n = 13, 14 (up to dihedral symmetry)
import itertools
from cyc import embed, violated
for n in (13,14):
    P=embed(n,[1]); reps=set()
    for J in itertools.combinations(range(n),8):
        v=violated(P,list(J),maxdim=1)
        if len(v)==0:
            orb=[]
            for s in range(n):
                for sg in (1,-1):
                    orb.append(tuple(sorted((sg*j+s)%n for j in J)))
            reps.add(min(orb))
    print(n,sorted(reps))
