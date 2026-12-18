import sympy as S,json
from sympy.polys.rings import ring
H=S.I*S.sqrt(3)
K=S.QQ.algebraic_field(H)
R,X,Y=ring("X,Y",K)
om=K.from_sympy((-1+H)/2)
T=X+om;U=Y+om**2
P=(1+T*T)*T**3*(1-U*U)**2*(T*T-U*U)**2+(1+U*U)*U**3*(1-T*T)**2*(T*T-U*U)**2+(T*T+U*U)*T**3*U**3*(1-T*T)**2*(1-U*U)**2
entries=[]
for (a,b),coef in sorted(P.items()):
 w=coef.to_list(); v=(0,0) if not w else (0,w[0]) if len(w)==1 else (w[0],w[1])
 entries.append([a,b,int(v[1]*65536),int(v[0]*65536)])
 assert v[0]*65536==entries[-1][3] and v[1]*65536==entries[-1][2]
assert len(entries)==95
d={(a,b):(r,i) for a,b,r,i in entries}
assert d.get((0,0),(0,0))==(0,0)
assert d[(1,0)]==d[(0,1)]==(-27*65536,0)
assert d[(2,0)]==(99*65536,99*65536)
assert d[(1,1)]==(9*65536,0)
assert d[(0,2)]==(99*65536,-99*65536)
from pathlib import Path
from subprocess import run
import sys
name=("verify-coorbital-common-phase-global-dyadic.js" if "--dyadic" in sys.argv
      else "verify-coorbital-common-phase-global.js")
run(["node",str(Path(__file__).with_name(name))],
    input=json.dumps(entries),text=True,check=True)
