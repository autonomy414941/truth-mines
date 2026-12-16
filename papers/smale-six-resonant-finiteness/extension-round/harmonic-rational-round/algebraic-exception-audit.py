"""Exact factoring plus isolations for the possible algebraic exceptions."""
import runpy,sys,time,hashlib
from pathlib import Path
G=runpy.run_path(str(Path(__file__).with_name('fast-eliminants.py')))
S=G['S'];get=G['getres'];tests=G['base']['tests']
clean=G['base']['clean']
K=[]
for t in tests:
    if t[0].startswith('S4') or t[0] in ('P11','C1'):K.append(t)
for i in ([int(sys.argv[1])] if len(sys.argv)>1 else range(4)):
 for t in K:
    st=time.monotonic(); r=clean(get(i,t))
    F=r.factor_list()[1]
    details=[]
    for f,k in F:
      sha=hashlib.sha256(','.join(map(str,f.all_coeffs())).encode()).hexdigest()
      roots=f.intervals(eps=S.Rational(1,2**20),inf=0,sup=1)
      details.append((f.degree(),k,sha,roots))
    print(i,t[0],details,'secs',round(time.monotonic()-st,3),flush=True)
