"""Fast exact elimination plus modular certificates against rational roots."""
import runpy,sys,time,hashlib,functools
from pathlib import Path
base=runpy.run_path(str(Path(__file__).with_name('harmonic-eliminants.py')))
S,ZZ,s,x=map(base.get,('S','ZZ','s','x'))
def X(p):
    return S.Poly(p,x,s,domain=ZZ)
@functools.lru_cache(None)
def shape(i):
  P=base['P']
  A,B,C=map(X,tuple(P[j] for j in ([1,0,2],[0,1,2],[0,2,1])[i-1]))
  Xx=X(x); T=Xx**2*(1+Xx)**2
  D=(A+B)*T+C*(Xx**2-(1+Xx)**2)
  H=A*B*Xx*(1+Xx)+B*C*(1+Xx)+A*C*Xx
  E=Xx*D+A*(T-Xx**2)-(B+C)*(1+Xx)**2
  return E,H**3,D*Xx*(1+Xx)
def getres(i,test):
  if not i:return base['getres'](i,test)
  tag,kind,A,B=test
  E,n,d=shape(i)
  u,v=[X(j) for j in S.fraction(S.cancel(A))]
  if kind=='sum':
    r,z=[X(j) for j in S.fraction(S.cancel(B))]
    F=v*z
    q=(n*F-d*(u*z+r*v))**3-27*u*r*F**2*n*d*d
  elif kind=='single':
    q=n*v-d*u
  else:
    q=(n*v)**2-56*n*v*d*u+676*(d*u)**2
  return E.resultant(q)
def modular(r):
    cs=[int(a) for a in r.all_coeffs()]
    def Horner(a,cs,p):
        v=0
        for c in cs:v=(v*a+c)%p
        return v
    for p in S.primerange(2,200):
        if cs[0]%p==0 or cs[-1]%p==0:continue
        mod=[c%p for c in cs]
        if all(Horner(a,mod,p) for a in range(p)):
            return p
    return None
def check(i,t):
    st=time.monotonic()
    r=base['clean'](getres(i,t))
    assert not r.is_zero
    pp=modular(r)
    if pp is None:
        roots=r.ground_roots()
        how='roots='+str(dict(roots))
        relevant=[a for a in roots if 0<a<1]
    else:how='prime='+str(pp); relevant=[]
    sha=hashlib.sha256(','.join(map(str,r.all_coeffs())).encode()).hexdigest()
    print(i,t[0],r.degree(),how,'relevant='+str(relevant),sha,
            round(time.monotonic()-st,3),flush=True)
    return relevant
if __name__=='__main__':
    found={}
    for i in ([int(sys.argv[1])] if len(sys.argv)>1 else range(4)):
        for t in base['tests']:
            if len(sys.argv)>2:
                if sys.argv[2]=='reduced':
                    if not (t[0].startswith('S4') or t[0] in ('P11','C1')):continue
                elif t[0]!=sys.argv[2]:continue
            out=check(i,t)
            if out:found[i,t[0]]=out
    print('candidates:',found,flush=True)
