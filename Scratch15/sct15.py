from loc15 import *
from itertools import product
def gp_calc_data():
    R=[]
    for W in [w[0] for w in curves()[:7]]+[[0,0,0,-1513**2,0]]:
        a1,a2,a3,a4,a6=W
        d6=a3*a3+4*a6;d4=a1*a3+2*a4;d2=a1*a1+4*a2
        D=-d2*d2*(d2*d6-d4*d4)//4 - 8*d4**3 - 27*d6*d6 + 9*d2*d4*d6
        m=abs(D)
        p=2;root=[]
        while p*p<=m:
            if m%p==0:
                root.append(p)
                while m%p==0:m//=p
            p+=1
        if m>1:root.append(m)
        R.append([W,[[p,[(p*v+1)/(p+1) for v in masses(residual(W),p)]] for p in root]])
    Path('loc15.gp').write_text('data='+str(R).replace('Fraction(', 'Q(').replace('Q(','Div(').replace('Div(','f(')+';')
    return R
def tests():
    laws=[]
    for W,D,P in curves()[:8]:
        for a,b in product(range(-24,25),range(1,25)):
            if gcd(a,b)>1:continue
            D=F(W,a,b)
            if D<=0:continue
            laws.append(D)
    code='V='+str(laws)+';\nfor(i=1,#V,print(coredisc(V[i],1)))\n'
    seen=set(); k=0;n=0
    for D,line in zip(laws,run_gp(code).splitlines(),strict=True):
        d,f=json.loads(line)
        assert D==d*f*f
        if d==1:n+=1
        for p in (2,3,5,7,11):
            chi={0:0,1:1,5:-1}[d%8] if p==2 and d%2 else 0 if p==2 or d%p==0 else (1 if pow(d,(p-1)//2,p)==1 else -1)
            m=0
            while f%p**(m+1)==0:m+=1
            key=(p,m,chi,D%(4*p**min(2*m+2,4)))
            if key in seen:continue
            seen.add(key)
            s=lambda j: (p**(j//2) if not (j%2) else -chi*p**(j//2)) if 0<=j<=2*m else 0
            # local root series times (1-chi*X) = (1+X) S
            r=1
            for j in range(1,15):
                if p**j>1500:break
                r=chi*r+s(j)+s(j-1)
                assert r==rho(D,p**j),(D,d,f,p,j,r,rho(D,p**j))
                k+=1
            if d==1: assert sum(s(j) for j in range(2*m+1))==p**m
    print(len(laws),'positive values',n,'squares',len(seen),'classes',k,'local tests')
if __name__=='__main__':gp_calc_data();tests()
