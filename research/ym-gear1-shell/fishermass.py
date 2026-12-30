"""Integer neighbor-ratio certificates and scalar comparison at chord .03."""
from itertools import product,combinations_with_replacement
from fractions import Fraction as Q
from functools import lru_cache
def need(x):
    if not x:raise ArithmeticError()
def nat(x):return (x[0],)+tuple(sorted(map(abs,x[1:])))
def step(s,i,d):
    return nat(s[:i]+(s[i]+d,)+s[i+1:])
def graph(n):
    X=[(a,)+t for a in range(-n,n+1)for t in combinations_with_replacement(range(n+1),3)]
    index={z:i for i,z in enumerate(X)}
    adj=[[index.get(step(z,i,d),len(X))for i,d in product(range(4),(-1,1))]for z in X]
    side=[j for j,p in enumerate(adj)if len(X)in p]
    return X,adj,side,index
graph=lru_cache(None)(graph)
def stencil(n,R,Bh,Bl,extra=10**9,K=10**18,maxit=400,rate=70):
    X,adj,side,index=graph(n)
    demand=[0]*len(X)
    demand[index[0,0,0,0]]=-R*K
    demand[index[1,0,0,0]]=1000*K
    T=[0]*(len(X)+1)
    for it in range(maxit):
        d=0
        for i,(a,b,c,e,f,g,h,j)in enumerate(adj):
            v=T[a]+T[b]+T[c]+T[e]+T[f]+T[g]+T[h]+T[j]+demand[i]+extra
            v=(10000*v)//(80000-Bh)if v>0 else (10000*v)//(80000+Bl)
            v+=(v-T[i])*rate//100
            d=max(d,abs(v-T[i]));T[i]=v
        if d<extra//10:break
    check=max(T[k]for k in side)
    err=min(10000*(8*T[i]-sum(T[j]for j in ls)-demand[i])-max(Bh*T[i],-Bl*T[i])for i,ls in enumerate(adj))
    print(n,R,Bh,Bl,it,len(X),check,err,flush=True)
    return check<0 and err>0
if __name__=='__main__':
    a=Q('.37175');z=Q('.42');m=Q('.03');G=Q('.074184')
    N2=24*Q('3.141593')**2/11
    M=m*Q('2.44949')
    need((M/m)**2>6 and a>(1+z)*M/6)
    need((a-(1+z)*M/6)**3>4*(1+z)**3*G**2*a*N2/(27*z))
    need((1+z)*M/a<Q('.2808') and z*M/a<Q('.0831'))
    s=Q('2.4494897')
    root=Q('.861608')
    need(s*s<6 and root**2>Q(2,3)*(1+Q('.09843924')+m/2+m*m/8))
    q=s/8/(1+m/2)/(root+m*m/(2-m*m))**2
    R=Q('1.816')
    upper=a*(1+R)**2/(4*R)
    print("upper",upper,"<",q,"lower")
    need(upper<Q('.40583')<Q('.40592')<q)
    top=0
    for n,hi,lo in [(10,2808,370),(12,2438,650),(13,2158,831)]:
        need(top+hi==2808 and lo>top)
        need(stencil(n,1816,hi,lo))
        top=lo
    need(top==831)
