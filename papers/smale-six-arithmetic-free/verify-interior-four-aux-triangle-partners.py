"""Exact finite-field nonidentity witnesses for a four-auxiliary ordinary triangle."""
from itertools import permutations
from pathlib import Path
from runpy import run_path
from sympy import GF
from sympy.polys.rings import ring

BASE = run_path(str(Path(__file__).with_name('verify-interior-k4-multiple-partners.py')))
P = 1009

def four_aux(P,m,N,collision_index):
 inv=lambda x:pow(int(x)%P,-1,P)
 R,p,t=ring('p,t',GF(P))
 zA=2*N[4]*inv(m[4])%P
 z=[0,zA,t,-((m[1]+m[4])*zA+m[2]*t)*inv(m[3])]
 L=[sum(m[1:]),m[1]+m[4],m[2],m[3]]
 D=[N[i]-m[i]*z[i]*inv(2) for i in range(4)]
 Q=sum((D[i]*z[i]-L[i]*z[i]**2 for i in range(1,4)),R.zero).drop(p)
 H=zA*(t-z[3]); X=p*H; Y=D[0]*zA*t - L[0]*zA*t*z[3] - p*t*(zA-z[3])
 G=[x*H for x in D]
 data=[(0,1,X),(0,2,Y),(0,3,G[0]-X-Y),(1,2,-G[3]-X-Y),(1,3,G[1]+G[3]+Y),(2,3,G[2]+G[3]+X)]
 F=[R.zero]*4
 for i,j,U in data:
  W=U**3*(z[i]-z[j])*inv((m[i]*m[j])**2);F[i]+=W;F[j]-=W
 assert all(f.degree(p)==3 for f in F)
 assert Q.degree()==2
 collision={2:z[2]-zA, 3:z[3]-zA, 4:z[2]-z[3]}
 GCD=Q if collision_index is None else Q.exquo(collision[collision_index].drop(p))
 assert GCD.degree()==(2 if collision_index is None else 1)
 for f in F[1:]:GCD=GCD.gcd(F[0].resultant(f))
 assert GCD.degree()==0, (m,N,collision_index,str(GCD))


def main():
    for split,a,b,e,f,o,h in ((False,2,2,3,10,223,974),(True,2,2,3,4,195,300)):
        L=a+e+(0 if split else f)
        T=b+(f if split else 0)
        S=L+T
        assert (b*b*T*h**3-a*a*L)%P==0
        assert (o*o*S*(1+h)**3-a*a*L)%P==0
        assert (o*h*b*T*S*(1+h))%P!=0
        inv=lambda x:pow(x%P,-1,P)
        x=T*inv(S)%P
        th=h*inv(1+h)%P
        l=(x-th)*inv(2*L)%P
        r=-(x-th)*inv(2*T)%P
        m=[o,a,b,e,f]
        N=[P-1,(1-th+a*l)%P,(th+b*r)%P,e*l%P,f*(r if split else l)%P]
        assert sum(N)%P==0 and 0 not in N
        assert all((N[i]+N[j])%P for i in range(5) for j in range(i))
        original_row=[0,1,2,1,2 if split else 1]
        count=[0,0,0]
        for ix in permutations(range(5)):
            if ix[2]>ix[3]:
                continue
            boundary=None
            if ix[0]==0 and ix[4] in (3,4) and original_row[ix[1]]==original_row[ix[4]]:
                pairs=[j for j in (2,3) if original_row[ix[j]]==original_row[ix[4]]]
                if len(pairs)==1:
                    boundary=pairs[0]
                elif len(pairs)==0 and original_row[ix[2]]==original_row[ix[3]]:
                    boundary=4
            four_aux(P,[m[i] for i in ix],[N[i] for i in ix],boundary)
            count[0]+=1
            count[1]+=int(boundary is not None)
        for absent in (0,1):
            for ix in permutations(range(5)):
                placement=dict(zip([i for i in range(6) if i!=absent],ix))
                for free in (17,23,29):
                    masses=[m[placement[i]] if i in placement else free for i in range(6)]
                    normals=[N[placement[i]] if i in placement else 0 for i in range(6)]
                    try:
                        if BASE['two_triangle_witness'](P,masses,normals)==(3,0):
                            break
                    except (AssertionError,ZeroDivisionError):
                        continue
                else:
                    raise AssertionError((split,absent,ix))
                count[2]+=1
        assert count==[60,2 if split else 4,240], (split,count)
        print(split,count,flush=True)


if __name__=='__main__':
    main()
