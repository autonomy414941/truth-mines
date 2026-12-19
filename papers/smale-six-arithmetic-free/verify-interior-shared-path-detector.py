"""Exact modular nonidentity witnesses on the shared-label path detector."""
from itertools import permutations,combinations
from runpy import run_path
from pathlib import Path
V=run_path(str(Path(__file__).with_name("verify-interior-six-aux-triangle-partners.py")))
P=1009
inv=lambda x:pow(int(x)%P,-1,P)
sq={i*i%P:i for i in range(1,P//2+1)}
def triangle(x,y,theta):
    A=x*x*(1+theta)**3%P
    B=y*y*theta**3%P
    h2=A*B*inv(B-A)%P
    h=sq[h2]
    alpha=-h2*inv(B)%P
    return h,alpha,[-1-theta,theta,1]
def sample(x,y,v,theta,psi):
    h,alpha,U=triangle(x,y,theta)
    j,beta,V=triangle(x,v,psi)
    Y=(y+h*alpha)%P; Z=(v+j*beta)%P
    S=x+y+h+v+j
    e=Y*Z*inv(S-Y-Z)%P
    r=-Z*inv(e)%P;k=-Y*inv(e)%P
    s=(1+alpha*(r-1))%P;l=(1+beta*(k-1))%P
    assert ((r-1)*(k-1)*e-(S+e))%P==0
    mu=h*inv(U[1]*inv(s-1)+U[0]*inv(s-r))%P
    nu=j*inv(V[1]*inv(l-1)+V[0]*inv(l-k))%P
    assert (mu*(U[2]*inv(r-1)+U[0]*inv(r-s))-e*k-y)%P==0
    assert (nu*(V[2]*inv(k-1)+V[0]*inv(k-l))-e*r-v)%P==0
    for mm,zz,uu in (([x,y,h],[1,r,s],U),([x,v,j],[1,k,l],V)):
        assert sum(uu)==0
        cube=[uu[i]**3*(zz[k]-zz[l])*mm[i]**2%P
              for i,k,l in ((0,1,2),(1,2,0),(2,0,1))]
        assert len(set(cube))==1 and cube[0]
    m=[x,y,h,v,j,e]
    n=[(x*inv(2)-mu*U[0]-nu*V[0])%P,(y*r*inv(2)-mu*U[1])%P,(h*s*inv(2)-mu*U[2])%P,
       (v*k*inv(2)-nu*V[1])%P,(j*l*inv(2)-nu*V[2])%P,e*r*k*inv(2)%P]
    assert sum(n)%P==0
    return m,n
def main():
    samples=[sample(2,3,5,2,psi) for psi in (5,6,7,8,11)]
    assert all(all(m) and all(n) for m,n in samples)
    # Positive control: the detector admits the original role assignment.
    assert not V["path_polynomials"](P,*samples[0],0)
    subset_count=0
    for size in range(1,6):
        for ix in combinations(range(6),size):
            assert any(sum(n[i] for i in ix)%P for _,n in samples),ix
            subset_count+=1
    assert subset_count==62
    path_count=0
    for ix in permutations(range(6)):
        if {ix[0],ix[5]}=={0,5}:
            continue
        for m,n in samples:
            try:
                if V['path_polynomials'](P,[m[i] for i in ix],[n[i] for i in ix],0):
                    break
            except (ZeroDivisionError,AssertionError,ValueError):
                continue
        else:
            raise AssertionError(ix)
        path_count+=1
    assert path_count==672
    for f in ('cubic','cube_mix'):
        count=0
        for ix in permutations(range(6)):
            for m,_ in samples:
                try:
                    if V[f]([m[i] for i in ix]):
                        break
                except ValueError:
                    continue
            else:
                raise AssertionError((f,ix))
            count+=1
        assert count==720
    print(f"F_{P}: {subset_count} subset sums, {path_count} changed centre/extra role assignments, and 720 assignments each of two mixed-path mass equations")


if __name__=='__main__':
    main()
