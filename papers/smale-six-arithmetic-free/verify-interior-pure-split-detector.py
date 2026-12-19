"""Exact normal-subset and rivalry witnesses for the pure split O6 detector."""
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path

V=run_path(str(Path(__file__).with_name("verify-interior-six-aux-triangle-partners.py")))
P=1009
inv=lambda x:pow(x%P,-1,P)
sq={i*i%P:i for i in range(1,P//2+1)}


def triangle(x,alpha,theta):
    h2=x*x*(1-alpha)*(1+theta)**3%P
    y2=-h2*inv(alpha*theta**3)%P
    h,y=sq[h2],sq[y2]
    W=[-1-theta,theta,1]
    cube=[W[i]**3*di*mi**2%P for i,(di,mi) in
          enumerate(zip((1-alpha,alpha,-1),(x,y,h)))]
    assert len(set(cube))==1 and cube[0]
    return [x,y,h],W,(W[1]*inv(alpha)+W[0]*inv(alpha-1))%P


def sample(alpha,theta,psi):
    a,U,fu=triangle(2,alpha,theta)
    b,V,fv=triangle(3,alpha,psi)
    nu=-fu*inv(fv)%P
    assert nu
    n=[-v%P for v in U]+[-nu*v%P for v in V]
    assert sum(n[:3])%P==sum(n[3:])%P==0
    return a+b,n


def main():
    S=[sample(2,2,psi) for psi in (3,4,5,6,7,8,9,14)]
    assert all(all(m) and all(n) for m,n in S)
    count=0
    for size in range(1,6):
        for ix in combinations(range(6),size):
            if ix in ((0,1,2),(3,4,5)):continue
            assert any(sum(n[i] for i in ix)%P for _,n in S),ix
            count+=1
    assert count==60
    for name in ("cubic","cube_mix"):
        count=0
        for ix in permutations(range(6)):
            for m,_ in S:
                try:
                    if V[name]([m[i] for i in ix]):break
                except ValueError:pass
            else:raise AssertionError((name,ix))
            count+=1
        assert count==720
    print(f"F_{P}: pure split detector, 60 normal subsets and 720 assignments of each rival mass equation")


if __name__=="__main__":
    main()
