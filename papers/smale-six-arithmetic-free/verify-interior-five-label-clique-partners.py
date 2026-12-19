"""K4+A4 versus the five-label triangle without an origin."""
from itertools import permutations
from pathlib import Path
from runpy import run_path

HERE=Path(__file__).parent
V=run_path(str(HERE/'verify-interior-six-aux-triangle-partners.py'))
W=run_path(str(HERE/'verify-interior-four-aux-triangle-partners.py'))
P=1009


def main():
    samples=[]
    for c in ((3,1,2),(4,1,2),(5,2,3),(6,1,3),(7,2,4)):
        try:
            m,n=V['sample'](c,0,100)
        except (AssertionError,ValueError):
            continue
        # Merge the two split auxiliary labels back into a single row mass.
        M=m[:3]+[(m[3]+m[4])%P,m[5]]
        N=n[:3]+[(n[3]+n[4])%P,n[5]]
        if all(M) and all(N):
            samples.append((M,N))
    tested=0
    for ix in permutations(range(5)):
        if ix[2]>ix[3]:
            continue
        for m,n in samples:
            try:
                W['four_aux'](P,[m[i] for i in ix],[n[i] for i in ix],None)
            except (AssertionError,ZeroDivisionError):
                continue
            break
        else:
            raise AssertionError(ix)
        tested+=1
    assert tested==60
    print(f"F_{P}: {tested} five-label clique role witnesses, conic degree 2, cubic degree 3, gcd one")


if __name__=='__main__':
    main()
