"""Independent finite checks for the parity-mask classification."""
from fractions import Fraction as Q
from itertools import product

def require(cond, message):
    if not cond:
        raise ValueError(message)

def parity(A):
    return tuple((A[i-1]+A[i])%2 for i in range(len(A)))

def feasible(m):
    return sum(not v for v in m)<=1

def repairs(d,odd):
    return [m for m in product(range(3),repeat=d) if feasible(m) and parity(m)==odd]

def validate():
    for d in (4,5):
        states=0
        for odd in product(range(2),repeat=d):
            if sum(odd)%2:
                continue
            B=max((p for p in product(range(2),repeat=d) if parity(p)==odd),key=sum)
            t=B.count(0)
            picks=[i for i,v in enumerate(B) if not v] or [None]
            M=[tuple(1 if v else 2*int(e!=i) for e,v in enumerate(B)) for i in picks]
            require(all(parity(m)==odd and feasible(m) for m in M),"valid connected patch")
            require(all(sum(m[i] for m in M)<=len(M) for i in range(d)),"conditional cap")
            states+=1
        print("PASS universal parity states",d,states)
    for d in (6,7,8,9):
        odd=tuple(int(i in (0,d//2)) for i in range(d))
        M=repairs(d,odd); val=min(map(sum,M))
        require(val==(d-d//2)+2*(d//2-1),"far pair bound")
        if d!=7:
            require(Q(val)>Q(4,3)*(d-1),"strict obstruction")
    pairs=[(0,3),(1,4),(2,5),(3,6)]
    w=[Q(9,50),Q(8,25),Q(8,25),Q(9,50)]
    require(all(sum(p for p,e in zip(w,pairs) if u in e)<=Q(8,21) for u in range(7)),"old cap")
    for pair in pairs:
        R=repairs(7,tuple(int(i in pair) for i in range(7)))
        require(min(map(sum,R))==8 and all(m[6]==1 for m in R if sum(m)==8),"tight seven obstruction")
    print("PASS strict and tight cycle-substitution obstructions")

if __name__=="__main__":
    validate()
