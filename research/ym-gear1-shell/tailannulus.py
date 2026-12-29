"""Elementary finite ingredients of the stationary tail proof."""
from fractions import Fraction as F
from itertools import product,combinations
from math import comb
def check(cond,*vals):
    if not cond:
        raise ArithmeticError(vals)
def annulus():
    s=F(51,50)
    check(s**2<F(11,10) and 1/s>F(97,100))
    # Stars in a max-norm shell, then use Euclidean r = 1+|x|.
    check(F(89,100)/(2*s)>F(2,5))
    check(F(9,10)*F(19,50)>F(1,3))
    labs=list(product(range(4),(-1,1)))
    root=(0,1)
    parent={v: root if v[0] else (1,1) for v in labs if v!=root}
    def join(a,b):
        return a[0]!=b[0]
    edges={frozenset((a,b)) for a,b in combinations(labs,2) if join(a,b)}
    covered={frozenset((a,b)) for a,b in parent.items()}
    counts=[len(covered)]
    while True:
        new={e for e in edges-covered if any(
            all(frozenset((v,c)) in covered for v in e) for c in labs)}
        if not new:break
        covered |= new
        counts.append(len(covered))
    check(covered==edges)
    print('chart overlaps known after triangle steps',counts)
def rates():
    m=F(11,4)
    for q in (F(9,2),F(6)):
        check(2*m-1==q)
        m=min(q-1,F(4))
    check(m==4)
    # Further weights needed in a multipole step.
    for m in range(5,1001):
        check(2*m-1>4+(m-1))
        check(2*m-3>=m+1)
    print('exterior decay exponents checked')
def cube_bianchi():
    # Dressed far faces and ordered near faces in the edge group
    def inv(t):
        return [-x for x in t[::-1]]
    def red(t):
        stack=[]
        for a in t:
            if stack and stack[-1]==-a:stack.pop()
            else:stack.append(a)
        return stack
    def edge(x,i):
        return [1+3*x+i]
    def face(x,i,j):
        return (edge(x,i)+edge(x+(1<<i),j)+
            inv(edge(x+(1<<j),i))+inv(edge(x,j)))
    def far(i,j,k):
        return edge(0,i)+face(1<<i,j,k)+inv(edge(0,i))
    q=[face(0,(i+1)%3,(i+2)%3) for i in range(3)]
    w=[far(i,(i+1)%3,(i+2)%3) for i in range(3)]
    check(not red(q[0]+inv(w[2])+q[1]+inv(w[1]+inv(q[2])+w[0])))
    print('six-face product checked by edge cancellation')
if __name__=='__main__':
    annulus(); rates(); cube_bianchi()
