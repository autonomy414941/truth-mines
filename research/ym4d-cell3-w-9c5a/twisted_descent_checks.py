"""Exact tests for twisted_descent.md, using the 24 Hurwitz units and rational gas weights."""
from fractions import Fraction as F
from itertools import product,combinations
from math import prod

# Units stored at twice their coordinates, closed under Hamilton multiplication.
Q=tuple(tuple(s*2*int(i==j) for i in range(4)) for j in range(4) for s in (1,-1))
Q+=tuple(product((-1,1),repeat=4))
one,I,J=Q[0],Q[2],Q[4]

def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    v=(a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
       a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
    assert all(not k%2 for k in v)
    return tuple(k//2 for k in v)

def conj(x):
    a,b,c,d=x
    return a,-b,-c,-d

def chain(*xs):
    w=one
    for y in xs:
        w=mul(w,y)
    return w

def shift(x,j,t=1):
    return x[:j]+(x[j]+t,)+x[j+1:]

def face(U,x,i,j):
    return chain(U(x,i),U(shift(x,i),j),conj(U(shift(x,j),i)),conj(U(x,j)))

def geometry(P,twisted):
    rot=(I,one,one,J) if twisted else (one,)*4
    def base(x,j):
        return Q[(7*j+sum((h+2)*x[h] for h in range(4))+x[(j+1)%4]**2)%24]
    def lift(x,j):
        pos=tuple(u%v for u,v in zip(x,P))
        tr=chain(*(rot[i] for i in range(4) if x[i]//P[i]%2))
        return chain(conj(tr),base(pos,j),tr)
    def physical(x,j):
        pos=tuple(u%v for u,v in zip(x,P))
        return chain(base(pos,j),conj(rot[j]) if pos[j]==P[j]-1 else one)
    locations=list(product(*(range(p) for p in P)))
    flips=0
    for x in locations:
        for i,j in combinations(range(4),2):
            signed=twisted and (i,j)==(0,3) and x[i]==P[i]-1 and x[j]==P[j]-1
            a=face(lift,x,i,j)
            b=face(physical,x,i,j)
            assert a==tuple((-1 if signed else 1)*y for y in b)
            flips+=a!=b
            # A change of sheet commutes with adjoining the next sheet.
            for k in (0,3):
                assert lift(shift(x,k,P[k]),i)==chain(conj(rot[k]),lift(x,i),rot[k])
    assert flips==int(twisted)*P[1]*P[2]
    # Copied background on the covering lattice with centered 3-blocks.
    def copy(x,i):
        y=tuple((t+1)//3 for t in x)
        return lift(y,i) if x[i]%3==1 else one
    for x in locations:
        y=tuple(3*t for t in x)
        for k in range(4):
            assert chain(*(copy(shift(y,k,h),k) for h in range(3)))==lift(x,k)
        for i,j in combinations(range(4),2):
            for u,v in product(range(-1,2),repeat=2):
                z=shift(shift(y,i,u),j,v)
                assert face(copy,z,i,j)==(face(lift,x,i,j) if u==v==1 else one)
    # Haar translation leaves each noise normalizer identical, even when
    # the random prediction itself changes with the sector.
    z=sum(2**(2+x[0]) for x in Q)
    for a in Q:
        assert sum(2**(2+mul(x,conj(a))[0]) for x in Q)==z

def subsets(xs):
    for n in range(len(xs)+1):
        yield from combinations(xs,n)

def gas(labels,flags):
    ans=F()
    for xs in subsets(labels):
        supports=[s for s,d,w in xs]
        if any(s&t for s,t in combinations(supports,2)):
            continue
        if any(s&flags!=d for s,d,w in xs):
            continue
        if set().union(*(d for s,d,w in xs))==flags:
            ans+=prod(w for s,d,w in xs)
    return ans

def merged(labels,flags,attach):
    # a single activation with support Y contributes the factor 1+w
    # when a flag in Y is present. It must join ALL touching occurrences.
    Y,w=attach
    if Y.isdisjoint(flags):
        return labels
    ans=list(labels)
    for xs in subsets([x for x in labels if x[0]&Y]):
        if not xs or any(a[0]&b[0] for a,b in combinations(xs,2)):
            continue
        sup=Y.union(*(s for s,d,v in xs))
        fs=set().union(*(d for s,d,v in xs))
        if fs==sup&flags:
            ans.append((sup,fs,w*prod(v for s,d,v in xs)))
    return ans

def alternatives():
    a=[({0},{0},F(1,19)),({1,2},{1},F(-1,13)),({2},{2},F(3,20)),
       ({0,1},{0,1},F(1,53)),({1},{1},F(-3,10))]
    b=a[:]+[({1},{1},F(1,400))]
    c=a[:-1]+[({1},{1},F(-3,10)+F(1,400))]
    for fs in subsets(range(3)):
        flags=set(fs)
        assert gas(b,flags)==gas(c,flags)
        for s in subsets(range(3)):
            Y=set(s)
            h=F(-1,17)
            assert gas(merged(b,flags,(Y,h)),flags)==gas(b,flags)*(1+(h if Y&flags else 0))
    # The relative error need not be bounded by the added absolute weight.
    tiny=[({1},{1},F(1,10**25))]
    assert gas(tiny+[({1},{1},F(1,10**12))],{1})>10**10*gas(tiny,{1})

def entry(j,n,sg):
    return sum(F(1,4)**j*sg**(sum(path)//n) for path in product((1,-1),repeat=j) if sum(path)%n==0)

def recurrences():
    for n in range(3,11):
        for j in range(n):
            assert entry(j,n,1)==entry(j,n,-1)
        assert entry(n,n,1)-entry(n,n,-1)==4*F(1,4)**n
    # Use powers of two to model the exponential support reserve.
    # T_i doubles at least. Local multipliers can grow like exp(T_i/16).
    d=F(1,2**(64*2**7))
    for i in range(7,0,-1):
        t=64*2**i
        d=2**(t//16)*d+F(1,2**(t//2))
        assert d<=F(1,2**(t//4))
    assert sum(F(3**(4*i),2**(64*2**i)) for i in range(8))<F(1,2**63)
    # A fixed scalar difference per finest site does not admit this sum.
    assert 3**(4*15)*F(1,2**64)>1

if __name__=="__main__":
    for shape in ((3,3,3,3),(3,3,3,2)):
        for twist in (False,True):
            geometry(shape,twist)
    alternatives()
    recurrences()
    print("OK: projective seams, copied blocks, Haar normalization, signed gas, winding and volume losses")
