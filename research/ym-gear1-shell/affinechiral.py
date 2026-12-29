"""Exact affine-mode witness. Python standard library."""
from itertools import product,permutations,combinations
from functools import lru_cache
from fractions import Fraction as Q
I=range(4);pairs=list(combinations(I,2));o=(0,)*4
def move(x,i,t=1):return tuple(b+t*(i==j) for j,b in enumerate(x))
def mul(n,A):return tuple(n*x for x in A)
def add(*v):return tuple(map(sum,zip(*v)))
def sub(a,b):return add(a,mul(-1,b))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    u,v,w=a;x,y,z=b
    return v*z-w*y,w*x-u*z,u*y-v*x
# w is twice the center coordinate. d is the slope.
def form(w,i,j,d,e):
    A=(w[0],0,0);B=(0,w[0],0);C=(w[2],-w[1],0)
    C=add(mul(d/2,C),(0,0,-1))
    if j<i:return mul(-1,form(w,j,i,d,e))
    return {(0,1):mul(d/2,A),(0,2):mul(d/2,B),(0,3):add(C,(0,0,-e)),
            (1,2):add(C,(0,0,e)),(1,3):mul(-d/2,B),(2,3):mul(d/2,A)}[i,j]
def cup(v):
    def face(x,i,j):
        return (v.get((x,i),0)+v.get((move(x,i),j),0)
                -v.get((move(x,j),i),0)-v.get((x,j),0))
    vals={};fs=set()
    for x,i in v:
        for j in I:
            if j!=i:
                for y in (x,move(x,j,-1)):fs.add((y,min(i,j),max(i,j)))
    for x,i,j in fs:
        for a,b in product((0,1),repeat=2):
            z=move(move(x,i,a),j,b)
            vals.setdefault(z,{}).setdefault((i,j),[]).append(face(x,i,j))
    q={}
    for t in vals.values():
        for j in range(3):
            for a in t.get(pairs[j],[]):
                for b in t.get(pairs[5-j],[]):
                    if a*b==0:continue
                    k=tuple(sorted((abs(a),abs(b))))
                    q[k]=q.get(k,0)+(-1)**j*(1 if a*b>0 else -1)
    return {k:a for k,a in q.items() if a}
def test(d,e):
    @lru_cache(None)
    def v(x,s,i,j):
        return form(move(move(mul(2,x),i,s[i]),j,s[j]),i,j,d,e)
    @lru_cache(None)
    def H(x,s,i,j,k):
        m=(i,j,k)
        p=[];a=[]
        for l,r,t in ((i,j,k),(j,k,i),(k,i,j)):
            p.append(mul(s[r]*s[t],v(x,s,r,t)))
            a.append(mul(s[r]*s[t],v(move(x,l,s[l]),s,r,t)))
        assert add(*p)==add(*a)
        # Second-order imaginary part of q0 bar(q2') q1 = q1' bar(q2) q0'.
        z=add(cross(a[2],p[0]),cross(p[0],p[1]),cross(p[1],a[2]),
              cross(a[1],p[2]),cross(a[0],a[1]),cross(p[2],a[0]))
        z=mul(s[i]*s[j]*s[k],z)
        # First-order formula with triple center and triple gradients.
        w=mul(2,x)
        for l in m:w=move(w,l,s[l])
        b=[form(w,r,t,d,e) for r,t in ((j,k),(k,i),(i,j))]
        z0=add(*(mul(2*s[m[l]],cross(b[(l+1)%3],b[(l+2)%3]))
                 for l in range(3)))
        slope=[mul(Q(1,2),sub(f,g)) for f,g in zip(a,p)]
        assert add(*slope)==(0,0,0)
        corr=mul(-2*s[i]*s[j]*s[k],cross(slope[1],slope[2]))
        assert z==add(z0,corr)
        return z
    def lap(x,s,i,j):
        return mul(-1,add(*(mul(t,H(x,s[:k]+(t,)+s[k+1:],k,i,j))
                             for k in I if k!=i and k!=j for t in (-1,1))))
    def minus(X):
        return [mul(Q(1,2),sub(X[r],mul((-1)**r,X[5-r]))) for r in range(3)]
    verts=[o]+[move(o,j) for j in I]
    verts += [move(move(o,i),j) for i in I for j in range(i,4)]
    for x in verts:
        cc=0
        for s in product((-1,1),repeat=4):
            for j in I:
                eq=add(*(mul(t,v(x,s[:l]+(t,)+s[l+1:],l,j))
                         for l in I if l!=j for t in (-1,1)))
                assert eq==(0,0,0)
            a=minus([v(x,s,i,j) for i,j in pairs])
            b=minus([lap(x,s,i,j) for i,j in pairs])
            expect=[mul(d/4,t) for t in [(s[0],0,0),(0,s[0],0),(-s[2],s[1],0)]]
            expect[2]=add(expect[2],(0,0,-e))
            assert a==expect
            if e==0:
                assert [c[:2] for c in b]==[mul(d,t) for t in [
                      (2*s[0],-s[3]),(s[3],2*s[0]),(-s[2],s[1])]]
                assert 2*sum(dot(c,f) for c,f in zip(a,b))==3*d*d
            assert b[2][2]==-d*d*(Q(5,2)+6*s[0]*x[0]+s[1]*x[1]+s[2]*x[2])
            cc+=b[2][2]
        assert cc/16==-Q(5,2)*d*d
    print('parameter',d,e,'verified on',len(verts)*16,'signed vertices')
if __name__=='__main__':
    for d,e in [(1,0),(1,1),(Q(1,8),Q(1,64))]:test(Q(d),Q(e))
    p={(o,1):1,(move(o,0,-1),1):-1,((-1,0,-1,-1),2):-1}
    q=cup(p)
    print('cup',q)
    assert q=={(1,1):2,(1,2):-1}
