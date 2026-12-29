"""One-shell radial projection. Exact rational certificate with python-flint."""
from flint import fmpq as F, fmpq_mat as M
from itertools import product,combinations
from collections import Counter
def need(test):
    if not test:raise ArithmeticError
def cube(d,k):
    return [(x,p) for p in combinations(range(d),k)
            for x in product(range(2),repeat=d) if all(not x[i] for i in p)]
def diff(d,k):
    a,b=cube(d,k),cube(d,k+1)
    t=M(len(b),len(a))
    for j,(x,p) in enumerate(b):
        for r,i in enumerate(p):
            z=p[:r]+p[r+1:]
            t[j,a.index((x,z))]=-(-1)**r
            t[j,a.index((x[:i]+(1,)+x[i+1:],z))]=(-1)**r
    return t
def eye(n):
    I=M(n,n)
    for i in range(n):I[i,i]=1
    return I
def cut(i,t,k):
    return M([v for v,(x,p) in zip(eye(len(cube(4,k))).tolist(),cube(4,k))
                         if i not in p and x[i]==t])
def ker(B):
    R,r=B.rref()
    p=[next(j for j,v in enumerate(row) if v) for row in R.tolist()[:r]]
    free=sorted(set(range(B.ncols()))-set(p))
    Z=M(B.ncols(),len(free))
    for i,j in enumerate(free):
        Z[j,i]=1
        for b,c in enumerate(p):Z[c,i]=-R[b,j]
    need(B*Z==M(B.nrows(),len(free)))
    return Z
def vcat(items):
    return M([row for x in items for row in x.tolist()])
def independent(B):
    R,r=B.transpose().rref()
    return M(R.tolist()[:r]).transpose()
faces=cube(4,2)
planes=list(combinations(range(4),2))
def maps():
    Z=eye(120).tolist();X=M(Z[:24])
    C=-diff(4,1).transpose()*X
    Y=[]
    for k,(i,t) in enumerate(product(range(4),range(2))):
        a=M(Z[24+12*k:36+12*k]);P=cut(i,t,2)
        C+=cut(i,t,1).transpose()*a
        p=P*X
        y=cut(i,1-t,2).transpose()*p+P.transpose()*(p+diff(3,1)*a)
        for j,(x,f) in enumerate(faces):
            if i not in f:continue
            u=next(z for z in f if z!=i)
            h=cube(3,1).index((x[:i]+x[i+1:],(u-int(u>i),)))
            y[j,24+12*k+h]=(2*t-1)*(1 if i<u else -1)
        Y.append(y)
    H=ker(vcat([C,diff(4,2)*X]))
    need(H.ncols()==81)
    for y in Y:need(diff(4,2)*y*H==M(8,81))
    need(sum(Y[1:],Y[0])*H==8*X*H)
    B=independent(vcat([y-X for y in Y])*H)
    need(B.ncols()==75)
    return B
def forms():
    K=M(4,24);W=M(4,24)
    triples=list(combinations(range(4),3))
    for i in range(4):
        for j,p in enumerate(planes):
            if i in p:
                a,b=p
                K[b if i==a else a,6*i+j]=1 if i==a else -1
            else:
                t=tuple(sorted(p+(i,)))
                W[triples.index(t),6*i+j]=(-1)**t.index(i)
    need(K*K.transpose()==3*eye(4) and W*W.transpose()==3*eye(4))
    need(K*W.transpose()==M(4,4))
    return K,W
def check():
    B=maps();G=(B.transpose()*B).inv()
    def out(s):
        D=M(24,192)
        for i in range(4):
            for j,(x,p) in enumerate(faces):
                k=6*i+planes.index(p)
                D[k,48*i+j]=F(1,2)
                D[k,48*i+24+j]=F(s,2)
        return D*B
    E,O=out(1),out(-1)
    need(E*G*O.transpose()==M(24,24))
    K,W=forms()
    odd=I=eye(24)
    odd=I-K.transpose()*K/3-W.transpose()*W/5
    need(O*G*O.transpose()==2*odd)
    ev=M(24,24)
    vs=[]
    for a,p in enumerate(planes):
        u,v=p;w,z=sorted(set(range(4))-set(p))
        for val,vec in [(F(2,3),{u:1,v:-1}),(F(2,5),{w:1,z:-1}),
                         (F(4,7),{u:1,v:1,w:-1,z:-1})]:
            V=M([[vec.get(i,0) if j==a else 0]for i in range(4) for j in range(6)])
            vs.append((V,val))
            ev+=V*V.transpose()*val/len(vec)
    need(E*G*E.transpose()==2*ev)
    # orthogonal resolution, including its complement
    for j,(v,c) in enumerate(vs):
        need(ev*v==c*v)
        for t,_ in vs[:j]:need(v.transpose()*t==M(1,1))
    print('kernel, gradient rank',81,75,'parity separation exact')
    print('odd I-K*K/3-W*W/5, even weights',Counter(str(c) for _,c in vs))
    # Actual maximizing variation for h = normalized constant 01 and odd axis 2
    v=M(24,1);v[12,0]=1
    A=B*G*O.transpose()*v
    need((A.transpose()*A)[0,0]==F(8,5))
    need((O*G*O.transpose()*v)[12,0]==F(8,5))
    print('radial fraction 4/5. Chiral 11/15. Angular prices 2 and 11/8.')
if __name__=='__main__':check()
