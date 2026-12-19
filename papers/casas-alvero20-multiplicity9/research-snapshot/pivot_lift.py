"""Exact digit tests in Z_19[unramified root,pi], pi^e=19*K."""
from math import comb

P=19
BIN=[[comb(j,k) for k in range(j+1)] for j in range(21)]

class Ring:
    def __init__(self,e,K,unram=(0,1),precision=8):
        self.e,self.K,self.pol=e,K,unram
        self.d=len(unram)-1
        self.M=P**precision
        assert unram[-1]==1 and self.d>=1 and K%P
        self.zero=(0,)*(e*self.d)
        self.one=self.monomial((1,)+(0,)*(self.d-1),0)

    def add(self,a,b,c=1):
        return tuple((x+c*y)%self.M for x,y in zip(a,b))

    def mul(self,a,b):
        d,e,M=self.d,self.e,self.M
        layers=[[0]*(2*d-1) for _ in range(e)]
        for i,u in enumerate(a):
            if not u:continue
            q,k=divmod(i,d)
            for j,v in enumerate(b):
                if not v:continue
                r,l=divmod(j,d)
                layers[(q+r)%e][k+l]+=u*v*(P*self.K if q+r>=e else 1)
        out=[]
        for row in layers:
            for j in range(2*d-2,d-1,-1):
                for k in range(d):
                    row[j-d+k]-=row[j]*self.pol[k]
            out.extend(x%M for x in row[:d])
        return tuple(out)

    def monomial(self,residue,v):
        q,r=divmod(v,self.e)
        a=[0]*(self.e*self.d)
        for i,x in enumerate(residue):
            a[r*self.d+i]=x*(P*self.K)**q%self.M
        return tuple(a)

    def digit(self,a,v):
        q,r=divmod(v,self.e)
        return tuple((a[r*self.d+i]//P**q)*pow(self.K,-q,P)%P
                     for i in range(self.d))

    def fadd(self,a,b,c=1):
        return tuple((x+c*y)%P for x,y in zip(a,b))

    def fmul(self,a,b):
        return tuple(x%P for x in self.mul(self.monomial(a,0),self.monomial(b,0))[:self.d])

    def finv(self,v):
        assert any(v)
        n=P**self.d-2
        out=self.one[:self.d]
        while n:
            if n&1:out=self.fmul(out,v)
            n//=2
            v=self.fmul(v,v)
        return out

    def evaluation(self,mask,witness_map,scaled_roots,root_weights,pivot=10):
        rt=[self.mul(u,self.monomial(self.one[:self.d],w))
            for u,w in zip(scaled_roots,root_weights)]
        a=[self.zero]*21
        a[20]=self.one
        for k in range(18,1,-1):
            if k>=pivot and not (mask>>(k-pivot)&1):continue
            j0=witness_map.get(k)
            r=self.one if j0 is None else self.add(self.one,rt[j0])
            pw=self.one
            for j in range(k+1,21):
                pw=self.mul(pw,r)
                a[k]=self.add(a[k],self.mul(a[j],pw),-BIN[j][k])
        h=self.monomial((19,)+(0,)*(self.d-1),0)
        for j in range(2,19):h=self.add(h,a[j],j-1)
        Q=[]
        for i in range(21-pivot):
            s=self.zero
            for j in range(pivot+i,21):s=self.add(s,a[j],BIN[j][i+pivot])
            Q.append(s)
        E=[h]
        for u in rt:
            y=self.zero
            for q in reversed(Q):y=self.add(self.mul(y,u),q)
            E.append(y)
        return E

    def reject(self,mask,witness_map,root_weights,roots,offsets,steps,pivot=10):
        """Test successive digits. An inconsistent row certifies rejection."""
        U=[self.monomial(r,0) for r in roots]
        nvar=len(U)
        for n in range(1,steps+1):
            L=self.evaluation(mask,witness_map,U,root_weights,pivot)
            N=[v+n for v in offsets]
            assert all(not any(self.digit(x,j)) for x,v in zip(L,N) for j in range(v))
            b=[self.digit(x,v) for x,v in zip(L,N)]
            cols=[]
            for j in range(nvar):
                V=U[:]
                V[j]=self.add(V[j],self.monomial(self.one[:self.d],n))
                T=self.evaluation(mask,witness_map,V,root_weights,pivot)
                cols.append([self.fadd(self.digit(x,v),y,-1) for x,v,y in zip(T,N,b)])
            rows=[[col[i] for col in cols]+[tuple(-x%P for x in bb)]
                  for i,bb in enumerate(b)]
            for j in range(nvar):
                i=next(i for i in range(j,len(rows)) if any(rows[i][j]))
                rows[j],rows[i]=rows[i],rows[j]
                v=self.finv(rows[j][j])
                rows[j]=[self.fmul(x,v) for x in rows[j]]
                for i in range(len(rows)):
                    if i!=j:
                        v=rows[i][j]
                        rows[i]=[self.fadd(x,self.fmul(v,y),-1)
                                 for x,y in zip(rows[i],rows[j])]
            for row in rows[nvar:]:
                if any(row[-1]):return n,row[-1]
            U=[self.add(u,self.monomial(rows[i][-1],n)) for i,u in enumerate(U)]
        return None

def verify():
    for K,roots,wit,defect in [
       (2,[1,3,8],{10:0,11:1,12:1,13:0,15:2,16:0},1),
       (7,[0,14,2,1],{10:0,11:1,12:2,13:3,15:1,16:3},7)]:
        r=Ring(5,K);n=len(roots)
        assert r.reject(111,wit,[1]*n,[(x,) for x in roots],[7]+[9]*n,2)==(1,(defect,))
    # Check the nontrivial residue field inverse.
    r=Ring(5,7,(1,-8,5,-6,-2,1))
    x=(0,1,0,0,0)
    assert r.fmul(x,r.finv(x))==r.one[:5]
    print('PASS: generic lift engine, two simple external cases, degree-five residue arithmetic')


if __name__=='__main__':verify()
