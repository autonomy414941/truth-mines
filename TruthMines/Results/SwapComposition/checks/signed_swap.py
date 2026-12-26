"""Noncommuting signed-SWAP example and adversarial tests of the product bound.

Run OPENBLAS_NUM_THREADS=1 python3 checks/signed_swap.py. No optimization
oracle is required. All permutations and the cubic identity are exact.
"""
from collections import Counter
from itertools import product
import numpy as np

rng = np.random.default_rng(176927)
counts = Counter()
ratio = {}


def check(tag, x, y, eq=False):
    a,b=float(x),float(y)
    s=max(1,abs(a),abs(b))
    if not a <= b+5.e-8*s or (eq and not b <= a+5.e-8*s):
        raise ArithmeticError((tag,a,b))
    if not eq and 0 <= a and 1.e-8 < b:
        ratio[tag]=max(ratio.get(tag,0.),a/b)
    counts[tag]+=1


def vec(m):
    v=rng.normal(size=m)+1j*rng.normal(size=m)
    return v/np.linalg.norm(v)


def iso(m,n):
    return np.linalg.qr(rng.normal(size=(m,n))+1j*rng.normal(size=(m,n)))[0]


def dag(U):
    return U.conj().T


def dm(v):
    u=v.flatten()
    return np.outer(u,u.conj())


def scale(x):
    return max(.0, float(np.real(x)))


def exact():
    for d in range(2,10):
        N=d**3
        I=np.eye(N,dtype=np.int16)
        ind=np.arange(N).reshape(d,d,d)
        S=I[ind.swapaxes(0,1).flatten()]
        T=I[ind.swapaxes(0,2).flatten()]
        ST=S[ind.swapaxes(0,2).flatten()]
        TS=T[ind.swapaxes(0,1).flatten()]
        L=S-T
        L2=L[ind.swapaxes(0,1).flatten()]-L[ind.swapaxes(0,2).flatten()]
        assert np.array_equal(L2,2*I-ST-TS)
        assert np.array_equal(L2[ind.swapaxes(0,1).flatten()]-L2[ind.swapaxes(0,2).flatten()],3*L)
        assert not np.array_equal(ST,TS)
        # Direct full-spectrum calculation, independent of the cubic relation.
        eig=np.linalg.eigvalsh((2*I-L)/4)
        check("logical-min", eig[0], (2-np.sqrt(3))/4,True)
        check("logical-max", eig[-1], (2+np.sqrt(3))/4,True)
        counts["integer-columns"]+=N
        for i in range(d):
            for j in range(d):
                if i==j:
                    continue
                U=iso(d,d)
                for b in (0,1):
                    P=(np.outer(U[:,i],U[:,j])+(-1)**b*np.outer(U[:,j],U[:,i]))/np.sqrt(2)
                    check("signed-pair", np.linalg.norm(P-(-1)**b*P.T), 0.,True)
                    check("marginal",np.linalg.norm(P@dag(P)-(dm(U[:,i])+dm(U[:,j]))/2),0.,True)


def apply_read(V,X,q):
    # rows = (exposed A, private B), columns = hidden A
    return (V@X).reshape(q,-1,X.shape[1]).transpose(0,2,1).reshape(q*X.shape[1],-1)


def energy(T,U,X,q):
    Y=apply_read(U,X,q)
    return float(np.vdot(Y,T@Y).real)


def best(P):
    w,V=np.linalg.eigh((P+dag(P))/2)
    return V[:,w>0]@dag(V[:,w>0])


def choose(c,X):
    y=c.conj()@X
    p=scale(np.vdot(y,y))
    v=y/np.sqrt(p) if p>1.e-23 else vec(len(y))
    return p,np.outer(c,v)


def random_case(D,q,m,g,bnum,mode,attempt):
    # D is the number of spokes; d = D+1 is the logical dimension.
    # The code and the local readout are independent dense isometries.
    d=D+1
    e=(m+q-1)//q
    V=iso(m,d)
    if mode==4:
        V=np.eye(m,d)
    a=product_cost=leak_avg=err_avg=budget=0.
    fakes=[[] for _ in range(d)]
    for b in range(2):
        Xs=[]
        for j in range(1,d):
            left,right=vec(g),vec(g)
            if mode==0:
                W=iso(g,2)
                left,right=W[:,0],W[:,1]
            if mode==1:
                right=left
            X=(np.outer(V[:,0],left)+(-1)**b*np.outer(V[:,j],right))/np.sqrt(2)
            if mode==2:
                eps=rng.uniform()
                X=(1-eps)*X+eps*vec(m*g).reshape(m,g)
            if mode==3:
                X=np.outer(V[:,j],right) if j%2 else np.outer(V[:,0],left)
            if mode==4 and attempt:
                X=np.outer(V[:,-1],left)
            X/=np.linalg.norm(X)
            p,Y=choose(V[:,0],X)
            s,Z=choose(V[:,j],X)
            leak=max(0,.5-p)+max(0,.5-s)
            L=(Y+Z)/np.sqrt(2)
            check("unit-repair",np.linalg.norm(L),1.,True)
            check("repair",np.linalg.norm(L-X)**2,2*leak)
            leak_avg+=leak/(2*D)
            Xs.append((X,Y,Z,L,leak))
        weights=rng.uniform(size=bnum)
        weights/=sum(weights)
        E=np.zeros((D,4))
        for l,w in enumerate(weights):
            U=iso(e*q,m)
            if mode==4:
                U=np.eye(e*q,m)
            P=U@V
            c=P[:,0].reshape(q,e)
            parts=[]
            for j in range(1,d):
                R=c@dag(P[:,j].reshape(q,e))
                parts.append(np.linalg.norm(R)**2)
                check("traceless",abs(np.trace(R)),0.,True)
            pur=np.linalg.norm(c@dag(c))**2
            check("Bessel",sum(parts)+pur,q)
            check("Bessel-sharp",q*sum(parts),q*q-1)
            # Choose an effect AFTER seeing all physical witnesses to maximize
            # the product-vs-honest cost difference. It must be fixed over j.
            effects=[]
            direct_obj=[]
            for X,Y,Z,L,leak in Xs:
                XX,YY,ZZ,LL=(apply_read(U,x,q) for x in (X,Y,Z,L))
                direct_obj.append((YY@dag(YY)+ZZ@dag(ZZ))/2-XX@dag(XX))
            if l%3==0:
                T=best(sum(direct_obj))
            elif l%3==1:
                T=best(direct_obj[attempt%D])
            else:
                A=iso(q*g,q*g)
                T=(A*rng.uniform(size=q*g))@dag(A)
            for h,(X,Y,Z,L,leak) in enumerate(Xs):
                u=np.array([energy(T,U,x,q) for x in (X,Y,Z,L)])
                E[h]+=w*u
                check("POVM-cont",u[3]-u[0],np.sqrt(2*leak))
                check("coherence",abs((u[1]+u[2])/2-u[3]),.5*np.sqrt(q*parts[h]))
                YY,ZZ=apply_read(U,Y,q),apply_read(U,Z,q)
                ZY=YY@dag(ZZ)
                # Worst label-dependent measurement, using the exact trace norm.
                check("optimal-effect",np.linalg.eigvalsh(ZY+dag(ZY)).clip(0).sum(),
                      np.sqrt(q*parts[h]))
        check("spoke-avg",np.mean(np.abs((E[:,1]+E[:,2])/2-E[:,3])),
              .5*np.sqrt((q*q-1)/D))
        fakes[0].append(E[:,1])
        for j in range(1,d):
            fakes[j].append(E[j-1,2])
        for X,Y,Z,L,leak in Xs:
            err_avg+=np.sqrt(2*leak)/(2*D)
        a+=np.mean(E[:,0])/2
        product_cost+=np.mean((E[:,1]+E[:,2])/2)/2
    candidates=list(np.mean(np.array(fakes[0]),axis=0))+[np.mean(v) for v in fakes[1:]]
    check("single-centre",min(candidates),product_cost)
    check("Jensen",err_avg,np.sqrt(2*leak_avg))
    check("common-product",min(candidates),a+np.sqrt(2*leak_avg)+.5*np.sqrt((q*q-1)/D))
    counts["whole-cases"]+=1



def limits():
    # Sharpness of the interference estimate, including q=1.
    for q in (2,3,4,5,7,8):
        I=np.eye(q,dtype=complex)
        v=I/np.sqrt(q)
        total=0.
        for a,b in product(range(q),repeat=2):
            if a==b==0:
                continue
            U=np.roll(I,a,axis=0)*np.exp(2j*np.pi*b*np.arange(q)/q)
            w=U/np.sqrt(q)
            # Attach orthogonal outside records. Optimizing joint effect on
            # Q and a qubit saturates 1/2 even at dimension q^2-1.
            y=np.vstack((v,np.zeros_like(v)))
            z=np.vstack((np.zeros_like(w),w))
            cross=y@dag(z)
            dif=-(cross+dag(cross))/2
            check("Weyl-contrast",np.linalg.eigvalsh(dif).clip(0).sum(),.5,True)
            total+=np.linalg.norm(v@dag(w))**2
        check("Weyl-mass",q*total,q*q-1,True)
    # Dropping the classical marginal condition allows monogamy of a
    # hidden Bell pair. Two Bell tests have zero separate energy and
    # combined minimum 1/4. Merely measuring a decoded label is inadequate.
    I=np.eye(2)
    bell=dm(I/np.sqrt(2))
    idx=np.arange(8).reshape(2,2,2).swapaxes(1,2).flatten()
    A=np.kron(bell,I)
    B=A[idx][:,idx]
    check("hidden-Bell-escape",np.linalg.eigvalsh(np.eye(8)-(A+B)/2)[0],.25,True)
    # If the readout can depend on the spoke label, decode its two-dimensional
    # span and compare the sign directly with q=2. There is no fixed Bessel sum.
    for d in (4,8,16,32,64,128):
        eye=np.eye(d)
        worst=0.
        for j in range(1,d):
            perm=[0]+[i for i in range(1,d) if i!=j]
            perm.insert(d//2,j)
            X=eye[perm,0].reshape(2,-1)
            Y=eye[perm,j].reshape(2,-1)
            worst+=np.linalg.norm(X@Y.T)**2
        check("readout-escape",worst,d-1,True)


if __name__=='__main__':
    exact()
    for D,q,m,g in ((1,1,2,2),(3,2,4,2),(4,3,6,3),(10,2,11,4),
                    (12,4,16,5),(28,2,32,3),(64,2,65,2)):
        for mode,attempt in product(range(5),range(3)):
            random_case(D,q,m,g,4,mode,attempt)
    limits()
    for k,v in sorted(counts.items()):
        print('%22s %7d'%(k,v),('max ratio %.7g'%ratio[k]) if k in ratio else '')
    print('OK')

