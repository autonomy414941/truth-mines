"""A single-square quaternionic equation including four independent link forces.
Uses only sharpforce.py and the Python standard library."""
from sharpforce import Q,Random,need,add,scale,dot,sq,inv,mul
def sub(a,b):return add(a,scale(-1,b))
def go(x,i):
    j=abs(i)-1
    return x[:j]+(x[j]+(1 if i>0 else -1),)+x[j+1:]
def patch(seed,d,n=4):
    rng=Random(seed)
    links={}
    axes=tuple(range(1,n+1))+tuple(range(-n,0))
    def edge(x,i):
        if i<0:return inv(edge(go(x,i),-i))
        if (x,i) not in links:
            v=tuple(rng.randint(-3,3)for j in range(3))
            r=sq(v)
            links[x,i]=scale(Q(1,d*d+r),(d*d-r,*scale(2*d,v)))
        return links[x,i]
    def path(x,*order):
        p=(1,0,0,0)
        for i in order:
            p=mul(p,edge(x,i));x=go(x,i)
        return p
    def triangle(x,i,j,k):
        t=(1,0,0,0)
        for a,b in ((i,j),(j,k),(k,i)):
            t=mul(t,sub(path(go(x,a),-a,b),path(go(x,a),b,-a)))
        return t[0]
    def equation(x,j,k):
        h=go(go(x,j),k)
        U=path(x,j,k);V=path(x,k,j);D=sub(U,V)
        y=1-dot(U,V);m2=1-dot(U,V)**2
        F=[];tan=[];far=[];cost=[];value=[];chordal=[]
        for a,b,sg in ((j,k,1),(k,j,-1)):
            for w,e,r,l,t in ((x,a,(1,0,0,0),edge(go(x,a),b),-b),
                               (go(x,a),b,edge(x,a),(1,0,0,0),a)):
                def grad(i):
                    p=path(w,e,i,-e,-i)
                    return scale(sg,mul(mul(r,mul((0,*p[1:]),edge(w,e))),l))
                F.append(add(*(grad(i)for i in axes if abs(i)!=abs(e))))
                tan.append(scale(-1,grad(t)))
                chordal.append(1-path(w,e,t,-e,-t)[0])
        for i in axes:
            if abs(i)in(abs(j),abs(k)):continue
            trs=[]
            for a,b,sg in ((j,k,1),(k,j,-1)):
                T=path(x,a,b)
                t=path(x,i,a,-i,b);u=path(x,a,i,b,-i)
                z=path(x,i,a,b,-i)
                C=add(T,z,scale(-1,t),scale(-1,u))
                need(C==mul(mul(sub(T,t),inv(T)),sub(T,u)))
                tau=triangle(go(x,a),i,-a,b)
                need(sg*dot(D,C)==tau)
                s=2-dot(T,t)-dot(T,u)
                cost.append(scale(sg,sub(scale(s,T),C)))
                value.append(y*s-tau)
                trs.append(z)
            far.append(sub(*trs))
        force=add(*F)
        L=add(scale(4-2*y+len(far),D),scale(-1,add(*tan,*far)))
        need(L==add(force,*cost))
        need(dot(D,L)==dot(D,force)+sum(value))
        need(dot(D,L)==sum(m2-dot(D,t)for t in tan)
                         +sum(sq(D)-dot(D,t)for t in far))
        # Parallel chord rewrite including the exact real-part gradient.
        need(sum(sq(D)-dot(D,t)-y*q for t,q in zip(tan,chordal))
             +sum(sq(D)-dot(D,t)for t in far)
             ==dot(D,force)+sum(value)+y*(4*y-sum(chordal)))
        return dot(D,force),dot(D,L),sum(value),sum(sq(t)for t in F)
    x=(0,)*n
    for j in range(1,n+1):
        for k in range(1,j):
            q=equation(x,j,k)
            v=equation(go(x,k),j,-k)
            w=equation(go(go(x,j),k),-j,-k)
            need(v==equation(go(x,j),-j,k) and w==q)
            need(q[0]==v[0] and q[3]==v[3])
    return q[3]>0
if __name__=='__main__':
    for n in (3,4,5):
        for d in (2,8,90):
            need(patch(2026+d,d,n))
        print(n,"dimensions, both diagonals at each face passed")
