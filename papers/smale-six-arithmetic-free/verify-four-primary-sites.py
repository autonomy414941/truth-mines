"""Exact interval certificate for four equal primaries and their test sites."""
from collections import Counter
from pathlib import Path
from runpy import run_path

lib=run_path(str(Path(__file__).with_name("verify-restricted-cubic-site.py")))
I,J,R,Q,check=(lib[k] for k in ("I","J","R","Q","check"))
I0=I(0)
HALF=I("0.5")
DANGER=I("0.015625")
EPS=I("0.0001")

def pt(x):
    return R((x.a+x.b)//2,(x.a+x.b)//2)

def box(cx,cy):
    return tuple(R(I(p).a-EPS.b,I(p).b+EPS.b) for p in (cx,cy))

def kraw(F,B):
    P=tuple(pt(x) for x in B)
    mids=[f.x for f in F(J(P[0],1,0),J(P[1],0,1))]
    FF=F(J(B[0],1,0),J(B[1],0,1))
    A=[[v.d0,v.d1] for v in FF]
    j,k,u,v=(pt(a) for row in A for a in row)
    D=j*v-k*u
    check(not D.zero())
    T=[[pt(v/D),pt(-k/D)],[pt(-u/D),pt(j/D)]]
    Jerr=[[I(int(i==j))-sum(T[i][k]*A[k][j] for k in range(2))
           for j in range(2)] for i in range(2)]
    for i in range(2):
        check(sum(z.mag() for z in Jerr[i])<Q)
        K=P[i]-sum(T[i][j]*mids[j] for j in range(2))+sum(Jerr[i][j]*(B[j]-P[j]) for j in range(2))
        check(B[i].a<K.a<=K.b<B[i].b)
    return A

def p3(z):
    return z*z.sqrt()

def primary_kite(a,b):
    c=(a+b)/4
    h=1/p3(1+a.sq()); k=1/p3(1+b.sq())
    L=I(".25")+h+k
    d=1/(a-b).sq()
    return L*(a-c)-2*a*h-d,L*(b-c)-2*b*k+d

def axf(a):
    return I(".25")+1/(a+1).sq()-1/(a-1).sq()-(1/(4*a.sq())+1/(a-1).sq()+1/(a+1).sq())/a

def kitelam(a,b):
    return I(".25")+1/p3(1+a.sq())+1/p3(1+b.sq())

def det(A):
    A=[row[:] for row in A]
    det=I(1)
    for j in range(len(A)):
        choices=[(min(abs(A[i][j].a),abs(A[i][j].b)),i) for i in range(j,len(A)) if not A[i][j].zero()]
        if not choices:
            raise RuntimeError(f"unresolved determinant pivot {j}")
        _,i=max(choices)
        if i!=j:
            det=-det
            A[i],A[j]=A[j],A[i]
        piv=A[j][j]
        det*=piv
        for i in range(j+1,len(A)):
            f=A[i][j]/piv
            for k in range(j+1,len(A)):
                A[i][k]-=f*A[j][k]
    return det

def site_data(x,y,P,C,L,clipping):
    F=[L*(x-C[0]),L*(y-C[1])]
    A=[[L,I0],[I0,L]]
    for p in P:
        u,v=x-p[0],y-p[1]
        d=u.sq()+v.sq()
        if clipping:
            if d.b<DANGER.a:
                return None
            d=R(max(d.a,DANGER.a),d.b)
        r3=p3(d)
        F[0]-=u/r3
        F[1]-=v/r3
        A[0][0]+=(-1+3*u.sq()/d)/r3
        A[1][1]+=(-1+3*v.sq()/d)/r3
        A[1][0]+=3*u*v/(r3*d)
    A[0][1]=A[1][0]
    return F,A

def heavy_rank(P,L):
    A=[[L if j==i else I0 for j in range(8)] for i in range(8)]
    for i,(x,y) in enumerate(P):
        for j,(xx,yy) in enumerate(P):
            if i==j:
                continue
            u,v=x-xx,y-yy
            d=u.sq()+v.sq()
            r3=p3(d)
            B=[[(1-3*u.sq()/d)/r3,-3*u*v/(r3*d)],[-3*u*v/(r3*d),(1-3*v.sq()/d)/r3]]
            for k in range(2):
                for l in range(2):
                    A[2*i+k][2*j+l]+=B[k][l]
                    A[2*i+k][2*i+l]-=B[k][l]
    for rm in range(8):
        try:
            v=det([[A[i][j] for j in range(8) if j!=rm] for i in range(8) if i!=rm])
        except RuntimeError:
            continue
        if not v.zero():
            return rm,v
    raise RuntimeError("no exact nonzero seven-dimensional primary minor")

def Ipair(x,y):
    return I(x),I(y)

def refl(pts):
    return sorted({(s*x,y) for x,y in pts for s in [-1,1]})

def check_sites(name,P,C,L,candidates):
    # At distance <= 1/8 from a primary that body's force dominates.
    check(min(( (x-xx).sq()+(y-yy).sq()).a
              for i,(x,y) in enumerate(P) for xx,yy in P[:i])>I(".81").b)
    check(L.a>I(".09").b and L.b<I(2).a)
    check(max((x.sq()+y.sq()).b for x,y in P)<I(16).a)
    check((C[0].sq()+C[1].sq()).b<I(1).a)
    check(L.a*7>Q//4)
    # Conversely, |q| >= 8 has force linear part exceeding 4/(8-4)^2.
    def fun(x,y):
        F=[L*(x-C[0]),L*(y-C[1])]
        for xx,yy in P:
            u,v=x-xx,y-yy
            d=p3(u.sq()+v.sq())
            F[0]-=u/d; F[1]-=v/d
        return F
    boxes=[box(str(x),str(y)) for x,y in candidates]
    for i,B in enumerate(boxes):
        for Cbox in boxes[:i]:
            check(any(b.b<c.a or c.b<b.a for b,c in zip(B,Cbox)))
    positives=0
    for B,(x,y) in zip(boxes,candidates):
        A=kraw(fun,B)
        p,q=A[0]
        r,z=A[1]
        D=p*z-q*r
        check(not D.zero() and (p+z).a>0)
        positives+=(2 if D.a>0 else 1)
        if name!="square" or x!=0 or y!=0:
            check(not (p-z).zero() or not q.zero())
    todo=[(I(-8,8),I(-8,8),0)]
    Cnt=Counter()
    Max=0
    while todo:
        x,y,dep=todo.pop()
        if any(B[0].a<=x.a<=x.b<=B[0].b and B[1].a<=y.a<=y.b<=B[1].b for B in boxes):
            why="root"
        else:
            v=site_data(x,y,P,C,L,True)
            if v is None:
                why="collision"
            elif not v[0][0].zero() or not v[0][1].zero():
                why="force"
            else:
                why=None
        if why:
            Cnt[why]+=1
            Max=max(Max,dep)
            continue
        if dep>=55:
            raise RuntimeError(f"{name} unresolved {x}, {y}, depth {dep}")
        if x.b-x.a>=y.b-y.a:
            m=(x.a+x.b)//2
            todo.extend([(R(x.a,m),y,dep+1),(R(m,x.b),y,dep+1)])
        else:
            m=(y.a+y.b)//2
            todo.extend([(x,R(y.a,m),dep+1),(x,R(m,y.b),dep+1)])
    print(name,len(candidates),positives,dict(Cnt),"depth",Max,"rank",heavy_rank(P,L),flush=True)
    return len(candidates),positives

def main():
    q=I(3).sqrt()/2
    # Candidates from exploratory roots; only the interval checks are evidence.
    ak=I("1.81723939","1.81723940")
    bk=I(".65037847",".65037848")
    kraw(primary_kite,(ak,bk))
    check(0<bk.a<bk.b<ak.a)
    ao=I("3.1621203980","3.1621203982")
    check(axf(R(ao.a,ao.a)).b<0<axf(R(ao.b,ao.b)).a)
    cases=[
      ("square",[Ipair(*p) for p in [(1,0),(0,1),(-1,0),(0,-1)]],Ipair(0,0),
       1/I(2).sqrt()+I(".25"),[(0,0)]+[(s*x,u*y) for x,y in [(1.880455410281,0),(0,1.880455410281),(.493122487601,.493122487601),(1.133073906832,1.133073906832)] for s in ([-1,1] if x else [1]) for u in ([-1,1] if y else [1])]),
      ("triangle",[(I(1),I0),(-HALF,q),(-HALF,-q),(I0,I0)],Ipair(0,0),1+1/I(3).sqrt(),
       [(1.704784891494,0),(.502200370563,0),(-1.206941501560,0)]+[(x,s*y) for x,y in [(-.852392445747,1.476387024022),(-.251100185281,.434918278697),(.603470750780,1.045242001233)] for s in [-1,1]]),
      ("kite",[(I(-1),I0),(I(1),I0),(I0,ak),(I0,bk)],(I0,(ak+bk)/4),kitelam(ak,bk),
       refl([(1.710180787095,-.440973055370),(1.248329870496,1.306233776055),(.501154411637,.321027132590),(0,-.818863604050),(0,1.235168592256),(0,2.648237604497)])),
      ("collinear",[(x,I0) for x in [-ao,I(-1),I(1),ao]],Ipair(0,0),(1/(4*ao.sq())+1/(ao-1).sq()+1/(ao+1).sq())/ao,
       refl([(4.864985962263,0),(2.065058648958,0),(0,0),(0,2.910527529876),(0,-2.910527529876)]))
    ]
    data=[check_sites(name,P,C,L,candidates) for name,P,C,L,candidates in cases]
    check(data==[(13,18),(9,12),(9,12),(7,9)])
    # The scalar square centre has eight angular roots, not two per eigenaxis.
    subtotal=[n*(n-1)+2*j+(4 if i==0 else 0) for i,(n,j) in enumerate(data)]
    check(subtotal==[196,96,96,60])
    check(sum(n*k for n,k in zip(subtotal,[6,8,24,12]))==4968)

if __name__=="__main__":
    main()
