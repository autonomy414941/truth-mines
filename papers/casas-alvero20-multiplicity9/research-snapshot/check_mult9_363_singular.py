import sympy as S
from weighted_pivot import initial_forms
from itertools import product
U=S.symbols('z v a b c d t'); z,v,a,b,c,d,t=U
H,T=initial_forms(363,{k:i for i,k in enumerate([9,10,12,14,15,17])},[1]*7,8,11,9)
def forms(R,N):
 return sum(j*pow(7,-nu,19)*S.prod(z**i for z,i in zip(U,e)) for (w,nu,e),j in R.items() if w==N)
P=forms(T,10); Q=P.subs({z:1,v:10})
p=lambda x:S.Poly(x,t,modulus=19)
inv=S.invert(p(S.diff(Q,t)),p(Q))
j=S.Matrix([[S.diff(P.subs(t,w),y).subs({z:1,v:10}) for y in [z,v]] for w in [z,v]])
print('J',j,'null',j.det()%19)
assert j[0,0]%19
k=-int(j[0,1])*pow(int(j[0,0]),-1,19)%19
r=(-(p(S.diff(P,z).subs({z:1,v:10})*k+S.diff(P,v).subs({z:1,v:10}))*inv)%p(Q)).as_expr()
print('tangent',k,r)
h=forms(H,9).subs({z:1,v:10})
hv=S.diff(forms(H,9),v).subs({z:1,v:10})
for bits in product((0,1),repeat=4):
 ys=(a,b,c,d); sub={y:0 for y,m in zip(ys,bits) if not m}; free=[y for y,m in zip(ys,bits) if m]
 der=(hv+sum(S.diff(h,y)*r.subs(t,y) for y in free)).subs(sub)
 eq=[h.subs(sub),*[Q.subs(t,y) for y in free]]
 if not free:continue
 J=S.groebner(eq+[der],*free,modulus=19)
 print(bits,list(J),flush=True)
Y=(z,v,a,b,c,d); X=S.symbols('Z V A B C D'); L=S.symbols('L')
V0={z:1,v:10}
F0=[forms(H,9)]+[P.subs(t,y) for y in Y]
F1=[forms(H,10)]+[forms(T,11).subs(t,y) for y in Y]
for bits in product((0,1),repeat=4):
 sub={y:0 for y,m in zip(Y[2:],bits) if not m}
 sub.update({x:0 for x,m in zip(X[2:],bits) if not m})
 free=[y for y,m in zip(Y[2:],bits) if m]
 if not free:continue
 W=[k,1]+[r.subs(t,y) if m else 0 for y,m in zip(Y[2:],bits)]
 eq=[h.subs(sub),*[Q.subs(t,y) for y in free]]
 quad=[]
 for i,(f,g) in enumerate(zip(F0,F1)):
    if i>=3 and not bits[i-3]:
        quad.append(0);continue
    M=S.hessian(f,Y).subs(V0)
    # Quadratic coefficient half the Hessian, with direction held constant.
    B=S.expand(10*(S.Matrix(W).T*M*S.Matrix(W))[0]).subs(sub)
    quad.append(B)
    G=(g+sum(S.diff(f,y)*k for y,k in zip(Y,X))).subs(V0).subs(sub)
    eq.append(G+L*B)
 e=(hv+sum(S.diff(h,y)*r.subs(t,y) for y in free)).subs(sub)
 eq.append(L*e)
 j10=int(j[1,0])*pow(int(j[0,0]),-1,19)%19
 D=S.Poly(quad[2]-j10*quad[1],L,modulus=19).as_expr()
 assert D==4 or D!=0
 J=S.groebner(eq,*X,L,*free,modulus=19)
 print('digit',bits,'quad',D,list(J),flush=True)
