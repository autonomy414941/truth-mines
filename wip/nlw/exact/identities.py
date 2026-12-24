# off-shell numerical check of the averaged identities (beta = 1). For any field Theta, periodic in tau and w,
#   d/dt <Hc^a (e-2q)>   - <Hc^a (2q - a e)>        = k <X^(a+1) H^(a-1) E>,        t = -ln X, Hc = X H, q = X m, v2 = X |grad Theta|^2
#   d/dt <Hc^a e (e-2q)> - <Hc^a e (2q - a e)>      = k <X^(a+1) H^(a-1) e E>
#   d/dt Pi              - <Hc^a (q (2q-a e) - v2)> = k <X^(a+1) H^(a-1) q E>,      Pi = <Hc^a (a q e - l q^2 + v2)>/(1+a)
# with k = -1 in all three, so the right hand sides vanish for solutions (E = 0).
import sympy as sp,numpy as np
t,X,x,y=sp.symbols('t X x y',positive=True); a=sp.Rational(1,3); l=1+2*a
rng=np.random.default_rng(3); r=lambda: sp.Rational(int(rng.integers(-9,10)),2400)
Th=-sp.Rational(17,100)*sp.log(X)+sum((r()+r()*X+r()*X**2)*f for f in (sp.cos(t)*sp.cos(x),sp.sin(t)*sp.cos(y),sp.cos(t+x+y),sp.sin(2*t-x),sp.cos(2*y+t),sp.cos(x)*sp.cos(y)))
D=sp.diff; e=1+D(Th,t); m=-D(Th,X); g=[D(Th,x),D(Th,y)]; v=g[0]**2+g[1]**2; H=m*(e-X*m)-v; yy=e-2*X*m; q=X*m; Hc=X*H; v2=X*v
P=g[0]*D(e,x)+g[1]*D(e,y); N=g[0]*D(m,x)+g[1]*D(m,y); Q=g[0]**2*D(Th,x,2)+2*g[0]*g[1]*D(Th,x,y)+g[1]**2*D(Th,y,2); L=D(Th,x,2)+D(Th,y,2)
E=(a*yy**2-2*X*H)*D(m,X)-2*(H+a*m*yy)*D(m,t)-a*m**2*D(e,t)+4*a*m*P+4*a*yy*N-4*a*Q+2*H*L-2*a*H*m-a*yy*m**2
F=[(Hc**a*(e-2*q),Hc**a*(2*q-a*e),1),(Hc**a*e*(e-2*q),Hc**a*e*(2*q-a*e),e),(Hc**a*(a*q*e-l*q**2+v2)/(1+a),Hc**a*(q*(2*q-a*e)-v2),q)]
G=np.arange(24)*2*np.pi/24; T,A,B=np.meshgrid(G,G,G,indexing='ij')
for X0 in (.6,1.,1.3):
    out=[]
    for f,s,w in F:
        lhs=sp.lambdify((t,X,x,y),-X*D(f,X)-s,'numpy'); rhs=sp.lambdify((t,X,x,y),X**(a+1)*H**(a-1)*w*E,'numpy'); out.append((lhs(T,X0,A,B).mean(),rhs(T,X0,A,B).mean()))
    print("X =",X0,"  ratios k:",["%.10f"%(u/z) for u,z in out],"  right hand sides:",["%.2e"%z for _,z in out])
