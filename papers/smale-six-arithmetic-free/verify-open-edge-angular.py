import sympy as s
d,a,t=s.symbols('d a t')
V=[(s.S(1),s.S(0)),(-s.S(1)/2,s.sqrt(3)/2),(-s.S(1)/2,-s.sqrt(3)/2)]
def f(x,y):
 p=s.sqrt(3)*(x*x+y*y)/6
 for u,v in V:
  l=s.Poly(s.expand(x*x+y*y-2*(u*x+v*y)),d)
  q=s.Poly(1,d)
  for k in range(1,7):
   q=s.Poly(s.expand(q.as_expr()*l.as_expr()),d)
   q=s.Poly.from_dict({m:z for m,z in q.terms() if m[0]<=6},d)
   p+=s.binomial(-s.S(1)/2,k)*q.as_expr()
 return s.Poly(s.expand(p),d)
vals=[]
for b in range(2):
 x=a*d*d+d if b==0 else a*d*d
 y=s.S(0) if b==0 else d
 p=f(x,y)
 c4=p.nth(4);c6=p.nth(6)
 aa=s.solve(s.diff(c4,a),a)[0]
 vals.append(s.simplify(c6.subs(a,aa)))
 print('p4,p6,centre,eff6',c4,c6,aa,vals[-1])
print('mode6=',s.radsimp((vals[0]-vals[1])/2))

mode=s.simplify((vals[0]-vals[1])/2)
expected=(-167054193+82104300*s.sqrt(3))/778688
if s.simplify(mode-expected)!=0 or not 2*82104300<167054193:
 raise RuntimeError("balanced pair sixth mode not certified negative")
c,d=s.symbols("c d", real=True)
W=[(1-c-d)/2,(1-c+d)/2,c]
p=[-s.S(1)/2,s.S(1)/2,s.I*s.sqrt(3)/2]
mean=sum(w*x for w,x in zip(W,p))
M=s.expand(sum(w*(x-mean)**3 for w,x in zip(W,p)))
if s.simplify(s.diff(s.im(M),c).subs({c:0,d:0})+3*s.sqrt(3)/4)!=0:
 raise RuntimeError("triangle boundary derivative not verified")
print("balanced sixth harmonic and triangular boundary first derivative verified")
