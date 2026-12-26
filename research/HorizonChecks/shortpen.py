exec(open('pencheck2.py').read().split('cp=specialize')[0])
import sympy as s
def testp(w,short=1):
 cp=specialize(h,w)
 for a,n in [(cp[0][1:],2),(cp[1],3),(cp[2],2),(cp[4],0)]:
  for i in range(n+1):
   b=sum(binomial(n-j,i-j)*a[j]*h**j*(x*w)**(i-j) for j in range(i+1))
   p,q=s.cancel(b.subs(x,z/(1+z))).as_numer_denom()
   print(min(Poly(p,z).all_coeffs()),s.factor(b) if not short else '')
if __name__=='__main__':
 testp(k,False)
 for c0 in [k,s.Integer(2),s.Integer(3),s.Integer(4)]:
  print('k',c0)
  cm=specialize(h,c0,True)
  for a in cm:
   print([s.factor(f) for f in a])
