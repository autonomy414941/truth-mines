from kescale import *
v=L*y/S.sqrt((1+L*x)*((1+L*x)**2+L**2*y*y))
ratio=S.factor(v.diff(L).subs(L,1)/v.subs(L,1))
var=S.factor((t*ratio).diff(t)-S.Rational(1,2)-x/2/(1+x)+k*k*t*t/(1+k*k))
print('conformal log derivative',var)
print('average',S.factor(S.integrate(var,(t,-1,1))/2))
for k0 in [.8,.995,.999]:
 import numpy as np
 for L0 in [1.,1+0.4*(1-k0*k0)]:
  e=S.lambdify(t,(v.diff(t)/S.sqrt(L)/a/om).subs({k:k0,L:L0}),'numpy')
  s=np.linspace(-.999999999,.999999999,20001)
  A=float(a.subs(k,k0))
  y0=np.tanh(np.arctanh(s)+(L0-1)*k0*k0*s/(1+k0*k0))
  x0=k0*k0*(1-s*s)/(1+k0*k0*s*s)
  w=e(s)*np.sqrt(x0*4/k0**2/(1+L0*x0)/(1-y0*y0))
  print('k,L',k0,L0,'area',A*np.trapezoid(e(s)**2,s)/2,'rho',np.trapezoid(1/w,y0)/np.trapezoid(w,y0))
