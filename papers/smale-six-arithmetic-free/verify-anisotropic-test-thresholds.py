from sympy import cancel,diff,symbols
def require(ok):
    if not ok:raise RuntimeError("boundary thresholds not verified")
t=symbols('t',positive=True)
p=t/(1+t);q=1/(1+t)
den=1/p**2+1/q**2-1
a=(1/q**2-q)/den
B=t**4+2*t**3+t**2+2*t+1
W=a/p**3+(1-a)/q**3
require(cancel(W-4-2*t*(3*t**2+8*t+3)/B)==0)
require(cancel(8-W-2*(t-1)**2*(t+2)*(2*t+1)/B)==0)
den=1-1/(1+t)**2+1/t**2
a=(1/t**2-t)/den
W=a/(1+t)**3+(1-a)/t**3
require(cancel(4-W-2*t*(2*t**4+6*t**3+6*t**2+4*t+3)/((1+t)*B))==0)
require(cancel(W-1-(1-t)*(t*t+t+1)*(t*t+3*t+3)/((1+t)*B))==0)
require(cancel(diff(a,t)+t**2*(t+1)*(t**5+3*t**4+3*t**3+11*t**2+15*t+9)/B**2)==0)
require(cancel(diff(W,t)+2*(6*t**6+24*t**5+43*t**4+42*t**3+21*t**2+8*t+3)/((t+1)**2*B**2))==0)
print('strict threshold bounds and exterior monotonicity verified')
