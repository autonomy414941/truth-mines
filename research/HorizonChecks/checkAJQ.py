import sympy as S
a,l,k,t=S.symbols('a Λ k s',real=True)
F=1+k*k*t*t
Y=(1-t*t)*(a*(1+k*k)-l*a*a*k*k*(1-t*t)/3)
q=(a-l*a*a-k*k*(a-l*a*a/3))/(1+k*k)
print('ODE',S.factor(F*Y.diff(t,2)-2*k*k*t*Y.diff(t)+2*k*k*Y+2*l*a*a*F**2+2*q*(1+k*k)**2))
X=Y/F;P=S.Function('P')(t);H=-k/(a*F)
E=(t+k*k*t)/F
B=k*(t*t-1)/F
R=-X.diff(t,2)/2-(X*S.sqrt(F).diff(t)).diff(t)/S.sqrt(F)-l*a*a-X*a*a*H**2-q*(E.diff(t)**2+B.diff(t)**2)
print('R',S.factor(R))
J=-a*X*H+q*(E*B.diff(t)-B*E.diff(t))
pb= a-l*a*a/3+q
print('J minus target',S.factor(J-k*pb))
g=X*S.sqrt(F).diff(t)/S.sqrt(F)
G=-F*(X.diff(t)/2+g)+k*k*t*X+k*k*t*q*(E*E+B*B)-2*q*(E+k*t*B)-l*a*a*(t+k*k*t**3/3)+t*q
print('G flux',S.factor(G.diff(t)-2*k*J))
