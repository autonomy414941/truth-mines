from sympy import *
t,z,r,p=symbols('t z r p')
d=(t,z,r,p)
f=1/r-1
g=Matrix([[-r*r*z*z, r*r, 0,0],[r*r,0,0,0],[0,0,1/f,0],[0,0,0,f]])
gi=g.inv();I=range(4)
C=[[[cancel(sum(gi[i,l]*(diff(g[l,k],d[j])+diff(g[l,j],d[k])-diff(g[j,k],d[l]))/2 for l in I)) for k in I] for j in I] for i in I]
Ric=Matrix(4,4,lambda i,j:factor(sum(diff(C[k][i][j],d[k])-diff(C[k][k][i],d[j])+sum(C[l][i][j]*C[k][k][l]-C[l][k][i]*C[k][l][j] for l in I) for k in I)))
print('det',g.det(), 'Ricci', Ric)
assert Ric==zeros(4)
# t=z spacelike slice, profile f_lapse and X=Id, true projected quantity W
q=diag(r*r*(2-z*z),1/f,f)
eta=r*r*z*z
a=Matrix([diff(eta,c) for c in d[1:]])
X=Matrix([(1-z*z)/(2-z*z),0,0])
N2=cancel(eta+(X.T*q*X)[0])
W=(q.inv()*a-X*(a.T*X)[0]/N2).applyfunc(cancel)
print('N²',N2,'W',W)
print('integral of r/z dr/dz',cancel(diff((r*r+1/(z*z)),r)*W[1]+diff(r*r+1/(z*z),z)*W[0]))
