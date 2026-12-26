# Gaussian null jets, signature (-+++), indices v,r,x,y.
from sympy import Matrix, zeros, symbols, simplify, eye, expand
I=range(4)
A=range(2,4)
g=Matrix([[0,1,0,0],[1,0,0,0],[0,0,1,0],[0,0,0,1]])
z=g.inv()
k,h2,h3=symbols('k h2 h3')
h=[0,0,h2,h3]
d=[zeros(4) for i in I]
dd=[[zeros(4) for j in I] for i in I]
d[1][0,0]=-2*k
for a in A:
    d[1][a,0]=d[1][0,a]=h[a]
    for b in A:
        if b>=a:
            d[1][a,b]=d[1][b,a]=symbols(f'c{a}{b}')
# All second derivatives permitted by GNC, nonexpansion on r=0,
# normal coordinates of the cut, arbitrary angular curvature.
for i in I:
    for j in range(i,4):
        for a in I:
            for b in range(a,4):
                if 1 in (a,b):continue
                if 1 not in (i,j) and (i<2 or a<2):continue
                x=symbols(f'd{i}{j}_{a}{b}')
                dd[i][j][a,b]=dd[i][j][b,a]=dd[j][i][a,b]=dd[j][i][b,a]=x
dz=[-z*q*z for q in d]
def gam(L,B,k,i,j):return sum(L[k,l]*(B[i][j,l]+B[j][i,l]-B[l][i,j]) for l in I)/2
def G(k,i,j):return gam(z,d,k,i,j)
def D(a,k,i,j):return gam(dz[a],d,k,i,j)+gam(z,dd[a],k,i,j)
def Ric(a,b):
    return expand(sum(D(i,i,a,b)-D(a,i,i,b)+sum(G(i,i,j)*G(j,a,b)-G(i,a,j)*G(j,i,b) for j in I) for i in I))
for a in A:
    for b in A:
        ric2=sum(D(i,i,a,b)-D(a,i,i,b) for i in A)
        expected=ric2+(dd[1][a][0,b]+dd[1][b][0,a]-h[a]*h[b])/2-dd[0][1][a,b]-k*d[1][a,b]
        assert simplify(Ric(a,b)-expected)==0
print("angular Ricci, including derivative in v: all four entries verified")
# theta = - g(N, nabla_{e_A} e_B) gamma^{AB};
# outgoing N^v=1 has N_flat=(0,1,0,0)+eps*(-k*u,0,-u_2,-u_3).
u,u2,u3,u22,u33=symbols('u u2 u3 u22 u33')
du=[0,0,u2,u3]
lap=u22+u33
dn=Matrix([-k*u,0,-u2,-u3])
n=Matrix([0,1,0,0])
assert 2*(dn.T*z*n)[0]+u*(n.T*dz[1]*n)[0]==0
assert (z*dn+u*dz[1]*n)[0]==0
assert all(G(1,a,b)==0 for a in A for b in A)
actual=-lap-sum(sum(dn[i]*G(i,a,a) for i in I)+u*D(1,1,a,a)+2*du[a]*G(1,1,a) for a in A)
target=-lap+sum(-du[a]*h[a]-u*dd[1][a][0,a]+u*(dd[0][1][a,a]+k*d[1][a,a])/2 for a in A)
assert expand(actual-target)==0
print("outgoing stability operator verified")
