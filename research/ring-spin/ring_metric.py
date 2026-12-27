"""Pomeransky--Senkov (hep-th/0612005), (1)--(5), k=1, signature -++++.
The cyclic coordinates in the last block are psi, phi in this order.
"""
import sympy as s
from sympy import Matrix as M, factor as F, sqrt
x,y,l,n=s.symbols('x y l n')
def G(x):
    return (1-x**2)*(1+l*x+n*x**2)
def H(x,y):
    return 1+l**2-n**2+2*l*n*(1-x**2)*y+2*l*x*(1-y**2*n**2)+x**2*y**2*n*(1-l**2-n**2)
def J(x,y):
    return 2*(1-x**2)*(1-y**2)*l*sqrt(n)*(1+l**2-n**2+2*(x+y)*l*n-x*y*n*(1-l**2-n**2))/((x-y)*(1-n)**2)
def Z(x,y):
    q=(1-n)**2-l**2
    return 2/((x-y)**2*(1-n)**2)*(G(x)*(1-y**2)*(q*(1+n)+y*l*(1-l**2+2*n-3*n**2))+
        G(y)*(2*l**2+x*l*((1-n)**2+l**2)+x**2*q*(1+n)+x**3*l*(1-l**2-3*n**2+2*n**3)-x**4*(1-n)*n*(-1+l**2+n**2)))
O=-2*l*sqrt((1+n)**2-l**2)/H(y,x)*M([(1+y)/(1-l+n)*(1+l-n+x*x*y*n*(1-l-n)+2*n*x*(1-y)),(1-x*x)*y*sqrt(n)])

f=H(y,x)/H(x,y)
h=-f*O*O.T-M([[Z(x,y),J(x,y)],[J(x,y),-Z(y,x)]])/H(y,x)
beta=-f*O
base=2*H(x,y)/((x-y)**2*(1-n)**2)
g=s.diag(-f,base/G(x),-base/G(y),h)
g[0,3:]=beta.T
g[3:,0]=beta
