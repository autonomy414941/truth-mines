from fforce import *
m=s.symbols('m',real=True)
S0s=s.symbols('s sn sm sz')
W0s=s.symbols('w wn wm wz')
p0s=s.symbols('p pn pm pz')
Ss,Sn,Sm,Sz=S0s
Ws,Wn,Wm,Wz=W0s
ps,pn,pm,pz=p0s
J=2*y+Ss*xx+Ws*yy+ps*V
def gadd(qq):return qq[1]*a*n-qq[2]*m*l+qq[3]*2*(w+z*l)
base=(k2-k**2)/2+ld**2+mm(w)+wd**2+R*(mm(D)-mm(C))+2*n*a.dot(C)
expr=base+div(Ss,Ws,ps)+(l+m*C).dot(J)-mm(J)/4+gadd(S0s).dot(xx)+gadd(W0s).dot(yy)+gadd(p0s).dot(V)
def mred(p):return s.factor(red(p).subs(R,m*m/2))
if __name__=='__main__':
 data={C[1]:0,C[2]:0,T:-4*b*C[0]/3+4*b*z*V[0]/(3*g),X:0,Y:0,F:0,Z:0,k:ld,V[0]:0,V[1]:0,V[2]:0}
 data[T]=0
 sub=expr.subs(k,ld).subs(data)
 print(mred(sub/mm(C).subs(data)))
