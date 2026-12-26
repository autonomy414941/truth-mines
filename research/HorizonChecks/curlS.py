from stable import *
p=R-1
c=R*z
tm=m*n
divA=-2*l.dot(w)+2*ld*wd+2*R*C.dot(D)-a.dot(w)-2*wd*a.dot(B)/n
Ae=w+wd*B/n
ms0,mt0,mc0,md0,mtt0,mtc0,mdt0,mdc0,mcc0,mdd0=s.symbols("q q_t q_c q_d q_tt q_tc q_dt q_dc q_cc q_dd")
# d = t d_p+p d_t, c,t independent remaining, [partial_t,d]=partial_p
# take jets in c,t at fixed p
M=2*c*ms0-2*R*d*mc0
gP=-2*R*l
gT=m*n*a-m*n*l
gC=2*R*w
def Qgrad(u,v,r):return u*gC+v*gT+(r-p*v)/tm*gP
gMs=2*c*Qgrad(mc0,mt0,md0)+2*gC*ms0-2*R*d*Qgrad(mcc0,mtc0,mdc0)-(2*tm*gT-2*p*gP-2*c*gC)*mc0
H=m*md0
gH=m*(Qgrad(mdc0,mdt0,mdd0)-l*md0)
Jq=H*Ae+M*C+2*ms0*U+Qgrad(mc0,mt0,md0).cross(B)
dq=gMs.dot(C)+H*divA+gH.dot(Ae)-(n*P0+A0).dot(Jq)
linbase={C[0]:0,C[1]:1,C[2]:0,T:0,X:0,Y:0,Z:0,F:0,k:0,V[0]:0,V[1]:0,V[2]:0}
def linn(x):return mred(x.subs(linbase))
if __name__=='__main__':
 print([linn(j) for j in Jq],linn(dq))
 for x in ev:
  print(x,linn(dq.diff(x)),flush=True)
 print('regular')
 for x in ev:
  print(x,linn(dQ.diff(x)),flush=True)
