# off-shell numerical check of the identity on the trapped surface X = B(tau,w), any growth exponent beta = 1-eps:
#   < (N/z)(L ln rho + beta) > - (2 - beta l) <N>  =  k < H^(a-1) E >,   rho = -Theta_X, N = H^a rho, g = e - rho B_tau + rho B_tau ... on the surface:
#   s = Theta|_B, g = 1 + s_tau - eps s - 2 grad s . grad B, u = |grad s|^2, b = B - B_tau + |grad B|^2, y = sqrt((g^2 - 4 b u)/l), rho = (g-y)/(2b), z = y/g <= l^(-1/2),
#   L = d_tau - (2 grad B + 2 a y grad s/(H + a rho y)) . grad   (the sound rays that generate the surface).
# E does not contain Theta_XX here because the surface is characteristic; the value sg below is arbitrary and must drop out.
import sys; sys.path.insert(0,'.')
from ex import pointwise
import numpy as np
n=36; G=np.arange(n)*2*np.pi/n; T,A,C=np.meshgrid(G,G,G,indexing='ij'); k=np.fft.fftfreq(n,1/n); k[n//2]=0; K=[1j*k[:,None,None],1j*k[None,:,None],1j*k[None,None,:]]
d=lambda f,i: np.fft.ifftn(K[i]*np.fft.fftn(f)).real
rng=np.random.default_rng(5); fs=[np.cos(T)*np.cos(A),np.sin(T)*np.cos(C),np.cos(T+A+C),np.sin(2*T-A),np.cos(2*C+T),np.cos(A)*np.cos(C)]; rnd=lambda c: sum(c*rng.uniform(-1,1)*f for f in fs)
for a,ep in ((1/3,0.),(1/3,.2),(.05,.03)):
    l=1+2*a; s=rnd(.02); B=1+rnd(.03); g=1+d(s,0)-ep*s-2*(d(s,1)*d(B,1)+d(s,2)*d(B,2)); u=d(s,1)**2+d(s,2)**2; b=B-d(B,0)+d(B,1)**2+d(B,2)**2; y=np.sqrt((g*g-4*b*u)/l); rho=(g-y)/(2*b); z=y/g
    for sg in (0.,.7):
        S=[d(s,i) for i in range(3)]; Bd=[d(B,i) for i in range(3)]; R=[d(rho,i) for i in range(3)]
        Th=[S[i]+rho*Bd[i] for i in range(3)]; H2=lambda i,j: d(S[i],j)+rho*d(Bd[i],j)+Bd[i]*R[j]+Bd[j]*R[i]+sg*Bd[i]*Bd[j]; mm=[R[i]+sg*Bd[i] for i in range(3)]
        e=1+Th[0]-ep*s; E,D,x=pointwise(B,a,ep,e,H2(0,0)-ep*Th[0],rho,mm[0],-sg,(Th[1],Th[2]),(H2(0,1)-0*ep,H2(0,2)),(mm[1],mm[2]),(H2(1,1),H2(1,2),H2(2,2)))
        H=x['H']; N=H**a*rho; c=[-2*Bd[i]-2*a*y*S[i]/(H+a*rho*y) for i in (1,2)]; Lr=(R[0]+c[0]*R[1]+c[1]*R[2])/rho
        lhs=(N/z*(Lr+1-ep)).mean()-(2-(1-ep)*l)*N.mean(); rhs=(H**(a-1)*E).mean(); print("a %.3f eps %.2f sg %.1f: lhs %.8e  <H^(a-1)E> %.8e  ratio %.8f  max z sqrt(l) %.4f, characteristic: %.1e"%(a,ep,sg,lhs,rhs,lhs/rhs,z.max()*l**.5,abs(a*y*y-2*b*H).max()))
