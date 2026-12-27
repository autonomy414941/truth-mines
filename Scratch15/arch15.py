import numpy as np
def hcoeff(u,d,r=1/6,K=120,sym=True):
    dt=np.clongdouble if np.iscomplexobj(u) else np.longdouble
    u=dt(u);d=np.longdouble(d);r=np.longdouble(r)
    H=np.zeros((K+1,2*K+1),dtype=dt)
    H[0,K]=1
    k0=np.arange(-K,K+1,dtype=np.longdouble)
    for n in range(1,K+1):
        a=np.arange(K-n,K+n+1,2)
        k=k0[a]
        x1=H[n-1,(a-1)%(2*K+1)]
        x2=H[n-1,(a+1)%(2*K+1)]
        H[n,a]=(r/4*((u+2*k-2)*(u+2*k-1)*x1+(u-2*k-2)*(u-2*k-1)*x2)
         +r**2*(u*(u-1)+4*d*(n-2))*H[n-2,a])/(d*n+k*k)
    return H.sum(axis=0)
def val(h,phi):
    K=len(h)//2
    return h[K]+2*h[K+1:]@np.cos(np.arange(1,K+1)*np.longdouble(phi))
def test():
    import mpmath as m
    m.mp.dps=35;pi=m.pi
    I=m.quad(lambda w:1/m.sqrt(1-m.cos(w)/3),[0,pi])/pi
    print('I',I)
    ref=hcoeff(1,1)
    for d in [.00001,.002,.13,.6,2.,4.5]:
        h=hcoeff(d,d);g=hcoeff(1+d,d)
        c=np.longdouble(str(m.sqrt(I)))
        B0=np.log(val(h,0)*c)/d
        BP=np.log(val(h,np.pi)*c)/d
        err=max(abs(val(h,phi)*c-(val(ref,phi)*c)**d) for phi in np.arange(0,6.2,.07))
        print('power', d,B0,BP,B0-BP,err)
        for u in ([d,1+d] if d<.05 else [d,1+d,.3+.8j,-1.2]):
            x=hcoeff(u,d);y=hcoeff(1-u,d);z=hcoeff(1+2*d-u,d)
            H=len(x)//2
            M=1
            for k in range(0,45):
                assert abs(y[H+k]-M*x[H+k])<1.e-11,(k,d,u,y[H+k],M*x[H+k])
                if u+2*k==0 or u+2*k+1==0:break
                M*=((1-u+2*k)*(2-u+2*k))/((u+2*k)*(u+2*k+1))
            for phi in [0,1,2,3]:
                assert abs(val(z,phi)-val(x,phi)*(1-np.cos(phi)/3)**(u-d-.5))<1.e-11,(phi,u,d)
if __name__=='__main__':test()
def check_points():
    from loc15 import run_gp
    out=run_gp('''for(i=1,2,n=if(i==1,34,3026);E=ellinit([0,0,0,-n^2,0]);P=ellsaturation(E,ellrank(E)[4],40);for(j=1,#P,X=P[j][2]/(P[j][1]+n);a=numerator(X);b=denominator(X);H=(a^2+n*b^2)/gcd(a,n);print(log(H)-2*ellheight(E,P[j])+log(3/2)/4," ",4*atan(X/sqrt(n)))))''')
    h=hcoeff(1,1)
    for z in out.strip().splitlines():
        B,phi=map(np.longdouble,z.split())
        assert abs(np.log(val(h,phi)*np.sqrt(np.longdouble("1.02220494386608091986")))-B)<1.e-14
    print('height tests passed')
if __name__=='__main__':check_points()
