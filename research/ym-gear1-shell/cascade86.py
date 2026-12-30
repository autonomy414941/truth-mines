"""Three capped levels of moment transfer for the square-root test.
Run beside bernscore.py. Standard Python only."""
from bernscore import *
n=8
def chart(F,axis):
    C={}
    for i,x in F.items():
        t=sum(i[:2])-2
        need(t>=0)
        idx=list(i);idx[axis]=t
        add(C,tuple(idx),x)
    return P(C)
def local_positive(R,label):
    # In the chart with x/l largest, the first two coordinates need
    # more frequent subdivision near zero.
    T,d=array(R)
    def rec(Y,r=0):
        if min(Y)>=0:return 1
        need(r<120 and Y[0]>=0 and Y[-1]>=0,label,d,r)
        return sum(rec(h,r+1)for h in half(Y,d,[0,1,0,1,0,1,2][r%7]))
    v=rec(T)
    print(label,d,'boxes',v,flush=True)
M=Q(3,8)
def loss(l,o,r):
    x=r/16
    need(0<=r<=4)
    t=x*x*(20-16*x+2*x*x)
    d=x*(40-48*x+8*x*x)/16
    a=(Q(1,8)+o)/M
    return o-Q(3,4)*a*d,a*(r*d-t)/l
def constrained(F,E,tag):
    T,d=array(F);B,e=array(E)
    path=[]
    def rec(T,B):
        if min(T)>=0 or min(B)>0:return 1
        need(len(path)<130 and (T[0]>=0 or B[0]>0) and (T[-1]>=0 or B[-1]>0),tag,d,''.join(path))
        i=len(path)%3
        s=0
        for j,(a,b) in enumerate(zip(half(T,d,i),half(B,e,i))):
            path.append(str(j));s+=rec(a,b);path.pop()
        return s
    print(tag,'boxes',rec(T,B),flush=True)
def edge(l,obs,B,c,C0,D0,C1,D1,q0,q1,level):
    t,G,u=variables(3)
    S=1+t*t
    X=1-2*t-t*t;Y=1+2*t-t*t
    N=X**3+Y**3
    s=4*t*(1-t*t)
    need(not (Y*Y-X*X-2*s) and not (Y*Y+X*X-2*S**2))
    K=20
    g=sum(Q(2*h,h+1) for h in range(1,6))
    need(g==Q('7.1'))
    A=(Q(7,2)-g/4)*N*S**(K-3)+(5-3*g/2)*S**K
    w=Q(1)
    for i in range(11):
        if i%2==0:A+=2*(g-6)*w*(Q(4,3)if i==10 else 1)*(s/2)**i*S**(K-2*i)
        w=w*(Q(3,2)-i)/(i+1)
    A=Y*A/(2*M)+Q(4,3)*obs*u*(Y*Y-X*X)**2*S**(K-3)
    if not level:A-=Q(9,100)/(2*l)*(Y-X)**2*(Y+X)*Y*S**(K-3)
    P1=-A;R=0;D=0
    for k,(C0a,D0a,q)in enumerate([(C0,D0,q0),(C1,D1,q1-q0)]):
        L=X**(3+k)*u**k*Y**(1-k)
        H=Y**4*u**k
        for j,(v,w)in enumerate(zip(C0a,D0a)):
            P1+=v*(L*G**(j+1)+H*(-G)**(j+1))*S**(K-3)
            R+=w*(L*G**j-H*(-G)**j)
        D+=q*(L+H)
    gap=s-G*S*S
    P1*=S*S*Y*Y+l*u*D
    P1+=S**(K-5)*(Y*Y*D*gap**2-R*gap*S**2*Y**2-l*u*R*R*S**2/4)
    bound=Q('.414214')
    need((1+bound)**2>2)
    for sign in [1,-1]:
        Z=P({(i,j,k):w*bound**i*(2*sign)**j for (i,j,k),w in P1.items()})
        cap=[Q(3,4),Q(35,128),Q(35,256)][level]
        F0=(Y*Y-X*X)*u*u-cap*Y*Y
        for i in range(2):
            F1=P({(a,a*i,b):v*bound**a for (a,_,b),v in F0.items()})
            constrained(chart(Z,i),F1,('edge',sign,i))
def local(l,obs,B,c,C0,D0,C1,D1,q0,q1,top=False):
    d,y,x,z,w=variables(5)
    a=d+2*y;b=d-2*y
    u=Q(1)if top else x
    q=q0+u*(q1-q0)
    x=l*x
    f=a*((y+w)/2+z+c*a*a)
    g=b*((y+w)/2-z+c*b*b)
    def L(v,h):
        A=sum((p+u*r)*v**(i+1) for i,(p,r)in enumerate(zip(C0,C1)))
        B0=sum((p+u*r)*v**i for i,(p,r)in enumerate(zip(D0,D1)))
        return A+B0*h+q*h*h
    E=(n-1)*y*y+(comb(n+1,2)+1)*z*z+comb(n+1,3)*w*w+2*y*w+c*(a**3-b**3)
    E+=a*f+b*g-(f*f+g*g)/2
    E-=x*(L(a,f)+L(-b,-g)-B*x)
    need(all(i[3]+i[4]<=2 for i in E))
    P.n=3
    def coef(i,j):return P({idx[:3]:v for idx,v in E.items()if idx[3:]==(i,j)})
    A=coef(2,0);D=coef(0,2);C=coef(1,1)/2
    r=coef(1,0);s=coef(0,1);F=coef(0,0)
    R=4*(A*D-C*C)*F-D*r*r-A*s*s+2*C*r*s
    need(all(i%2==0 for i,j,k in R))
    R=P({(i//2,j,k):v for (i,j,k),v in R.items()})
    need(comb(n+1,2)+1>8*(Q(1,2)+l*max(q0,q1))*Q(5,4))
    u,v,w=variables(3)
    for sign in [-1,1]:
        S=R.subst([4*(1-v)**2*u,sign*v,w])
        for i in range(2):positive(projective(S,i),('site',sign,i))
        local_positive(projective(S,2),('site',sign,2))
def row(s):
    l,o,r,B,c,*v=map(Q,s.split())
    m=(len(v)-2)//4
    need(len(v)==4*m+2)
    need(min(v[-2:])>=0)
    obs,W=loss(l,o,r)
    return l,o,r,B+W,(l,obs,B,c,v[:m],v[m:2*m],v[2*m:3*m],v[3*m:4*m],*v[-2:])
table="""
0.19122000 0.12892900 0.33900000 0.37996700 0.06000000 -0.59206770 -0.12078550 -0.02195320 0.06310520 -0.00896340 -4.01773260 -6.37632240 1.19097530 3.08984920 -0.34618480 -0.23790830 -0.12193600 -0.15721930 -0.15414470 -0.07365180 3.66589870 7.00000000 1.93170730 -2.51129080 0.20256400 15.89791860 6.66813940
0.19122000 0.16245500 0.34960000 0.43058800 0.06000000 -0.57930450 -0.10191010 -0.08956460 -0.04479360 -0.03784680 -4.19785220 -6.68634310 -0.93690810 0.07257900 -1.37344680 -0.30770660 -0.17124970 -0.12178970 -0.06447640 -0.04843600 3.74196980 7.00000000 4.11449110 0.86777540 1.33007290 15.89791860 4.45966520
0.19122000 0.20107300 0.36170000 0.49373600 0.06000000 -0.56883260 -0.08402550 -0.09808700 -0.08399310 -0.07337660 -4.43579660 -6.95172820 -1.86066230 -1.29346760 -0.30128340 -0.38515560 -0.22304310 -0.14337940 -0.04352180 -0.01659140 3.86291500 7.00000000 4.87657250 2.30204070 0.28417140 15.89791860 5.06326560
0.19122000 0.24622400 0.37600000 0.57461500 0.06000000 -0.55822490 -0.06619290 -0.07639410 -0.09189930 -0.14780110 -4.50748970 -7.00000000 -1.50175970 -1.65944320 -0.06141890 -0.47190250 -0.27114970 -0.18241250 -0.04721040 0.05468290 3.94182100 7.00000000 4.43922260 2.61621330 0.04087260 15.89791860 5.92424260
0.04780500 0.26085800 0.09520000 0.80121000 0.06000000 -0.74229800 -0.11179140 0.09545570 0.27032310 0.00909450 -4.28539140 -7.00000000 5.48658900 7.00000000 -1.77269480 -0.44558880 -0.17657760 -0.09542500 -0.12102690 -0.21656390 3.97395230 7.00000000 -2.21796200 -6.11975120 3.39145710 26.00000000 1.37498870
0.04780500 0.27606800 0.09640000 0.83233500 0.06000000 -0.74044020 -0.10838140 0.11119440 0.28236860 -0.01729310 -4.33229510 -7.00000000 6.23433190 7.00000000 -3.27942850 -0.47032960 -0.18518070 -0.10603160 -0.12729220 -0.18856710 4.02333440 7.00000000 -2.87993860 -5.84634530 5.00236500 26.00000000 2.89586760
0.04780500 0.29189000 0.09760000 0.86541900 0.06000000 -0.73773660 -0.10426630 0.10938650 0.27650150 -0.02784340 -4.33428310 -7.00000000 6.51630200 7.00000000 -3.79315190 -0.49668870 -0.19475740 -0.10060730 -0.11234420 -0.17384100 4.05292810 7.00000000 -2.95510130 -5.04163380 5.91487580 26.00000000 2.22701760
0.04780500 0.30836300 0.09890000 0.90058400 0.06000000 -0.73641490 -0.10220200 0.13599180 0.31168020 -0.03643260 -4.33937180 -7.00000000 6.85155600 7.00000000 -4.57403500 -0.52273390 -0.20192600 -0.11847510 -0.14122240 -0.16350040 4.07580970 7.00000000 -3.32234350 -5.10341310 6.69035290 26.00000000 2.83429280
0.01195125 0.33100000 0.00000000 0.96200000 0.06000000 -0.72452090 -0.08646030 -0.78252460 -1.03533020 -2.02567150 -3.05406100 -5.48296140 7.00000000 1.12418530 3.20675250 -0.56051030 -0.22336710 0.89218970 2.00460590 4.00000000 3.85641720 7.00000000 -7.00000000 7.00000000 -0.68883740 26.00000000 26.00000000
"""
def front():
    m=Q('.086');V=M/Q('.19122')
    t=Q('.0015');z=Q('.34');A=1+t*z*z;c=Q('.257')
    need(2*c<=Q('3.3'))
    # Mmax=sqrt(6)m. t <= (3.3-2c) Mmax^2 / (24*C).
    need((Q('3.3')-2*c)**2*(6*m*m)**2*6>=(8*24*t)**2)
    need(8*Q('.7409')*m*V*A<1)
    need(6*(Q('2.244')*c)**2>=(8*A*V*Q('.09'))**2)
    a=Q('.0991')*A+2*z*t-m/2
    need(a>0 and a*a>6*(c*m*(1+Q('.604')*m))**2)
    need(6*(m*V)**2>Q('.089010')**2*24*Q('3.141593')**2/11)
    print('scalar and stationary constants passed')
def run():
    front()
    u=Q('.0991');start=Q('.19122')
    rows=[row(s)for s in table.strip().splitlines()]
    need(len(rows)==9)
    for k,(l,o,r,B,p) in enumerate(rows):
        tail=k==8
        need(l==start/4**(k//4) and (not tail or not r) and B>0)
        u+=l*M*B*(Q(16,3)if tail else 1)
        need(u<=o,k,u,o)
        print("row",k+1,"coefficient <",int(u*10**8+1),"/ 10^8",flush=True)
        edge(*p,k//4)
        local(*p)
        if tail:local(*p,top=True)
    need(u<=Q('.332'))
if __name__=='__main__':run()
