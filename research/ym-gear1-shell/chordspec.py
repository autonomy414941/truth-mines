"""Full chord price on Z^4. Uses the exact Bernstein utilities of ricspec.py."""
from ricspec import F,P,bern,fibers,halves,certify,need,product
def either(p,r):
    z,s=bern(p);w,t=bern(r)
    a=[fibers(s,i)for i in range(3)]
    b=[fibers(t,i)for i in range(3)]
    def corners(s):
        return [(i*s[1]+j)*s[2]+k for i,j,k in product(*((0,q-1)for q in s))]
    c=list(zip(corners(s),corners(t)))
    stack=[(z,w,0,0)];ct=0
    while stack:
        z,w,i,d=stack.pop();ct+=1
        if min(z)>=0 or min(w)>=0:continue
        if any(z[h]<0 and w[j]<0 for h,j in c)or d>70 or ct>150000:
            print("failure",s,t,ct,i,d);raise ArithmeticError
        for x,y in zip(halves(z,a[i]),halves(w,b[i])):
            stack.append((x,y,(i+1)%3,d+1))
    return ct
m=F(".324");d=F(".14");eta=F(".990");fee=F(".015")
g0=eta-fee;g1=4*m*d;g2=g0/(1+m/2);gn=g2-g1
coeff=[
(0, 75, 599490, -224999, 37492, -2038, -562, 141),
(75, 116, 409604, 134180, -3585, -115609, 172460, -87626),
(116, 125, 509600, 4933, 22454, -88356, 115427, -53225),
(125, 132, 510852, -13306, -825, -15, -28, 4),
(132, 139, 496694, -15095, -984, -122, 16, -11),
(139, 145, 480511, -14934, -1005, -92, -16, 2),
(145, 152, 464480, -20152, -1840, -228, -11, -3),
(152, 160, 442197, -26650, -13733, 21583, -8924, -2089),
(160, 168, 412488, -33533, -8414, -178, -52, 19),
(168, 175, 370365, -44732, -6117, -3137, 4221, -2125),
(175, 185, 318499, -85539, -18695, 4288, -3566, 1229),
(185, 195, 216252, -118123, -14524, -1221, -601, 64),
(195,200)]
def main():
    need(F('.010126')**2/36*F(16,6)*F(24,11)*F('3.14160')**2*(1+m/2)**2<fee**2)
    need(gn>0 and g1>0 and g2>0)
    t,s,w=(P({e:1})for e in ((1,0,0),(0,1,0),(0,0,1)))
    cost=0;prev=0
    for l,r,*c in coeff:
        need(l==prev and r>l);prev=r
        q=F(l,100)+F(r-l,100)*t
        g=q*(2-q)
        h=4*q-F(2,3)*q**2+F(1,18)*q**3
        dh=4-F(4,3)*q+F(1,6)*q**2
        B=F(9,20)*(1+q)*q**2*(2-q)**3
        db=F(9,20)*((1+q)*q*(2-q)**2*(4-5*q)+q**2*(2-q)**3)
        if c:a=sum(F(v,100000)*t**i for i,v in enumerate(c))*(t if l==0 else 1)
        else:a=db+F('8.70')*g
        cost+=F(r-l,100)*sum(v/(i+1) for (i,j,k),v in a.items())
        mainpart=h*(a-db);corr=h*db+B*dh
        ct=certify(mainpart)+certify(mainpart+corr)
        def chk(v,y,z,u):
            G=mainpart+y*corr
            T=h**3*v**2+(g*G+2*h*y*B)*u**2
            R=gn*h*G*v*u
            return either(T*(g0-g1*z*(1+m*z))-R*(1+m*z), T*(g2-g1*z)-R)
        if c:
            ct+=chk(s,w,s*w,P(1))
            ct+=chk(P(1),w*s,w,s)
        else:
            need(l==195)
            ct+=certify(-corr)+certify(4*h-F('8.70')*q)
            ct+=chk(4*(2-q)*s,w,4*(2-q)*s*w,P(1))
        print(l,r,ct,flush=True)
    need(prev==200)
    low=cost*gn**2*F(3,8)
    print(cost,low,float(low))
    need(low>F('1.0967')>F(12,11))
if __name__=='__main__':main()
