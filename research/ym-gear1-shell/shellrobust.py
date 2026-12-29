"""Outermost envelope dependence for the Nine-Cube test. Use the flux script with its coefficient accessor."""
from shellflux import *
def weight(t,v):
    return 1/(t+(v-t)*(R(1)/10+R(3)*t/(20*v)))
def fulltest(a):
    u,jet,directed=calc(a[0],"ex")
    cap=R(6).sqrt()*R('.3195')
    low=R(0);hi=R(0)
    cost=sum(u(c)*u(c)for c in C1);z=sum(u(c)**3 for c in C1)/cost
    c=4/R(6).sqrt();target=2*c/((6/R(11)).sqrt()/(1+z*z/24).sqrt()+c*z/6)
    count=[0,0];deriv=[1.,1.]
    edge=R(0)
    for C in C1:
        # all interior weight maxima at the central cube
        assert all(u(v)<u(C0) for v in nb(C) if v!=C0)
        h=weight(u(C),u(C0))
        for i,t in product(I,[-1,1]):
            d=nxt(C,i,t)
            edge+=(u(d).sqrt()-u(C).sqrt())**2
            if d in C1:continue
            assert u(d)<u(C)<cap
            for v in nb(d):
                if v in C1:
                    assert abs(u(C)-u(v))<R('1e-32')
            upper=R(0)
            for v in nb(d):
                if v in C1:upper=upper.max(u(v))
            w=weight(u(d),upper);lo=weight(u(d),cap)
            x=directed(C,i,t);y=directed(d,i,-t)
            J=jet(C)[1][i,t];Q=jet(d)[1][i,-t]
            phi=lambda f:f*x-h*y-R(3)/8*(f-h)*(f-h)*(J/h-Q/f)
            der=lambda f:x-R(3)/8*(2*(f-h)*J/h-Q*(1-h*h/(f*f)))
            kind=int(d.count(0)==2);count[kind]+=1
            assert J>Q and w>lo>h
            assert der(w)>[R('.02'),R('.0072')][kind]
            deriv[kind]=min(deriv[kind],float(der(w)))
            low+=phi(lo)
            hi+=phi(w)
    assert count==[8,48]
    v=(edge+low)/cost;w=(edge+hi)/cost
    print('derivatives',deriv,'\nratios',v,w,'\nthreshold',target)
    return v,w,target

def variant():
    return links(w=11,z=('-.12','.01','-.075'),a='.12')
if __name__=='__main__':
    low,hi,target=fulltest(links())
    assert low>R('3.48887') and hi<R('3.57375')<target
    q=variant()
    s,t=audit(q[0],cap_sine='.318358')
    assert R('8.20072')<s<R('8.20073') and R('8.37795')<t<R('8.37796')
    low,hi,target=fulltest(q)
    assert target<R('3.62241')<R('3.65196')<low and hi<R('3.70714')
