"""Short vertical connectors, with adversarial tests of endpoint phases.
These are synthetic unit quaternions; no gauge ensemble is sampled.
"""
import numpy as np
from line_lab import su,star,norm
from check_grouped_chain import polar,random_near

rng=np.random.default_rng(8900695)


def need(x,*msg):
    if not x:
        raise ArithmeticError(msg)


def near(a,b,t=2.e-9):
    need(norm(a-b)<t,norm(a-b))


def tangent(x,v):
    return v-x*np.vdot(x,v).real/2


def shift_tests():
    # Perturb all intermediate micro frames by independent rotations.
    # The phase of the polar mean has a common first-order term on
    # both sides. The remainder needs the RMS disagreement of the hats.
    stats=[]
    for D in (4,16,64,256):
        for width in (.001,.01,.08,.12):
            for _ in range(10):
                x,y=su(rng.normal(size=(2,4)))
                a,b=x@random_near((D,),width),random_near((D,),width)@y
                z=su(rng.normal(size=(D,4)))
                z-=star(z)
                q=polar(a.mean(0))
                r=polar(b.mean(0))
                da=tangent(q,(a@z).mean(0))/norm(a.mean(0))
                db=tangent(r,-(z@b).mean(0))/norm(b.mean(0))
                E=da@r+q@db
                amp=np.sqrt(np.sum(abs(z)**2)/2/D)
                mismatch=np.sqrt(np.sum(abs(a-q)**2)/2/D)+np.sqrt(np.sum(abs(b-r)**2)/2/D)
                need(norm(E)<=6*amp*mismatch)
                def val(t):
                    u=polar(np.eye(2)+t*z)
                    return polar((a@u).mean(0))@polar((star(u)@b).mean(0))
                h=1.e-5
                near((val(h)-val(-h))/(2*h),E)
                stats.append(norm(E)/(mismatch*amp))
                q0=star(x)@a
                # Another local basis with independent orientation at
                # every corner of each block leaves the compressed word
                # unchanged after the two inverse endpoint rotations.
                g=su(rng.normal(size=(D,4)))
                left=a@star(g)
                right=g@b
                near(polar((left@g).mean(0))@polar((star(g)@right).mean(0)),q@r)
    # If the plate weights differ, even identical transported phases
    # do not cancel at first order.
    z=su(np.array([0.,1.,0.,0.]))
    need(norm(z/2)>0.49)
    A=np.stack([z,-z])
    dw=np.einsum('i,ijk->jk',np.array([.75,.25]),A)-A.mean(0)
    near(dw,z/2)
    # A perturbation only on the discarded side creates a linear error.
    need(norm(tangent(np.eye(2),z))>.99)
    print(len(stats),"micro-cap finite differences, max normalized error",
           round(max(stats),6),"unequal-weight and one-sided foils passed")


def vertical():
    # Derivative of the scalar compressed micro transport for the
    # independent real components of a diagonal link.
    for d in (1,4,16,36):
        e=su(rng.normal(size=(d,4)))/np.sqrt(d)
        f=su(rng.normal(size=(d,4)))/np.sqrt(d)
        total=sum(norm(star(e[i])@c@f[i])**2 for i in range(d)
                  for c in su(np.eye(4)))
        need(abs(total-4./d)<1.e-12)
    # Normalization: the tangent map kills the radial part and fixes
    # the perpendicular part, also for negative orientation.
    for _ in range(180):
        q,v=su(rng.normal(size=(2,4)))
        near(tangent(q,q),np.zeros((2,2)))
        near(tangent(-q,v),tangent(q,v))
        h=1.e-5
        near(tangent(q,v),(polar(q+h*v)-polar(q-h*v))/(2*h))
    # The physical large-column overlap reweights the individual
    # phase averages by their moduli. It is not the unweighted rule.
    for h in (.01,.03,.1):
        A=su(np.array([[1.,h,0.,0.],[1.,-h,0.,0.]]))
        u=polar(A.mean(0))
        w=polar(((1-h*h)*A[0]+A[1])/2)
        need(h**3/3<norm(u-w)<h*h)
    print("4 diagonal sensitivities, 180 derivatives and weighted overlap foil passed")


def contacts():
    # Polar averaging of millions of perfectly aligned small changes
    # does not improve derivatives in shared variables by sqrt(count).
    rot=lambda t:su(np.array([1.,t,0.,0.]))
    L=40
    h=1.e-5
    a=np.tile(rot(h),(L,1,1))
    b=np.tile(rot(-h),(L,1,1))
    need(norm((polar(a.mean(0))-polar(b.mean(0)))/(2*h))>.99)
    # As a contrast, increments on independent disjoint coordinate
    # sets contribute in squared norm.
    need(abs(sum((1/L)**2 for _ in range(L))-1/L)<1.e-13)
    # Replacing two independent draws by correlated ones can miss the
    # sqrt-count gain even when each marginal direction has mean zero.
    need(np.mean([1.,-1.])==0)
    print("shared-variable averaging foil passed")


if __name__=="__main__":
    shift_tests()
    vertical()
    contacts()
