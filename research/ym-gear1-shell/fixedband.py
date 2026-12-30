"""Normalization and strip estimates for a bounded-physical-length seed.
All tests are independent arithmetic checks. No Wilson moments are inputs."""
from fractions import Fraction as Q
from pressureband import need,lbd,ebounds,width,size,h,H,P,p,C
def check_all():
    k=13
    # P=4k. Estimate h<=k/2 and B<3 P B0 from XXIV.
    need(width(k)<Q(k,2))
    need(18*4*67584*Q(1,2)**4*k**8<2**(4*k))
    need(Q(k+1,k)**8<16)
    need(2*k>k*H+3+lbd(25)[1]+3*lbd(k)[1])
    need(2-H-Q(3,k)>0)
    # Periodization of sech and the weighted image sum for k>=13.
    t=1/ebounds(26)[0]
    need((1+4*t/(1-t*t))/p<Q(1,2))
    need(2*(1+2/(1-t))/p<3)
    # Growth and normalized point recovery
    need(100*k+3<2**k)
    need(51200*4*k*C*2**(15*k)<ebounds(14)[0]**k)
    need(2**16<ebounds(14)[0])
    # Normalized positive kernel concentrates at displacement 0.
    # log 4 * p_2 >= p_2 >= 67584 k T^2 / 8.
    need(Q(67584*k*(k*16)**2,8)>4*k*H+1)
    # Fixed target inequalities
    need(1/ebounds(Q(1,2))[1]>Q(3,5))
    need(1-2/Q(24*k*16)-1/ebounds(4)[0]>Q(95,100))
    need(Q(95,200)-Q(1,5)>Q(1,4))
    need(1/ebounds(1)[1]>Q(1,3))
    # Optional explicit radius recipe from the localized bound B.
    need(lbd(Q(4*10**5,1981))[1]+1<8)
    # Check representative starting indices and the old degree budget.
    for t0 in [12,20,64,128,256]:
        j=t0+1; oldp,_,oldb=size(j)
        b=oldb*(4*j)
        # The -1 in l_j-1 means B does not simply scale with P.
        need(b/ Q(oldp)<3*(4*j)*67584*j**3*width(j)**4)
        need((Q(j*width(j),t0*width(t0)))**2<2)
    print('normalized-band bounds, slit, and recovery passed')
def fixture():
    # Small exact analogue. Symmetric uniform laws on half-step indices.
    # The exponent is even so the final indices are integers.
    freq={0:Q(1)}
    data=[(6,3),(10,2),(19,1)]
    for n,m in data:
        for _ in range(2*m):
            v={}
            for i,w in freq.items():
                for j in range(n):v[i+2*j+1-n]=v.get(i+2*j+1-n,Q(0))+w/n
            freq=v
    B=sum((n-1)*m for n,m in data)
    need(sum(freq.values())==1 and max(freq)==2*B)
    need(all(j%2==0 and w==freq[-j] and 0<w<=freq[0]for j,w in freq.items()))
    need(freq[0]>Q(1,6*B))
    print('kernel fixture, degree',B,'coefficients',len(freq))
if __name__=='__main__':
    fixture();check_all()
