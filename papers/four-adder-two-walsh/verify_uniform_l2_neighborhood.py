from fractions import Fraction as F
from math import comb

def need(v, msg):
    if not v:
        raise ValueError(msg)

# A=1/(3+sqrt(6)); b=(2sqrt(6)-2)/(18+6sqrt(6)).
slo, shi = F(2449489742, 10**9), F(2449489743, 10**9)
need(slo*slo < 6 < shi*shi, "sqrt6 bracket")
Al, Au = F(183503418,10**9), F(183503420,10**9)
bl, bu = F(88662106,10**9), F(88662109,10**9)
need(Al < 1/(3+shi) < 1/(3+slo) < Au, "A bracket")
need(bl < (2*slo-2)/(18+6*shi) < (2*shi-2)/(18+6*slo) < bu, "b bracket")
Cl, Cu = (6*slo-14)/(18+6*shi), (6*shi-14)/(18+6*slo)
need(0 < Cl and Cu/bl**2 < 9 and 1/(3*bl) < 5, "latent fourth moments")

ga, v = F(73,100), F(39,500)
eta = Al*ga
p = F(2369,1000)
q = F(2369,369)
need(2/p+1/q==1 and ga*(p-1)<1 and Au*(q-1)<1, "negative part Holder")
p2, o2, p3, o3 = F(637,1000), F(422,1000), F(721,1000), F(535,1000)
need(2*Au**2*ga**2/bl < p2**2 and 2*bu < o2**2, "probe noise 2")
need(3**6*Au**14*ga**14/bl**7 < p3**14 and 3**6*5*bu**7 < o3**14, "probe noise 3")
need(p2**20<eta**3 and o2**40<eta**17 and p3**10<eta and o3**10<eta**3, "probe allocation")
I2,I3,m3,m4,B = map(lambda x:F(x,1000),(843,824,407,386,484))
need(8*bu<I2**2 and 3**24*5**3*bu**14<I3**14, "probe product bases")
need(8*bu**3/Al**2<m3**2 and 9*bu**2/Al<m4 and bu/Al<B, "ordinary bases")
c3,c4=F(685,1000),F(643,1000)
need(9*ga**4*Au<c3**2 and 9*ga**3*Au<c4, "moments 3,4")
need(1/(2*Al)<9, "output fourth moment")
b5=F(846,1000)
need(4*bl**2>Cu and 4*bl>F(1,3), "quintic moment majorant")
need((4*ga**2*Au**2/bl)**25<eta**2 and (4*bu)**25<eta**12,
     "quintic probe allocation")
need(32**2*bu**3<b5**2, "quintic product base")
poly = [16*comb(5,k//2)*4**(5-k//2) if k%2==0 else 0 for k in range(11)]
coeff = (32,0,80,0,10,3)
for i,a0 in enumerate(coeff):
    for j,b0 in enumerate(coeff):
        poly[i+j] -= a0*b0
for k in range(11):
    need(sum(F(poly[j]*2**j*comb(k,j),comb(10,j)) for j in range(k+1))>0,
         "sparse W 2-to-5 Bernstein coefficient")
s=F(9,4)
need(1<=s<=4, "clipped cubic range")
margin=6*s-F(3,2)*s*s*ga-9*B/ga
margin-=(6*m3/ga+9*s*I2+s**3*c3/2)*v
margin-=(6*s*I3+F(3,2)*m4/ga+(s-1)**3*c4/2)*v*v
margin-=F(3,2)*s*b5*v**3
need(margin>F(15,1000), "corrected entropy margin")
v_growth=F(1057,1000)
terms=((9,B/ga),(6,m3/ga*v_growth),(9*s,I2*v_growth),
       (s**3/2,c3*v_growth),(6*s,I3*v_growth**2),
       (F(3,2),m4/ga*v_growth**2),((s-1)**3/2,c4*v_growth**2),
       (F(3,2)*s,b5*v_growth**3))
need(all(0<base<1 for _,base in terms), "high-degree decay bases")
large=6*s-F(3,2)*s*s*ga-sum(coeff0*base**24 for coeff0,base in terms)
need(large>1, "high-degree entropy margin")
print("Minimum degree 24; L2 <= 1.057^r; normalized margin >", int(large*10**6), "/ 1000000")
print("L2 radius 39/500; normalized power gap >", int(margin*10**6), "/ 1000000")
