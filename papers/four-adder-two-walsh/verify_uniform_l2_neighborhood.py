from fractions import Fraction as F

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

ga, v = F(73,100), F(1,20)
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
c3,c4,c5,c6=map(lambda x:F(x,1000),(685,643,749,873))
need(9*ga**4*Au<c3**2 and 9*ga**3*Au<c4, "moment 3,4")
need(9*125*ga**8*Au**3<c5**2 and 125*ga**5*Au**2<c6, "moment 5,6")
need(1/(2*Al)<5 and 3/(8*Al**2)<125, "output moments")
margin=12-6*ga-9*B/ga-(6+6*m3/ga+18*I2+10*c3)*v-(12*I3+F(3,2)*m4/ga+F(15,2)*c4)*v*v-3*c5*v**3-c6*v**4/2
need(margin>F(45,1000), "entropy margin")
print("L2 radius 1/20; normalized power gap >", int(margin*10**6), "/ 1000000")

