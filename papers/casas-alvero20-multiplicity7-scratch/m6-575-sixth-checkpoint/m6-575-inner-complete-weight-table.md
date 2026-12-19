# Zero-triple-cluster: isolating the residual slopes

The necessary small-scale cubics are as in the fifth checkpoint. Here a
and d have valuation sigma, b,c,e,f have residue zero at this scale,
and tau is the next scale, attained by all three roots after factoring
out the outer simple roots. Write delta=d/a mod 19 in {1,7,11}. If
delta=1 then d=a exactly; otherwise Q(a)=0 can be solved uniquely for
d/a by the implicit series since its reduced coarse derivative is
-15 delta^2. All relevant monomials of Q evaluated at a marked outer
root have degree at least six in the marked shifts; the only monomials
with coefficient of valuation zero have degrees 12 and 13. Dividing by
19 a^6 therefore gives power series in the small ratios, a, 19 and
k=a^6/19 (no negative powers). The coefficients of the terms a, k in
the effective outer equation are, respectively, A_delta=(9,-7,-5)
and 1. In the raw row use 6Q(a)-5Q(d) if d differs, or Q(a) when d=a.

If c!=f, the first fine term is L_delta (c-f)/a with L_delta=(8,-5,4).
Compare sigma, 6sigma-1, tau-sigma and the independent H1 table; the
necessary pairs are (1/5,3/5), (1/2,1), (2/11,3/11), (1/3,2/3).
All 1,674 author-side digit replays for these charts have full column
rank and an inconsistent row.

If c=f, replacing the raw row by its difference with 16(f/a)Q(a)
eliminates the linear term identically in d/a. The quadratic term at
delta, after multiplying by a^2, is as follows (v=e-f):
  delta=1: -8b²-3bf-8f²+3v²
  delta=7: -7b²-5bf+12f²-5v²
  delta=11: -4v².
For nonzero quadratic angular coefficient, the basic isolated
possibilities are (1/5,3/5) when r!=f and sigma<1/3,
(2/3,1) when r!=f and sigma>1/3,
(1/5,3/10) from the triple tie when r=f,e!=f,
and (1/3,1/2) when r=f. The first one permits a zero quadratic
coefficient as well. These charts have 500 author-side full-rank
inconsistent lifts. On sigma in (1/5,1/3) with r=f,e!=f, the apparent
interval of possible slopes requires 2 A_delta v² + P2=0; the finite
angular check gives only delta=1 with b≠0,c=f=0,e/b=2 and delta=7
with b=c=f. There is no case for delta=11.

The exceptional paths use the following further rows.
* For delta=1,c=f=0,b≠0: q2=q5=0 exactly. Taking the divided
  difference of Q(e)=Q(b)=0 and H8(b) implies the e/b ratio
  does not move off its fine residue before order min(1,3(tau-sigma)).
  Indeed the next local terms q4*b/q3 and q6*b³/q3 have order
  at least 3(tau-sigma), and the reduced quadratic in e/b is
  separable. For e/b=-3 the quadratic vanishes and the next effective
  coefficient is 7b^4, giving (4/5,1) or (2/5,1/2).
  For e/b=2, r=f=0 in the balanced interval, take a²Q(a)+10a^6 H1
  with H1 the exact raw first-derivative row. The quartic normalized
  coefficient is 15, while the coefficient of 19/a² is 10 and of
  a^6/19 is 1. The only possible slope is sigma=1/4, tau=3/8.
* For delta=7 and b=c=f with r=f,e!=f in the balanced interval, take
  a²(-5Q(d))+7a^6 H1 after eliminating Q(a). The next cubic coefficient
  is -8f in fine units (using (e-f)^2/a^3=1/2 at the leading level).
  If f is the exact center, the cubic disappears and the quartic
  coefficient is 8. With f!=0, comparing 3(tau-sigma), 6sigma-1 and
  1-2sigma gives (2/9,1/3) or (2/7,3/7). With f=0 it gives (1/4,3/8).
* If e=f=c and the quadratic coefficient is zero, the only nonzero
  cubic occurs for delta=11 and f(b-f)!=0: coefficient 6f(b-f)^2.
  Otherwise the effective quartic is -f^4 for delta=1,b=f; 11f^4 for
  delta=7,b=f; 10f^4 for delta=11,b=f; and 10b^4 for delta=11,f=0.
  Let ell be 3 or 4 accordingly. The possible pairs are
  (ell/(ell+1),1) when r!=f, or (1/3,(ell+1)/(3ell)) when r=f.
  If all b,c,e,f equal the center, no such cubic or quartic balance
  is possible (the older sigma=1/5 chart already covers r!=f below
  1/3).

All assertions about vanishing below a fine order are interpreted
after imposing the simple Q(a) graph and the exact aliases; a mere
coincidence of angular ratios is not treated as an exact equality
except for labels on the fine square-free cubic. The higher isolated
charts still require the corresponding full-rank lift audit.
