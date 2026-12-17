# Negative first-order gap does not give quadratic-tail control

Fix h>=2 and alpha<2 sufficiently close to 2. Let q_n=delta_0 and
p_n=(1-epsilon_n)U_n+epsilon_n q_n. The jth term in the mixture
ratio R_n has coefficient C(h,j)(1-epsilon_n)^(h-j)epsilon_n^j
and independent-column factor r_j(k)=2^j C(h-j,k)/C(h,k).
Put B_j=E_nu r_j^2. At alpha=2,
B_j=4^j C(2(h-j),h-j)/C(2h,h); strict log convexity follows
from the decreasing adjacent ratios of C(2m,m) as m decreases,
or directly by its consecutive ratios 4-2/(m+1) as m increases.
In particular B_j<B_h^(j/h) for 0<j<h, which continues for
alpha close enough to 2. Also B_h>1.
Set epsilon_n=u B_h^(-n/(2h)), any fixed u>0. Then all middle
j<h terms vanish in L^2, and the j=h term is a point spike on
all output counts zero: its value grows like u^h nu(0)^(-n/2),
its L^2 mass squared is exactly u^{2h}, and its L^1 mass tends
to zero. Hence R_n ->1 in L^alpha, while G -> u^{2h}.
On that corner, R_n is at least the stated spike; its normalized
squared-deviation tilted log^+ mean grows at least linearly in n.

To also have L=ER-1<0, tensor with a single fixed biased input
of sufficiently small nonzero logit t. For that block
ER_b=1+(Var_nu(K)-h/4)t^2/2+O(t^4)<1, and
E R_b^2=1+(2Var_nu(K)-h/4)t^2+O(t^4)>1 in this alpha range.
The composite R is R_b R_n. The limit L is a fixed negative
number of order t^2 and G limit is order t^2+u^{2h}. Taking
u^{2h} proportional to t^2 gives arbitrarily small fixed G,
with |L| comparable to G, but the squared-deviation tilt of
log^+R still diverges. This is an obstruction to that sufficient
tail condition, not a counterexample to the entropy theorem.
