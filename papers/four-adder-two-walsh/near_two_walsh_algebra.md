# A dimension-uniform window near order two on bounded Walsh algebra balls

Fix h>=4 and L>0. There exists delta(h,L)>0, independent of n, such
that for all alpha in [2-delta,2] and all cube densities f=1+g>=0
with sum_{S!=empty}|ghat(S)|<=L, the Renyi entropy of the componentwise
integer sum of h independent draws from f times uniform is at most the
uniform value, strictly unless g=0. No claim for inputs with unbounded
Walsh algebra norm across dimensions. Gu 1809.07364 Prop. 3.8 covers
alpha=2 without this restriction; here the restriction yields a positive
order interval. This is a proof draft, not a reviewed or formalized claim.

Let Y be the sum under fair reference rows, Q its law, and define
R(Y)=E[prod_i f(X_i)|Y], W_alpha=E_{nu_alpha^n} R^alpha with one-column
nu_alpha(k) proportional to binom(h,k)^alpha. W_alpha is exactly the
ratio of power sums to the fair one. Let M_j(k) be the conditional
product moment of j distinct uniform signs given k in a column,
M_0=1, b_j=E_{nu_alpha}M_j, d_j=E_{nu_alpha}(M_1 M_j),
and A=d_1. Let m_j(Y)=E[prod_{i=1}^j g(X_i)|Y], V=m_1,
T=E V^2=sum_S A^{|S|}ghat(S)^2. We have R=sum_j binom(h,j)m_j.
Reflection kills every odd b_j and even d_j. Also
B=b_2=(hA-1)/(h-1), |B|<=A for 1<=alpha<=2, since
A=4 Var_nu(K)/h^2 decreases from 1/h to 1/(2h-1) as alpha rises
from 1 to 2. Variance monotonicity follows from the covariance of
(k-h/2)^2 with log binom(h,k); the endpoint is hypergeometric.

At alpha=2 the K tilt and conditional row signs coincide with the
first h of 2h uniform signs conditioned to have total zero. The
mean product of j distinct bridge signs satisfies c_0=1 and
j c_{j-1}+(2h-j)c_{j+1}=0 for j odd, by multiplying the zero
total sign sum by the product of j signs and taking expectation.
Thus b_{2s}=(-1)^s binom(h,s)/binom(2h,2s) for 2s<=h. With the
same bridge formula for c_{h+1} if needed,
d_j=(j b_{j-1}+(h-j)b_{j+1})/h=-c_{j+1} for odd j.
All |b_j| for even 4<=j<=h and |d_j| for odd 3<=j<=h
are at most (3/(2h-3))A < A: consecutive even bridge ratios are
(2s+1)/(2h-2s-1) and these are <=1 up to the relevant index h+1.
By continuity, on some compact interval I=[2-delta0,2]
all these higher moment ratios are at most rho<1; also A<=a1<1
and A>=a0=1/(2h-1). Let theta=max(rho,a1)<1.

Use Fenchel at u=1+hV (allowing u negative):
W_alpha >= alpha E[R u] - (alpha-1) E[(u_+)^beta], beta=alpha/(alpha-1).
For |x|<=hL, the upper expansion is
(1+x)_+^beta <=1+beta x+K x^2 with
K=beta(beta-1)(1+hL)^{beta-2}/2.
Taylor proves this for x>=-1, and for x<-1 the left is zero and the
quadratic upper bound follows from K>=beta-1. Shrinking I if needed
makes the main coefficient
alpha(h^2-binom(h,2))-(alpha-1)K h^2 >= h/2,
since it equals h at alpha=2. Here E[R u] has contributions
1+binom(h,2) E m_2+h^2 T plus higher terms, and E m_2>=-T.
So it suffices that the higher terms cost at most (h/4)T.

For any higher term in E m_j or E[V m_j], expand the Walsh sum.
Each interaction has m>=3 supports and is zero unless their XOR
is empty. If nonzero, it is bounded by A^{|union|} rho^{|H|},
where H contains the coordinates covered at least four times.
The two-support factor at coverage two is b_2 or d_1, each of
magnitude <=A. If any support has size >=D, pick it as S_3, and
take any two others as S_1,S_2 (only the inequality is symmetric;
the designated V may still be anywhere). Each coordinate of S_3
outside S_1 intersect S_2 adds >=1/2 to
|union|-(|S_1|+|S_2|)/2. Each inside is in H, since the coverage
is even. Thus the interaction is bounded by
theta^{D/2} A^{(|S_1|+|S_2|)/2}. For rigor when selecting positions,
upper bound by summing this estimate over all possible positions
of a high-degree support, using some other pair for each position.
For fixed S_3,...,S_m, XOR determines S_2 from S_1; coefficient
summation by Cauchy-Schwarz costs at most T. The remaining
absolute amplitudes cost at most L^{m-2}. Hence all higher terms
having at least one high-degree support cost <=C(h,L) theta^{D/2} T.
Choose integer D so this is <=hT/8.

For the other terms define G(x)=sum_{0<|S|<D}|ghat(S)| chi_S(x).
Their moments are bounded by the XOR sum E G^m (which is nonnegative),
as all column weights have absolute value at most 1. By the standard
Bonami hypercontractive inequality, this is <=
(m-1)^{Dm/2} ||G||_2^m. Since T>=a0^D ||G||_2^2, finite m<=h+1,
one may choose eta(h,L)>0 such that if ||G||_2<=eta,
the weighted sum of these errors is <=hT/8.
This proves strict W_alpha>=1+(h/4)T on the small-low-degree class.

Otherwise ||G||_2>eta. At alpha=2 the quantitative Parseval argument
gives W_2-1 >= h sum_S (2h-1)^{-|S|}ghat(S)^2 > h a0^D eta^2.
Indeed, on each Fourier reflection orbit, Jensen lower-bounds the
2h power of the characteristic-function ratio by the hth power of
its mean square, 1+sum_S ghat(S)^2 prod_{i in S} tan^2(t_i/2);
the one-coordinate tilted mean of tan^2 is 1/(2h-1).

For dimension-uniform Lipschitz continuity of W_alpha in alpha,
0<=R<=(1+L)^h gives a uniform Lipschitz bound for R^alpha itself.
It remains to compare E_{nu_alpha^n} R^2 against E_{nu_2^n} R^2.
Expand R^2 into two copies of the row likelihood polynomial. Each
product of column factors has entries from the finite list
E_{nu_alpha} M_j M_k, 0<=j,k<=h. Every entry is either constant
1 (since M_j(0)M_k(0)=1), or has absolute value <1 throughout I:
nu_alpha has full support and |M_j M_k|<=1 at every count.
Compactness bounds the latter entries in absolute value by tau<1.
Their derivatives have a finite uniform bound J (covariance
with log binom(h,k)). A product with m nonconstant entries has
derivative bounded by J m tau^{m-1}<=J/(1-tau)^2; no dimension
factor remains. The expansion has total absolute coefficient
sum <=(1+L)^{2h}, hence |W_alpha-W_2|<=C'(h,L)|alpha-2|.
Shrink delta further below h a0^D eta^2/(2 C') so the fixed
positive gap persists. This covers all bounded-Walsh-algebra laws.

Bonami's standard Boolean-cube hypercontractive inequality:
A. Bonami, Etude des coefficients de Fourier des fonctions de
L^p(G), Ann. Inst. Fourier 20 (1970), 335–402, doi:10.5802/aif.357.

### Preliminary literature check

The live registry search found no matching upstream PR or issue and
no matching arXiv item with these precise queries. Its OpenAlex match
concerns Stabilizer Rényi entropy, not classical independent binary
vector sums. This is not an exhaustive novelty determination.
[Gu](https://arxiv.org/abs/1809.07364), Proposition 3.8, already gives
the unrestricted order-two endpoint; this note asks review of the
dimension-uniform interval, not the endpoint. The Bonami inequality
is used as a standard external input.
<!-- prior-art-terms: {"queries":["Rényi entropy binary vector sum Gu Conjecture 5.4 Walsh Fourier algebra norm near order two","binary cube integer sums Rényi Fourier Walsh norm bounded alpha near two"],"declarations":[],"constants":[]} -->
