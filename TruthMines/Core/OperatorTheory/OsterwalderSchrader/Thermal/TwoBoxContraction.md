# Proposed Foundation: native spectral two-box contraction (early review)

This is an early-feedback specification, not a claimed compiled theorem
or a solution to a Yang--Mills problem. The requested pure analytic
closure is the small-root 2:1 iteration, connected to the existing
native positive transfer data. No Result statement is changed.

## Exact target

Use the existing `ThermalTransfer` and `excess`, with an attained
positive top eigenvalue. For a time power p>0 put
y = Z(p)/lambda_top^p - 1, alpha = log(Z(p)^2/Z(2p)).
These are actual excess and log-purity, not a two-state approximation.
For 0<=y<=1 the sharp two-bin inequality is
(1+y)^2/(1+y^2) <= exp(alpha) <= (1+y)^2.
The lower bound follows from the sum of squares of the excited
normalized eigenvalues being no larger than the square of their sum.
Since y <= existing defect by Core, initial alpha<=23/1000 first gives
y<1, then the sharper bound y <= 11635/10^6. This last inequality uses
a proved rational upper enclosure for exp(23/1000), not a numerical
assertion.

Define phi(z)=(1+z)^2/(1+z^2), strictly increasing on [0,1].
For s=(1+y)^4-1 in [0,1] take the small root
g(y)=s/(1+sqrt(1-s^2)); phi(g(y))=(1+y)^4, 0<=g(y)<=1.
The reciprocal root is not the relevant branch. Although g is
increasing and expands near zero, the pointwise square
G(y)=g(g(g(y)))^2 has a small attracting range.
Establish the unique positive fixed point y* in (0.01175,0.012)
on [0,0.012] and, for 0<=y<=y*, prove
G(y)<=y*(y/y*)^2. The proof uses strict monotonicity of g(y)/y and
then G(y)/y^2. All three intermediate arguments lie in the
small-root domain. Exact rational endpoint certificates may use
denominator 10^9 and the chains
11750000 -> 23931140 -> 49730642 -> 108388300 (upper bounds),
12000000 -> 24450073 -> 50854150 -> 111087250 (lower bounds),
12000000 -> 24450075 -> 50854160 -> 111087290 (upper bounds).
The signs follow by integer cross multiplication. Continuity and IVT,
not a decimal root assertion, give the fixed point.

Use actual native transfer rectangular data, with each spatial
extension subject to the shape identities/inequalities
Z_new(p)<=Z_old(p)^2 and Z_new(2p)=Z_old(4p).
The former is the positive spectral moment inequality in the
spatial transfer direction, the latter is rotation of the same
isotropic positive system; they are explicit hypotheses of the
pure spectral theorem, not automatic for arbitrarily unrelated
transfers. Consequently phi(y_new)<=Z_new(p)^2/Z_new(2p)
<= (1+y_old)^4, giving y_new<=g(y_old) once y_new<1
(which follows from the native defect bound). Three such spatial
moves, followed by genuine temporal doubling of the final transfer,
give y_next<=G(y). Temporal doubling is justified by the actual
sum of squares of the excited eigenvalues. For a sequence of
such dyadic boxes and initial alpha<=23/1000,
the strictly positive c*=log(y*/(11635/10^6)) yields
alpha_k<=2*y*exp(-c* 2^k), including all nonnegative integer k.
No arbitrary alpha sequence is claimed to satisfy this from its
initial value alone.

The upper bound alpha_next<=2 log(1+G(y)) does NOT imply
r(alpha_next)<=G(y) for r the inverse of log(phi). In fact for
positive G, r(2 log(1+G))>G. We never silently substitute r(alpha)
for the actual spectral tail after a time-doubling step.

## Closest sources and boundary of significance

The established preceding paper proof of high-purity binary transfer
moment comparisons and rectangular updates is available in the
repository's earlier verified work `7297c31d3:BinaryTransfer.lean`,
including exact `major`, `envelope`, `time_step`, `rotate_step`.
Its arbitrary-index binary envelope is the high-purity two-mass
case of Sakai and Iwata, *Sharp Bounds Between Two Rényi Entropies
of Distinct Positive Orders*, arXiv:1605.00019, §II, Theorem 1/Lemma 3
and Theorem 2 (the cited finite-dimensional theorem is more general
than the high-purity case). The source's rectangular update works
for general real reference/time ratios; this requested analytic
delta is the concrete 2:1 closure. Reflection-positive standard
context: Fröhlich, Simon and Spencer, *Phase Transitions and
Reflection Positivity I*, Commun. Math. Phys. 62 (1978), §§3–4.
Do not claim that this classical source states the specific numeric
fixed point. The classical spectral sums and trace-power comparison
are the only physics-independent inputs.

Existing Core `Thermal/Period.lean` provides excess_nonneg,
excess_le_defect, defect_le_excess and excess_decay, but no sharp
binary inverse/root, spatial interface or dyadic iteration.
The earlier external certificate `d1c72e1e09` Pass 25 uses
a different log-defect update Theta, not an exact inverse recurrence.
The requested map has the advertised approximate fixed point
0.0117514863 in the tail variable, not the older alpha fixed point
0.0231257. We will not label either numeric observation as a
kernel certificate.

**Review question:** Does the complete native spectral moment and
rectangular-transfer contraction chapter above qualify as a
standalone Foundation, independently of the future physical
application? If the requested specialized iteration is simply an
elementary helper, please say so and do not recommend a standalone
Core micro-PR. If a canonical high-purity sharp Rényi moment
envelope and the source's general rectangular update are necessary
for the theorem to meet the Foundation bar, distinguish that
coherent directly used chapter from unrelated bundling. No
unverified hypothesis about Yang--Mills is to be hidden by a
definition, and no RG or continuum gap claim is proposed.
