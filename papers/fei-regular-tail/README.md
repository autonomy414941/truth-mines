# A regular exponential-tail test class for Fourier entropy–influence

Use natural logarithms. Let (D) be the degree sampled from the squared Walsh spectrum, and (I=\mathbb E D). There are absolute positive constants (c,C) such that, to prove the [Fourier entropy–influence conjecture](https://doi.org/10.1090/S0002-9939-96-03732-X), it is enough to prove it for balanced Boolean functions on (n) bits satisfying
$$
 c\log n \le I\le C\log n,qquad
 \max_i I_i \le C(\log n)/n,qquad
 \mathbb E\exp(cD/I)\le C.
$$
In particular, adding the hypothesis \(\mathbb E D^2=O(I^2)\) to this class does not make the conjecture easier in the sense of logical implication. The result is a reduction, not a solution to either version of the conjecture.

## Data blocks

Given a fixed nonconstant sign (f), pad it to (b) coordinates with (b) a power of two, put (q=I(f)>0), and let (k) tend to infinity. Build a block (h) from the product of (k) copies by using a uniform helper address in `[b]` to apply the same circular shift to each copy, and multiply by an independent fair sign. The block is balanced. Replace each helper and fair-sign input by a disjoint fixed-depth balanced recursive ternary majority with individual influence at most (q/b). This depth depends on (f) only. Conditional on the physical helpers the data function is a signed permuted tensor product. All (kb) data influences are (q/b); the other influences are at most (q/b) by the chain rule for disjoint balanced substitutions. Thus (I(h)=kq+O_f(1)).

By Parseval the marginal squared law on the data coordinates is the average of the shifted tensor laws, so (H(h)\ge kH(f)), and the data degree has the law of a sum of (k) independent copies of (D_f). The number of helper frequencies in a sample is at most a fixed number depending on (f).

## First-trigger selector

Take \(M=\lceil e^{kq}\rceil\) and \(R=\lceil 4Mb/q\rceil\). At stage (j), with probability (r_j>1/R) of reaching it, use a fresh width \(w_j=\max(2,\lceil\log_2(Rr_j)\rceil)\) block, successful when all bits are one, with probability (p_j=2^{-w_j}). Subtract (r_jp_j) from (r_j) and stop when the remaining probability is at most (1/R). These decrements lie in ([1/(4R),1/R]). Group consecutive stages by the integer part of (M) times the cumulative mass of their predecessors. Add the terminal event to the final label. Each label has mass at most (1/M+2/R), and no more than (M) are used. One can allocate all (M) blocks regardless of unused labels. The selector uses (O(R\log R)) bits with maximum width (W=O(\log R)).

Let (F) evaluate (h) on the selected block. Its balance is exact. Its payload influence is exactly (I(h)), and no payload coordinate has influence greater than (O(q/(Mb))). A stage bit can change the outcome only when its stage is reached and all its other stage bits are one, so its influence is at most (2r_jp_j\le2/R). The selector's total influence is at most (2\sum_j w_jr_jp_j\le2W). Hence (n=\Theta(Mkb)), (I(F)=\Theta(kq)=\Theta(\log n)), and all individual influences are (O((\log n)/n)), with absolute constants for sufficiently large (k) depending on (f).

The selector indicators (Q_l) are supported on disjoint physical events. Because (h) is balanced, whenever a coefficient of (Q_lh(x^l)) is nonzero, its frequency on the entire block (l), including its helper coordinates, is nonempty, and all other payload blocks are empty. The original (kb) coordinates alone may have empty frequency. Thus these terms are disjoint in frequency. Parseval makes the spectral mixture weight of label (l) exactly the squared norm of its indicator, which is its physical probability. Conditional on the label, the selector and whole-block degrees are independent, with the same whole-block law for every label. In particular (H(F)\ge H(h)\ge kH(f)) and (H(F)/I(F)\ge cH(f)/I(f)).

## Exponential moment

Fix (s>0) with (u=e^s-1<1). For any nonzero real function (v) on selector bits, its normalized moment is
$$
 L(v)=\frac{\sum_T e^{s|T|/W}\widehat v(T)^2}{\|v\|_2^2}.
$$
For a one-block failure indicator at stage (j), its nonempty normalized spectral mass is (p_j). Thus (L\le1+up_j). The moment multiplies over products on disjoint blocks.

For a group of consecutive stages, let \(G\) be its all-failure indicator,
\(b_0=\prod_j(1-p_j)\), and \(V=\prod_j(1-p_j)(1+up_j)\).
The unnormalized Fourier moment of \(G\) is at most \(V\). The product bound
$$
V\le u+(1-u)b_0
$$
follows because each factor is no more than \(u+(1-u)(1-p_j)\) and
\((u+(1-u)a)(u+(1-u)b)\le u+(1-u)ab\) for \(a,b\in[0,1]\).
Subtracting \(G\) from one changes only the empty squared coefficient.
The unnormalized moment for group success is therefore bounded by
$$
(1-b_0)L(1-G)=1-2b_0+b_0 L(G)\le(1+u)(1-b_0).
$$
Equivalently \(L(1-G)-1=b_0(L(G)-1)/(1-b_0)\) for \(b_0<1\).
For the final label the selector indicator uses only the failure product
from previous groups; it combines all remaining successes with the fallback.

The sum of unnormalized moments over labels is consequently bounded by
the backward recurrence with terminal value \(1\) and update
$$
B_{\rm current}=(1+u)(1-b_0)+V B_{\rm rest}.
$$
The constant \(K=(1+u)/(1-u)\) is a supersolution because
\((1+u)(1-b_0)+(u+(1-u)b_0)K=K\).
This includes the terminal label without an infinite sum or an asymptotic
hazard argument. The finite product and backward-recurrence inequalities
are checked over the rationals in
[RegularTailSelector.lean](../../TruthMines/FourierEntropy/RegularTailSelector.lean).
To apply the rational version directly, choose the degree weight
\(z=1+1/(2W)\) and \(u=2/3\). Since \(z^W<e^{1/2}<1+u\) and
\(z\ge e^{1/(3W)}\), this gives the same exponential-tail assertion.
The Fourier factorization and passage from these finite inequalities to
the full Boolean reduction are analytic, not formalized by this module.

For the payload, the moment at scale (W) of the data-degree sum is at most \(\exp(O(kq/W))\): for sufficiently large (k), \(sD_f/W\le1\) pointwise and \(e^x\le1+2x\) there. The fixed number of helpers adds only a bounded factor. Since \(W=\Theta(kq)\) and \(I(F)=\Theta(kq)\), independence in the label mixture yields the claimed absolute exponential moment.

## Optional refinement: the balanced tribes influence scale

For every fixed \(\delta>0\), the same implication holds if the class is
further required to satisfy
$
 I(F)\le(\ln 2+\delta)\log_2 n,\qquad
 \max_i I_i(F)\le(\ln 2+\delta)\frac{\log_2 n}{n}.
$
The fraction of the original ratio retained and the constants in the
other bounds may depend on \(\delta\). The number \(\ln 2\) here is the
balanced tribes benchmark, not an assertion about an optimal KKL constant.

Start with the same block \(h\), now activate it on one input of a fresh
fixed-width gate, and output \(+1\) if inactive. Denote the activation
probability by \(\theta\) and the resulting block by \(h_\theta\). The
gate inputs can use the same fixed-depth majority substitution as the
helpers. This preserves \(\theta\) and gives all block influences
\(O(\theta q/b)\). The original data carry exactly \(\theta kq\)
influence; the other terms total \(O_{f,\theta}(1)\).
The mean is \(\mu=1-\theta\), and \(H(h_\theta)\ge\theta kH(f)\)
by concavity on the data marginal.

Choose \(M=\lceil e^{\theta kq/\epsilon}\rceil\), with fixed
\(0<\theta\le\epsilon,\ \theta=2^{-r}\). In the outer selector \(A_\theta\), the
common empty-payload coefficient comes solely from the global constant
\(\mu\): write
\(A_\theta=\mu+\sum_lQ_l(h_\theta(x^l)-\mu)\).
The nonempty whole-block frequencies are again disjoint. Consequently
\(H(A_\theta)\ge H(h_\theta)\), and the grouped moment argument applies to
the nonconstant part with a common centered payload. At scale \(W\), the
payload moment is bounded by a constant depending only on \(\epsilon\)
and \(\theta\), using the tensor degree estimate above, a mixture with
the empty data atom, and the fixed number of gate and helper bits.
For distinct labels the block signs are independent of mean \(\mu\),
so they disagree with probability \((1-\mu^2)/2\le\theta\). Thus
$
 I(A_\theta)\le\theta kq+2\theta W+O_{f,\theta}(1).
$
Since \(W/\log_2 M\to1\), the first two terms have ratios to
\(\log_2 M\) at most \(\epsilon\ln2+2\theta+o(1)\). The number of bits
is still \(\Theta(Mkb)\): the selector needs \(O((Mb/q)\log M)\)
bits, and \(\theta\le\epsilon\). Individual influences retain the
\(O((\log n)/n)\) profile.

We balance with an independent sign \(G\), as follows. For width \(w\),
put \(p=2^{-w}\). From the two consecutive counts of disjoint tribes
whose failure probabilities bracket \(1/2\), choose the count \(m\)
whose failure probability \(b_1=(1-p)^m\) is closer. The bracketing
probabilities differ by at most \(p/[2(1-p)]\). Hence
\(\left|b_1-1/2\right|\le p/[4(1-p)]\). Independently test whether an
\(L\)-bit address lies in a lexicographic initial segment with
probability the lower \(L\)-bit dyadic approximation \(\tau_L\) to
$$
 \tau=\frac{|b_1-1/2|}{\max(b_1,1-b_1)}\le \frac{p}{2(1-p)}.
$$
On success, force the sign to the less probable sign of the original
tribes. The remaining absolute bias in either sign probability is
at most \(2^{-L}\). Change just enough majority-sign points on the
enlarged cube to obtain exact balance. The required number is an
integer, and the relative number changed is at most \(2^{-L}\).

Put \(N_0=mw\) and \(L=\lceil C N_0/\ln N_0\rceil\) for a sufficiently
large absolute \(C\). Choose \(w\) so that \(N_0\) is between a large fixed multiple \(K\) and \(3K\) times the
number of bits of \(A_\theta\). The correction changes each influence
by at most \(2^{1-L}\). Each lexicographic bit has test influence at most
\(\min(2\tau_L,2^{1-i})\), since a pivotal input either lies in the
initial segment or is adjacent to one, and its preceding prefix agrees
with the cut. The total added influence is
\(O(\tau_L\ln(e/\tau_L))\). Ordinary tribes have influence
\(2mw p(1-p)^{m-1}\sim w\ln2\), so
\(I(G)/\log_2(N_0+L)\to\ln2\), and the largest individual influence
is at most \((1+o(1))p\): the ordinary tribe influence is
\(2p(1-p)^{m-1}\), forcing the sign cannot increase it, and each
lexicographic bit costs at most \(2\tau\).
In particular \(N_0\max_i I_i(G)/\log_2 N_0\le\ln2+o(1)\).

For completeness, these balance corrections preserve the Fourier moment
at weight \(z=e^{c/\ln N_0}\). The ordinary tribe failure product has
bounded moment by the independent block estimate above. For a
lexicographic failure indicator one cofactor is a constant \(a\in\{0,1\}\)
and the other is a smaller lexicographic indicator \(v\).
Writing \(\|\cdot\|_z^2=\sum_S z^{|S|}\widehat{\cdot}(S)^2\), the
recursion is at most \((1+z)(a^2+\|v\|_z^2)/4\): the cross term
\((1-z)a\mathbb E v/2\) is nonpositive. This gives a universal bound
when \(1\le z\le2\). Products on disjoint blocks multiply these moments. Forcing either sign is a product of independent indicators or one minus such a product, both bounded in weighted norm.
The final sign correction contributes squared weighted norm at most
\(4\cdot2^{-L}z^{N_0+L}\), bounded for the stated choice of \(L\).
Therefore \(\Psi=G A_\theta\), with disjoint inputs, is exactly balanced
and still satisfies the exponential moment and maximum-influence
requirements. Choose \(K\) large in terms of \(\delta\), then \(\epsilon,\theta\)
small in terms of \(K,\delta\). The dimension factor \(n/N_0\) is at
most \(1+1/K+o(1)\). For the embedded portion, multiplying its maximum
influence by \(n/\log_2 n\) gives \(O(K\epsilon)\).
Thus both bounds at the start of this refinement hold for large \(k\),
while \(H(\Psi)\ge\theta kH(f)\) and \(I(\Psi)=O_\delta(\theta kq)\).
This proves the refined test-class implication. In addition, its squared
law is at total variation distance \(1-\mu^2\) from that of \(G\)
padded by zeros; the nonempty payload/control branch can nevertheless
retain the input entropy-to-influence ratio.

## Scope and review

The standard use of padding to make influence at most logarithmic does not give the maximum-influence or exponential-moment conditions above. The classical [O’Donnell–Wright–Zhou](https://www.cs.cmu.edu/~odonnell/papers/fei.pdf) discussion derives KKL from FEI, a different direction; [Kelman et al.](https://arxiv.org/abs/1911.10579) study low-influence Fourier concentration, and [O’Donnell–Tan](https://arxiv.org/abs/1304.1347) give the composition framework. [Shmalo, Sections 8.3–8.4](https://arxiv.org/html/2610.16069v1#S8.SS3) already gives a full-FEI reduction by a two-cell selector based on a balanced tensor power, and a separate rare-activation reduction preserving the optimal FEI constant. In the two-cell selector each of the two payload bits has influence one half; the construction there does not establish the small maximum influence in our statement. The word regular here concerns comparable coordinate influences, not Shmalo's separate definition of regular Boolean functions. [Shalev](https://arxiv.org/abs/1806.03646) reduces full FEI to classes with extremely small total influence or extremally large entropy; neither reduction simultaneously enforces the balanced logarithmic-influence class and the exponential moment above. The new claim here is the simultaneous normal form, not tensor amplification, selector identities, rare activation, or an assertion of FEI for a new class. Early review is sought on the exponential-moment step and on whether an equivalent normal form is already known.
