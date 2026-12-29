# Testing the unrestricted generic affine claim at a single temporal gauge

**Research argument for audit, 29 December 2026.** We use the data coordinates and comparison under change of Cauchy surface of [tail-chart.md](tail-chart.md) and [gauge-tests.md](gauge-tests.md). This strengthens the single-gauge test in §6 there to the original claim, including all nonexhausting witnesses allowed by the draft. The new geometric input is [large-enclosures.md](large-enclosures.md) and [its moving-cut comparison](enclosure-clock.md), conditional on the indicated optical and spacetime harmonic arguments. We do not prove the residual statement in the test class.

## 1. Form of the reduction

Let $\mathcal D$ denote the original smooth weighted vacuum data, $\mathcal D_+$ its future timelike ADM part, and $W$ the actual assertion for the development in [the draft](main-statement.md). The single chosen bounded smooth reference must work through all requested lengths. There is no restriction on enclosing shapes or exhaustion. We identify the property between maximal developments by marked uniqueness. Write $(S,N)$ for the spatial and temporal gauge classes in the chart note, $\rho=\sqrt{1+|x|^2}$, and
$$
    N_a=[+\partial^2(a\log\rho)],\qquad
    \mathcal E_a=\{d\in\mathcal D_+:(S,N)=(0,N_a)\},\qquad
    \mathcal E_a(e)=\{d\in\mathcal E_a:E_{\rm ADM}=e\}.
$$
The brackets refer to the leading quotient. In particular the prescription fixes neither the freely radiating transverse traceless classes nor the momentum.

**Theorem 1.** Subject to the stated paper inputs, the following are equivalent.

1. $W$ is residual in $\mathcal D$.
2. $W$ is residual in $\mathcal E_1$.
3. For some sequence of positive numbers $e_j\downarrow0$, $W$ is residual in every $\mathcal E_1(e_j)$.
4. For **every** $e>0$, $W$ is residual in $\mathcal E_1(e)$.

For example one can test just $e_j=1/j$, keeping the spatial gauge zero and the same unit logarithmic temporal gauge. The small energies in 3 are not a smallness hypothesis on the marked jets. The test still includes all sizes of local fields. No projection of a residual set to a prescribed individual fiber is implicit in the equivalences.

## 2. A uniform transfer for a large change at infinity

Use the normal graph constructions $G_R,H_R$ of [gauge-tests.md](gauge-tests.md), §§2–3, with nonnegative forward height. For any admissible fixed potential and any neighborhood with the finite uniform end bounds needed for those maps, there is a sufficiently large cutoff $R$ such that
$$
                           d\in W\ \Longrightarrow\ G_R d\in W       \tag{1}
$$
throughout the neighborhood on the common domain. The key uniformity is that $R$ can be chosen **before** learning the reference of any success in the neighborhood.

In fact choose $r_*$ from Corollary 2 of the large-enclosure argument uniformly by the initial bounds, and take $R>4r_*$ large enough for the graphs and their recovery estimates. If the datum admits the bounded alternative, its successful reference lies inside $B_{r_*}(0)$ and Lemma 3 of the gauge note applies. Equivalently the bounded domains and their rims lie entirely on the unchanged portion of the two Cauchy surfaces. If the datum admits $W^{\rm ex}$, Lemma 4 of that note carries the reference itself forward and uses sufficiently large enclosures to include the necessary initial shadows. Both arguments keep the true incoming frontier after crossing, with the affine normalizations compared there. These are exhaustive cases by that corollary. No common bound on the constants in the moving-cut argument for *different* developments was used. The uniform bounded-branch radius alone is needed here.

## 3. Proof of Theorem 1

Necessity of both 2 and 4 follows from [gauge-tests.md](gauge-tests.md), Theorem 1 and its unnormalized version. For 4 normalize the energy first, using the dilation homeomorphism between $\mathcal D_+$ and the product of the unit-energy data with the positive half-line. Dilation by a factor $\lambda>0$ scales the energy by $\lambda$ and takes $N_a$ to $N_{\lambda a}$. The difference of $\log\rho(x/\lambda)$ and $\log\rho(x)$ is asymptotically constant with Hessian in the little class. Spatial class zero stays zero. The affine test is invariant under the scaling since all lengths scale by $\lambda$. Thus at energy $e$ use the normalized gauge $N_{1/e}$. This works at each $e$, without making an uncountable intersection. Clearly 4 implies 3.

Assume 3. Dilation by $1/e_j$ gives residual $W$ on $\mathcal E_{1/e_j}(1)$ for an unbounded list of gauge coefficients. Fix the target energy one and any target temporal class $N$ with a representative $f_N$ in the convention $[-\partial^2 f_N]=N$. For sufficiently large $1/e_j$ the potential
$$
                             f=f_N+e_j^{-1}\log\rho
$$
has radial derivative at least $1/r$ in the far end and bounded spherical oscillation. Thus after subtracting its value at $R\mathbf e_1$, adding a fixed positive constant larger than that oscillation and using the radial cutoff as in (1) of the gauge note, the height is nonnegative. Its gauge change is $N-N_{1/e_j}$. It preserves the ADM vector and TT classes. Near any target datum with gauge $(0,N)$ the inverse graph $H_R$ gives a homeomorphism onto a relatively open earlier patch. We can take $R$ large enough for (1) on this earlier patch. To verify the order of choices, take finite bounds on the target near the datum and the fixed potential. The graph estimates give uniform finite initial **end** bounds on all these inverse images for large $R$, since their derivatives on annuli have the changes controlled by (2) of the gauge note and its strip estimates. In particular the same $r_*$ works, irrespective of $R$. One can first increase the finite input order on the target neighborhood as required by the forward estimates. Now fix such a large $R$ and use (1).

Pull back the residual successes from that earlier patch. This proves residuality locally near every target datum, hence on the whole target by localization of meagreness. A fixed spatial diffeomorphism gives every spatial class. The equivalence of the gauge note at energy one proves 1.

If instead 2 holds, dilation gives residual success in $\mathcal E_a$ with the energy left free for all $a>0$. Apply the same argument at free energy with an unbounded sequence of $a$. The unnormalized gauge equivalence again proves 1. $\square$

## 4. What is still required in the test classes

Within any fixed $\mathcal E_1(e_j)$ the open projection to the TT pair and the open momentum ball $|P|<e_j$ of the chart argument has Polish fibers. Consequently item 3 is equivalent to the following iterated tests separately for each $j$. For residual TT classes, and then for residual momenta, the affine claim must hold residually in the resulting fixed leading class. Here one can use [the nested-reference trials](nested-classes.md) with compact changes of one exact end per final class, subject to their stated geometric hypotheses. In particular the gauge simplification does not discharge the control of the physical leading TT variables.

Scaling a given vacuum pair to energy $e_j$ concentrates all its finite-scale structure. For instance under dilation by $\lambda$, a nonzero derivative of order $m$ of the metric at the original origin becomes $\lambda^{-m}$ times that derivative, and a derivative of order $m$ of the second form gets the factor $\lambda^{-m-1}$. The far gauge change may be chosen to leave the origin unchanged. Thus no small-data stability theorem can be applied to item 3 just from $e_j\to0$. The new equivalence separates an issue about the unknown reference and the choice of slice from the unsolved global evolution question.
