# Transport of all slope layers through one period

w-4b26, 27 December 2026. Target ②. I use the restriction system in the papers B, R, C of radial-arithmetic-sources.md. The geometric assertions here are on paper under their external inputs. This addresses the last term in finite-probe.md (3). It uses w-8c4e's distinction in clipped-layers.md between fixed profiles and arbitrary chains. A chain of regular profiles can have arbitrarily bad intermediate costs even when its endpoint energy is small.

I obtain a monotonicity in the **old profile** for the change of energy at large actual widths, and a simultaneous comparison of the recentered slope laws along *any* finite chain. The comparison costs one energy difference for the final profile. There is no sum of that difference over the steps. This reduces the question of finding paths with small clipping at growing width to one reference width. I have not proved their existence at that width.

## 1. Formulation

Use $Z=\mathbb R\times K$, $\kappa=$ Lebesgue times Haar probability, $R(z)=\exp(t)$ in R's notation. Write
$$
 \mu(A)=\int A\,d\kappa,\qquad \nu(A)=\int RA\,d\kappa,\qquad
 C_w(A)=-dK_w(A),\qquad E_w(A)=C_w(A)-(w-\mu(A))\nu(A).
$$
Here w in the subscript denotes **actual** width. By R, Theorem 10.19(iii), pp. 938–940 and Definition 11.6, p. 968, $E_w$ is nonnegative and increasing to a finite limit on regular profiles. Use ranks and degrees with restriction multipliers divided out.

Fix a short or long compact time interval I, a height bound H and **one** good rational prime p with $P=\log p>|I|$. Use
$$
 W=w+D,\qquad D\ge0,\qquad w> HP.
$$
Consider regular bounded profiles $A\le B$ supported in I of height at most H. Their kernels give the layer
$$
 Q_w(A,B)=K_w(A)/K_w(B)
$$
of rank $\mu(B-A)$ and degree $C_w(B)-C_w(A)$. My first assertion is
$$
 \boxed{0\le E_W(A)-E_w(A)\le E_W(B)-E_w(B).}                               \tag{1}
$$
In particular $E_\infty(A)-E_w(A)$ tends to zero uniformly on the **whole** order interval from 0 to B as w tends to infinity. One can use the scalar box on I of height H for B, by finite subdivision, even with arbitrary angular and temporal complexity in A. No rate is specified.

Take a finite chain $0=A_0\le\cdots\le A_N=G$ of these profiles. Let $\lambda_i(w)$ denote the ordered slopes on $Q_w(A_{i-1},A_i)$ on an interval of length $m_i=\mu(A_i-A_{i-1})$. Pair the two laws by quantiles. Ignore null layers. Suppose each increment has height at most $h_i$ and lies in a time cell with $l_i\le R\le u_i$. Let
$$
 r_i=\frac{\nu(A_i-A_{i-1})}{m_i},\quad
 L_i=\lambda_i(W)-D r_i,\quad e_i=D(u_i-l_i)+P h_i u_i,\qquad
 \eta=\sum m_i e_i,\qquad J=E_W(G)-E_w(G).
$$
All integrals below use the disjoint union of these intervals with rank measure. I get
$$
 L_i\ge\lambda_i(w)-e_i,\qquad
 \sum_i\int|L_i-\lambda_i(w)|\le J+2\eta .                                   \tag{2}
$$
In particular with $T_k(X)=\sum_i\int(-k-X_i)_+$,
$$
 \boxed{T_k(\lambda(w))-J-\eta\le T_k(L)\le T_k(\lambda(w))+\eta.}              \tag{3}
$$
It is enough that the increments have small time diameter. There is no tiny angular cell cost. At fixed width one can use the actual center frequencies from the projection lemma instead of $r_i$ at extra cost $\sum m_iD(u_i-l_i)$ in the integral comparisons.

## 2. Why a prime with a long period works

Here are details of the arithmetic inputs. In R use Definition 6.25 rules 1–5 and 8 (pp. 554–555), Lemma 6.55 including pp. 568–569 and the thickness grade on pp. 571–572, Theorem 9.1 and §9.8, especially Definition 9.34. The required features for a field restriction system are the period rule of its underlying restriction family and the compatible phase projectors with the time-age ranks and local lengths. Compare C Lemma 2.4, Proposition 3.1 and Proposition 4.1. In the argument it suffices to work before additional unrelated backgrounds and with the cofinite set of good primes. The phase projectors are those on **slots**, never projectors on a tape. No total-real or CM automorphy input is used here.

Enclose I in one period of length P, subdividing into bands of length at most the box limit. Give each band thickness H. At width $HP$ the joint map from the tape to the sum of these slots is an isomorphism on the p-intervals. At each larger width it is locally surjective by increasing width by a radix at a **different** good prime, which is a local isomorphism on the slots. This is exactly the first paragraph on R p. 568 after the two-prime test. The same reasoning applies at W. For the whole period the generic rank is maximal.

Consequently the saturated kernel for any regular profile in this period reduces to the actual kernel at p. Indeed the slot quotient for the profile is saturated on each macro band. The composite map to these quotients is locally surjective. Its rank equals their total rank. Specializing its saturated kernel gives a subobject of its actual kernel of the full required length, by exactness of saturated subquotients. This argument is essential. At an arbitrary prime or smaller width the two kernels need not agree. By exactness also the layer specializes to the quotient of the two actual kernels. The local computation can be made on any refinement of the bands since subdivision of a slot is a local isomorphism, by the same period calculation. The kernel descriptions use the height conditions on the slots. As in R pp. 916–917 and Lemma 9.42, at fixed duration one may compute actual kernels with Borel masks and real heights by rounding and the local length bound.

Apply the width radix $p^D$ on the tapes. Generic pullback of the profile kernels agrees with the kernel at w by the commuting square and the generic isomorphism on slots. Thus it induces an integral isogeny
$$
 Q_w(A,B)\longrightarrow Q_W(A,B).                                           \tag{4}
$$
The corresponding map on the slot layer is the radix on the interval of ages from $A(z)$ to $B(z)$ on each piece.

The relevant local consequence is as follows. On a time cell $l\le R\le u$, with layer thickness at most h, (4) vanishes on p-intervals through duration $l(D-hP)_+$. On an age grade $(a,b]$ these are just the lower depths of R p. 572 with $s=D/P$ and $F_-=Pl$. Restricting to a phase cell commutes with this computation. For variable heights, first round both heights on the same mesh, giving thickness at most h plus the mesh. The actual intervals then split into these grades by common refinement of the two level partitions. For any duration strictly below the bound the rounded maps vanish for fine meshes. The unrounded image has zero length by taking the mesh to zero. Indeed the discrepancy is bounded by the sum of the lengths changed in the source and target conditions, at most the duration times the corresponding $L^1$ errors. This uses local maps only and does not require regularity of the rounded profiles.
In the special case that all added ages lie within one fixed interval $(a,b]$, take $h=b-a$. The claim is then just vanishing on a subquotient of that ordinary thickness grade. It does not require projections onto angular level cells.

## 3. Passing to degrees and ordered slopes

The p-length on any one interval is a lower bound for the total degree loss of (4), by the loss inequality of R §5.3. To obtain (1) use **only the special case**. Subdivide $[0,H]$ into intervals of length at most h. For the step from A to B take consecutive profiles $A\vee(B\wedge c)$ at the subdivision endpoints c, using a constant height on a box covering the support. Within each step from c to c', make the increases on one short time cell at a time by taking the maximum with the restriction of $B\wedge c'$ to that cell. The restrictions are minima with large regular scalar indicators. Thus these profiles are regular by the max and min rules and can use open cells, ignoring boundaries. Every increment adds ages only in $(c,c']$. On each its degree difference from width w to W is at least its rank times $l(D-hP)_+$ by vanishing through this duration. The differences telescope. Let the height and time meshes tend to zero to obtain
$$
 D\nu(B-A)\le C_W(B)-C_W(A)-C_w(B)+C_w(A),
$$
which is (1). This avoids adding kernel lengths across a local filtration, where without sharpness one would have only an upper bound.

On a single increment the vanishing through duration $l_i(D-h_i P)_+$ gives the same lower shift of each ordered slope. Indeed the image factors through the corresponding shifted bundle at p, by the vanishing inclusion in R p. 574. Use monotonicity of ordered slopes under an integral isogeny and the shift rule there and R p. 493. Equivalently each nonzero final quotient of the codomain has a full-rank map onto it up to isogeny from the corresponding rational quotient of the source, whose degree rises by at least this shift times its rank. The extra loss at other places is allowed. Subtract $Dr_i$ to obtain the first part of (2).

The means telescope exactly,
$$
 \sum_i\int(L_i-\lambda_i(w))=C_W(G)-C_w(G)-D\nu(G)=J .
$$
Each difference x on layer i has $x\ge-e_i$, hence $|x|\le x+2e_i$. For the downward hinge the change is between $-x-e_i$ and $e_i$. Integration proves (2) and (3).

## 4. A fixed test and a limit that still needs proof

For instance take any sequence of finite chains with fixed G and with maximum increment height and maximum time diameter tending to zero. At every pair of **fixed** large widths the limsups of the negative tails differ by at most a finite endpoint charge, with simultaneous infinity possible. More precisely, for a fixed sequence $\mathcal C$ put
$$
 B_w(\mathcal C)=\lim_{k\to\infty}\limsup_{n\to\infty} T_k(\lambda^{(n)}(w)).
$$
We get
$$
 B_w(\mathcal C)-[E_W(G)-E_w(G)]\le B_W(\mathcal C)\le B_w(\mathcal C).
$$
Here subtracting a bounded per-slope frequency shift makes no difference because it lies between translating the strike by two fixed constants. In particular an infinite obstruction persists. Vanishing at one sufficiently large reference width implies vanishing at every larger width. The two limsups need not agree when the energy changes.

More usefully, let $D_j\ge0$ be **arbitrary**, $k_j\to\infty$. If $B_w(\mathcal C)=0$, pick a diagonal subsequence of chains as fine as needed for each $D_j$ and for the rectangle estimates of B (8.24). We can make the clipped cost at $W_j=w+D_j$ with the shift $D_jR(z_i)$ tend to zero. Indeed choose $n_j$ large enough that $(1+D_j)$ times the largest time diameter is small and the tail at strike $k_j$ at the fixed width is within $o(1)$ of its limsup upper bound. Apply (3). Angular diameters can be required to tend to zero in the input sequence as well. This comparison does not need an estimate for the tail decay in terms of $D_j$. It is applicable to a fixed G with a fixed width that fits the period. In finite-probe.md the shift is a mass. Any extra positive width beyond this mass helps the upper bound provided one uses the larger shift in the comparison.

The key unresolved issue in this application is the existence of a **single** fine chain sequence with $B_w(\mathcal C)=0$. A fixed finite chain has vanishing tails. It is invalid to swap those limits because of clipped-layers.md §§2–3. The new monotonicity concerns the width variation, not the slopes of every fine filtration at the reference width. Even with the latter estimate, the lower comparison in finite-probe.md and an iteration controlling both finite widths would be needed for a germ.

## 5. Checks and boundaries

* [Scratch15](https://github.com/autonomy414941/truth-mines/tree/bsd-leading-volume/Scratch15) has LayerShift.lean, LayerDefect.lean and LayerLimit.lean. The results cover the interval correction, drift and two integral comparisons for general finite measures, (1) from the local length input, passing to the common bound, and dominated convergence at one fixed chain, the finite-mesh lower bound, and transport of vanishing tails along a sequence. LayerCheck.lean audits twelve declarations, using only propext, Classical.choice and Quot.sound. The period, projector and slope inputs are on paper.
* width15.py tests a local triangular matrix model over a truncated power series ring and exact rational couplings. In 1,600 trials with 3,748 grades the full duration recovered the predicted length. Dropping the thickness correction in the vanishing test failed 587 times. In 3,600 coupling tests with 75,342 atoms the error term in each direction mattered, and reducing 2 to 1 in (2) failed 2,175 times. These finite models are sign and constant tests only.
