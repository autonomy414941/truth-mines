# Exact unramified GL₃ triple-product sections

[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) give
one local existence theorem for the triple-product program of Getz,
Gu, Hsu and Leslie ([G], [arXiv 2503.21648v3](https://arxiv.org/pdf/2503.21648v3),
§§4.5, 5.2, 6.2 and 7). The same spherical section has **exact**
Whittaker periods for all Satake triples, including repeated roots, and
all four arguments in the convergence cone. It lives on the open orbit
of the paired rows and tensor cube, is locally constant, has integral
support and satisfies a uniform rapid bound for the **logarithmic**
height described below. The construction picks a minimal-norm section
with the exact full-product periods, rather than identifying the
conjectural Fourier-fixed basic function of [G]. For the full product
(with all six auxiliary weights equal to one) it also has a spherical
unitary symmetry, whose limited role is explained below.

The naïve integral of [G, Theorem 6.2 and Corollaries 6.3, 6.5] leaves
a correction. For example, strip off the three Rankin–Selberg factors
in (6.2.6). With the notation below, the indices
$\ell=0,\ n_i=k_i=1$ and all others zero give
$-\det(D_i) Z_iY_i$. Even after substituting for $Z$ this Laurent
monomial has no other contributor. Its $X$-degree is one, so either
$\ell=1$ or just one $n_j=1$. Its negative $Y$-degrees at the two
other indices force the latter with $j=i$. The desired tensor and
standard factors have no such term. The problem is to correct all
degrees at once on this orbit while enforcing its stabilizer,
integral tests and boundary estimates.

## The period

Let $q$ be the residue cardinality and $S=\sqrt q$. Write
$D_i=\alpha_i^{-1}$ for the inverse Satake matrices,
$X=q^{-s-1/2}$, $Y_i=q^{-s_i-1/2}$. Then
$Z_i=XY_i^2/(S\prod_j Y_j)=q^{-C_i-1/2}$ by [G, (5.2.2)].
For normalized spherical Whittaker functions the value is

$$
\det(1-X D_1\otimes D_2\otimes D_3)^{-1}
\prod_i\det(1-a_iY_iD_i)^{-1}
\det(1-b_iZ_i\wedge^2D_i)^{-1}.
$$

The proof uses intermediate auxiliary weights of modulus at most one.
The frozen headline theorem takes all six equal to one, so it has
full $S_3$ symmetry and the full Euler product displayed above.
No separate assertion of a pure degree-27 basic section is made here.
For arbitrary spherical eigenfunctions we retain the product of their
values at the identity.

Lean proves nonemptiness of normalized inputs, quotient representatives,
conductor-zero scales and the absolute convergence region for each
Satake triple. [Statement/Period.lean](Statement/Period.lean) gives
the integral with all six matrix variables before torus reduction.
It converges absolutely on the sufficient cone of
[Statement/Convergence.lean](Statement/Convergence.lean).
[Statement/Quotient.lean](Statement/Quotient.lean) gives the reduced
integral for arbitrary representatives. It also converges after
oscillation on the larger cone of
[Statement/Spectral.lean](Statement/Spectral.lean). For fixed roots,
$s=2t,\ s_i=t$ with $t$ large positive lies deep inside both cones
and the convergence range of [G]. Indeed $C_i=t$ and with the
radius fixed the slack variable $u$ is of order $q^{-t/3}$.

## Source conventions

The coordinate theorem is valid at **every finite place** of a number
field. For comparison with [G] use its unramified setting in §4.5 and §6.2,
in particular an unramified extension of $\mathbb Q_p$ with $p\geq 5$,
and the following conventions.
These identifications with the paper are explanatory. The formal
statement starts with explicit local spaces and measures.

* Use the rank-one auxiliary input $\pi'_i=\omega_i^{-1}$ from
  central matching in (1.3.1) and §6.2. The roots of
  $\pi_i\times\pi'_i$ are those of $\wedge^2 D_i$. This is the
  factor in (7nA) and the proof of Corollary 10.6. The printed
  (8) has $\pi_i^\vee$ as second input. That rank-three alternative
  even has the wrong central covariance. Twist one Satake triple
  by a unit phase $r$ and scale $X,Y_i$ by $r$. This preserves the
  reduced integrand on unit determinants. Only $Z_i$ changes among
  the $Z$'s, by $r^2$. The exterior-square roots absorb that factor,
  while the roots of $\pi_i\times\pi_i^\vee$ are unchanged.
* Use the positive line character on the top radical and its
  inverse on the Whittaker side. The literal printed pairing of
  two positive characters would give $\psi(x)\psi(x)=\psi(2x)$
  rather than $\psi(x)\psi(-x)=1$ on the top radical. The formal
  period uses the opposite pair consistently throughout. In `Kernel.lean`, `total_phase`
  and `Lifts.kernel_value` combine the Whittaker shear and last
  additive factors into one oscillator: with the physical character
  written $\psi$ it is $\psi(-\lambda(d+\sum_i c_i y_i))$.
  Thus the top radical cancels and the remaining phase is a single
  coupled expression, not an independent sign choice for the last
  factor. `PeriodDescent.period_stabilizer` proves descent with
  this convention, which is also used by the reduced shell formula.
  This does not assert that changing $\lambda$ alone switches just
  the last phase of a differently normalized integral.
* In [Statement/Ambient.lean](Statement/Ambient.lean) the six row
  entries and eight tensor entries are those of (3.3.5) and (3.4.4).
  Absorb the unit $\beta$ of (3.6.4) in the second paired coordinate.
  Inverse transpose on rows becomes inverse action on columns.
  The open orbit uses the frames of (3.5.3) and (4.1.3) with signed
  orders. The rows are $(\varpi^{T_i},0)$ and the fiber coordinates
  $(c_1,c_2,c_3,d)$ in the basis $e_{156},-e_{246},e_{345},e_{456}$
  have $c_i=\varpi^{\kappa_i}w_i$. Compact basis changes act on the
  tensor cube. The integral tests include the two bottom matrix rows
  and the determinant unit of Lemma 3.8.

## Measures and matrix arguments

Use [G, (5.2.4)] with the signs above. Identify $H^e$ with
$\mathrm{GL}_2^3\times\mathbb G_m$ by
$[z,h]\mapsto (B_i=z_i h_i,\tau=\nu(h)\prod z_i)$. Indeed
$\nu=\prod\det B_i/\tau^2$ and the choices
$z_i^2=\det B_i/\nu,\ \prod z_i=\tau/\nu$ form exactly one
$\mathcal E$-torsor. This gives the inverse by descent.
Divide $g_i,B_i$ by $g_i'$ and $\tau$ by $\prod_i g_i'$.
The two central characters cancel. This is the simultaneous central
quotient in the three integrations, with product multiplicative
measure on the scalar variables. The remaining unit of $\tau$ acts
trivially on spherical data, with volume one.

Write $t=\mathrm{ord}(\tau)$, $D=\sum_i\mathrm{ord}\det B_i$.
The argument of the physical section is the translate of the base
point with matrices $\mathrm{diag}(1,B_i)^{-1}g_i$, paired columns
$B_i^{-1}e_1$ and tensor $\tau^{-1}v_0\cdot(B_i)_i$.
The character in (4.1.2) becomes $1/\tau$, hence the multiplier in
(4.2.1) is $S^{t+D}$. The character (5.2.1) is

$$
|\nu|^{A}\prod_i|\det B_i|^{-C_i/2}
=X^{t-D}\prod_i Y_i^{D-t-\mathrm{ord}\det B_i}\ S^{D-2t}.
$$

Use the six Iwasawa decompositions of §4.1 with compact groups of
mass one. Write $r_i$ for the last simple roots on the long groups
and $s_i'$ for the three short shears. After the top radicals and
the matched shears of sum zero, the free variables are
$(r_i-s_i',\sum_i s_i')$. This integral linear change has determinant
of absolute value one when completed by two short shears and the top
rows. It uses the **sum** coordinate. The remaining measure is
the product of four additive measures, counting measure on $t$ and
six flag measures with the inverse Borel moduli. See
[Statement/Cyclic.lean](Statement/Cyclic.lean) and
[PeriodDescent.lean](PeriodDescent.lean). Both additive integer rings
and multiplicative unit groups have mass one.

On a contributing frame let $P_i,R_i$ be the diagonal orders on
the short groups. Put $p=t-\sum_i R_i$. Then
$T_i=-P_i,\ \kappa_i=P_i-R_i-p$. For long diagonal orders $L_i$
the determinant condition gives

$$
L_i=(-A_i-B_i',A_i+P_i,B_i'+R_i).
$$

Here $A_i,B_i'$ are the two bottom orders after removing the short
block. They are written $A_i,B_i$ in the proof guide. Shifting $L_i$
by $T_i$ in all three entries contributes the inverse central
character at $\varpi^{T_i}$. The shifted argument has orders
$(T_i-A_i-B_i',A_i,B_i'-p-\kappa_i)$.
The free variables change by powers of $\varpi$ of orders
$(R_i-P_i,-p)$ to $(y_i,d)$. Their pushforward has multiplier
$q^{\sum_i(R_i-P_i)-p}$. [PeriodCoefficient.lean](PeriodCoefficient.lean)
combines it with the six inverse moduli, the character, the unitary
multiplier and the Plücker factor $|\prod c_i|^{1/2}$ in the section.
[AngleReduction.lean](AngleReduction.lean) restores the probability
averages in $\lambda=\varpi^p z$ and $c_i$ using
$(y_i,d)\mapsto (zw_i y_i,zd)$. [PeriodFubini.lean](PeriodFubini.lean)
passes from the levelwise calculation to the group integral.

Equivalently in the second line of (5.2.5), retain $g_i$ in the
reduction of (6.2.2)–(6.2.4). With $[c]=\prod c_i$, use
$d=[c]y_{\rm old}$ and $\lambda_{\rm old}=[c]\lambda$.
The additive Jacobian is $|[c]|^{-1}$ and the multiplicative
Jacobian is one. Keep the integral in $d$ with its Fourier phase
in place of the cutoff in $\lambda$. The GL₃ arguments are
$\mathrm{diag}(\varpi^{T_i},1,(\lambda c_i)^{-1})g_i$ and the
outside powers in the normalized row frame are
$X^p\prod_i Y_i^{\kappa_i} Z_i^{T_i} q^{T_i+p+\kappa_i}$.
[Kernel.lean](Kernel.lean) and [QuotientSum.lean](QuotientSum.lean)
treat this version with the Core Weil measure on full flags.

## Boundary and Hilbert space

Use the row action of (3.4.4) as in (4.2.6) and Lemma 6.6. The
display in (4.2.4) omits the involution on that row. In the
similitude-one Borel coordinates of (3.5.3) the sum of the shears
is $d/[c]$ and $\delta_{B^e}=|[c]|^{-2}$. The diagonal shear in
(4.2.4) is $y=d/(3[c])$. Thus $d(\sum_i s_i')=|3|\,dy$ and the
extra factor in that display is
$\max(1,|d|/|3|)^{-1/2}$. At the good places this is one on support.
Indeed the ambiguity from an upper triangular compact changes $d$
by a sum of multiples of the integral $c_i$, up to units. All the
representatives in the minimum give the same value. Over 3 the
factor can be smaller, even at $d=c_i=1$, and the comparison can
cost $|3|^{-1/2}$. The Lean normalization uses the sum coordinate
at every place.

For ranks three the remaining row factor is $q^{\sum_i T_i/2}$.
In (4.2.6) take the orders of $z,t_{r-2},t_r$ to be respectively
$A_i,-2A_i-B_i,A_i-B_i$ in each block. The other power in (4.2.7)
is therefore $q^{(5A_i+7B_i)/4}$ per block. The remaining GL₂
spherical average is integrated over the actual maximal compact in
[Statement/HarishChandra.lean](Statement/HarishChandra.lean).
[Statement/Physical.lean](Statement/Physical.lean) uses the product
height built from the normalized logarithmic size $1+l\log q$
at valuation depth $l$. It includes the lower block and its inverse,
the row orders, inverse pivot product and $d/[c]$. This matches the
logarithmic size estimates used in the proof of [G, Lemma 4.3];
it equals one on compact unit data. The literal expression
$1+\max$ in [G, §2.1], however, grows exponentially in valuation
depth, not polynomially. This display appears to omit a logarithm:
[G, Lemma 4.3] uses $1+l\log q$ and the companion
[Getz–Gu–Hsu, §2.3](https://arxiv.org/abs/2608.09446v2) explicitly
uses a logarithmic size. No comparison by taking powers can convert
our logarithmic bound to the literal exponential height. The claim
therefore proves the logarithmic-height version of (4), not the
literally stronger printed desideratum. In our normalization
each of the five height factors is bounded on supported frames by
$1+M\log q$, where $M=\sum_i(T_i+\kappa_i)$; the rapid bound has
constant one above a residue threshold depending only on the power.
The comparison near residue characteristic three is also subject to
the sum-coordinate qualification above.

The order $D-2t$ of the similitude is unrestricted in the period.
In the norm, quotient also by the one-dimensional stabilizer. Its
diagonal with last entry $\varpi^l$ in all six blocks and
$\tau=\varpi^{2l}$ has grade $-l$ and scales the normalized
pullback by $S^{5l}$. Hence one samples precisely grade zero,
with the residual stabilizer units of mass one. Indeed (4.1.3) contributes
$\prod_i|\det B_i|^{-1/2}$ on the row orbit. The matrix change
$g_i\mapsto\mathrm{diag}(1,B_i)^{-1}g_i$ contributes
$\prod_i|\det B_i|^{-1}$ on the top radical quotient. At grade
zero the combined multiplier $\prod_i|\det B_i|^{-3/2}$ is
exactly $|S^{t+D}|^2$. The norm of the pullback therefore uses
the four additive variables and six flag measures. [CellEnergy.lean](CellEnergy.lean) and
[EnergySeries.lean](EnergySeries.lean) compute and bound it directly.

[Statement/Cyclic.lean](Statement/Cyclic.lean) takes the closed
span of the translates of **all** square-integrable spherical
sections of this normalized induction. The proof constructs the
strongly continuous unitary action there. For real weights and each
allowed unit twist, it constructs a complex-linear unitary involution
fixing the specified vector and intertwining inverse transpose with
the inner twist of (3.4.3). Conjugation together with a top-row sign
gives a commuting real structure. On any real spherical cyclic
vector the relevant Gram matrices agree by the Cartan double-coset
identity. [SphericalInvolution.lean](SphericalInvolution.lean)
extends from orthogonal cyclic spaces, starting with the prescribed
one. This is a general spherical real-vector/Gram-matrix argument,
not a construction of the intended Fourier kernel. The unit twists
amount to compact conjugations; they are not claimed as additional
external novelty. No choice of a common transform for different
weights is asserted. In particular, the involution clause does not
establish compatibility with the individual fiber transforms or
preservation of the conjectural Schwartz space.

The theorem concerns the local period and the spherical part of
the Hilbert-space question. A transform on the full space preserving
a Schwartz space containing all open-orbit test sections, the
adelic Poisson formula of Conjecture 4.9 and the resulting analytic
continuation and functoriality remain open here.

## Proof guide

1. [SchurExpansion.lean](SchurExpansion.lean) expands the product in
   Schur polynomials. A signed table has 27 tensor entries, nine
   singleton entries and nine complementary-pair entries, together
   with a Weyl permutation in each block. Order the shifted margins
   strictly. The Vandermonde argument is extended across coincident
   roots by a summable majorant. [Cancellation.lean](Cancellation.lean)
   pairs off tables whose second row cannot fit in the available
   integral orders. Swapping two Weyl shifts is compensated along a
   single coordinate axis of the tensor table.
2. Write $n,k_i,l_i$ for the tensor, singleton and pair degrees.
   For second and third rows $u_i,v_i$, put $h_i=u_i+v_i-l_i$.
   The initial shares are $e_i=\min(h_i,k_i+\sum_{j\ne i}h_j)$.
   Hold every table entry except the all-zero tensor cell fixed.
   [Anchors.lean](Anchors.lean) groups the stable range into one ray.
   [Capping.lean](Capping.lean) and [Rectangles.lean](Rectangles.lean)
   shorten the shares at earlier degrees while preserving the
   inequalities needed for integral support. At the exceptional
   equal rectangles we decrease the first share by one. The final
   average permutes the three blocks and the weights together to
   restore every symmetry of the weights.
3. For final shares $e_i$ put $E=\sum e_i$, $p=n-E$,
   $T_i=e_i+l_i$, $\kappa_i=k_i+E-2e_i$,
   $A_i=T_i-u_i$, $B_i=h_i-e_i$. The identity

$$
S^E X^{n-E}\prod_iY_i^{\kappa_i}Z_i^{T_i}
=X^n\prod_iY_i^{k_i}Z_i^{l_i}
$$

   pays for the displacement of the Fourier order. In the GL₃ frame
   with exponents $(-A_i-B_i,A_i,B_i)$, let $y_i$ be the remaining
   simple root. [Profile.lean](Profile.lean) uses a box
   $y_i\in\varpi^{-J_i}\mathcal O$ and amplitude
   $S^E\prod_i q^{A_i+2B_i-J_i}$ times the signed auxiliary weights.
   On the ray use $\mathbf1_{\mathcal O}(d)$. At an earlier degree
   use the inverse transform of a single negative valuation shell
   at $d+\sum_i c_i y_i$. This joint argument is invariant under
   opposite shears. Separating the cutoff in $d$ from the $y_i$
   integrals could lose terms with $p+\kappa_i<0$.
4. [Glue.lean](Glue.lean) checks frame overlaps.
   [PhysicalSmooth.lean](PhysicalSmooth.lean) descends local constancy.
   [Decay.lean](Decay.lean) uses the positive saving from the share
   bounds and at most $216(1+M)^{45}$ profiles at fixed orders.
   [Rapid.lean](Rapid.lean) compares with the actual compact average
   and gives the uniform height bound, including the unit orbit.
5. [Kernel.lean](Kernel.lean) cancels the radical characters, leaving
   $\psi(-\lambda(d+\sum_i c_i y_i))$ for the positive line convention.
   [FlagVolume.lean](FlagVolume.lean) gives the orbit mass
   $q^{-2A_i-4B_i}$. With the box volume $q^{J_i}$ and the residual
   Whittaker modulus $q^{A_i+2B_i}$ this cancels the corresponding
   amplitude. The highest weight at inverse roots is
   $(T_i+p+\kappa_i-B_i,T_i-A_i,A_i+B_i)$.
   [Matching.lean](Matching.lean) identifies each surviving term.
   [Absolute.lean](Absolute.lean) estimates norms before cancellation.
   [QuotientSum.lean](QuotientSum.lean) regroups the two series.
   [PeriodFormula.lean](PeriodFormula.lean) evaluates the full period.
6. The exact periods alone need not determine a physical section.
   [Projected.lean](Projected.lean) defines `balanced` by projection
   of the explicit profile section and then uses permutation averaging.
   [Determine.lean](Determine.lean), `determine` and `determine_pieces`,
   isolate each projected coefficient from agreement of normalized
   periods. [PhysicalMinimum.lean](PhysicalMinimum.lean),
   `physical_minimum`, transfers the resulting Pythagorean identity
   to the actual physical norm and proves equality rigidity by
   `extension_unique`. Minimality is a concrete normalization
   among exactly the smooth, compact-invariant, integrally supported,
   line-character-equivariant sections with the normalized periods
   specified in the claim, not an identification with the
   Fourier-fixed basic function posited in [G].

The exact Euler-product expression by itself might be produced by a
formal Hecke-series construction without controlling its geometric
support. The substantive step here is to realize that expression
with the integral-frame constraints and uniform logarithmic rapid
bound at every degree. The share redistribution and capping in
steps 2–4 enforce these support constraints while controlling
all signed profiles at once.

For comparison, [Sakellaridis](https://arxiv.org/abs/1410.2312)
studies inverse Satake transforms on spherical varieties; see §2
and its open-Borel-orbit hypothesis. In the effective algebraic
coordinates underlying the rank-three product model, the Borel
dimension is $3\cdot6+3\cdot3+1=28$, whereas the orbit dimension
from the 12 upper coordinates, four free coordinates and
one split stabilizer direction is $40-9=31$. Thus the direct
spherical-variety inverse Satake theorem does not apply to this
combined orbit. This dimension comparison is explanatory, not a
separate formal algebraic-group theorem.
[Getz, Gu and Hsu](https://arxiv.org/abs/2608.09446) study transforms
on individual fibers. The present proof constructs and estimates the
section on the combined orbit. It uses the Core spherical
Casselman–Shalika formula and actual local quotient measures.

## Scope and prior-work check

The formal entry is `Claim.spherical_triple_product_basic_section` and
its identically typed theorem in `Solution.lean`. The proof is the
explicit coordinate construction for the full product; it is not a
formal identification of the coordinate model with every global
geometric space in [G]. The comparison was checked against [G, v3]
(10 September 2026), in particular Theorem 6.2, Corollaries 6.3 and 6.5,
and the distinction between the naive and actual basic function in
§1.4. Their approximate local section does not give the exact period
with correction factor one. The closest related fiber transform
construction is [Getz–Gu–Hsu, arXiv:2608.09446v2](https://arxiv.org/abs/2608.09446v2),
(11.0.2), Lemmas 11.3–11.4 and Corollary 11.5. The lemmas give
support/decay and exact zeta integrals for the basic functions on
individual affine bundles (Rankin–Selberg and standard factors),
and the corollary proves that they lie in the corresponding
Schwartz space and are fixed by the single-fiber Fourier transform.
They do not
give the coupled 27-root tensor factor with the joint integral
support constraints. The combined-fiber compatibility is also
part of the remaining program in [G, §11.3]. Here the external
delta is the exact full-product period with all those local
support constraints and the proved logarithmic-height estimate;
the square-norm minimum provides a normalization. The abstract
spherical unitary action is a property of that same physical
section in the spherical cyclic space, addressing a limited aspect
of the program's Hilbert-space question. The general Gram-matrix
construction is not a proof of the period or a separate claimed
external result. A full transform on the
general Schwartz space and a global functorial transfer are not
asserted.

### Correspondence of the frozen clauses with the source

| Formal clause | Relation to [G] |
| --- | --- |
| `physicalSupport`, `physicalSmooth`, `physicalCompact`, `physicalRadical` | Explicit integral coordinate support, local constancy, compact action and line character; compare §§3.5–3.8 and 4.2, with the stated coordinate comparison. |
| `physicalRapid` | Uniform rapid estimate in the logarithmic normalization above, related to (4) but not the literal exponential height in §2.1. |
| `realizes`, `groupFormula`, `regular`, `descends`, shell sums | The exact local zeta period with the (7nA) factors, motivated by (8); inverse central character replaces the inconsistent printed dual input. The absolute and oscillatory convergence cones are separately stated. |
| Norm and equality rigidity | Minimal-norm normalization among the smooth, compact-invariant, integrally supported, line-character-equivariant sections with the prescribed periods. |
| `unitaryModel` | Abstract spherical unitary action and involution; it does not prove the Schwartz-space Fourier-transform requirements (1)–(3). |

The link with the algebraic source varieties is deliberately
explanatory. Within the explicit model, `Level.base_frame`
([GroupBase.lean](GroupBase.lean)) computes the physical orbit map
on the Iwasawa frames; `base_dilation` in
[GroupDilation.lean](GroupDilation.lean) proves the split direction
fixes the base point; `period_stabilizer` and `period_coordinates`
([PeriodDescent.lean](PeriodDescent.lean)) give descent and the
free-coordinate formula; and `radial_projection`
([FlagMeasure.lean](FlagMeasure.lean)) proves that the flag measure
pushes forward to the existing Weil quotient measure. These
are actual local identities, not a formal theorem identifying the
full algebraic stabilizer or the global Schwartz space of [G].
