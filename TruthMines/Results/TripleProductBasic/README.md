# A minimum-norm unramified GL₃ triple-product section

At every finite place of a number field we construct **one spherical
section on the combined orbit** of the paired rows and the tensor cube.
Its full Whittaker period equals the triple-product Euler factor
times the six auxiliary factors, with correction factor one. The
same section works for every Satake triple, including repeated roots,
and every point of the absolute convergence cone. It has integral
support and a uniform rapid bound in logarithmic height. Among all
smooth spherical sections with the same support condition, line
character and the prescribed normalized periods **at finite-order
Satake data alone**, it uniquely minimizes the squared norm.
Both minimality and equality rigidity hold in physical coordinates.

[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean)
prove this local result for ranks $(3,3,3)$ in the program of Getz,
Gu, Hsu and Leslie ([G], [arXiv:2503.21648v3](https://arxiv.org/pdf/2503.21648v3),
Conjecture 4.9, §§4.5, 5.2, 6.2, 7). The target is the period in
(8) with the inverse central character as in (7nA). We explain the
source conventions below. Identification with a Fourier-fixed basic
function, the Schwartz-space transform, Poisson summation and the
global consequences of Conjecture 4.9 remain open here.

The target comes from [G, §1.4, pp. 5–6, §4.5, (3)–(4) and §7,
(7nA) and (8)]. It asks for the exact simultaneous period, integral
support and rapid decay of the same basic section. Fourier invariance
in (3) is an additional requirement. The integral with this section
would enter the good factors in the application to the global
triple product in [G, Theorem 10.1]. The assertion here uses no
global continuation or nonvanishing hypotheses.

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
In Core's spherical Casselman–Shalika convention the degree-$j$
minuscule operator has eigenvalue
$q^{j(3-j)/2}e_j(\alpha_i)$, where $e_j$ is elementary symmetric.
Thus the uniformizer acts by $\det\alpha_i$, the roots of
$\pi_i^\vee$ are $D_i$, and those of $\pi_i\otimes\omega_i^{-1}$
are exactly the three pairwise products from $D_i$.
For normalized spherical Whittaker functions the value is

$$
\det(1-X D_1\otimes D_2\otimes D_3)^{-1}
\prod_i\det(1-a_iY_iD_i)^{-1}
\det(1-b_iZ_i\wedge^2D_i)^{-1}.
$$

The proof uses intermediate weights $a_i,b_i$ of modulus at most
one. In the theorem they all equal one. This gives the full Euler
product and permutation symmetry. For arbitrary spherical
eigenfunctions the answer is multiplied by $\prod_i W_i(1)$.
The theorem supplies conductor-zero scales and flag representatives,
and for every Satake triple it supplies normalized Whittaker functions
and points of the absolute convergence region.

[Statement/Original.lean](Statement/Original.lean) retains the
three auxiliary GL₁ inputs, the three long and three short matrices
and the extra scalar. [Statement/Period.lean](Statement/Period.lean)
uses the effective group after absorption. Its integral is absolutely
convergent on the smaller cone below. [Statement/Quotient.lean](Statement/Quotient.lean)
gives the reduced integral for arbitrary flag representatives.
After the oscillatory integrations the reduced series has the
same value throughout the larger cone.

To compare the domains with [G, Proposition 5.2], choose
$R>\max_{i,j}|D_{ij}|$ and write $\rho=\log_q R$,
$x=\Re(s)+1/2$ and $y_i=\Re(s_i)+1/2$. Take the union over such $R$.

| Region | Inequalities for all $i$ |
| --- | --- |
| [Reduced](Statement/Spectral.lean) | $x>3\rho$, $y_i>\rho$, $\Re(C_i)+1/2>2\rho$ |
| [Absolute](Statement/Convergence.lean) | $x>3\rho$, $y_i>x/3$, $\Re(C_i)>x/6+3\rho/2$ |

In the second row put $u=q^{-(x-3\rho)/6}$ and
$\theta=q^{-\delta}$. The three strict margins are equivalent
to margins at least $\delta,3\delta,3\delta$, respectively, for
some common $\delta>0$. Thus for fixed Satake data the second
row includes the range where $\Re(s)$, $\Re(s_i-s/3)$ and
$\Re(C_i-s/6)$ are all sufficiently large as in (5.2.6).
For example $s=2t$, $s_i=t$ gives $C_i=t$.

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
  factor in (7nA), the proof of Proposition 10.4 immediately
  after (10.0.9), and the proof of Corollary 10.6. The printed
  (8) has $\pi_i^\vee$ as second input. That rank-three alternative
  even has the wrong central covariance. Twist one Satake triple
  by a unit phase $r$ and scale $X,Y_i$ by $r$. This preserves the
  reduced integrand on unit determinants. Only $Z_i$ changes among
  the $Z$'s, by $r^2$. The exterior-square roots absorb that factor,
  while the roots of $\pi_i\times\pi_i^\vee$ are unchanged.
* Use the positive line character on the top radical and its
  inverse on the Whittaker side. The literal printed pairing of
  two positive characters would give $\psi(x)\psi(x)=\psi(2x)$
  on the top radical. The choice here gives $\psi(x)\psi(-x)=1$.
  In `WhittakerMatrix.lean`, `total_phase` and `Lifts.kernel_value` combine
  the Whittaker shear and last additive factor into one oscillator.
  With physical character $\psi$ this is $\psi(-\lambda(d+\sum_i c_i y_i))$.
  This coupled sign is used throughout the reduction, including
  `period_stabilizer` in `PeriodDescent.lean`.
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
$\mathcal E$-torsor. The kernel is
$\mathcal E=\{(\epsilon_i)\in\mu_2^3\mid \prod_i\epsilon_i=1\}\simeq\mu_2^2$,
acting by simultaneous signs on $z_i,h_i$. The product equation
is consistent since the product of the three squares is
$(\tau/\nu)^2$. Taking square roots of the first two factors gives
the inverse after a faithfully flat extension. Any two choices
give the same point of the quotient. This is an isomorphism after
descent, so the resulting coordinates apply to all local points
even if individual square roots are missing in the local field.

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

The equality before and after removing these scalars is pointwise.
In [Statement/Original.lean](Statement/Original.lean) let the raw
auxiliaries be $a_i=g_i'$, put $\ell_i=\mathrm{ord}(a_i)$,
$L=\sum_i\ell_i$, and denote the raw short determinant orders
by $D_i'$, their sum by $D'$ and the raw scalar order by $t'$.
The row columns are $a_i B_i^{-1} e_1$ and the long arguments are
$\mathrm{diag}(a_i,B_i)^{-1}g_i$. In the first line of (5.2.5)
the multiplier of the section is $S^{t'+D'-3L}$.
The exponents of $X,Y_i,S$ in the character are respectively

$$
t'-D'+L,\qquad D'-t'-D_i'+2\ell_i-L,\qquad D'-2t'.
$$

The inverse coordinates, formalized in
[RawVariables.lean](RawVariables.lean), are
$t_0=\tau'/\prod_i a_i$, $t=\mathrm{ord}(t_0)$,
$\varepsilon=t_0\varpi^{-t}$ and
$(g_i,B_i)=(a_i^{-1}g_i^{\rm raw},a_i^{-1}B_i^{\rm raw})$.
In particular, the map from an effective point, three scalars and
one unit to the raw tuple is bijective.

Starting with an effective representative, multiply $g_i,B_i$ by
$a_i$ and $\tau$ by $\varepsilon\prod_i a_i$ with $\varepsilon$ a
unit. Then $t'=t+L$ and $D_i'=\mathrm{ord}\det B_i+2\ell_i$ for
the effective $B_i$. All auxiliary orders cancel in those exponents
and the section multiplier. The extra tensor unit acts through the
compact group. Each $W_i$ picks up its central character and the
GL₁ input cancels it. [CentralDescent.lean](CentralDescent.lean)
proves this identity for arbitrary choices of the scalars and
unit, even depending on the group point. Thus the composed
integrand equals a fixed function before any integration.
In the Haar comparison one can first fix the auxiliary scalars.
The substitutions in the other factors are translations, and the
simultaneous central quotient removes the three multiplicative
measures. The units of the remaining scalar have mass one.

Use the six Iwasawa decompositions of §4.1 with compact groups of
mass one. Write $r_i$ for the last simple roots on the long groups
and $s_i'$ for the three short shears. After the top radicals and
the matched shears of sum zero, the free variables are
$(r_i-s_i',\sum_i s_i')$. This integral linear change has determinant
of absolute value one when completed by two short shears and the top
rows. It uses the **sum** coordinate. The remaining measure is
the product of four additive measures, counting measure on $t$ and
six flag measures with the inverse Borel moduli. See
[Statement/Norm.lean](Statement/Norm.lean) and
[PeriodDescent.lean](PeriodDescent.lean). Both additive integer rings
and multiplicative unit groups have mass one.

More intrinsically, let $P$ map the effective group to the product
of all six left unipotent quotients and $\mathbb Z$. Write $dQ$ for
the product of their Weil and counting measures and $U(z)$ for
the section of the four free coordinates in [Statement/Action.lean](Statement/Action.lean).
For **every** right inverse $L$ of $P$, every right translate $a$
and every nonnegative measurable left-stabilizer-invariant test $F$,
[MatrixIntegration.lean](MatrixIntegration.lean) proves

$$
\int F(U(z)g a)\,d\mathrm{density}(g,z)
=\int\left[\int F(U(z)L(q))\,dz\right]\,dQ(q).
$$

Here the stabilizer means its unipotent part. The inner integral on
the right is measurable as a function of $q$ for arbitrary $L$.
Translation in the four free coordinates makes the inner integral
constant on full unipotent orbits. Surjective Borel descent and
the Core quotient projections then give the formula. This is the
`disintegration` clause of the original period, including at places
above 3.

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
$q^{\sum_i(R_i-P_i)-p}$. [PeriodLevels.lean](PeriodLevels.lean)
combines it with the six inverse moduli, the character, the unitary
multiplier and the Plücker factor $|\prod c_i|^{1/2}$ in the section.
[PeriodDescent.lean](PeriodDescent.lean) restores the probability
averages in $\lambda=\varpi^p z$ and $c_i$ using
$(y_i,d)\mapsto (zw_i y_i,zd)$. [PeriodLevels.lean](PeriodLevels.lean)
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
[WhittakerMatrix.lean](WhittakerMatrix.lean) and [QuotientSum.lean](QuotientSum.lean)
treat this version with the Core Weil measure on full flags.

## Boundary estimates and squared norm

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
logarithmic size estimates used in the proof of [G, Lemma 4.3].
It equals one on compact unit data. Section 2.1 of [G] calls
these functions ‘log norms’, but the displayed $1+\max$ grows
exponentially in valuation depth. Lemma 4.3 uses $1+l\log q$.
The companion [Getz–Gu–Hsu, §2.3](https://arxiv.org/abs/2608.09446v2)
explicitly uses $\sigma=1+\log(\max(\ldots))$. Our estimate addresses
the logarithmic-height version of (4). It does not imply the
bound for the literal exponential height by changing the power.
Each of the five height factors on supported frames is bounded
by $1+M\log q$, where $M=\sum_i(T_i+\kappa_i)$. The rapid bound has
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
   [Profile.lean](Profile.lean) groups the stable range into one ray.
   [Capping.lean](Capping.lean)
   shortens the shares at earlier degrees while preserving the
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
5. [WhittakerMatrix.lean](WhittakerMatrix.lean) cancels the radical characters, leaving
   $\psi(-\lambda(d+\sum_i c_i y_i))$ for the positive line convention.
   [FlagVolume.lean](FlagVolume.lean) gives the orbit mass
   $q^{-2A_i-4B_i}$. With the box volume $q^{J_i}$ and the residual
   Whittaker modulus $q^{A_i+2B_i}$ this cancels the corresponding
   amplitude. The highest weight at inverse roots is
   $(T_i+p+\kappa_i-B_i,T_i-A_i,A_i+B_i)$.
   [Torus.lean](Torus.lean) identifies each surviving term.
   [Absolute.lean](Absolute.lean) estimates norms before cancellation.
   [QuotientSum.lean](QuotientSum.lean) regroups the two series.
   [PeriodFormula.lean](PeriodFormula.lean) evaluates the full period.
6. To select a canonical solution, impose the minimum norm condition.
   [Projected.lean](Projected.lean) defines `balanced` by projection
   of the explicit profile section and then uses permutation averaging.
   [Determine.lean](Determine.lean), `determine` and `determine_pieces`,
   isolate each projected coefficient from agreement of normalized
   periods. For fixed degree this gives a finite Schur relation.
   Multiply by the Weyl denominators and separate two distinct
   exponent tables by inserting a primitive root of order greater
   than both entries at a coordinate where they differ. The test
   set is closed under multiplication. Successive elimination
   therefore needs only roots of unity. This countable Satake
   family belongs to the tempered unramified locus in [G, §6.2].
   The four complex shifts still vary on the absolute cone.
   [PhysicalMinimum.lean](PhysicalMinimum.lean),
   `physical_minimum`, transfers the resulting Pythagorean identity
   to the actual physical norm and proves equality rigidity by
   `extension_unique`. Minimality is a concrete normalization
   among exactly the smooth, compact-invariant, integrally supported,
   line-character-equivariant sections with the normalized periods
   specified in the claim. The squared distance identity even
   permits competitors of infinite norm. Equality of norms forces
   pointwise equality of the two physical sections.

## Comparison with other constructions

The exact determinant series alone does not control the support or
the size of a section on this orbit. In the construction above, the
redistribution, capping and gluing in steps 2–4 impose the integral
tests while controlling all signed profiles simultaneously.

* [G, v3, Theorem 6.2 and Corollaries 6.3, 6.5] compute the naïve
  integral with the correction discussed above. The distinction
  between this section and the basic function sought in Conjecture
  4.9 already appears in §1.4.
* [Getz–Gu–Hsu, arXiv:2608.09446v2](https://arxiv.org/abs/2608.09446v2),
  (11.0.2), Lemmas 11.3–11.4 and Corollary 11.5 give support, decay,
  exact zeta integrals and Fourier invariance on individual affine
  bundles. The present problem requires the additional 27-root
  tensor factor with the joint support conditions. Compatibility
  with the individual transforms is part of [G, §11.3].
* Byoungwoo Lee's two manuscripts also target coefficient one.
  The titles below are from the title pages of the linked PDFs.
  The repository records use different titles.
  * [Edge Nonvanishing for Triple Products of Fixed Symmetric Powers in the Interior Rank Range](https://zenodo.org/records/22803829/files/HD3_PaperIII_AllInterior_Manuscript_v1.0.pdf?download=1),
    17 September 2026, [record v1.0](https://doi.org/10.5281/zenodo.22803829),
    PDF v0.2r9, §7.1, Lemma 7.1, Proposition 7.2 and Remark 7.3
    (PDF pp. 15–16). The remark explicitly limits the result to
    the distinguished restricted section.
  * [Coherent Weak Tensor Transfers from Hybrid Restricted Triple Products](https://zenodo.org/records/23191402/files/Coherent_Weak_Tensor_Transfers_Compositio_v2.0.pdf?download=1),
    6 October 2026, [record v2.0](https://doi.org/10.5281/zenodo.23191402),
    §7, (7.1) and the paragraph immediately above (7.2), pp. 13–14,
    Proposition 7.1. The infinite series is explicitly used as a
    stabilized punctured germ.

  These prescriptions take $H_m$ by inverse Satake applied to
  $\mathrm{tr}\,\mathrm{Sym}^m(D_1\otimes D_2\otimes D_3)$ and use
  finite cutoffs. Stabilization at each fixed $m$ leaves open the
  construction of one locally constant section with simultaneous
  matrix, integral and uniform boundary conditions. This distinction
  holds even granting all the shell identities.

  A separate caution concerns the shift after (7.1). Commutation
  of the radial shift with a fixed spherical Hecke operator holds.
  For $(Df)_m=q f_{m-1}$ and $(M_H f)_m=H_m f_m$ the commutator is
  $((DM_H-M_HD)f)_m=q(H_{m-1}-H_m)f_{m-1}$. Thus fixed-operator
  commutation alone does not justify moving a shell-dependent
  multiplier through the shift. Already at identity Satake data
  $H_0,H_1$ have eigenvalues $1,27$. We use no result from either
  manuscript.
* [Sakellaridis, §2](https://arxiv.org/abs/1410.2312) studies
  inverse Satake transforms on spherical varieties with an open
  Borel orbit. Here the effective group has dimension
  $3\cdot9+3\cdot4+1=40$ and its Borel has dimension
  $3\cdot6+3\cdot3+1=28$. The open homogeneous orbit has dimension
  $40-(12-4)-1=31$ after the eight stabilizing upper coordinates
  and one split direction. Hence the Borel cannot have an open
  orbit there. This dimension count explains the scope of the
  comparison. The Lean proof uses the Core spherical
  Casselman–Shalika formula and local quotient measures.

## Guide to the statement

The Lean claim uses explicit local coordinates. The following
dictionary records the comparison to [G]. It makes no assumption
about a global Schwartz space.

| Definitions | Comparison and normalizations |
| --- | --- |
| [`coordinates`, `turn`, `openOrbit`, `physicalSupport`](Statement/Ambient.lean) | (3.3.5), (3.4.4), (3.5.3) and Lemma 3.8. Integral rows, tensor, bottom matrix rows and determinant units. |
| [`basePoint`, `generator`](Statement/Action.lean) | (4.1.2), (4.2.1), (5.2.5). Pullback of the physical section with the norm multiplier. |
| [`Arguments.value`, `representative`, `originalFormula`](Statement/Original.lean) | (5.2.1)–(5.2.5) before central absorption, including the compact scalar. |
| [`eta`, `period`, `groupFormula`, `torsionTests`](Statement/Period.lean) | (5.2.1)–(5.2.5) after absorption. The last definition uses only normalized finite-order Satake tests, without a norm hypothesis. |
| [`free`](Statement/Stabilizer.lean), [`density`](Statement/Norm.lean) | §4.1 and (5.2.4). Disintegration over six Weil measures, four free additive coordinates and counting measure on scalar orders. |
| [`grade`](Statement/Action.lean), [`squareNorm`](Statement/Norm.lean) | (4.1.3) and (4.2.1). Only the norm selects the grade-zero slice. |
| [`xi`](Statement/HarishChandra.lean), [`height`, `physicalRapid`](Statement/Physical.lean) | (4.2.4)–(4.2.9) with the sum coordinate, logarithmic size and the compact GL₂ average. |
| [`Z`, `euler`, `cone`](Statement/Spectral.lean), [`integralCone`](Statement/Convergence.lean) | (5.2.2), (5.2.6), (7nA) and (8), with the GL₁ input explained above. |
| [`kernel`, `shellIntegral`](Statement/Quotient.lean) | Reduced integral following (6.2.2)–(6.2.4), with the coupled additive phase. |
| [Minimum and equality case](Statement.lean) | Intrinsic normalization by the prescribed periods, an additional characterization of this witness. |

Within the model, [GroupMatrix.lean](GroupMatrix.lean) computes the
orbit map on Iwasawa frames. [PeriodDescent.lean](PeriodDescent.lean)
proves unipotent descent and the free-coordinate identity.
[FlagMeasure.lean](FlagMeasure.lean) projects the flag measure onto
the Core Weil quotient. [MatrixIntegration.lean](MatrixIntegration.lean)
proves disintegration for arbitrary representatives.
[CentralDescent.lean](CentralDescent.lean)
connects the original and effective matrix arguments. The algebraic
identification of the global varieties and stabilizers in [G] lies
outside this local theorem.
