# Exact spherical sections for three GL₃ factors

[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) give one
local theorem in the program of Getz, Gu, Hsu and Leslie
([G], [arXiv 2503.21648v3](https://arxiv.org/pdf/2503.21648v3)).
At every finite place of a number field we construct a smooth spherical
section on the open row and tensor orbit, with integral support, uniform
rapid decrease and a prescribed Whittaker integral. The same section
works for all Satake parameters, including repeated roots, and all
four variables. The character has conductor the integer ring.

The naïve section in [G, Theorem 6.2 and Corollaries 6.3, 6.5] leaves
a rational correction factor. The construction here gives an exact
product. It also gives a section for the degree-27 factor alone. The
difficulty is realizing the inverse spectral expansion **on this space**,
with its character, integral tests and decay near the boundary.
The construction is explicit and allows choices. No canonicity,
membership in a conjectural Schwartz space, Fourier invariance, global
Poisson formula, continuation of a global L-function or automorphic
transfer is asserted.

## The target

Let $q$ be the residue cardinality and $S=\sqrt q$. Use the three
inverse Satake matrices $D_i=\alpha_i^{-1}$ and write
$X=q^{-s-1/2}$, $Y_i=q^{-s_i-1/2}$. Then
$Z_i=XY_i^2/(S\prod_jY_j)=q^{-C_i-1/2}$ by [G, (5.2.2)].
For normalized spherical Whittaker functions the value is

$$
\det(1-X D_1\otimes D_2\otimes D_3)^{-1}
\prod_i\det(1-a_iY_iD_i)^{-1}
\det(1-b_iZ_i\wedge^2D_i)^{-1}.
$$

The six complex weights have modulus at most one. Set them all to one
for the full product, or all to zero for the tensor factor alone. For
arbitrary spherical eigenfunctions we retain the product of their
values at the identity. Lean proves existence of normalized inputs and
of a point in the absolute convergence region for every triple of
Satake parameters. [Statement/Spectral.lean](Statement/Spectral.lean)
gives the exact cone for the asserted sum of integrals.
[Statement/Convergence.lean](Statement/Convergence.lean) gives the
sufficient smaller cone for summability with the absolute value
**inside** the integrals. We make no maximality claim for either cone.

**Source conventions.** The rank-one auxiliary input is
$\pi_i'=\omega_i^{-1}$ as required by central matching in [G, §6.2].
The roots of $\pi_i\times\pi_i'$ are precisely those of
$\wedge^2D_i$. This follows (1.3.1), (7nA) and the proof of Corollary
10.6. The printed display (8) instead has $\pi_i^\vee$ as the second
input, of rank three. We only treat the rank-one convention. We use
opposite characters on the radical and in the Whittaker function
so their product descends. The sign of the last Fourier phase is the
sign in the Whittaker function.

## Geometry and measures

The identification with [G] uses the following coordinate conventions.
The formal claim starts with these explicit local spaces and measures.
It does not invoke an unfolding theorem.

* In [Statement/Ambient.lean](Statement/Ambient.lean) use the six paired
  row entries and eight tensor entries of (3.3.5) and (3.4.4). Absorb
  the unit $\beta$ of (3.6.4) in the second paired coordinate. The
  inverse-transpose row action becomes the inverse action on columns.
  The open orbit is given by the image of the frames of (3.5.3) and
  (4.1.3), with arbitrary signed orders. The normalized rows are
  $(\varpi^{T_i},0)$ and the four fiber coordinates are
  $(c_1,c_2,c_3,d)$ in the basis $e_{156},-e_{246},e_{345},e_{456}$,
  with $c_i=\varpi^{\kappa_i}w_i$. The compact changes of basis act
  on the actual tensor cube. Auxiliary scalar units can be absorbed
  into the three two-dimensional bases, a common tensor unit and
  right central units in the three GL₃ factors. Smoothness uses the
  ambient subspace topology. The integral tests include the bottom
  two matrix rows and the determinant unit of Lemma 3.8.
* [Statement/Quotient.lean](Statement/Quotient.lean) uses the second
  integral of (5.2.5) in the torus coordinates of (6.2.2)–(6.2.4).
  To recover the formula on this support, apply the compact reductions
  of §6.2, retaining the matrix variables and the additive coordinate.
  With $[c]=\prod c_i$, set $d=[c]y_{\rm old}$ and
  $\lambda_{\rm old}=[c]\lambda$. This gives the additive Jacobian
  $|[c]|^{-1}$ and phase $\psi(\lambda d)$. The original section
  contains the Plücker factor $|[c]|^{1/2}$ of (3.5.9), divided out
  in the function called `normalized`. Central matching cancels the
  common scalar in the two Whittaker inputs. The GL₁ input contributes
  $\omega_i(\varpi^{T_i})^{-1}$. The angular part of the row parameter
  is absorbed by the compact action. Before evaluating the GL₃
  functions the remaining powers from (6.2.4) are

$$
X^p\prod_i Y_i^{\kappa_i} Z_i^{T_i} q^{T_i+p+\kappa_i},
\qquad \lambda=\varpi^p z .
$$

* The GL₃ arguments are
  $\mathrm{diag}(\varpi^{T_i},1,(\lambda c_i)^{-1})g_i$.
  Integrate modulo the top radical in stages, over the remaining
  simple root and the full left unipotent quotient. The latter uses
  the Core Weil measure. Additive integer rings and multiplicative
  unit groups have mass one. The section vanishes outside nonnegative
  $T_i,\kappa_i$ and unit determinants. For arbitrary representatives
  the two inner integrals, with and without absolute values, descend
  pointwise to integrable functions on each shell.
* [Statement/HarishChandra.lean](Statement/HarishChandra.lean) uses
  the genuine GL₂ spherical average. In (4.2.4) use the action of
  (3.4.4) as in (4.2.6) and Lemma 6.6. In the integral frame the
  denominator is one since $|d|\le1$, and the resulting factor is
  $q^{\sum_i T_i/2}$. The printed row in (4.2.4) omits the involution.
  The height in our theorem is explicitly $1+M\log q$ with
  $M=\sum_i(T_i+\kappa_i)$. We use a normalized logarithmic height
  throughout. The literal $1+\max$ in §2.1 would already give two
  on an identity matrix. On the support, sizes in (4.2.8) including
  inverses and $d/[c]$ are at most $q^{O(M)}$.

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
   equal rectangles we decrease the first share by one. In particular
   permutation symmetry of the section is not asserted.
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
   $\psi(\lambda(d+\sum_i c_i y_i))$.
   [FlagVolume.lean](FlagVolume.lean) gives the orbit mass
   $q^{-2A_i-4B_i}$. With the box volume $q^{J_i}$ and the residual
   Whittaker modulus $q^{A_i+2B_i}$ this cancels the corresponding
   amplitude. The highest weight at inverse roots is
   $(T_i+p+\kappa_i-B_i,T_i-A_i,A_i+B_i)$.
   [Matching.lean](Matching.lean) identifies each surviving term.
   [Absolute.lean](Absolute.lean) estimates norms before cancellation.
   [QuotientSum.lean](QuotientSum.lean) regroups the two series.

For comparison, [Sakellaridis](https://arxiv.org/abs/1410.2312)
studies inverse Satake transforms on spherical varieties.
[Getz, Gu and Hsu](https://arxiv.org/abs/2608.09446) study transforms
on individual fibers. The present proof constructs and estimates the
section on the combined orbit. It uses the Core spherical
Casselman–Shalika formula and actual local quotient measures.
