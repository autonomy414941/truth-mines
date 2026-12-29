# Modular curves: the $\Gamma_0(N)$ cusp interface

Foundation track: [Core/README.md](../../../README.md) (formerly `elliptic-iwasawa`). The cusp set is
Mathlib's `CuspOrbits` of the real image of `CongruenceSubgroup.Gamma0`,
not a parallel quotient. These orbits are the boundary labels for later
modular-symbol work; before quotienting, the endpoints are individual
cusps. The cusp periods are expressed in Mathlib's own
`Subgroup.strictPeriods` and width definitions used for $q$-expansions.

## Downstream interfaces

- Weight-two Manin symbols use individual parabolic cusp points of the
  full modular group. The map `gamma0CuspOrbitOfPoint` sends those same
  points to the actual $\Gamma_0(N)$ orbit set. It is $\Gamma_0(N)$-invariant
  and agrees with `gamma0Cusp` on integral coordinate matrices. An oriented
  cusp edge therefore has the boundary obtained by applying this map
  to its two endpoints and taking their difference.
- `gamma0OrbitWidth` assigns a positive natural width directly to a cusp
  orbit, using the denominator label. In any integral coordinate at that
  cusp the actual `Subgroup.widthInfty` is its real cast. Thus an orbit
  determines the period parameter used by Mathlib's cusp $q$-expansions;
  a choice of cusp coordinate is still needed to translate the form.

## All-level classification and widths

For every $N>0$, `gamma0CuspEquiv` identifies the real cusp orbits with pairs
$(d,u)$ where $d\mid N$ and $u\in(\mathbb Z/\gcd(d,N/d)\mathbb Z)^\times$.
If the representing integral matrix has first column $(a,c)$,
`gamma0CuspEquiv_label` computes $d=\gcd(c,N)$ and $u=a(c/d)$ in that
residue ring. In particular, a representative with denominator $d$ has
label $u=a$. `gamma0Cusp_card` derives the classical sum of totients.

Writing $c$ for the bottom-left matrix entry, `gamma0Cusp_widthInfty`
identifies Mathlib's ordinary width at infinity of the transported group
with $N/\gcd(N,c^2)$. Its real strict periods are the integer multiples
of this width. The width is independent of the integral representative.
These statements include level one and the cusp at infinity.

The classification proves the orbit relation via the stabilizer of
infinity, whose integral matrices are precisely the signed translations.
For two coordinate matrices with bottom rows $(c,s)$ and $(c',s')$, the
transition through a translation by $t$ has lower-left entry
$c's-cs'-tcc'$. Bézout reduces this condition to one gcd test; the determinant
identities convert it to the residue test. Surjectivity uses Mathlib's
unit reduction and a primitive integral column. For widths, integral
conjugation gives a lower-left entry of $-tc^2$. Conversely every real
period is already integral, by taking the upper-right entry of its
integral preimage.

## References and scope

- [Doan–Kim–Lang–Tan, §3.3 and Lemma 3.3](https://arxiv.org/html/2601.01324v1#S3.SS3):
  all-level normalized cusp representatives, their equivalence criterion,
  and the totient count (classical results recalled in their work).
- [Saha, *The Manin constant and p-adic bounds on denominators of the Fourier coefficients of newforms at cusps*, “Some facts on cusps”](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2230-17.pdf):
  the width formula used here.
- External Lean precedent: the FLT translation project contains solutions for
  [classification](https://github.com/tianyipeng/fermats-last-theorem/blob/9e5f05a13048588eeef806e16f4cb2161801bc8a/P2M/Sol/S_ModularCurve_CuspSpace_classification.lean)
  and the [integral width test](https://github.com/tianyipeng/fermats-last-theorem/blob/9e5f05a13048588eeef806e16f4cb2161801bc8a/P2M/Sol/S_ModularCurve_CuspSpace_conj_T_zpow_mem_Gamma0_iff.lean)
  for its rational cusp model. This module does not use or copy that code.
  Its contribution is to make the classical results available directly
  to this repository's pinned Mathlib real cusp-orbit and real period
  interfaces. It claims neither a new external theorem nor a first Lean
  formalization.
