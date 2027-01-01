# Archimedean Weil Groups, Representation Classification, and Local Factors

This directory provides a pure-MIT formalization of the archimedean Weil groups
`W_ℂ` and `W_ℝ`, the complete classification of their **irreducible and semisimple**
continuous finite-dimensional complex representations (and semisimple `d`-dimensional
archimedean Langlands parameters), the Tate–Langlands local `L`-, `ε`-, and `γ`-factors
(both on parameter multisets and lifted to general semisimple representations), and
Tate's archimedean local zeta integrals and functional equation on the convergence strip.

## Conventions

- Normalized absolute values: `|x|_ℝ = |x|` on `ℝ` and `|z|_ℂ = |z|² = z z̄` on `ℂ`.
- Standard unitary additive characters: `ψ_ℝ(x) = e^{2πix}` (reusing
  `TruthMines.Core.NumberTheory.Arith.Thesis.phase`) and
  `ψ_ℂ(z) = ψ_ℝ(Tr_{ℂ/ℝ}(z)) = e^{4πi Re(z)}`, with scalings `ψ_{F, a}(x) = ψ_F(a x)`.
- Relation to `TruthMines/Core/NumberTheory/Arith/Thesis/`: that library already
  provides place-based additive characters, Fourier transforms, local zeta integrals,
  and archimedean gamma factors for its Hecke characters. This directory covers
  arbitrary archimedean quasicharacters and general Schwartz functions on `ℝ` and `ℂ`,
  and uses the opposite Fourier transform sign convention (`ψ(x * y)` here versus
  `ψ(-(x * y))` in `Arith/Thesis/Local.lean`).
- Self-dual additive Haar measures:
  `dμ_{ψ_{ℝ, a}}(x) = |a|^{1/2} dx` and `dμ_{ψ_{ℂ, a}}(z) = 2 ‖a‖ dx dy`.
- Multiplicative Haar measures:
  `d×x = dx / |x|` on `ℝˣ` and `d×z = 2 dx dy / |z|²` on `ℂˣ`, so
  `Z(s, f_δ, η_{δ, t}) = Γ_ℝ(s + t + δ)` and
  `Z(s, f_n, χ_{n, t}) = π Γ_ℂ(s + t + |n|/2)` (the constant `π` cancels identically
  in the local functional equation).
- Branch-cut-free quasicharacters:
  `χ_{n, t}(z) = (z / ‖z‖)^n exp(2 t log ‖z‖)` on `ℂˣ` and
  `η_{δ, t}(x) = (sgn x)^δ exp(t log |x|)` on `ℝˣ`.
- Totalized Gamma division for `γ`: `gammaFactorMultisetC/R` and `gammaFactorC/R`
  are defined by pointwise division of totalized Gamma values, which can differ from
  the meromorphic continuation at removable singularities (for example, for the complex
  parameters `(0, 0)` and `(0, 1)` with `a = 1` at `s = 0`, the pointwise value is `0`
  while the continued quotient has limit `-1`). Involution identities assume
  nonvanishing of the `L`-factors.

## Modules

- [Characters.lean](Characters.lean): Classification of continuous homomorphisms
  `ℝ → ℂˣ`, quasicharacters `η_{δ, t}` of `ℝˣ` and `χ_{n, t}` of `ℂˣ` (including
  the Hodge-type parameter bijection), unitarity criteria, and classification of
  nontrivial continuous unitary additive characters `ψ_{F, a}` built directly on
  `TruthMines.Core.NumberTheory.Arith.Thesis.phase`.
- [WeilGroup.lean](WeilGroup.lean): Realization of `W_ℂ = ℂˣ` and
  `W_ℝ = ℂˣ ⊔ j ℂˣ ⊂ ℍˣ` as a closed subgroup of `Quaternion ℝ` units, the
  non-splitting exact sequence `1 → W_ℂ → W_ℝ → {±1} → 1`, the continuous open
  surjective reciprocity map `rec_ℝ : W_ℝ →* ℝˣ`, the identity
  `ker rec_ℝ = [W_ℝ, W_ℝ] = S¹`, the bundled topological abelianization isomorphism
  `realWeilAbEquiv : Abelianization RealWeil ≃ₜ* ℝˣ`, Weil norms, and universal
  character factorization.
- [Representations.lean](Representations.lean): Continuity, boundedness, and
  unitarizability for `Representation ℂ G V` (proving `IsUnitarizableRep` implies
  boundedness, which implies semisimplicity); canonical representations `χ_{n, t}`,
  `η̃_{δ, t}`, and `I(n, t)` (with explicit `coind` and `ind` isomorphisms);
  classification of irreducible and semisimple continuous finite-dimensional complex
  representations of `W_ℂ` and `W_ℝ`; restriction, induction, norm twists,
  contragredients, determinants, and tensor-product decompositions; diagonalizability
  criterion for semisimplicity; boundedness implies semisimplicity; multiset parameter
  bijection for `d`-dimensional semisimple representations; and continuous
  non-semisimple 2-dimensional counterexamples (`nonSemisimpleCounterexampleR` and
  `not_isSemisimple_nonSemisimpleCounterexampleC`) showing semisimplicity is necessary.
- [LocalFactors.lean](LocalFactors.lean): Langlands `λ`-constant
  `λ_{ℂ/ℝ}(ψ_{ℝ, a}) = (sgn a) i`; local `L`-, `ε`-, and `γ`-factors built directly
  on Mathlib's `Complex.Gammaℝ` and `Complex.Gammaℂ`; functorial bridge theorems
  connecting `paramOfRepC/R` to `Representation.prod`, `Representation.dual`,
  `normTwistC/R`, `sgnTwistR`, `Representation.ind complexToRealWeil`, restriction
  along `complexToRealWeil`, and `LinearMap.det` (via `recR` over `ℝ`); representation-level
  isomorphism invariance, multiplicativity, norm-twist shifts, additive-character scaling
  via `det`, duality/involution identities, induction and base-change compatibility;
  holomorphy/pole locations and classical specializations (`1`, `sgn`, `I(k - 1, 0)`);
  and the representation-level uniqueness theorem `localFactors_unique` from direct sums
  (`Representation.prod`), degree-`0` inductivity (`Representation.ind`), and
  1-dimensional quasicharacters (`repC`, `repR1`).
- [ZetaIntegrals.lean](ZetaIntegrals.lean): Self-dual Haar measures, scaled Fourier
  transforms (with `fourierCSchwartz` built on Mathlib's `Complex.orthonormalBasisOneI`),
  Gaussian-polynomial test functions `f_δ` and `f_n`, explicit Fourier transform and
  Mellin–Gamma evaluations, absolute convergence for Schwartz functions, additive
  Parseval identity, Tate's multiplication formula, the local functional equations
  `zetaIntegralR_functional_eq` and `zetaIntegralC_functional_eq` on the convergence
  strip `0 < Re(s + τ) < 1`, and uniqueness of `γ` on connected open domains of common
  analyticity meeting that strip. Meromorphic continuation of local zeta integrals for
  arbitrary Schwartz functions is not formalized here.

## References

- A. W. Knapp, *Local Langlands Correspondence: The Archimedean Case*,
  Proc. Sympos. Pure Math. 55, Part 2 (1994), 393–410.
- J. Tate, *Number Theoretic Background*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), 3–26.
- J. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions* (1950),
  in *Algebraic Number Theory*, Academic Press, 1967, Ch. XV, §2.5.
- P. Deligne, *Valeurs de fonctions L et périodes d'intégrales*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §5.3.

## Attribution

This is an independent MIT-licensed formalization following the cited
literature above. The topic selection and scope were inspired by the
archimedean Weil group and local factor development in
[`constantterm/gln`](https://github.com/constantterm/gln) (commit `9924a353`).
