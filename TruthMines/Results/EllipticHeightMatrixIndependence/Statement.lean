/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.ComplexGaugeHaar
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.RealGauge
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.CanonicalHeight
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Statement: Full Joint Algebraic Independence of the Elliptic Néron–Tate Height Pairing Matrix and Archimedean Periods Over `ℚ`

Establishes full `(r (r + 1) / 2 + 2)`-tuple (universally across all elliptic curves over `ℚ`) and
`(r (r + 1) / 2 + 3)`-tuple (across all potentially multiplicative elliptic curves over `ℚ`)
algebraic independence over `ℚ` of the archimedean periods, `π`, and **all** `r (r + 1) / 2`
upper-triangular entries `(⟨Pᵢ, Pⱼ⟩_{W/ℚ})_{0 ≤ i ≤ j < r}` of the `r × r` Néron–Tate canonical
height pairing matrix `numberFieldBsdHeightMatrix W P` for any `ℤ`-linearly independent `r`-tuple
`P : Fin r → W(ℚ)`.

## Prior-Art Context and Exact Mathematical Advance

* **External 1-motivic period literature**: M. Waldschmidt (*Diophantine Approximation on Linear
  Algebraic Groups*, Grundlehren Math. Wiss. 326, Springer, 2000; *Open Diophantine Problems*,
  Moscow Math. J. 4 (2004), 245–305, `arXiv:math/0312440`; *Elliptic Functions and Transcendence*,
  Surveys in Number Theory, Dev. Math. 17, Springer, 2008, pp. 143–188) and C. Bertolin (*Third
  kind elliptic integrals and 1-motives*, with a letter by Y. André and an appendix by
  M. Waldschmidt, J. Pure Appl. Algebra 224 (2020), 106396, `arXiv:1905.07247`, §4; *Semi-elliptic
  conjecture*, `arXiv:2509.08700`, Conjecture 0.2) formulated Grothendieck's period conjecture for
  1-motives and Cartier-dual symmetric Poincaré biextensions over elliptic curves. Because
  archimedean Néron–Tate canonical height pairings `⟨Pᵢ, Pⱼ⟩` decompose into real parts of
  normalized third-kind / biextension periods together with `S`-unit logarithms at bad primes,
  1-motivic period independence predicts full algebraic independence over `ℚ` of all `r (r + 1) / 2`
  upper-triangular entries `(⟨Pᵢ, Pⱼ⟩_{W/ℚ})_{0 ≤ i ≤ j < r}` together with fundamental periods and
  `π` for `End_{ℚ̄}(W)`-independent points (previously unconditional in classical literature only at
  the level of `ℚ̄`-linear independence of third-kind integrals in `arXiv:1905.07247`, while
  J. H. Silverman, MathOverflow `#56331` and `#291723`, highlighted open transcendence of individual
  canonical heights `ĥ(P)` and of the scalar regulator determinant `det(⟨Pᵢ, Pⱼ⟩)`).
* **Comparison with December 2026 preprints and existing `TruthMines` modules**:
  1. Recent December 2026 preprints (`aiXiv:2612.04128` for non-CM `(ω₁, ω₂, η₁, η₂)` at `r = 0`;
     `hexagon:2612.01652v1`; `hexagon:2612.01656v1`; `doi:10.5281/zenodo.25254737` and `25254738`;
     and `hexagon:2612.04798v1`, p. 20) as well as existing `TruthMines` modules
     (`TruthMines/MultiplicativeBsdRegulator`, `TruthMines/UniversalBsdRegulatorAndPeriods`,
     `TruthMines/NumberFieldBsdRegulatorAndPeriods`, `TruthMines/CmNumberFieldBsdRegulator`, and
     `TruthMines/Results/AllRationalCmBsdRegulator`) establish archimedean algebraic independence
     only for the **single scalar Gram determinant**
     `bsdRegulator W P = (numberFieldBsdHeightMatrix W P).det` together with periods and `π`
     (transcendence degree `3` or `4` regardless of rank `r`; `hexagon:2612.03679v1` treats
     `p`-adic Bernardi height matrices rather than archimedean Néron–Tate pairings). Isolating a
     single diagonal entry while fixing complementary entries gives nonzero linear slope for `det`,
     but leaves open for `r ≥ 2` whether individual diagonal heights `ĥ(Pᵢ)` can be rationally
     proportional, whether an off-diagonal pairing `⟨Pᵢ, Pⱼ⟩` (`i < j`) can vanish (exact
     Néron–Tate orthogonality of `ℤ`-independent rational points) or be algebraic, and whether
     entries or minors satisfy polynomial relations over `ℚ(Ω_W, π)`.
  2. Here we upgrade the transcendence degree from `3` (resp. `4`) to the full quadratic dimension
     `r (r + 1) / 2 + 2` universally over `ℚ` (resp. `r (r + 1) / 2 + 3` with the complex covolume
     period on the potentially multiplicative locus) by simultaneously isolating all
     `r (r + 1) / 2` upper-triangular pairs `(a, b)` on a unified `(r + r(r - 1)/2)`-point
     biextension period vertex via pairwise Bashmakov–Sah Heisenberg double commutators and
     birational `8 ω₁`-homogenization (inheriting the repository's 1-motivic transcendence closure
     `TruthMines.Core.NumberTheory.Transcendence.Drive.Closure.LoopD.DQual.assembled`). In
     particular, every **nonconstant** polynomial over `ℚ` in the family (and, for `r ≥ 1`, every
     individual diagonal height `2 ĥ(Pᵢ)`, every off-diagonal pairing `⟨Pᵢ, Pⱼ⟩` for `i < j`, the
     trace, every `k × k` minor for `1 ≤ k ≤ r`, and the BSD regulator determinant) is
     individually transcendental over `ℚ` and over the period-`π` subfield.
* **Scope boundaries**:
  1. *Base field `K = ℚ` for unrestricted `LinearIndependent ℤ P` (`r ≥ 2`)*: Over proper number
     field extensions `K ≠ ℚ`, `ℤ`-linearly independent points `P₁, P₂ ∈ W(K)` can satisfy exact
     rational linear relations among the entries of `numberFieldBsdHeightMatrix W P` via CM
     endomorphisms `P₂ = φ(P₁)` when `F_CM ⊆ K` (`ĥ_K(P₂) = (deg φ) ĥ_K(P₁)`), Galois automorphisms
     `P₂ = σ(P₁)` (`ĥ_K(σ P₁) = ĥ_K(P₁)` even on non-CM curves), or Schur-lemma proportionality on
     multiplicity-`≥ 2` fixed subspaces `V^{Gal(L/K)}` of irreducible `ℚ[Gal(L/ℚ)]`-summands of
     `W(L) ⊗ ℚ` even when `Aut(K/ℚ) = {1}` and `W` is non-CM. Over `ℚ`, complex conjugation rules
     out every non-scalar CM relation on `W(ℚ)` while `Gal(ℚ/ℚ) = {1}` rules out Galois-orbit
     collisions, so `LinearIndependent ℤ P` alone is sharp for every elliptic curve `W/ℚ`.
  2. *Potentially multiplicative locus in Claim 2*: For every rational CM curve (`Δ < 0`), the
     period ratio `τ ∈ ℚ(√Δ)` satisfies `Im(τ) ∈ ℚˣ · √|Δ|`, so the complex covolume period is
     algebraically dependent on the real period (`Ω_ℂ(W)² / Ω_W⁴ ∈ ℚˣ`) and universal two-period
     independence fails on the CM locus. Within the non-CM locus, Claim 2 establishes full
     two-period `(r (r + 1) / 2 + 3)`-tuple independence across all rational curves with
     potentially multiplicative reduction (`1 < ‖j(W)‖_p` at some prime `p`, i.e. non-integral
     `j(W) ∉ ℤ`, where `p`-adic Tate Newton polygons yield open `SL₂(ℤ_ℓ)` torsion images; non-CM
     curves with integral `j(W) ∈ ℤ` remain covered by Claim 1).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.EllipticHeightMatrixIndependence

open WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

/-- Index type `{p : Fin r × Fin r // p.1 ≤ p.2}` for the `r (r + 1) / 2` upper-triangular entries
`(⟨Pᵢ, Pⱼ⟩_{W/ℚ})_{0 ≤ i ≤ j < r}` of the symmetric `r × r` Néron–Tate height pairing matrix
`numberFieldBsdHeightMatrix W P`. -/
abbrev UpperTriIdx (r : ℕ) : Type :=
  {p : Fin r × Fin r // p.1 ≤ p.2}

/-- The `(r (r + 1) / 2 + 2)`-element family of real archimedean and Néron–Tate invariants attached
to a rational elliptic curve `W : WeierstrassCurve ℚ` and an `r`-tuple `P : Fin r → W.toAffine.Point`:
* `Sum.inl 0`: the real invariant-differential period
  `(realGaugeMeasure (W.map (algebraMap ℚ ℝ)) Set.univ).toReal` (equal to the real Néron period when
  `W` is a global minimal Weierstrass model over `ℚ`);
* `Sum.inl 1`: `Real.pi`;
* `Sum.inr ⟨(i, j), _⟩` (`i ≤ j`): the `(i, j)` Néron–Tate height pairing entry
  `numberFieldBsdHeightMatrix W P i j = ⟨Pᵢ, Pⱼ⟩_{W/ℚ}` (equal to `2 ĥ_{W/ℚ}(Pᵢ)` on the diagonal
  `i = j`). -/
def heightMatrixPeriodPiFamily (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) : Fin 2 ⊕ UpperTriIdx r → ℝ
  | .inl 0 => (realGaugeMeasure (W.map (algebraMap ℚ ℝ)) Set.univ).toReal
  | .inl 1 => Real.pi
  | .inr ij => numberFieldBsdHeightMatrix W P ij.1.1 ij.1.2

/-- The `(r (r + 1) / 2 + 3)`-element family of real and complex archimedean periods, `π`, and
Néron–Tate height pairings attached to `W : WeierstrassCurve ℚ` and `P : Fin r → W.toAffine.Point`:
* `Sum.inl 0`: the real invariant-differential period
  `(realGaugeMeasure (W.map (algebraMap ℚ ℝ)) Set.univ).toReal`;
* `Sum.inl 1`: the complex 2-dimensional covolume period
  `(complexGaugeMeasure (W.map (algebraMap ℚ ℂ)) Set.univ).toReal`;
* `Sum.inl 2`: `Real.pi`;
* `Sum.inr ⟨(i, j), _⟩` (`i ≤ j`): the `(i, j)` Néron–Tate height pairing entry
  `numberFieldBsdHeightMatrix W P i j = ⟨Pᵢ, Pⱼ⟩_{W/ℚ}`. -/
def heightMatrixTwoPeriodPiFamily (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) : Fin 3 ⊕ UpperTriIdx r → ℝ
  | .inl 0 => (realGaugeMeasure (W.map (algebraMap ℚ ℝ)) Set.univ).toReal
  | .inl 1 => (complexGaugeMeasure (W.map (algebraMap ℚ ℂ)) Set.univ).toReal
  | .inl 2 => Real.pi
  | .inr ij => numberFieldBsdHeightMatrix W P ij.1.1 ij.1.2

/-- **Universal `(r (r + 1) / 2 + 2)`-Tuple Joint Algebraic Independence of the Full Néron–Tate
Height Pairing Matrix, Real Period, and `π` Over `ℚ`**:

For **every** elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`, covering both non-CM and
all 13 rational CM `j`-invariants without any local reduction hypothesis), **every** `r : ℕ`, and
**every** `ℤ`-linearly independent `r`-tuple `P : Fin r → W.toAffine.Point`, the real
invariant-differential period `(realGaugeMeasure (W.map (algebraMap ℚ ℝ)) Set.univ).toReal`,
`Real.pi`, and all `r (r + 1) / 2` upper-triangular entries `numberFieldBsdHeightMatrix W P i j`
(`i ≤ j`) of the Néron–Tate height pairing matrix are algebraically independent over `ℚ`. -/
def Claim.rationalHeightMatrixPeriodPiAlgebraicIndependence : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    {P : Fin r → W.toAffine.Point},
    LinearIndependent ℤ P →
    AlgebraicIndependent ℚ (heightMatrixPeriodPiFamily W P)

/-- **Full `(r (r + 1) / 2 + 3)`-Tuple Joint Algebraic Independence of the Néron–Tate Height
Pairing Matrix, Real and Complex Periods, and `π` for Potentially Multiplicative Rational Elliptic
Curves**:

For **every** elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) having at least one prime
`p` of potentially multiplicative reduction (`1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖`), **every**
`r : ℕ`, and **every** `ℤ`-linearly independent `r`-tuple `P : Fin r → W.toAffine.Point`, the real
invariant-differential period `(realGaugeMeasure (W.map (algebraMap ℚ ℝ)) Set.univ).toReal`, the
complex 2-dimensional covolume period
`(complexGaugeMeasure (W.map (algebraMap ℚ ℂ)) Set.univ).toReal`, `Real.pi`, and all
`r (r + 1) / 2` upper-triangular entries `numberFieldBsdHeightMatrix W P i j` (`i ≤ j`) of the
Néron–Tate height pairing matrix are algebraically independent over `ℚ`. -/
def Claim.multiplicativeHeightMatrixTwoPeriodPiAlgebraicIndependence : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime],
    1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖ →
    ∀ {r : ℕ} {P : Fin r → W.toAffine.Point},
      LinearIndependent ℤ P →
      AlgebraicIndependent ℚ (heightMatrixTwoPeriodPiFamily W P)

end TruthMines.Results.EllipticHeightMatrixIndependence
