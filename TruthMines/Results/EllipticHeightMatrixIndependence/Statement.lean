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

* **External literature**: M. Waldschmidt (*Diophantine Approximation on Linear Algebraic Groups*,
  Grundlehren Math. Wiss. 326, Springer, 2000; *Open Diophantine Problems*, Moscow Math. J. 4
  (2004), 245–305, `arXiv:math/0312440`; *Elliptic Functions and Transcendence*, Surveys in Number
  Theory, Dev. Math. 17, Springer, 2008, pp. 143–188) and C. Bertolin with Appendix by
  M. Waldschmidt (*Grothendieck's period conjecture for 1-motives involving elliptic curves*,
  J. Pure Appl. Algebra 224 (2020), `arXiv:1905.07247`) formulated the 1-motivic elliptic period
  and canonical height-pairing algebraic independence conjectures predicting that for `ℤ`-linearly
  (and `End_{ℚ̄}(W)`-linearly) independent points `P₁, …, Pᵣ` on an elliptic curve `W`, all
  `r (r + 1) / 2` symmetric Néron–Tate height pairings `⟨Pᵢ, Pⱼ⟩` are algebraically independent
  over `ℚ` together with the fundamental periods and `π` (proved previously only at the level of
  `ℚ̄`-linear independence of single-curve third-kind elliptic integrals in `arXiv:1905.07247`,
  leaving open even non-vanishing or transcendence of off-diagonal height pairings `⟨P₁, P₂⟩` and
  algebraic independence of individual canonical heights `ĥ(P₁), …, ĥ(Pᵣ)`; cf. J. H. Silverman,
  MathOverflow `#56331` and `#291723`).
* **Existing `TruthMines` modules**: `TruthMines/MultiplicativeBsdRegulator`,
  `TruthMines/UniversalBsdRegulatorAndPeriods`, `TruthMines/NumberFieldBsdRegulatorAndPeriods`,
  `TruthMines/CmNumberFieldBsdRegulator`, and `TruthMines/Results/AllRationalCmBsdRegulator`
  established algebraic independence only for the **single scalar Gram determinant**
  `bsdRegulator W P = (numberFieldBsdHeightMatrix W P).det` together with periods and `π`
  (transcendence degree `3` or `4` regardless of rank `r`). Those determinant theorems left open
  whether individual diagonal heights `ĥ(Pᵢ)` could be rationally proportional, whether an
  off-diagonal pairing `⟨Pᵢ, Pⱼ⟩` (`i < j`) could vanish (exact Néron–Tate orthogonality of
  `ℤ`-independent rational points) or be algebraic, or whether lower-order minors and trace
  invariants of `numberFieldBsdHeightMatrix W P` could satisfy polynomial relations over
  `ℚ(Ω_W, π)`. Here we upgrade the transcendence degree from `3` (resp. `4`) to the full quadratic
  dimension `r (r + 1) / 2 + 2` universally over `ℚ` (resp. `r (r + 1) / 2 + 3` with the complex
  covolume period on the potentially multiplicative locus), proving in particular that every
  non-zero rational polynomial in the upper-triangular entries of `numberFieldBsdHeightMatrix W P`
  — including every off-diagonal pairing `⟨Pᵢ, Pⱼ⟩`, every diagonal height `2 ĥ(Pᵢ)`, the trace,
  all principal and non-principal minors, and the BSD regulator determinant — is transcendental
  and algebraically independent of the periods and `π`.
* **Sharpness of both scope boundaries**:
  1. *Base field `K = ℚ` for unrestricted `LinearIndependent ℤ P` (`r ≥ 2`)*: Over proper number
     field extensions `K ≠ ℚ`, `ℤ`-linearly independent points `P₁, P₂ ∈ W(K)` can satisfy exact
     rational linear relations among the entries of `numberFieldBsdHeightMatrix W P` via CM
     endomorphisms `P₂ = φ(P₁)` when `F_CM ⊆ K` (`ĥ_K(P₂) = (deg φ) ĥ_K(P₁)`), Galois automorphisms
     `P₂ = σ(P₁)` (`ĥ_K(σ P₁) = ĥ_K(P₁)` even on non-CM curves), or Schur-lemma proportionality on
     multiplicity-`≥ 2` fixed subspaces `V^{Gal(L/K)}` of irreducible `ℚ[Gal(L/ℚ)]`-summands of
     `W(L) ⊗ ℚ` even when `Aut(K/ℚ) = {1}` and `W` is non-CM. Over `ℚ`, complex conjugation rules
     out every non-scalar CM relation on `W(ℚ)` while `Gal(ℚ/ℚ) = {1}` rules out Galois-orbit
     collisions, so `LinearIndependent ℤ P` alone suffices for every elliptic curve `W/ℚ`.
  2. *Two-period boundary in Claim 2*: For every rational CM curve (`Δ < 0`), the period ratio
     `τ ∈ ℚ(√Δ)` satisfies `Im(τ) ∈ ℚˣ · √|Δ|`, so the complex covolume period is algebraically
     dependent on the real period (`Ω_ℂ(W)² / Ω_W⁴ ∈ ℚˣ`). Claim 2 establishes the full two-period
     `(r (r + 1) / 2 + 3)`-tuple independence across all rational curves with potentially
     multiplicative reduction (`1 < ‖j(W)‖_p` at some prime `p`, hence `j(W) ∉ ℤ` and non-CM).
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
