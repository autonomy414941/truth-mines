import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import TruthMines.Frontier
import TruthMines.LangSilvermanFaltingsLogLattices.LogTopFormLatticeAndRamificationNorm
import TruthMines.LangSilvermanFaltingsLogLattices.CanonicalHeightRegulatorAndOverGround

/-!
# Named Questions and Frontier for Logarithmic Top-Form Lattices and `LangSilvermanConjecture`

This module registers the settled structural/reduction theorems and open frontier conjecture for
`TruthMines/LangSilvermanFaltingsLogLattices/`:

1. **Settled — Unique ramification-index factorization & base-change invariance of
   `normalizedLogAbs`** (`RamificationFactorAndNormalizedLogAbsInvariance`): settles the well-defined
   denominator positivity, unique ramification factor `e ≥ 1`, and `Lˣ` base-change invariance of
   Alpöge's `IsAbovePlace` / `normalizedLogAbs` (`LangSilvermanConjecture.lean` lines 39–54).
2. **Settled — Universal `RegularOn` $\implies$ `InLogLattice` inclusion & `RatFunc ℚ` logarithmic
   pole separation** (`RegularToLogTopFormDualityAndPoleSeparation`): settles the all-dimension
   inclusion `RegularOn L' O (c⁻¹ • ω) → InLogLattice O c ω`, multiplier duality into `logNormSet`,
   and strict semistable pole separation `InLogLattice O 1 (X⁻¹ dX) ∧ ¬ RegularOn ℚ O (X⁻¹ dX)` on
   `RatFunc ℚ` (`LangSilvermanConjecture.lean` lines 56–76, 206–216; `HeightConjecture.lean`
   lines 163–173).
3. **Settled — Non-weakening 3-to-2 `OverGround` reduction, rank-1 regulator identity, & uniform
   torsion deduction from `HeightGap`** (`LangSilvermanOverGroundAndHeightGapTorsionReduction`):
   settles the non-weakening 3-to-2 reduction of `OverGround`, unconditional torsion vanishing
   `canon P = 0`, rank-1 regulator collapse `reg ![P] = canon P`, and deduction of
   `#(M_tors) ≤ B` from `HeightGap` (`LangSilvermanConjecture.lean` lines 323–373).
4. **Open — `AlpogeEllipticHeightGapConjecture`**: the `g = 1` specialization of
   `LangSilvermanConjecture.HeightGap` (uniform polynomial-in-`[K : ℚ]` canonical height lower bound
   and lattice-point counting bound on nonsingular Weierstrass elliptic curves over number fields),
   together with a verified proof (`alpogeEllipticHeightGap_imp_uniformTorsion`) that it implies
   the Polynomial Uniform Elliptic Torsion Conjecture over all number fields.
-/

set_option autoImplicit false

namespace TruthMines.LangSilvermanFaltingsLogLattices

open scoped Classical NumberField
open Filter IsDedekindDomain Topology

/-! ## Settled questions -/

/-- **Ramification-Index Extraction & Base-Change Invariance of `normalizedLogAbs`**:
for every extension of number fields `L' / L` and primes `w` of `𝓞 L`, `w'` of `𝓞 L'` satisfying
`AlpogeIsAbovePlace w w'`, there exists a unique `e : ℕ` (`1 ≤ e`) such that
`alpogePlaceOrder w' (algebraMap L L' c) = e * alpogePlaceOrder w c` for all `c ≠ 0`, the
denominator `alpogePlaceOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L))` is strictly
positive, and `alpogeNormalizedLogAbs w w' (algebraMap L L' c) = -(alpogePlaceOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)`
for all nonzero `c : L`. -/
@[open_question, search_keys "LangSilvermanConjecture" "normalizedLogAbs" "IsAbovePlace" "Faltings height ramification invariance"]
def RamificationFactorAndNormalizedLogAbsInvariance : Prop :=
  ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')),
    AlpogeIsAbovePlace w w' →
      0 < alpogePlaceOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) ∧
        (∃! e : ℕ, 1 ≤ e ∧ ∀ c : L, c ≠ 0 →
          alpogePlaceOrder w' (algebraMap L L' c) = (e : ℤ) * alpogePlaceOrder w c) ∧
        (∀ c : L, c ≠ 0 →
          alpogeNormalizedLogAbs w w' (algebraMap L L' c) =
            -(alpogePlaceOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal))

/-- Proof of `RamificationFactorAndNormalizedLogAbsInvariance`. -/
theorem ramificationFactorAndNormalizedLogAbsInvariance_proved :
    RamificationFactorAndNormalizedLogAbsInvariance := by
  intro L L' _ _ _ _ _ w w' habove
  have hex := existsUnique_ramificationFactor_of_isAbovePlace habove
  rcases hex with ⟨e, ⟨he1, hscale⟩, huniq⟩
  have hnorm := normalizedLogAbs_eq_div_ramification_and_baseChange he1 hscale
  exact ⟨hnorm.1, ⟨e, ⟨he1, hscale⟩, huniq⟩, hnorm.2.2⟩

/-- **Universal Regular-to-Logarithmic Top-Form Inclusion & Semistable Logarithmic-Pole Separation**:
in every dimension `g : ℕ`, over every field extension `K' / L'` and every valuation subring
`O : ValuationSubring K'`, `AlpogeRegularOn L' (O : Set K') (c⁻¹ • ω)` implies
`AlpogeInLogLattice O c ω` for all `c ≠ 0`; conversely, at `ratFuncOriginValuationSubring ⊂ RatFunc ℚ`,
`ratFuncOriginLogOneForm = X⁻¹ dX` satisfies `AlpogeInLogLattice O 1 ω_X` and
`¬ AlpogeRegularOn ℚ O ω_X`, with exact multiplier characterization `c * X⁻¹ ∈ O`. -/
@[open_question, search_keys "InLogLattice" "HeightConjecture RegularOn" "logarithmic differential lattice" "relFaltingsHeight"]
def RegularToLogTopFormDualityAndPoleSeparation : Prop :=
  (∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K']
      (O : ValuationSubring K') (c : K') (ω : ⋀[K']^g Ω[K'⁄L']),
      c ≠ 0 → AlpogeRegularOn L' (O : Set K') (c⁻¹ • ω) → AlpogeInLogLattice O c ω) ∧
    (AlpogeInLogLattice ratFuncOriginValuationSubring 1 ratFuncOriginLogOneForm ∧
      ¬ AlpogeRegularOn ℚ (ratFuncOriginValuationSubring : Set (RatFunc ℚ))
          ratFuncOriginLogOneForm ∧
      ∀ c : RatFunc ℚ,
        AlpogeRegularOn ℚ (ratFuncOriginValuationSubring : Set (RatFunc ℚ))
          (c • ratFuncOriginLogOneForm) ↔
          c * (RatFunc.X)⁻¹ ∈ ratFuncOriginValuationSubring)

/-- Proof of `RegularToLogTopFormDualityAndPoleSeparation`. -/
theorem regularToLogTopFormDualityAndPoleSeparation_proved :
    RegularToLogTopFormDualityAndPoleSeparation :=
  ⟨fun _ _ _ _ _ _ O _ _ hc hreg => regularOn_inv_smul_imp_inLogLattice O hc hreg,
    ratFunc_logOneForm_inLogLattice_not_regularOn⟩

/-- **Non-Weakening 3-to-2 `OverGround` Reduction, Rank-1 Regulator Identity, & Uniform Torsion
Deduction from `HeightGap`**:
1. `AlpogeOverGroundAt` reduces without weakening (same constant `B`) from 3 clauses to Clauses 2
   and 3,
2. every torsion point satisfies `alpogeCanon height P = 0` unconditionally,
3. whenever `height (n • P) / n² → L`, `alpogeReg height ![P] = alpogeCanon height P = L`, and
4. `AlpogeHeightGapAt height B` unconditionally implies `{P : M | IsOfFinAddOrder P}.encard ≤ B`. -/
@[open_question, search_keys "LangSilvermanConjecture OverGround" "HeightGap uniform torsion" "Neron-Tate regulator rank 1" "canonical height torsion"]
def LangSilvermanOverGroundAndHeightGapTorsionReduction : Prop :=
  (∀ (M Ω : Type) [AddCommGroup M] (EndSet : Set (M →+ M)) (IsMember : M → Ω → Prop)
      (height : M → ℝ) (OverPred : ℝ → Prop) (B : ℕ),
      AlpogeOverGroundAt EndSet IsMember height OverPred B ↔
        ((∀ t : ℝ, AlpogeGenerates EndSet IsMember {Q : M | alpogeCanon height Q ≤ t} →
            OverPred ((B : ℝ) * t)) ∧
          (∀ (r : ℕ) (P : Fin r → M), LinearIndependent ℤ P →
            AlpogeGenerates EndSet IsMember (Set.range P) →
            OverPred (((B * r : ℕ) : ℝ) ^ r * alpogeReg height P)))) ∧
    (∀ (M : Type) [AddCommGroup M] (height : M → ℝ) (P : M),
      IsOfFinAddOrder P → alpogeCanon height P = 0) ∧
    (∀ (M : Type) [AddCommGroup M] (height : M → ℝ) (P : M) (L : ℝ),
      Tendsto (fun n : ℕ => height (n • P) / (n : ℝ) ^ 2) atTop (𝓝 L) →
        alpogeReg height ![P] = alpogeCanon height P) ∧
    (∀ (M : Type) [AddCommGroup M] (height : M → ℝ) (B : ℕ),
      AlpogeHeightGapAt height B → {P : M | IsOfFinAddOrder P}.encard ≤ (B : ℕ∞))

/-- Proof of `LangSilvermanOverGroundAndHeightGapTorsionReduction`. -/
theorem langSilvermanOverGroundAndHeightGapTorsionReduction_proved :
    LangSilvermanOverGroundAndHeightGapTorsionReduction :=
  ⟨fun _ _ _ EndSet IsMember height OverPred B =>
      alpogeOverGround_iff_two_clause EndSet IsMember height OverPred B,
    fun _ _ height _ htors => (alpogeCanon_eq_zero_of_isOfFinAddOrder height htors).2,
    fun _ _ height _ _ htend => (alpogeReg_fin_one_eq_canon_of_tendsto height htend).2.2,
    fun _ _ height B hgap => alpogeHeightGap_imp_torsion_encard_le height B hgap⟩

/-! ## Open next question in the vein -/

/-- Projective Weierstrass `[x : y : 1]` coordinate logarithmic height on nonsingular affine points
`W.Point` (`0` at `.zero`), matching Alpöge's `CanonicalHeights.Embedding.height`
(`LangSilvermanConjecture.lean` line 330) for the planar Weierstrass embedding `W ↪ ℙ²_K`. -/
noncomputable def ellipticWeierstrassPointHeight {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve.Affine K) : W.Point → ℝ
  | .zero => 0
  | .some x y _ => Height.logHeight ![x, y, 1] / (Module.finrank ℚ K : ℝ)

/-- **Uniform Elliptic Canonical Height Gap & Lattice-Point Conjecture (`g = 1` Specialization of
`LangSilvermanConjecture.HeightGap`)**:
does there exist an exponent `C : ℕ` such that for every number field `K` and every nonsingular
Weierstrass elliptic curve `W : WeierstrassCurve.Affine K` (`W.Δ ≠ 0`),
`AlpogeHeightGapAt (ellipticWeierstrassPointHeight W) ((2 * Module.finrank ℚ K) ^ C)` holds on the
Mordell–Weil group `W.Point`? -/
@[open_question, search_keys "Lang canonical height conjecture" "Lang-Silverman height gap" "uniform elliptic torsion polynomial bound" "LangSilvermanConjecture HeightGap"]
def AlpogeEllipticHeightGapConjecture : Prop :=
  ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve.Affine K),
    W.Δ ≠ 0 →
      AlpogeHeightGapAt (ellipticWeierstrassPointHeight W) ((2 * Module.finrank ℚ K) ^ C)

/-- Direct corollary of `alpogeHeightGap_imp_torsion_encard_le`:
`AlpogeEllipticHeightGapConjecture` unconditionally implies a polynomial-in-`[K : ℚ]` uniform
torsion bound `#(W(K)_tors) ≤ (2 * [K : ℚ]) ^ C` across all number fields `K` and all elliptic
curves `W / K`. -/
theorem alpogeEllipticHeightGap_imp_uniformTorsion
    (hconj : AlpogeEllipticHeightGapConjecture) :
    ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve.Affine K),
      W.Δ ≠ 0 →
        {P : W.Point | IsOfFinAddOrder P}.encard ≤
          (((2 * Module.finrank ℚ K) ^ C : ℕ) : ℕ∞) := by
  rcases hconj with ⟨C, hC⟩
  exact ⟨C, fun K _ _ W hΔ =>
    alpogeHeightGap_imp_torsion_encard_le (ellipticWeierstrassPointHeight W) _ (hC K W hΔ)⟩

end TruthMines.LangSilvermanFaltingsLogLattices
