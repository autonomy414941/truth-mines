/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Non-Weakening 3-to-1 `SzpiroConjectureSharp.OverField` Reduction and Wild Type-II `oggValues` Membership & Discriminant Minimality

This module formalizes the local minimal-model height inequality, non-weakening 3-to-1 `OverField`
reduction (both for arbitrary `C : ℕ → ℕ → ℕ` and instantiated at Alpöge's prescribed function
`szpiroOverFieldConst`), and wild $p \in \{2, 3\}$ Type-II `szpiroOggValues` membership and global
$p$-adic discriminant minimality for Levent Alpöge's December 7, 2026 `SzpiroConjectureSharp.lean`
release (lines 31–252):

1. **Local minimal-model attainment, finite support of `minDiscOrd`, and exact `VariableChange`
   invariance of `jInv` (`szpiroJInv_variableChange`, `exists_isModelAt_attaining_minDiscOrd`,
   `szpiroMinDiscOrd_finite_support`)**:
   For every number field `F`, every non-singular Weierstrass curve `W : WeierstrassCurve F`
   (`W.Δ ≠ 0`), and every height-one prime `v : HeightOneSpectrum (𝓞 F)`, clearing denominators
   across `a₁, a₂, a₃, a₄, a₆` constructs an integral local model `SzpiroIsModelAt v W W'`,
   proving non-emptiness of Alpöge's `sInf` set at every prime `v` and vanishing
   `szpiroMinDiscOrd v W = 0` outside a finite set of primes.
2. **Place-by-place `j`-invariant height domination & non-weakening 3-to-1 `OverField` reduction
   (`szpiro_logMinDisc_and_jHeight_le_naiveCurveHeight`, `szpiro_overField_iff_generalised`,
   `szpiroOverField_iff_generalised_prescribed`)**:
   At every finite prime `v`, any minimal local model `W'` satisfies `v(W'.c₄) ≤ 1` and
   `WithZero.exp (-minDiscOrd v W) ≤ v(W'.Δ)`, bounding the finite-place positive log contribution
   `log⁺ (|j(W)|_v)` by `minDiscOrd v W * log N(v)`. Summing over all finite places and matching
   `InfinitePlace.mult` with complex embeddings `F →+* ℂ` proves
   `szpiroLogMinDisc W ≤ szpiroNaiveCurveHeight W` and
   `szpiroAbsoluteLogHeight (szpiroJInv W) ≤ szpiroNaiveCurveHeight W` over **every** number field
   `F`. Consequently, for every `C : ℕ → ℕ → ℕ`, the 3-clause conjunction
   `SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧ GeneralisedSzpiroFieldSharpWith C`
   is equivalent to `GeneralisedSzpiroFieldSharpWith C`, and Alpöge's exact `SzpiroOverField`
   statement reduces directly to `GeneralisedSzpiroFieldSharpWith szpiroOverFieldConst`.
3. **Tame `condExp ≤ 2` cap, wild $p \in \{2, 3\}$ Type-II `szpiroOggValues` membership, and
   $p$-adic discriminant minimality (`szpiroCondExp_le_two`,
   `wildTwoCubic_oggValue_six_and_minimal`, `wildThreeCubic_oggValue_five_and_minimal`)**:
   Proves `szpiroCondExp v W ≤ 2` at every height-one prime `v`, proves Type-II membership
   `6 ∈ szpiroOggValues (wildTwoCubic.baseChange ℚ_[2])` on $y^2 = x^3 + 2$ over `ℤ_[2]` together
   with discriminant minimality `6 ≤ W'.Δ.valuation` across all `ℤ_[2]`-models `W'`, and proves
   Type-II membership `5 ∈ szpiroOggValues (wildThreeCubic.baseChange ℚ_[3])` on $y^2 = x^3 + 3$
   over `ℤ_[3]` together with discriminant minimality `5 ≤ W'.Δ.valuation` across all
   `ℤ_[3]`-models `W'`.
-/

set_option autoImplicit false

namespace TruthMines.SteinitzWedgeAndSzpiroReductions

open scoped BigOperators Classical NNReal NumberField WithZero
open Height IsDedekindDomain Module NumberField

/-! ## 1. Verbatim `SzpiroConjectureSharp.Corollaries` definitions over arbitrary number fields `F` -/

/-- Verbatim `SzpiroConjectureSharp.AbcStatement.absoluteLogHeight` (line 23). -/
noncomputable def szpiroAbsoluteLogHeight {F : Type*} [Field F] [NumberField F] (x : F) : ℝ :=
  Height.logHeight₁ x / (Module.finrank ℚ F : ℝ)

/-- Verbatim `SzpiroConjectureSharp.Corollaries.DivAt` (line 45). -/
def SzpiroDivAt {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : Prop :=
  v.valuation F x ≤ WithZero.exp (-(n : ℤ))

/-- Verbatim `SzpiroConjectureSharp.Corollaries.IntegralAt` (line 48). -/
def SzpiroIntegralAt {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  SzpiroDivAt v W.a₁ 0 ∧ SzpiroDivAt v W.a₂ 0 ∧ SzpiroDivAt v W.a₃ 0 ∧
    SzpiroDivAt v W.a₄ 0 ∧ SzpiroDivAt v W.a₆ 0

/-- Verbatim `SzpiroConjectureSharp.Corollaries.IsModelAt` (line 51). -/
def SzpiroIsModelAt {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F) : Prop :=
  (∃ C : WeierstrassCurve.VariableChange F, W' = C • W) ∧ SzpiroIntegralAt v W'

/-- Verbatim `SzpiroConjectureSharp.Corollaries.minDiscOrd` (line 54). -/
noncomputable def szpiroMinDiscOrd {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ W', SzpiroIsModelAt v W W' ∧ ¬ SzpiroDivAt v W'.Δ (n + 1)}

/-- Verbatim `SzpiroConjectureSharp.Corollaries.condExp` (line 58). -/
noncomputable def szpiroCondExp {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if szpiroMinDiscOrd v W = 0 then 0
  else if ∃ W', SzpiroIsModelAt v W W' ∧
      ¬ SzpiroDivAt v W'.Δ (szpiroMinDiscOrd v W + 1) ∧ ¬ SzpiroDivAt v W'.c₄ 1 then 1
  else 2

/-- Verbatim `SzpiroConjectureSharp.Corollaries.logMinDisc` (line 63). -/
noncomputable def szpiroLogMinDisc {F : Type*} [Field F] [NumberField F]
    (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F),
    (szpiroMinDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    (Module.finrank ℚ F : ℝ)

/-- Verbatim `SzpiroConjectureSharp.Corollaries.logTameCond` (line 67). -/
noncomputable def szpiroLogTameCond {F : Type*} [Field F] [NumberField F]
    (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F),
    (szpiroCondExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    (Module.finrank ℚ F : ℝ)

/-- Verbatim `SzpiroConjectureSharp.Corollaries.jInv` (line 71). -/
def szpiroJInv {F : Type*} [Field F] (W : WeierstrassCurve F) : F :=
  W.c₄ ^ 3 / W.Δ

/-- Verbatim `SzpiroConjectureSharp.Corollaries.naiveCurveHeight` (line 99). -/
noncomputable def szpiroNaiveCurveHeight {F : Type*} [Field F] [NumberField F]
    (W : WeierstrassCurve F) : ℝ :=
  szpiroLogMinDisc W +
    (∑ σ : F →+* ℂ, Real.log (max 1 ‖σ (szpiroJInv W)‖)) / (Module.finrank ℚ F : ℝ)

/-- Verbatim `SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith` (line 111). -/
def SzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      szpiroLogMinDisc W ≤
        (6 + 1 / ((m : ℝ) + 1)) *
          (szpiroLogTameCond W + Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) + (C d m : ℝ)

/-- Verbatim `SzpiroConjectureSharp.Corollaries.JInvariantHeightFieldSharpWith` (line 118). -/
def JInvariantHeightFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      szpiroAbsoluteLogHeight (szpiroJInv W) ≤
        (6 + 1 / ((m : ℝ) + 1)) *
          (szpiroLogTameCond W + Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) + (C d m : ℝ)

/-- Verbatim `SzpiroConjectureSharp.Corollaries.GeneralisedSzpiroFieldSharpWith` (line 125). -/
def GeneralisedSzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      szpiroNaiveCurveHeight W ≤
        (6 + 1 / ((m : ℝ) + 1)) *
          (szpiroLogTameCond W + Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) + (C d m : ℝ)

/-! ## 2. Local minimal-model attainment, finite support, `j`-height domination, and 3-to-1 `OverField` equivalence -/

/-- Exact invariance of `szpiroJInv` under every `WeierstrassCurve.VariableChange F`. -/
theorem szpiroJInv_variableChange {F : Type*} [Field F]
    (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F) :
    szpiroJInv (C • W) = szpiroJInv W := by
  unfold szpiroJInv
  rw [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ,
    Units.val_inv_eq_inv_val, mul_pow, ← pow_mul]
  have hu12 : ((C.u : F)⁻¹ ^ (4 * 3)) ≠ 0 := pow_ne_zero _ (inv_ne_zero (Units.ne_zero C.u))
  exact mul_div_mul_left (W.c₄ ^ 3) W.Δ hu12

private theorem szpiroDivAt_zero_iff_mem_integer {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    SzpiroDivAt v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [SzpiroDivAt, Valuation.mem_integer_iff]

private theorem szpiroIntegralAt_c₄_and_Δ_le_one {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {W : WeierstrassCurve F}
    (hint : SzpiroIntegralAt v W) :
    v.valuation F W.c₄ ≤ 1 ∧ v.valuation F W.Δ ≤ 1 := by
  rcases hint with ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩
  rw [szpiroDivAt_zero_iff_mem_integer] at ha₁ ha₂ ha₃ ha₄ ha₆
  let R := (v.valuation F).integer
  have hb₂ : W.b₂ ∈ R := by
    unfold WeierstrassCurve.b₂
    exact R.add_mem (R.pow_mem ha₁ 2) (R.mul_mem (natCast_mem R 4) ha₂)
  have hb₄ : W.b₄ ∈ R := by
    unfold WeierstrassCurve.b₄
    exact R.add_mem (R.mul_mem (natCast_mem R 2) ha₄) (R.mul_mem ha₁ ha₃)
  have hb₆ : W.b₆ ∈ R := by
    unfold WeierstrassCurve.b₆
    exact R.add_mem (R.pow_mem ha₃ 2) (R.mul_mem (natCast_mem R 4) ha₆)
  have hb₈ : W.b₈ ∈ R := by
    unfold WeierstrassCurve.b₈
    exact R.sub_mem
      (R.add_mem
        (R.sub_mem
          (R.add_mem (R.mul_mem (R.pow_mem ha₁ 2) ha₆)
            (R.mul_mem (R.mul_mem (natCast_mem R 4) ha₂) ha₆))
          (R.mul_mem (R.mul_mem ha₁ ha₃) ha₄))
        (R.mul_mem ha₂ (R.pow_mem ha₃ 2)))
      (R.pow_mem ha₄ 2)
  have hc₄ : W.c₄ ∈ R := by
    unfold WeierstrassCurve.c₄
    exact R.sub_mem (R.pow_mem hb₂ 2) (R.mul_mem (natCast_mem R 24) hb₄)
  have hΔ : W.Δ ∈ R := by
    have ht1 : -(W.b₂ ^ 2) * W.b₈ ∈ R :=
      R.mul_mem (R.neg_mem (R.pow_mem hb₂ 2)) hb₈
    have ht2 : (8 : F) * W.b₄ ^ 3 ∈ R :=
      R.mul_mem (natCast_mem R 8) (R.pow_mem hb₄ 3)
    have ht3 : (27 : F) * W.b₆ ^ 2 ∈ R :=
      R.mul_mem (natCast_mem R 27) (R.pow_mem hb₆ 2)
    have ht4 : (9 : F) * W.b₂ * W.b₄ * W.b₆ ∈ R :=
      R.mul_mem (R.mul_mem (R.mul_mem (natCast_mem R 9) hb₂) hb₄) hb₆
    have hΔ_eq : W.Δ = -(W.b₂ ^ 2) * W.b₈ - (8 : F) * W.b₄ ^ 3 - (27 : F) * W.b₆ ^ 2 +
        (9 : F) * W.b₂ * W.b₄ * W.b₆ := by
      unfold WeierstrassCurve.Δ; ring
    rw [hΔ_eq]
    exact R.add_mem (R.sub_mem (R.sub_mem ht1 ht2) ht3) ht4
  exact ⟨hc₄, hΔ⟩

private theorem clear_denom_pow_div_mem_integer {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {n d q : 𝓞 F} (hd : (d : F) ≠ 0) (k : ℕ) :
    SzpiroDivAt v ((((d * q : 𝓞 F) : F) ^ (k + 1)) * ((n : F) / (d : F))) 0 := by
  have heq :
      (((d * q : 𝓞 F) : F) ^ (k + 1)) * ((n : F) / (d : F)) =
        algebraMap (𝓞 F) F ((d * q) ^ k * q * n) := by
    change (algebraMap (𝓞 F) F (d * q)) ^ (k + 1) *
        (algebraMap (𝓞 F) F n / algebraMap (𝓞 F) F d) =
      algebraMap (𝓞 F) F ((d * q) ^ k * q * n)
    simp only [map_mul, map_pow]
    field_simp [hd]
    ring
  rw [heq]
  unfold SzpiroDivAt
  simpa using v.valuation_le_one (K := F) ((d * q) ^ k * q * n)

/-- Every non-singular Weierstrass curve `W : WeierstrassCurve F` (`W.Δ ≠ 0`) admits a local
integral model `W'` at `v` realizing `szpiroMinDiscOrd v W`. -/
theorem exists_isModelAt_attaining_minDiscOrd {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    ∃ W' : WeierstrassCurve F,
      SzpiroIsModelAt v W W' ∧ ¬ SzpiroDivAt v W'.Δ (szpiroMinDiscOrd v W + 1) ∧
        SzpiroDivAt v W'.Δ (szpiroMinDiscOrd v W) := by
  rcases IsFractionRing.div_surjective (A := 𝓞 F) W.a₁ with ⟨n₁, d₁, hd₁, ha₁⟩
  rcases IsFractionRing.div_surjective (A := 𝓞 F) W.a₂ with ⟨n₂, d₂, hd₂, ha₂⟩
  rcases IsFractionRing.div_surjective (A := 𝓞 F) W.a₃ with ⟨n₃, d₃, hd₃, ha₃⟩
  rcases IsFractionRing.div_surjective (A := 𝓞 F) W.a₄ with ⟨n₄, d₄, hd₄, ha₄⟩
  rcases IsFractionRing.div_surjective (A := 𝓞 F) W.a₆ with ⟨n₆, d₆, hd₆, ha₆⟩
  have hd₁_ne : ((d₁ : 𝓞 F) : F) ≠ 0 :=
    (RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero hd₁))
  have hd₂_ne : ((d₂ : 𝓞 F) : F) ≠ 0 :=
    (RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero hd₂))
  have hd₃_ne : ((d₃ : 𝓞 F) : F) ≠ 0 :=
    (RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero hd₃))
  have hd₄_ne : ((d₄ : 𝓞 F) : F) ≠ 0 :=
    (RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero hd₄))
  have hd₆_ne : ((d₆ : 𝓞 F) : F) ≠ 0 :=
    (RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero hd₆))
  let D : 𝓞 F := d₁ * d₂ * d₃ * d₄ * d₆
  have hD_ne : (D : F) ≠ 0 := by
    dsimp [D]; push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd₁_ne hd₂_ne) hd₃_ne) hd₄_ne) hd₆_ne
  let u : Fˣ := Units.mk0 (D : F)⁻¹ (inv_ne_zero hD_ne)
  have hu_inv : ((u⁻¹ : Fˣ) : F) = (D : F) := by
    rw [Units.val_inv_eq_inv_val]
    exact inv_inv (D : F)
  let C : WeierstrassCurve.VariableChange F := ⟨u, 0, 0, 0⟩
  have hint : SzpiroIntegralAt v (C • W) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [WeierstrassCurve.variableChange_a₁]
      change SzpiroDivAt v (((u⁻¹ : Fˣ) : F) * (W.a₁ + 2 * 0)) 0
      rw [hu_inv, ← ha₁, mul_zero, add_zero, ← pow_one (D : F)]
      have hD1 : (D : F) = ((d₁ * (d₂ * d₃ * d₄ * d₆) : 𝓞 F) : F) := by dsimp [D]; push_cast; ring
      rw [hD1]; exact clear_denom_pow_div_mem_integer v hd₁_ne 0
    · rw [WeierstrassCurve.variableChange_a₂]
      change SzpiroDivAt v (((u⁻¹ : Fˣ) : F) ^ 2 * (W.a₂ - 0 * W.a₁ + 3 * 0 - 0 ^ 2)) 0
      rw [hu_inv, ← ha₂]; simp only [zero_mul, mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
      have hD2 : (D : F) = ((d₂ * (d₁ * d₃ * d₄ * d₆) : 𝓞 F) : F) := by dsimp [D]; push_cast; ring
      rw [hD2]; exact clear_denom_pow_div_mem_integer v hd₂_ne 1
    · rw [WeierstrassCurve.variableChange_a₃]
      change SzpiroDivAt v (((u⁻¹ : Fˣ) : F) ^ 3 * (W.a₃ + 0 * W.a₁ + 2 * 0)) 0
      rw [hu_inv, ← ha₃]; simp only [zero_mul, mul_zero, add_zero]
      have hD3 : (D : F) = ((d₃ * (d₁ * d₂ * d₄ * d₆) : 𝓞 F) : F) := by dsimp [D]; push_cast; ring
      rw [hD3]; exact clear_denom_pow_div_mem_integer v hd₃_ne 2
    · rw [WeierstrassCurve.variableChange_a₄]
      change SzpiroDivAt v (((u⁻¹ : Fˣ) : F) ^ 4 *
        (W.a₄ - 0 * W.a₃ + 2 * 0 * W.a₂ - (0 + 0 * 0) * W.a₁ + 3 * 0 ^ 2 - 2 * 0 * 0)) 0
      rw [hu_inv, ← ha₄]
      have hsimp : (n₄ : F) / (d₄ : F) - 0 * W.a₃ + 2 * 0 * W.a₂ - (0 + 0 * 0) * W.a₁ +
          3 * (0 : F) ^ 2 - 2 * 0 * 0 = (n₄ : F) / (d₄ : F) := by ring
      rw [hsimp]
      have hD4 : (D : F) = ((d₄ * (d₁ * d₂ * d₃ * d₆) : 𝓞 F) : F) := by dsimp [D]; push_cast; ring
      rw [hD4]; exact clear_denom_pow_div_mem_integer v hd₄_ne 3
    · rw [WeierstrassCurve.variableChange_a₆]
      change SzpiroDivAt v (((u⁻¹ : Fˣ) : F) ^ 6 *
        (W.a₆ + 0 * W.a₄ + 0 ^ 2 * W.a₂ + 0 ^ 3 - 0 * W.a₃ - 0 ^ 2 - 0 * 0 * W.a₁)) 0
      rw [hu_inv, ← ha₆]
      have hsimp : (n₆ : F) / (d₆ : F) + 0 * W.a₄ + (0 : F) ^ 2 * W.a₂ + 0 ^ 3 -
          0 * W.a₃ - 0 ^ 2 - 0 * 0 * W.a₁ = (n₆ : F) / (d₆ : F) := by ring
      rw [hsimp]
      have hD6 : (D : F) = ((d₆ * (d₁ * d₂ * d₃ * d₄) : 𝓞 F) : F) := by dsimp [D]; push_cast; ring
      rw [hD6]; exact clear_denom_pow_div_mem_integer v hd₆_ne 5
  have hmodel : SzpiroIsModelAt v W (C • W) := ⟨⟨C, rfl⟩, hint⟩
  have hΔ_CW_ne : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero C.u⁻¹)) hΔ
  have hval_ne : v.valuation F (C • W).Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr hΔ_CW_ne
  have hval_le1 : v.valuation F (C • W).Δ ≤ 1 := (szpiroIntegralAt_c₄_and_Δ_le_one v hint).2
  let k : ℤ := WithZero.log (v.valuation F (C • W).Δ)
  have hexp_k : WithZero.exp k = v.valuation F (C • W).Δ := WithZero.exp_log hval_ne
  have hk_le0 : k ≤ 0 := by
    rw [← hexp_k, ← WithZero.exp_zero] at hval_le1
    exact WithZero.exp_le_exp.mp hval_le1
  let m : ℕ := (-k).toNat
  have hm_eq : -(m : ℤ) = k := by
    have : ((m : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    omega
  have hnot_div : ¬ SzpiroDivAt v (C • W).Δ (m + 1) := by
    unfold SzpiroDivAt
    rw [← hexp_k, ← hm_eq]
    intro hle
    have := WithZero.exp_le_exp.mp hle
    omega
  let S : Set ℕ := {n : ℕ | ∃ W', SzpiroIsModelAt v W W' ∧ ¬ SzpiroDivAt v W'.Δ (n + 1)}
  have hS_ne : S.Nonempty := ⟨m, C • W, hmodel, hnot_div⟩
  obtain ⟨W_min, hW_min_mod, hW_min_not⟩ := Nat.sInf_mem hS_ne
  refine ⟨W_min, hW_min_mod, hW_min_not, ?_⟩
  rcases Nat.eq_zero_or_pos (szpiroMinDiscOrd v W) with h0 | hpos
  · rw [h0]
    unfold SzpiroDivAt
    simpa using (szpiroIntegralAt_c₄_and_Δ_le_one v hW_min_mod.2).2
  · have hlt : szpiroMinDiscOrd v W - 1 < sInf S := by
      change szpiroMinDiscOrd v W - 1 < szpiroMinDiscOrd v W
      omega
    have hnot_mem : szpiroMinDiscOrd v W - 1 ∉ S := Nat.notMem_of_lt_sInf hlt
    by_contra hnot_div_min
    refine hnot_mem ⟨W_min, hW_min_mod, ?_⟩
    have hsub : szpiroMinDiscOrd v W - 1 + 1 = szpiroMinDiscOrd v W := by omega
    rwa [hsub]

/-- For every `W : WeierstrassCurve F` with `W.Δ ≠ 0`, `szpiroMinDiscOrd v W = 0` outside a finite
set of primes `v : HeightOneSpectrum (𝓞 F)`. -/
theorem szpiroMinDiscOrd_finite_support {F : Type*} [Field F] [NumberField F]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | szpiroMinDiscOrd v W ≠ 0}.Finite := by
  let coeffSet : Fin 5 → F := ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]
  have hfin_coeff : ∀ i : Fin 5,
      {v : HeightOneSpectrum (𝓞 F) | coeffSet i ≠ 0 ∧ (FinitePlace.mk v) (coeffSet i) ≠ 1}.Finite := by
    intro i
    by_cases h0 : coeffSet i = 0
    · simp [h0]
    · have hmul : Function.HasFiniteMulSupport (fun w : FinitePlace F => w (coeffSet i)) :=
        FinitePlace.hasFiniteMulSupport h0
      refine (hmul.preimage (fun _ _ _ _ h => FinitePlace.mk_eq_iff.mp h)).subset ?_
      intro v hv
      exact hv.2
  have hfin_Δ : {v : HeightOneSpectrum (𝓞 F) | (FinitePlace.mk v) W.Δ ≠ 1}.Finite :=
    (FinitePlace.hasFiniteMulSupport hΔ).preimage (fun _ _ _ _ h => FinitePlace.mk_eq_iff.mp h)
  let Bad : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | (FinitePlace.mk v) W.Δ ≠ 1} ∪
      ⋃ i : Fin 5, {v | coeffSet i ≠ 0 ∧ (FinitePlace.mk v) (coeffSet i) ≠ 1}
  have hBad_fin : Bad.Finite := hfin_Δ.union (Set.finite_iUnion hfin_coeff)
  refine hBad_fin.subset fun v hv => ?_
  by_contra hv_good
  have hΔ1 : (FinitePlace.mk v) W.Δ = 1 := by
    by_contra hne
    exact hv_good (Or.inl hne)
  have hcoeff_le1 : ∀ i : Fin 5, SzpiroDivAt v (coeffSet i) 0 := by
    intro i
    unfold SzpiroDivAt
    simp only [Nat.cast_zero, neg_zero, WithZero.exp_zero]
    by_cases h0 : coeffSet i = 0
    · simp [h0]
    · have h1 : (FinitePlace.mk v) (coeffSet i) = 1 := by
        by_contra hne
        exact hv_good (Or.inr (Set.mem_iUnion.mpr ⟨i, h0, hne⟩))
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def] at h1
      have hnn : WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
          (v.valuation F (coeffSet i)) = 1 := by exact_mod_cast h1
      have hval1 := (WithZeroMulInt.toNNReal_eq_one_iff (v.valuation F (coeffSet i))
        (HeightOneSpectrum.absNorm_ne_zero v)
        (ne_of_gt (HeightOneSpectrum.one_lt_absNorm_nnreal v))).mp hnn
      rw [hval1]
  have hintW : SzpiroIntegralAt v W :=
    ⟨hcoeff_le1 0, hcoeff_le1 1, hcoeff_le1 2, hcoeff_le1 3, hcoeff_le1 4⟩
  have hmodW : SzpiroIsModelAt v W W := ⟨⟨1, (one_smul _ W).symm⟩, hintW⟩
  have hvalΔ1 : v.valuation F W.Δ = 1 := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def] at hΔ1
    have hnn : WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
        (v.valuation F W.Δ) = 1 := by exact_mod_cast hΔ1
    exact (WithZeroMulInt.toNNReal_eq_one_iff (v.valuation F W.Δ)
      (HeightOneSpectrum.absNorm_ne_zero v)
      (ne_of_gt (HeightOneSpectrum.one_lt_absNorm_nnreal v))).mp hnn
  have hnot_div1 : ¬ SzpiroDivAt v W.Δ 1 := by
    unfold SzpiroDivAt
    rw [hvalΔ1, ← WithZero.exp_zero]
    intro hle
    have := WithZero.exp_le_exp.mp hle
    omega
  have h0_mem : (0 : ℕ) ∈ {n : ℕ | ∃ W', SzpiroIsModelAt v W W' ∧ ¬ SzpiroDivAt v W'.Δ (n + 1)} :=
    ⟨W, hmodW, hnot_div1⟩
  have hsInf0 : szpiroMinDiscOrd v W = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le h0_mem)
  exact hv hsInf0

private theorem szpiro_finitePlace_posLog_jInv_le {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    Real.posLog ((FinitePlace.mk v) (szpiroJInv W)) ≤
      (szpiroMinDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  have hnorm_gt1 : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  by_cases hj0 : szpiroJInv W = 0
  · rw [hj0, map_zero, Real.posLog_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.log_pos hnorm_gt1))
  · obtain ⟨W', ⟨⟨C, rfl⟩, hint'⟩, hnot_div, _⟩ := exists_isModelAt_attaining_minDiscOrd v hΔ
    let n₀ : ℕ := szpiroMinDiscOrd v W
    have hj_eq : szpiroJInv W = szpiroJInv (C • W) := (szpiroJInv_variableChange C W).symm
    have hΔ'_ne : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero C.u⁻¹)) hΔ
    have hvΔ'_ne : v.valuation F (C • W).Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr hΔ'_ne
    have hvc₄_le1 : v.valuation F (C • W).c₄ ≤ 1 :=
      (szpiroIntegralAt_c₄_and_Δ_le_one v hint').1
    have hvΔ'_ge : WithZero.exp (-(n₀ : ℤ)) ≤ v.valuation F (C • W).Δ := by
      have hgt : WithZero.exp (-((n₀ + 1 : ℕ) : ℤ)) < v.valuation F (C • W).Δ :=
        lt_of_not_ge hnot_div
      rw [← WithZero.exp_log hvΔ'_ne] at hgt ⊢
      have hlt_int := WithZero.exp_lt_exp.mp hgt
      exact WithZero.exp_le_exp.mpr (by omega)
    have hvj_le : v.valuation F (szpiroJInv W) ≤ WithZero.exp (n₀ : ℤ) := by
      rw [hj_eq]
      unfold szpiroJInv
      rw [map_div₀, map_pow]
      have hc4_pow : (v.valuation F (C • W).c₄) ^ 3 ≤ 1 :=
        pow_le_one' hvc₄_le1 3
      calc (v.valuation F (C • W).c₄) ^ 3 / v.valuation F (C • W).Δ
          ≤ 1 / v.valuation F (C • W).Δ := div_le_div_of_nonneg_right hc4_pow bot_le
        _ ≤ 1 / WithZero.exp (-(n₀ : ℤ)) :=
            div_le_div_of_nonneg_left zero_le_one WithZero.exp_pos hvΔ'_ge
        _ = WithZero.exp (n₀ : ℤ) := by
            rw [one_div, ← WithZero.exp_neg, neg_neg]
    have habv_le :
        (FinitePlace.mk v) (szpiroJInv W) ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ n₀) := by
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def]
      have hmono := (WithZeroMulInt.toNNReal_strictMono
        (HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone
      have hnn := hmono hvj_le
      rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp,
        zpow_natCast] at hnn
      exact_mod_cast hnn
    have hpow_ge1 : (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ n₀ :=
      one_le_pow₀ (le_of_lt hnorm_gt1)
    rw [Real.posLog_eq_log_max_one (apply_nonneg _ _)]
    calc Real.log (max 1 ((FinitePlace.mk v) (szpiroJInv W)))
        ≤ Real.log ((Ideal.absNorm v.asIdeal : ℝ) ^ n₀) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
            (max_le hpow_ge1 habv_le)
      _ = (n₀ : ℝ) * Real.log (Ideal.absNorm v.asIdeal) :=
          Real.log_pow _ n₀

private theorem szpiro_archimedean_posLog_sum_eq {F : Type*} [Field F] [NumberField F] (x : F) :
    (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w x)) =
      ∑ σ : F →+* ℂ, Real.log (max 1 ‖σ x‖) := by
  classical
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (F →+* ℂ)) (fun σ => InfinitePlace.mk σ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hfiber :
      ∀ σ ∈ Finset.univ.filter (fun σ : F →+* ℂ => InfinitePlace.mk σ = w),
        Real.log (max 1 ‖σ x‖) = Real.posLog (w x) := by
    intro σ hσ
    have hw : InfinitePlace.mk σ = w := (Finset.mem_filter.mp hσ).2
    rw [← hw, InfinitePlace.apply, Real.posLog_eq_log_max_one (norm_nonneg _)]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const,
    InfinitePlace.card_filter_mk_eq w, nsmul_eq_mul]

/-- **Place-by-Place Height Domination by `szpiroNaiveCurveHeight`**:
for **every** number field `F` and **every** non-singular Weierstrass curve `W : WeierstrassCurve F`
(`W.Δ ≠ 0`), both `szpiroLogMinDisc W` and `szpiroAbsoluteLogHeight (szpiroJInv W)` are bounded
above by `szpiroNaiveCurveHeight W`. -/
theorem szpiro_logMinDisc_and_jHeight_le_naiveCurveHeight {F : Type*} [Field F] [NumberField F]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    szpiroLogMinDisc W ≤ szpiroNaiveCurveHeight W ∧
      szpiroAbsoluteLogHeight (szpiroJInv W) ≤ szpiroNaiveCurveHeight W := by
  have hdeg_pos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) :=
    Nat.cast_pos.mpr Module.finrank_pos
  constructor
  · unfold szpiroNaiveCurveHeight
    have harch_nn : 0 ≤ (∑ σ : F →+* ℂ, Real.log (max 1 ‖σ (szpiroJInv W)‖)) /
        (Module.finrank ℚ F : ℝ) := by
      refine div_nonneg (Finset.sum_nonneg fun σ _ => ?_) (le_of_lt hdeg_pos)
      exact Real.log_nonneg (le_max_left 1 _)
    linarith
  · unfold szpiroAbsoluteLogHeight szpiroNaiveCurveHeight szpiroLogMinDisc
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hdeg_pos)
    rw [NumberField.logHeight₁_eq, szpiro_archimedean_posLog_sum_eq, add_comm]
    refine add_le_add ?_ le_rfl
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    have hsupp_lhs :
        Function.HasFiniteSupport
          (fun v : HeightOneSpectrum (𝓞 F) =>
            Real.posLog ((FinitePlace.equivHeightOneSpectrum.symm v) (szpiroJInv W))) := by
      by_cases hj0 : szpiroJInv W = 0
      · simp [hj0, Function.HasFiniteSupport]
      · refine ((FinitePlace.hasFiniteMulSupport hj0).preimage
          (FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)).subset ?_
        intro v hv
        change Real.posLog ((FinitePlace.equivHeightOneSpectrum.symm v) (szpiroJInv W)) ≠ 0 at hv
        intro h1
        change (FinitePlace.equivHeightOneSpectrum.symm v) (szpiroJInv W) = 1 at h1
        rw [h1, Real.posLog_one] at hv
        exact hv rfl
    have hsupp_rhs :
        Function.HasFiniteSupport
          (fun v : HeightOneSpectrum (𝓞 F) =>
            (szpiroMinDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) := by
      refine (szpiroMinDiscOrd_finite_support hΔ).subset fun v hv => ?_
      change (szpiroMinDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≠ 0 at hv
      intro h0
      rw [h0, Nat.cast_zero, zero_mul] at hv
      exact hv rfl
    refine finsum_le_finsum hsupp_lhs hsupp_rhs fun v => ?_
    have heq_mk : FinitePlace.equivHeightOneSpectrum.symm v = FinitePlace.mk v := by
      apply FinitePlace.equivHeightOneSpectrum.injective
      simp [FinitePlace.maximalIdeal_mk]
    rw [heq_mk]
    exact szpiro_finitePlace_posLog_jInv_le v hΔ

/-- **Non-Weakening 3-to-1 Reduction of `SzpiroConjectureSharp.OverField`
(`SzpiroConjectureSharp.lean` line 240)**:
for **every** constant function `C : ℕ → ℕ → ℕ`, Alpöge's three-clause conjunction
`SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧ GeneralisedSzpiroFieldSharpWith C`
is unconditionally equivalent (with the exact same `C d m`) to `GeneralisedSzpiroFieldSharpWith C`
alone. -/
theorem szpiro_overField_iff_generalised (C : ℕ → ℕ → ℕ) :
    (SzpiroFieldSharpWith C ∧
      JInvariantHeightFieldSharpWith C ∧
      GeneralisedSzpiroFieldSharpWith C) ↔
    GeneralisedSzpiroFieldSharpWith C := by
  refine ⟨fun h => h.2.2, fun hgen => ⟨?_, ?_, hgen⟩⟩
  · intro d m F _ _ hd W hΔ
    exact le_trans (szpiro_logMinDisc_and_jHeight_le_naiveCurveHeight hΔ).1
      (hgen d m F hd W hΔ)
  · intro d m F _ _ hd W hΔ
    exact le_trans (szpiro_logMinDisc_and_jHeight_le_naiveCurveHeight hΔ).2
      (hgen d m F hd W hΔ)

/-- Verbatim prescribed constant function of `SzpiroConjectureSharp.OverField`
(`SzpiroConjectureSharp.lean` line 237). -/
def szpiroOverFieldConst (d m : ℕ) : ℕ :=
  7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72

/-- Verbatim `SzpiroConjectureSharp.OverField` (`SzpiroConjectureSharp.lean` lines 236–239). -/
def SzpiroOverField : Prop :=
  ∀ C, (C = fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) →
    SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧ GeneralisedSzpiroFieldSharpWith C

/-- Exact 3-to-1 reduction of `SzpiroConjectureSharp.OverField` instantiated at Alpöge's prescribed
function `szpiroOverFieldConst`. -/
theorem szpiroOverField_iff_generalised_prescribed :
    SzpiroOverField ↔ GeneralisedSzpiroFieldSharpWith szpiroOverFieldConst := by
  constructor
  · intro h
    exact (h szpiroOverFieldConst rfl).2.2
  · intro h C hC
    subst hC
    exact (szpiro_overField_iff_generalised szpiroOverFieldConst).mpr h

/-! ## 3. Verbatim `SzpiroConjectureSharp.ConductorCount`, Type-II `oggValues` membership, and `p`-adic discriminant minimality at `p = 2, 3` -/

/-- At **every** height-one prime `v` of **every** number field `F`, Alpöge's `OverField` conductor
exponent `szpiroCondExp v W` is bounded above by `2`. -/
theorem szpiroCondExp_le_two {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    szpiroCondExp v W ≤ 2 := by
  unfold szpiroCondExp
  split_ifs <;> omega

/-- Verbatim `SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol` (line 137). -/
inductive SzpiroKodairaSymbol where
  | typeI (n : ℕ)
  | typeII
  | typeIII
  | typeIV
  | typeIStar (n : ℕ)
  | typeIVStar
  | typeIIIStar
  | typeIIStar

/-- Verbatim `KodairaSymbol.componentCount` (line 147). -/
def SzpiroKodairaSymbol.componentCount : SzpiroKodairaSymbol → ℕ
  | .typeI n => max n 1
  | .typeII => 1
  | .typeIII => 2
  | .typeIV => 3
  | .typeIStar n => n + 5
  | .typeIVStar => 7
  | .typeIIIStar => 8
  | .typeIIStar => 9

/-- Verbatim `HasCoefficientOrders` (line 159). -/
def SzpiroHasCoefficientOrders {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (i₁ i₂ i₃ i₄ i₆ : ℕ) : Prop :=
  (p : ℤ_[p]) ^ i₁ ∣ W.a₁ ∧ (p : ℤ_[p]) ^ i₂ ∣ W.a₂ ∧ (p : ℤ_[p]) ^ i₃ ∣ W.a₃ ∧
    (p : ℤ_[p]) ^ i₄ ∣ W.a₄ ∧ (p : ℤ_[p]) ^ i₆ ∣ W.a₆

/-- Verbatim `HasCuspAtOrigin` (line 163). -/
def SzpiroHasCuspAtOrigin {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) : Prop :=
  (p : ℤ_[p]) ∣ W.a₃ ∧ (p : ℤ_[p]) ∣ W.a₄ ∧ (p : ℤ_[p]) ∣ W.a₆ ∧ (p : ℤ_[p]) ∣ W.b₂

/-- Verbatim `cubicDisc` (line 166). -/
noncomputable def szpiroCubicDisc {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) : ℤ_[p] :=
  W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 18 * W.a₂ * W.a₄ * W.a₆ -
    27 * W.a₆ ^ 2

/-- Verbatim `HasStarOrders` (line 170). -/
def SzpiroHasStarOrders {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  SzpiroHasCoefficientOrders W 1 1 ((n + 4) / 2) ((n + 5) / 2) (n + 3) ∧
    ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₂

/-- Verbatim `SatisfiesStarCondition` (line 173). -/
def SzpiroSatisfiesStarCondition {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  if Odd n then ¬ (p : ℤ_[p]) ^ (n + 4) ∣ W.b₆
  else ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆

/-- Verbatim `IsTateForm` (line 177). -/
def SzpiroIsTateForm {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) :
    SzpiroKodairaSymbol → Prop
  | .typeI n => (p : ℤ_[p]) ^ n ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ ∧
      (n = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄)
  | .typeII => SzpiroHasCuspAtOrigin W ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | .typeIII => SzpiroHasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | .typeIV => SzpiroHasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈ ∧
      ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₆
  | .typeIStar 0 => SzpiroHasCoefficientOrders W 1 1 2 2 3 ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ szpiroCubicDisc W
  | .typeIStar (n + 1) => SzpiroHasStarOrders W (n + 1) ∧ SzpiroSatisfiesStarCondition W (n + 1)
  | .typeIVStar => SzpiroHasCoefficientOrders W 1 2 2 3 4 ∧ ¬ (p : ℤ_[p]) ^ 5 ∣ W.b₆
  | .typeIIIStar => SzpiroHasCoefficientOrders W 1 2 3 3 5 ∧ ¬ (p : ℤ_[p]) ^ 4 ∣ W.a₄
  | .typeIIStar => SzpiroHasCoefficientOrders W 1 2 3 4 5 ∧ ¬ (p : ℤ_[p]) ^ 6 ∣ W.a₆

/-- Verbatim `IsModelOf` (line 191). -/
def SzpiroIsModelOf {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange ℚ_[p], C • E = W.baseChange ℚ_[p]

/-- Verbatim `oggValues` (line 194). -/
def szpiroOggValues {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]) : Set ℕ :=
  {f | ∃ (W : WeierstrassCurve ℤ_[p]) (κ : SzpiroKodairaSymbol),
    SzpiroIsModelOf W E ∧ SzpiroIsTateForm W κ ∧ f + κ.componentCount = W.Δ.valuation + 1}

private theorem padicInt_valuation_eq_zero_of_bezout {p : ℕ} [Fact p.Prime]
    (u a b : ℤ) (hbez : a * u + (p : ℤ) * b = 1) :
    ((u : ℤ) : ℤ_[p]).valuation = 0 ∧ ((u : ℤ) : ℤ_[p]) ≠ 0 := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_norm_lt1 : ‖(p : ℤ_[p])‖ < 1 := by
    have hp_ne : (p : ℤ_[p]) ≠ 0 := NeZero.ne _
    rw [PadicInt.norm_eq_zpow_neg_valuation hp_ne, PadicInt.valuation_p]
    simpa using inv_lt_one_of_one_lt₀ hp_gt1
  have hu_ne : ((u : ℤ) : ℤ_[p]) ≠ 0 := by
    intro h0
    have hcast : (((a * u + (p : ℤ) * b : ℤ) : ℤ_[p])) = (1 : ℤ_[p]) := by
      exact_mod_cast hbez
    push_cast at hcast
    rw [h0, mul_zero, zero_add] at hcast
    have hn1 : ‖(p : ℤ_[p]) * (b : ℤ_[p])‖ = 1 := by rw [hcast, norm_one]
    have hlt1 : ‖(b : ℤ_[p]) * (p : ℤ_[p])‖ < 1 := PadicInt.norm_lt_one_mul hp_norm_lt1
    rw [mul_comm] at hn1
    linarith
  refine ⟨?_, hu_ne⟩
  by_contra hv_ne
  have hv_pos : (0 : ℤ) < (((u : ℤ) : ℤ_[p]).valuation : ℤ) :=
    Int.natCast_pos.mpr (Nat.pos_of_ne_zero hv_ne)
  have hu_norm_lt1 : ‖((u : ℤ) : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_eq_zpow_neg_valuation hu_ne]
    exact zpow_lt_one_of_neg₀ hp_gt1 (by omega)
  have h1_lt : ‖(a : ℤ_[p]) * ((u : ℤ) : ℤ_[p])‖ < 1 :=
    PadicInt.norm_lt_one_mul hu_norm_lt1
  have h2_lt : ‖(b : ℤ_[p]) * (p : ℤ_[p])‖ < 1 :=
    PadicInt.norm_lt_one_mul hp_norm_lt1
  rw [mul_comm (b : ℤ_[p])] at h2_lt
  have hsum_lt := PadicInt.norm_lt_one_add h1_lt h2_lt
  have hcast : (a : ℤ_[p]) * ((u : ℤ) : ℤ_[p]) + (p : ℤ_[p]) * (b : ℤ_[p]) = 1 := by
    exact_mod_cast hbez
  rw [hcast, norm_one] at hsum_lt
  linarith

private theorem padicInt_not_pow_succ_dvd_p_pow_mul_unit {p : ℕ} [Fact p.Prime]
    (n : ℕ) {u : ℤ_[p]} (hu_ne : u ≠ 0) (hu_val : u.valuation = 0) :
    ¬ (p : ℤ_[p]) ^ (n + 1) ∣ (p : ℤ_[p]) ^ n * u := by
  rintro ⟨q, hq⟩
  have hlhs_ne : (p : ℤ_[p]) ^ n * u ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (NeZero.ne _)) hu_ne
  have hq_ne : q ≠ 0 := fun h0 => hlhs_ne (by rw [hq, h0, mul_zero])
  have hv := congrArg PadicInt.valuation hq
  rw [PadicInt.valuation_p_pow_mul n u hu_ne,
    PadicInt.valuation_p_pow_mul (n + 1) q hq_ne, hu_val] at hv
  omega

/-- Wild prime `p = 2` minimal curve `y² = x³ + 2` over `ℤ_[2]`. -/
noncomputable def wildTwoCubic : WeierstrassCurve ℤ_[2] :=
  ⟨0, 0, 0, 0, 2⟩

/-- **Wild Prime `p = 2` Type-II `szpiroOggValues` Membership & `2`-Adic Discriminant Minimality**:
on `wildTwoCubic` (`y² = x³ + 2` over `ℤ_[2]`):
1. `SzpiroIsTateForm wildTwoCubic .typeII` holds over `ℤ_[2]`,
2. `wildTwoCubic.Δ.valuation = 6`,
3. `6 ∈ szpiroOggValues (wildTwoCubic.baseChange ℚ_[2])`, and
4. **Global `2`-adic discriminant minimality**: for **every** `W' : WeierstrassCurve ℤ_[2]` with
   `SzpiroIsModelOf W' (wildTwoCubic.baseChange ℚ_[2])`, `6 ≤ W'.Δ.valuation`. -/
theorem wildTwoCubic_oggValue_six_and_minimal :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    SzpiroIsTateForm wildTwoCubic .typeII ∧
      wildTwoCubic.Δ.valuation = 6 ∧
      (6 : ℕ) ∈ szpiroOggValues (wildTwoCubic.baseChange ℚ_[2]) ∧
      ∀ W' : WeierstrassCurve ℤ_[2],
        SzpiroIsModelOf W' (wildTwoCubic.baseChange ℚ_[2]) → 6 ≤ W'.Δ.valuation := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨h27_val, h27_ne⟩ :=
    padicInt_valuation_eq_zero_of_bezout (p := 2) (-27) (-1) (-13) (by norm_num)
  have htate : SzpiroIsTateForm wildTwoCubic .typeII := by
    refine ⟨⟨⟨0, by simp [wildTwoCubic]⟩, ⟨0, by simp [wildTwoCubic]⟩,
      ⟨1, by simp [wildTwoCubic]⟩, ⟨0, by simp [wildTwoCubic, WeierstrassCurve.b₂]⟩⟩, ?_⟩
    have ha6 : wildTwoCubic.a₆ = ((2 : ℕ) : ℤ_[2]) ^ 1 * ((1 : ℤ) : ℤ_[2]) := by simp [wildTwoCubic]
    rw [ha6]
    obtain ⟨h1_val, h1_ne⟩ :=
      padicInt_valuation_eq_zero_of_bezout (p := 2) 1 1 0 (by norm_num)
    exact padicInt_not_pow_succ_dvd_p_pow_mul_unit (p := 2) 1 h1_ne h1_val
  have hΔ_eq : wildTwoCubic.Δ = ((2 : ℕ) : ℤ_[2]) ^ 6 * ((-27 : ℤ) : ℤ_[2]) := by
    simp only [wildTwoCubic, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have hΔ_val : wildTwoCubic.Δ.valuation = 6 := by
    rw [hΔ_eq, PadicInt.valuation_p_pow_mul 6 _ h27_ne, h27_val]
  have hogg : (6 : ℕ) ∈ szpiroOggValues (wildTwoCubic.baseChange ℚ_[2]) :=
    ⟨wildTwoCubic, .typeII, ⟨1, one_smul _ _⟩, htate, by simp [SzpiroKodairaSymbol.componentCount, hΔ_val]⟩
  refine ⟨htate, hΔ_val, hogg, ?_⟩
  intro W' ⟨C, hCW⟩
  -- Compare `b₄', b₆', Δ'` in `ℚ_[2]` to prove `‖C.u⁻¹‖ ≤ 1`, hence `6 ≤ W'.Δ.valuation`
  have hb₄_eq : (W'.b₄ : ℚ_[2]) = ((C.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) ^ 4 * (6 * C.r ^ 2) := by
    have h := congrArg WeierstrassCurve.b₄ hCW.symm
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₄, WeierstrassCurve.variableChange_b₄,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄] at h
    simpa [wildTwoCubic, WeierstrassCurve.b₂, WeierstrassCurve.b₄] using h
  have hb₆_eq : (W'.b₆ : ℚ_[2]) = ((C.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) ^ 6 * (8 + 4 * C.r ^ 3) := by
    have h := congrArg WeierstrassCurve.b₆ hCW.symm
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₆, WeierstrassCurve.variableChange_b₆,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆] at h
    have h' : (W'.b₆ : ℚ_[2]) = ((C.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) ^ 6 * ((4 : ℚ_[2]) * (2 : ℚ_[2]) + 4 * C.r ^ 3) := by
      have hc2 : ((2 : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) := rfl
      have hc4 : ((4 : ℤ_[2]) : ℚ_[2]) = (4 : ℚ_[2]) := rfl
      simpa [wildTwoCubic, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        Units.val_inv_eq_inv_val, inv_pow, hc2, hc4] using h
    rw [h']
    norm_num
  have hΔ'_eq : (W'.Δ : ℚ_[2]) = ((C.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) ^ 12 * (wildTwoCubic.Δ : ℚ_[2]) := by
    have h := congrArg WeierstrassCurve.Δ hCW.symm
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.variableChange_Δ,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at h
    exact h
  have huinv_ne0 : ((C.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) ≠ 0 := Units.ne_zero C.u⁻¹
  have h2_norm : ‖(2 : ℚ_[2])‖ = (1 / 2 : ℝ) := by
    simpa using (Padic.norm_p (p := 2))
  have h3_norm : ‖(3 : ℚ_[2])‖ = 1 := by
    obtain ⟨h3v, h3ne⟩ :=
      padicInt_valuation_eq_zero_of_bezout (p := 2) 3 1 (-1) (by norm_num)
    have h1 : ‖(((3 : ℤ) : ℤ_[2]) : ℚ_[2])‖ = 1 := by
      rw [PadicInt.norm_coe, PadicInt.norm_eq_zpow_neg_valuation h3ne, h3v]
      simp
    convert h1 using 2
    push_cast; rfl
  have h6_norm : ‖(6 : ℚ_[2])‖ = (1 / 2 : ℝ) := by
    have : (6 : ℚ_[2]) = 2 * 3 := by norm_num
    rw [this, norm_mul, h2_norm, h3_norm, mul_one]
  have h4_norm : ‖(4 : ℚ_[2])‖ = (1 / 4 : ℝ) := by
    have : (4 : ℚ_[2]) = 2 ^ 2 := by norm_num
    rw [this, norm_pow, h2_norm]; norm_num
  have h8_norm : ‖(8 : ℚ_[2])‖ = (1 / 8 : ℝ) := by
    have : (8 : ℚ_[2]) = 2 ^ 3 := by norm_num
    rw [this, norm_pow, h2_norm]; norm_num
  have hu_norm_le1 : ‖((C.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2])‖ ≤ 1 := by
    by_contra hgt1
    push Not at hgt1
    have hval_neg : ((C.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2]).valuation < 0 := by
      by_contra hge0
      push Not at hge0
      rw [Padic.norm_eq_zpow_neg_valuation huinv_ne0] at hgt1
      have : (2 : ℝ) ^ (-((C.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2]).valuation) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      linarith
    have hu_ge2 : (2 : ℝ) ≤ ‖((C.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2])‖ := by
      rw [Padic.norm_eq_zpow_neg_valuation huinv_ne0]
      have h1 : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ (-((C.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2]).valuation) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      simpa using h1
    let U : ℝ := ‖((C.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2])‖
    let R : ℝ := ‖C.r‖
    have hR_nn : 0 ≤ R := norm_nonneg _
    have hb4_le1 : (1 / 2 : ℝ) * U ^ 4 * R ^ 2 ≤ 1 := by
      have hn : ‖(W'.b₄ : ℚ_[2])‖ ≤ 1 := PadicInt.norm_le_one W'.b₄
      rw [hb₄_eq, norm_mul, norm_pow, norm_mul, h6_norm, norm_pow] at hn
      dsimp [U, R]; linarith
    have hUR_sq : (U ^ 2 * R) ^ 2 ≤ 2 := by nlinarith
    have hUR_le : U ^ 2 * R ≤ 3 / 2 := by
      have hnn : 0 ≤ U ^ 2 * R := by positivity
      nlinarith
    have hterm2_le : (1 / 4 : ℝ) * U ^ 6 * R ^ 3 ≤ 27 / 32 := by
      have hcube : (1 / 4 : ℝ) * U ^ 6 * R ^ 3 = (1 / 4 : ℝ) * (U ^ 2 * R) ^ 3 := by ring
      rw [hcube]
      have hnn : 0 ≤ U ^ 2 * R := by positivity
      nlinarith
    have hterm1_ge : (8 : ℝ) ≤ (1 / 8 : ℝ) * U ^ 6 := by
      have h64 : (64 : ℝ) ≤ U ^ 6 := by
        calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
          _ ≤ U ^ 6 := pow_le_pow_left₀ (by norm_num) hu_ge2 6
      linarith
    have hsub_eq :
        ((C.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) ^ 6 * (8 : ℚ_[2]) =
          (W'.b₆ : ℚ_[2]) - ((C.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) ^ 6 * (4 * C.r ^ 3) := by
      rw [hb₆_eq]; ring
    have htri : ‖((C.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) ^ 6 * (8 : ℚ_[2])‖ ≤
        ‖(W'.b₆ : ℚ_[2])‖ + ‖((C.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) ^ 6 * (4 * C.r ^ 3)‖ := by
      rw [hsub_eq]; exact norm_sub_le _ _
    have hb6_le1 : ‖(W'.b₆ : ℚ_[2])‖ ≤ 1 := PadicInt.norm_le_one W'.b₆
    rw [norm_mul, norm_pow, h8_norm, norm_mul, norm_pow, norm_mul, h4_norm, norm_pow] at htri
    dsimp [U, R] at hterm1_ge hterm2_le
    linarith
  have hΔ0_ne : wildTwoCubic.Δ ≠ 0 := by
    rw [hΔ_eq]
    exact mul_ne_zero (pow_ne_zero 6 (NeZero.ne _)) h27_ne
  have hW'Δ_ne : W'.Δ ≠ 0 := by
    intro h0
    have hc0 : (W'.Δ : ℚ_[2]) = 0 := by simp [h0]
    rw [hΔ'_eq] at hc0
    have h0_rhs : (wildTwoCubic.Δ : ℚ_[2]) ≠ 0 := PadicInt.coe_ne_zero.mpr hΔ0_ne
    exact mul_ne_zero (pow_ne_zero 12 huinv_ne0) h0_rhs hc0
  have hnorm_W'Δ : ‖(W'.Δ : ℚ_[2])‖ ≤ ‖(wildTwoCubic.Δ : ℚ_[2])‖ := by
    rw [hΔ'_eq, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu_norm_le1)
  rw [PadicInt.norm_coe, PadicInt.norm_coe,
    PadicInt.norm_eq_zpow_neg_valuation hW'Δ_ne,
    PadicInt.norm_eq_zpow_neg_valuation hΔ0_ne, hΔ_val] at hnorm_W'Δ
  have hexp_le : -(W'.Δ.valuation : ℤ) ≤ -(6 : ℤ) :=
    (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hnorm_W'Δ
  omega

/-- Wild prime `p = 3` minimal curve `y² = x³ + 3` over `ℤ_[3]`. -/
noncomputable def wildThreeCubic : WeierstrassCurve ℤ_[3] :=
  ⟨0, 0, 0, 0, 3⟩

/-- **Wild Prime `p = 3` Type-II `szpiroOggValues` Membership & `3`-Adic Discriminant Minimality**:
on `wildThreeCubic` (`y² = x³ + 3` over `ℤ_[3]`):
1. `SzpiroIsTateForm wildThreeCubic .typeII` holds over `ℤ_[3]`,
2. `wildThreeCubic.Δ.valuation = 5`,
3. `5 ∈ szpiroOggValues (wildThreeCubic.baseChange ℚ_[3])`, and
4. **Global `3`-adic discriminant minimality**: for **every** `W' : WeierstrassCurve ℤ_[3]` with
   `SzpiroIsModelOf W' (wildThreeCubic.baseChange ℚ_[3])`, `5 ≤ W'.Δ.valuation`. -/
theorem wildThreeCubic_oggValue_five_and_minimal :
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    SzpiroIsTateForm wildThreeCubic .typeII ∧
      wildThreeCubic.Δ.valuation = 5 ∧
      (5 : ℕ) ∈ szpiroOggValues (wildThreeCubic.baseChange ℚ_[3]) ∧
      ∀ W' : WeierstrassCurve ℤ_[3],
        SzpiroIsModelOf W' (wildThreeCubic.baseChange ℚ_[3]) → 5 ≤ W'.Δ.valuation := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : NeZero (3 : ℕ) := ⟨by decide⟩
  obtain ⟨h16_val, h16_ne⟩ :=
    padicInt_valuation_eq_zero_of_bezout (p := 3) (-16) (-1) (-5) (by norm_num)
  have htate : SzpiroIsTateForm wildThreeCubic .typeII := by
    refine ⟨⟨⟨0, by simp [wildThreeCubic]⟩, ⟨0, by simp [wildThreeCubic]⟩,
      ⟨1, by simp [wildThreeCubic]⟩, ⟨0, by simp [wildThreeCubic, WeierstrassCurve.b₂]⟩⟩, ?_⟩
    have ha6 : wildThreeCubic.a₆ = ((3 : ℕ) : ℤ_[3]) ^ 1 * ((1 : ℤ) : ℤ_[3]) := by simp [wildThreeCubic]
    rw [ha6]
    obtain ⟨h1_val, h1_ne⟩ :=
      padicInt_valuation_eq_zero_of_bezout (p := 3) 1 1 0 (by norm_num)
    exact padicInt_not_pow_succ_dvd_p_pow_mul_unit (p := 3) 1 h1_ne h1_val
  have hΔ_eq : wildThreeCubic.Δ = ((3 : ℕ) : ℤ_[3]) ^ 5 * ((-16 : ℤ) : ℤ_[3]) := by
    simp only [wildThreeCubic, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have hΔ_val : wildThreeCubic.Δ.valuation = 5 := by
    rw [hΔ_eq, PadicInt.valuation_p_pow_mul 5 _ h16_ne, h16_val]
  have hogg : (5 : ℕ) ∈ szpiroOggValues (wildThreeCubic.baseChange ℚ_[3]) :=
    ⟨wildThreeCubic, .typeII, ⟨1, one_smul _ _⟩, htate, by simp [SzpiroKodairaSymbol.componentCount, hΔ_val]⟩
  refine ⟨htate, hΔ_val, hogg, ?_⟩
  intro W' ⟨C, hCW⟩
  have hb₄_eq : (W'.b₄ : ℚ_[3]) = ((C.u⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) ^ 4 * (6 * C.r ^ 2) := by
    have h := congrArg WeierstrassCurve.b₄ hCW.symm
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₄, WeierstrassCurve.variableChange_b₄,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄] at h
    simpa [wildThreeCubic, WeierstrassCurve.b₂, WeierstrassCurve.b₄] using h
  have hb₆_eq : (W'.b₆ : ℚ_[3]) = ((C.u⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) ^ 6 * (12 + 4 * C.r ^ 3) := by
    have h := congrArg WeierstrassCurve.b₆ hCW.symm
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₆, WeierstrassCurve.variableChange_b₆,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆] at h
    have h' : (W'.b₆ : ℚ_[3]) = ((C.u⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) ^ 6 * ((4 : ℚ_[3]) * (3 : ℚ_[3]) + 4 * C.r ^ 3) := by
      have hc3 : ((3 : ℤ_[3]) : ℚ_[3]) = (3 : ℚ_[3]) := rfl
      have hc4 : ((4 : ℤ_[3]) : ℚ_[3]) = (4 : ℚ_[3]) := rfl
      simpa [wildThreeCubic, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        Units.val_inv_eq_inv_val, inv_pow, hc3, hc4] using h
    rw [h']
    norm_num
  have hΔ'_eq : (W'.Δ : ℚ_[3]) = ((C.u⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) ^ 12 * (wildThreeCubic.Δ : ℚ_[3]) := by
    have h := congrArg WeierstrassCurve.Δ hCW.symm
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.variableChange_Δ,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at h
    exact h
  have huinv_ne0 : ((C.u⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) ≠ 0 := Units.ne_zero C.u⁻¹
  have h3_norm : ‖(3 : ℚ_[3])‖ = (1 / 3 : ℝ) := by
    simpa using (Padic.norm_p (p := 3))
  have h2_norm : ‖(2 : ℚ_[3])‖ = 1 := by
    obtain ⟨h2v, h2ne⟩ :=
      padicInt_valuation_eq_zero_of_bezout (p := 3) 2 (-1) 1 (by norm_num)
    have h1 : ‖(((2 : ℤ) : ℤ_[3]) : ℚ_[3])‖ = 1 := by
      rw [PadicInt.norm_coe, PadicInt.norm_eq_zpow_neg_valuation h2ne, h2v]
      simp
    convert h1 using 2
    push_cast; rfl
  have h6_norm : ‖(6 : ℚ_[3])‖ = (1 / 3 : ℝ) := by
    have : (6 : ℚ_[3]) = 3 * 2 := by norm_num
    rw [this, norm_mul, h3_norm, h2_norm, mul_one]
  have h4_norm : ‖(4 : ℚ_[3])‖ = 1 := by
    have : (4 : ℚ_[3]) = 2 ^ 2 := by norm_num
    rw [this, norm_pow, h2_norm]; norm_num
  have h12_norm : ‖(12 : ℚ_[3])‖ = (1 / 3 : ℝ) := by
    have : (12 : ℚ_[3]) = 3 * 4 := by norm_num
    rw [this, norm_mul, h3_norm, h4_norm, mul_one]
  have hu_norm_le1 : ‖((C.u⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ ≤ 1 := by
    by_contra hgt1
    push Not at hgt1
    have hval_neg : ((C.u⁻¹ : ℚ_[3]ˣ) : ℚ_[3]).valuation < 0 := by
      by_contra hge0
      push Not at hge0
      rw [Padic.norm_eq_zpow_neg_valuation huinv_ne0] at hgt1
      have : (3 : ℝ) ^ (-((C.u⁻¹ : ℚ_[3]ˣ) : ℚ_[3]).valuation) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      linarith
    have hu_ge3 : (3 : ℝ) ≤ ‖((C.u⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖ := by
      rw [Padic.norm_eq_zpow_neg_valuation huinv_ne0]
      have h1 : (3 : ℝ) ^ (1 : ℤ) ≤ (3 : ℝ) ^ (-((C.u⁻¹ : ℚ_[3]ˣ) : ℚ_[3]).valuation) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      simpa using h1
    let U : ℝ := ‖((C.u⁻¹ : ℚ_[3]ˣ) : ℚ_[3])‖
    let R : ℝ := ‖C.r‖
    have hb4_le1 : (1 / 3 : ℝ) * U ^ 4 * R ^ 2 ≤ 1 := by
      have hn : ‖(W'.b₄ : ℚ_[3])‖ ≤ 1 := PadicInt.norm_le_one W'.b₄
      rw [hb₄_eq, norm_mul, norm_pow, norm_mul, h6_norm, norm_pow] at hn
      dsimp [U, R]; linarith
    have hUR_sq : (U ^ 2 * R) ^ 2 ≤ 3 := by nlinarith
    have hUR_le : U ^ 2 * R ≤ 2 := by
      have hnn : 0 ≤ U ^ 2 * R := by positivity
      nlinarith
    have hterm2_le : U ^ 6 * R ^ 3 ≤ 8 := by
      have hcube : U ^ 6 * R ^ 3 = (U ^ 2 * R) ^ 3 := by ring
      rw [hcube]
      have hnn : 0 ≤ U ^ 2 * R := by positivity
      nlinarith
    have hterm1_ge : (243 : ℝ) ≤ (1 / 3 : ℝ) * U ^ 6 := by
      have h729 : (729 : ℝ) ≤ U ^ 6 := by
        calc (729 : ℝ) = (3 : ℝ) ^ 6 := by norm_num
          _ ≤ U ^ 6 := pow_le_pow_left₀ (by norm_num) hu_ge3 6
      linarith
    have hsub_eq :
        ((C.u⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) ^ 6 * (12 : ℚ_[3]) =
          (W'.b₆ : ℚ_[3]) - ((C.u⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) ^ 6 * (4 * C.r ^ 3) := by
      rw [hb₆_eq]; ring
    have htri : ‖((C.u⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) ^ 6 * (12 : ℚ_[3])‖ ≤
        ‖(W'.b₆ : ℚ_[3])‖ + ‖((C.u⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) ^ 6 * (4 * C.r ^ 3)‖ := by
      rw [hsub_eq]; exact norm_sub_le _ _
    have hb6_le1 : ‖(W'.b₆ : ℚ_[3])‖ ≤ 1 := PadicInt.norm_le_one W'.b₆
    rw [norm_mul, norm_pow, h12_norm, norm_mul, norm_pow, norm_mul, h4_norm, one_mul, norm_pow] at htri
    dsimp [U, R] at hterm1_ge hterm2_le
    linarith
  have hΔ0_ne : wildThreeCubic.Δ ≠ 0 := by
    rw [hΔ_eq]
    exact mul_ne_zero (pow_ne_zero 5 (NeZero.ne _)) h16_ne
  have hW'Δ_ne : W'.Δ ≠ 0 := by
    intro h0
    have hc0 : (W'.Δ : ℚ_[3]) = 0 := by simp [h0]
    rw [hΔ'_eq] at hc0
    have h0_rhs : (wildThreeCubic.Δ : ℚ_[3]) ≠ 0 := PadicInt.coe_ne_zero.mpr hΔ0_ne
    exact mul_ne_zero (pow_ne_zero 12 huinv_ne0) h0_rhs hc0
  have hnorm_W'Δ : ‖(W'.Δ : ℚ_[3])‖ ≤ ‖(wildThreeCubic.Δ : ℚ_[3])‖ := by
    rw [hΔ'_eq, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu_norm_le1)
  rw [PadicInt.norm_coe, PadicInt.norm_coe,
    PadicInt.norm_eq_zpow_neg_valuation hW'Δ_ne,
    PadicInt.norm_eq_zpow_neg_valuation hΔ0_ne, hΔ_val] at hnorm_W'Δ
  have hexp_le : -(W'.Δ.valuation : ℤ) ≤ -(5 : ℤ) :=
    (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp hnorm_W'Δ
  omega

end TruthMines.SteinitzWedgeAndSzpiroReductions
