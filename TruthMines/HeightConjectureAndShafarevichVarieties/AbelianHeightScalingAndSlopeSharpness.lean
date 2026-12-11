/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Smooth.Basic

/-!
# Abelian Differential-Scale Invariance, Fractional-Ideal Monotonicity, and Faltings–Parshin–Szpiro Slope Sharpness

This module formalizes and analyzes the Arakelov–Faltings differential-model and stable-height
architecture from Levent Alpöge's December 7, 2026 `HeightConjecture.lean` (lines 16–45, 108–139,
172–181, 189–266):

1. **Global Product-Formula Differential-Scale Invariance of `DegreeBelow`, `bounds`, and
   `stableHeight` (`AlpogeTopFormModel.scale`, `archSqNorm_scale`, `regular_scale_iff`,
   `degreeBelow_scale_iff`, `alpogeAbelianBounds_scale_eq`, `alpogeStableHeight_scale_eq`)**:
   Scaling a top-differential model `m : AlpogeTopFormModel L K g` by any nonzero scalar `c ∈ L`
   (`m.scale c hc`, matching the `Kˣ`-orbit in `HeightConjecture.AllVarietiesOccurInFamilies`)
   multiplies each archimedean integral `m.archSqNorm s` by `(‖s c‖₊ : ENNReal)^2`, preserves
   `m.Regular`, shifts `smoothMultipliers L' (𝓞 L')` over any base extension `σ : L →+* L'` by
   `(σ c)⁻¹`, and — by exact cancellation between `FractionalIdeal.absNorm` (`|N_{L'/ℚ}(σ c)|⁻¹ =
   |N_{L/ℚ}(c)|⁻^{[L':L]}`) and the archimedean embedding product formula
   `∑_{s : L →+* ℂ} log ‖s c‖ = log |N_{L/ℚ}(c)|` — leaves `AlpogeDegreeBelow`,
   `alpogeAbelianBounds`, and `alpogeStableHeight` **strictly invariant**.
2. **Fractional-Ideal Monotonicity of `DegreeBelow` and `IsCompositum` Tower Composition
   (`fractionalIdeal_absNorm_anti_of_le`, `alpogeDegreeBelow_of_le_fractionalIdeal`,
   `alpogeIsCompositum_id_base`, `alpogeIsCompositum_tower_base`)**:
   For nonzero fractional ideals `I₁ ≤ I₂` in a number field `L'`, factoring `I₁ = J₀ * I₂` by a
   nonzero integral ideal `J₀ : Ideal (𝓞 L')` proves `FractionalIdeal.absNorm I₂ ≤
   FractionalIdeal.absNorm I₁` and `AlpogeDegreeBelow m (I₂ : Set L') H →
   AlpogeDegreeBelow m (I₁ : Set L') H`. Moreover, `AlpogeIsCompositum` satisfies identity and
   arbitrary tower transitivity along base field extensions.
3. **Unconditional Conductor Non-Negativity, Sub-`g / 2` Slope Obstruction, and Unbounded
   Bad-Reduction Conductor Deduction (`alpogeAbelianConductor_nonneg`,
   `not_subhalf_slope_bound_of_slopeSharp`,
   `upperSlope_and_slopeSharp_force_unbounded_conductor`)**:
   Proves `0 ≤ alpogeAbelianConductor K S` unconditionally for every number field `K` and finite
   place set `S`, proves that `SlopeSharp` unconditionally refutes any slope `β < g / 2` for every
   additive constant `C_bound`, and proves that combining the `n = 0` upper bound of
   `StableHeightWith` (`slope = g / 2 + 1`) with `SlopeSharp` forces `g`-dimensional varieties over
   `K` whose minimal bad-reduction conductor exceeds any real threshold `M`.
-/

set_option autoImplicit false

namespace TruthMines.HeightConjectureAndShafarevichVarieties

open scoped BigOperators Classical nonZeroDivisors
open IsDedekindDomain MeasureTheory Module NumberField

/-! ## 1. Verbatim `HeightConjecture` definitions -/

/-- Verbatim `Arithmetic.AbelianHeights.TopFormModel` (`HeightConjecture.lean` line 16). -/
structure AlpogeTopFormModel (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) where
  ring : Subalgebra L K
  ring_fg : ring.FG
  isFractionRing : IsFractionRing ring K
  coord : Fin g → ring
  isTranscendenceBasis : IsTranscendenceBasis L fun j => (coord j : K)
  coeff : ring
  coeff_ne_zero : coeff ≠ 0

namespace AlpogeTopFormModel

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : AlpogeTopFormModel L K g)

/-- Verbatim `TopFormModel.archSqNorm` (`HeightConjecture.lean` line 29). -/
noncomputable def archSqNorm (s : L →+* ℂ) : ENNReal :=
  ∫⁻ z : Fin g → ℂ,
    ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
      (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

/-- Verbatim `TopFormModel.Regular` (`HeightConjecture.lean` line 34). -/
def Regular : Prop :=
  ∀ s : L →+* ℂ, 0 < m.archSqNorm s ∧ m.archSqNorm s < ⊤

/-- Verbatim `TopFormModel.formIn` (`HeightConjecture.lean` line 41). -/
noncomputable def formIn (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K'] :
    ⋀[K']^g Ω[K'⁄L'] :=
  algebraMap K K' (m.coeff : K) • exteriorPower.ιMulti K' g
    (fun j => KaehlerDifferential.D L' K' (algebraMap K K' (m.coord j : K)))

/-- Scalar rescaling `ω ↦ c • ω` (`c ∈ L`, `c ≠ 0`) of `m : AlpogeTopFormModel L K g`. -/
noncomputable abbrev scale (c : L) (hc : c ≠ 0) : AlpogeTopFormModel L K g where
  ring := m.ring
  ring_fg := m.ring_fg
  isFractionRing := m.isFractionRing
  coord := m.coord
  isTranscendenceBasis := m.isTranscendenceBasis
  coeff := algebraMap L m.ring c * m.coeff
  coeff_ne_zero := by
    intro h0
    have hval := congrArg (Subtype.val : m.ring → K) h0
    simp only [Subalgebra.coe_mul, ZeroMemClass.coe_zero] at hval
    have hcK : (algebraMap L m.ring c : K) ≠ 0 := by
      have heq : (algebraMap L m.ring c : K) = algebraMap L K c := rfl
      rw [heq]
      exact (map_ne_zero (algebraMap L K)).mpr hc
    have hmK : (m.coeff : K) ≠ 0 := fun hm0 => m.coeff_ne_zero (Subtype.ext hm0)
    exact mul_ne_zero hcK hmK hval

end AlpogeTopFormModel

/-- Verbatim `Arithmetic.AbelianHeights.IsCompositum` (`HeightConjecture.lean` line 108). -/
def AlpogeIsCompositum {K L E E' : Type} [Field K] [Field L] [Field E] [Field E']
    (a : K →+* L) (b : K →+* E) (c : L →+* E') (φ : E →+* E') : Prop :=
  φ.comp b = c.comp a ∧
    (letI := b.toAlgebra; letI := c.toAlgebra
      ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x)) ∧
    Subfield.closure (Set.range c ∪ Set.range φ) = ⊤

/-- Verbatim `Neron.RegularOn` (`HeightConjecture.lean` line 127). -/
def AlpogeRegularOn (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (R : Set K) (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (f : Fin n → Fin g → K),
    (∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R) ∧
      ω = ∑ j, a j • exteriorPower.ιMulti K g fun i => KaehlerDifferential.D L K (f j i)

/-- Verbatim `Neron.IsSmoothPlace` (`HeightConjecture.lean` line 131). -/
def AlpogeIsSmoothPlace (L : Type) {K : Type} [Field L] [Field K] [Algebra L K]
    (O : Subalgebra (𝓞 L) K) : Prop :=
  (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

/-- Verbatim `Neron.smoothMultipliers` (`HeightConjecture.lean` line 134). -/
def alpogeSmoothMultipliers (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (R : Type) [CommRing R] [Algebra R L] (ω : ⋀[K]^g Ω[K⁄L]) : Set L :=
  {c | ∀ O, AlpogeIsSmoothPlace L O →
    (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
      AlpogeRegularOn L (O : Set K) (algebraMap L K c • ω)}

/-- Verbatim `Neron.DegreeBelow` (`HeightConjecture.lean` line 172). -/
def AlpogeDegreeBelow {L K L' : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    [Field L'] [NumberField L'] {g : ℕ} (m : AlpogeTopFormModel L K g)
    (𝔞 : Set L') (H : ℝ) : Prop :=
  ∃ I : FractionalIdeal (𝓞 L')⁰ L', I ≠ 0 ∧ (I : Set L') = 𝔞 ∧
    -(Real.log (FractionalIdeal.absNorm I) / (Module.finrank ℚ L' : ℝ) +
      (∑ s : L →+* ℂ, Real.log (m.archSqNorm s).toReal / 2) / (Module.finrank ℚ L : ℝ)) ≤ H

/-- Verbatim `Neron.Eventually` (`HeightConjecture.lean` line 177). -/
def AlpogeEventually (L K : Type) [Field L] [Field K] [Algebra L K]
    (P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K']
      [Algebra L' K'] [Algebra K K'], Prop) : Prop :=
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : L →+* L₁),
    ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K']
      [Algebra L' K'] [Algebra K K'] (b : L₁ →+* L'),
      AlpogeIsCompositum (b.comp a) (algebraMap L K) (algebraMap L' K') (algebraMap K K') →
        P L' K'

/-- Verbatim `Semiabelian.bounds` (`HeightConjecture.lean` line 236). -/
def alpogeAbelianBounds {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    (m : AlpogeTopFormModel L K g) : Set ℝ :=
  {H | AlpogeEventually L K fun L' K' _ _ _ _ _ =>
    AlpogeDegreeBelow m (alpogeSmoothMultipliers L' (𝓞 L') (m.formIn L' K')) H}

/-- Verbatim `Semiabelian.stableHeight` (`HeightConjecture.lean` line 239). -/
noncomputable def alpogeStableHeight {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] {g : ℕ} (m : AlpogeTopFormModel L K g) : ℝ :=
  sInf (alpogeAbelianBounds m)

/-! ## 2. Global product-formula differential-scale invariance -/

/-- Scaling `m.coeff` by `c ∈ L` (`c ≠ 0`) multiplies `m.archSqNorm s` by `(‖s c‖₊ : ENNReal)^2`. -/
theorem archSqNorm_scale {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (m : AlpogeTopFormModel L K g) {c : L} (hc : c ≠ 0) (s : L →+* ℂ) :
    (m.scale c hc).archSqNorm s = ((‖s c‖₊ : ENNReal) ^ 2) * m.archSqNorm s := by
  unfold AlpogeTopFormModel.archSqNorm
  have hpoint : ∀ z : Fin g → ℂ,
      (∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
        (‖φ.1 (m.scale c hc).coeff‖₊ : ENNReal) ^ 2) =
      ((‖s c‖₊ : ENNReal) ^ 2) *
        (∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
          (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2) := by
    intro z
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun φ => ?_
    change (‖φ.1 (algebraMap L m.ring c * m.coeff)‖₊ : ENNReal) ^ 2 = _
    have hφc : φ.1 (algebraMap L m.ring c) = s c :=
      RingHom.congr_fun φ.2.1 c
    rw [map_mul, hφc, nnnorm_mul, ENNReal.coe_mul, mul_pow]
  exact (lintegral_congr hpoint).trans
    (lintegral_const_mul' ((‖s c‖₊ : ENNReal) ^ 2) _ (ENNReal.pow_ne_top ENNReal.coe_ne_top))

/-- `AlpogeTopFormModel.Regular` is invariant under nonzero scalar rescaling `c ∈ Lˣ`. -/
theorem regular_scale_iff {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (m : AlpogeTopFormModel L K g) {c : L} (hc : c ≠ 0) :
    (m.scale c hc).Regular ↔ m.Regular := by
  constructor <;> intro h s
  · obtain ⟨hpos, hlt⟩ := h s
    rw [archSqNorm_scale] at hpos hlt
    have hsc_ne : s c ≠ 0 := (map_ne_zero s).mpr hc
    have hfac_pos : (0 : ENNReal) < (‖s c‖₊ : ENNReal) ^ 2 :=
      ENNReal.pow_pos (ENNReal.coe_pos.mpr (nnnorm_pos.mpr hsc_ne)) 2
    have hfac_lt : (‖s c‖₊ : ENNReal) ^ 2 < ⊤ :=
      lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    refine ⟨pos_iff_ne_zero.mpr fun h0 => ?_, lt_top_iff_ne_top.mpr fun htop => ?_⟩
    · rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
    · rw [htop, ENNReal.mul_top (ne_of_gt hfac_pos)] at hlt; exact lt_irrefl ⊤ hlt
  · obtain ⟨hpos, hlt⟩ := h s
    rw [archSqNorm_scale]
    have hsc_ne : s c ≠ 0 := (map_ne_zero s).mpr hc
    have hfac_pos : (0 : ENNReal) < (‖s c‖₊ : ENNReal) ^ 2 :=
      ENNReal.pow_pos (ENNReal.coe_pos.mpr (nnnorm_pos.mpr hsc_ne)) 2
    have hfac_ne_top : (‖s c‖₊ : ENNReal) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    exact ⟨ENNReal.mul_pos (ne_of_gt hfac_pos) (ne_of_gt hpos),
      ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hfac_ne_top) hlt⟩

/-- Archimedean embedding norm-product formula over a number field `L`:
for every `c ≠ 0` in `L`, `∑ s : L →+* ℂ, Real.log ‖s c‖ = Real.log |(Algebra.norm ℚ c : ℝ)|`. -/
theorem sum_embeddings_log_norm_eq_log_abs_norm {L : Type} [Field L] [NumberField L]
    {c : L} (hc : c ≠ 0) :
    (∑ s : L →+* ℂ, Real.log ‖s c‖) = Real.log |(Algebra.norm ℚ c : ℝ)| := by
  have hnorm_c_ne : Algebra.norm ℚ c ≠ 0 := Algebra.norm_ne_zero_iff.mpr hc
  have hprod_alg : (algebraMap ℚ ℂ) (Algebra.norm ℚ c) = ∏ σ : L →ₐ[ℚ] ℂ, σ c :=
    Algebra.norm_eq_prod_embeddings ℚ ℂ c
  have hnorm_eq : ‖(algebraMap ℚ ℂ) (Algebra.norm ℚ c)‖ = |(Algebra.norm ℚ c : ℝ)| := by
    change ‖((Algebra.norm ℚ c : ℚ) : ℂ)‖ = _
    rw [Complex.norm_ratCast]
  have hprod_norm : |(Algebra.norm ℚ c : ℝ)| = ∏ σ : L →ₐ[ℚ] ℂ, ‖σ c‖ := by
    rw [← hnorm_eq, hprod_alg, norm_prod]
  rw [hprod_norm, Real.log_prod (fun σ _ => norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr hc))]
  refine Fintype.sum_equiv (RingHom.equivRatAlgHom L ℂ) _ _ fun s => rfl

private theorem fractionalIdeal_mul_le_mul_left {L' : Type} [Field L'] [NumberField L']
    (A : FractionalIdeal (𝓞 L')⁰ L') {B C : FractionalIdeal (𝓞 L')⁰ L'} (h : B ≤ C) :
    A * B ≤ A * C := by
  rw [← FractionalIdeal.coe_le_coe, FractionalIdeal.coe_mul, FractionalIdeal.coe_mul]
  exact Submodule.mul_le.mpr fun a ha b hb =>
    Submodule.mul_mem_mul ha (FractionalIdeal.coe_le_coe.mpr h hb)

private theorem fractionalIdeal_mul_le_mul_right {L' : Type} [Field L'] [NumberField L']
    {A B : FractionalIdeal (𝓞 L')⁰ L'} (h : A ≤ B) (C : FractionalIdeal (𝓞 L')⁰ L') :
    A * C ≤ B * C := by
  rw [← FractionalIdeal.coe_le_coe, FractionalIdeal.coe_mul, FractionalIdeal.coe_mul]
  exact Submodule.mul_le.mpr fun a ha b hb =>
    Submodule.mul_mem_mul (FractionalIdeal.coe_le_coe.mpr h ha) hb

private theorem mem_spanSingleton_inv_mul_iff {L' : Type} [Field L'] [NumberField L']
    {a : L'} (ha : a ≠ 0) (I : FractionalIdeal (𝓞 L')⁰ L') (x : L') :
    x ∈ ((FractionalIdeal.spanSingleton (𝓞 L')⁰ a⁻¹ * I :
      FractionalIdeal (𝓞 L')⁰ L') : Set L') ↔ x * a ∈ (I : Set L') := by
  change x ∈ FractionalIdeal.spanSingleton (𝓞 L')⁰ a⁻¹ * I ↔ x * a ∈ I
  rw [← FractionalIdeal.spanSingleton_le_iff_mem, ← FractionalIdeal.spanSingleton_le_iff_mem]
  constructor
  · intro hle
    have hmul := fractionalIdeal_mul_le_mul_left
      (FractionalIdeal.spanSingleton (𝓞 L')⁰ a) hle
    rw [← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul,
      mul_comm a x] at hmul
    exact hmul
  · intro hle
    have hmul := fractionalIdeal_mul_le_mul_left
      (FractionalIdeal.spanSingleton (𝓞 L')⁰ a⁻¹) hle
    rw [← map_mul, mul_comm x a, ← mul_assoc, inv_mul_cancel₀ ha, one_mul] at hmul
    exact hmul

/-- **Exact Global Product-Formula Cancellation in `AlpogeDegreeBelow`**:
for any number field extension `σ : L →+* L'`, any `m : AlpogeTopFormModel L K g` satisfying
`m.Regular`, any `c ≠ 0` in `L`, and any subsets `𝔞 𝔞_c : Set L'` related by
`∀ x, x ∈ 𝔞_c ↔ x * σ c ∈ 𝔞`, `AlpogeDegreeBelow (m.scale c hc) 𝔞_c H` is unconditionally
equivalent to `AlpogeDegreeBelow m 𝔞 H`. -/
theorem degreeBelow_scale_iff {L K L' : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ}
    (m : AlpogeTopFormModel L K g) (hreg : m.Regular)
    (σ : L →+* L') {c : L} (hc : c ≠ 0)
    {𝔞 𝔞_c : Set L'} (hset : ∀ x : L', x ∈ 𝔞_c ↔ x * σ c ∈ 𝔞) (H : ℝ) :
    AlpogeDegreeBelow (m.scale c hc) 𝔞_c H ↔ AlpogeDegreeBelow m 𝔞 H := by
  let _ : Algebra L L' := σ.toAlgebra
  have : IsScalarTower ℚ L L' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : FiniteDimensional L L' := FiniteDimensional.right ℚ L L'
  have hσc_ne : (algebraMap L L' c) ≠ 0 := (map_ne_zero (algebraMap L L')).mpr hc
  have hnorm_c_ne : Algebra.norm ℚ c ≠ 0 := Algebra.norm_ne_zero_iff.mpr hc
  have hnorm_c_pos : (0 : ℝ) < |(Algebra.norm ℚ c : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr hnorm_c_ne)
  have hfinL_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hfinL'_pos : (0 : ℝ) < (Module.finrank ℚ L' : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hfinLL'_pos : (0 : ℝ) < (Module.finrank L L' : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hfin_mul : (Module.finrank ℚ L : ℝ) * (Module.finrank L L' : ℝ) =
      (Module.finrank ℚ L' : ℝ) := by
    exact_mod_cast Module.finrank_mul_finrank ℚ L L'
  have hnorm_tower :
      ((|(Algebra.norm ℚ ((algebraMap L L' c)⁻¹))| : ℚ) : ℝ) =
        |(Algebra.norm ℚ c : ℝ)|⁻¹ ^ (Module.finrank L L') := by
    have hnorm_inv :
        Algebra.norm ℚ ((algebraMap L L' c)⁻¹) = (Algebra.norm ℚ (algebraMap L L' c))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ hσc_ne, map_one])
    rw [hnorm_inv, ← Algebra.norm_norm (S := L), Algebra.norm_algebraMap, map_pow,
      abs_inv, abs_pow, Rat.cast_inv, Rat.cast_pow, Rat.cast_abs, inv_pow]
  have harch_shift :
      (∑ s : L →+* ℂ, Real.log ((m.scale c hc).archSqNorm s).toReal / 2) /
          (Module.finrank ℚ L : ℝ) =
        (∑ s : L →+* ℂ, Real.log (m.archSqNorm s).toReal / 2) /
          (Module.finrank ℚ L : ℝ) +
        Real.log |(Algebra.norm ℚ c : ℝ)| / (Module.finrank ℚ L : ℝ) := by
    rw [← add_div, ← sum_embeddings_log_norm_eq_log_abs_norm hc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨hm_pos, hm_lt⟩ := hreg s
    have hsc_ne : s c ≠ 0 := (map_ne_zero s).mpr hc
    have hsc_pos : 0 < ‖s c‖ := norm_pos_iff.mpr hsc_ne
    have hm_toReal_pos : 0 < (m.archSqNorm s).toReal :=
      ENNReal.toReal_pos (ne_of_gt hm_pos) (ne_of_lt hm_lt)
    rw [archSqNorm_scale, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
      coe_nnnorm, Real.log_mul (ne_of_gt (sq_pos_of_pos hsc_pos)) (ne_of_gt hm_toReal_pos),
      Real.log_pow]
    ring
  have hideal_shift : ∀ (I : FractionalIdeal (𝓞 L')⁰ L'), I ≠ 0 →
      Real.log (FractionalIdeal.absNorm
          (FractionalIdeal.spanSingleton (𝓞 L')⁰ ((algebraMap L L' c)⁻¹) * I)) /
        (Module.finrank ℚ L' : ℝ) =
      Real.log (FractionalIdeal.absNorm I) / (Module.finrank ℚ L' : ℝ) -
        Real.log |(Algebra.norm ℚ c : ℝ)| / (Module.finrank ℚ L : ℝ) := by
    intro I hI
    have hI_norm_ne : FractionalIdeal.absNorm I ≠ 0 :=
      mt FractionalIdeal.absNorm_eq_zero_iff.mp hI
    have hI_norm_pos : (0 : ℝ) < (FractionalIdeal.absNorm I : ℝ) :=
      Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm hI_norm_ne))
    rw [map_mul, FractionalIdeal.absNorm_span_singleton, Rat.cast_mul, hnorm_tower,
      Real.log_mul (ne_of_gt (pow_pos (inv_pos.mpr hnorm_c_pos) _)) (ne_of_gt hI_norm_pos),
      Real.log_pow, Real.log_inv, add_div, ← hfin_mul]
    field_simp [ne_of_gt hfinL_pos, ne_of_gt hfinLL'_pos]
    ring
  constructor
  · rintro ⟨I_c, hIc_ne, hIc_set, hIc_le⟩
    let I : FractionalIdeal (𝓞 L')⁰ L' :=
      FractionalIdeal.spanSingleton (𝓞 L')⁰ (algebraMap L L' c) * I_c
    have hspan_ne : FractionalIdeal.spanSingleton (𝓞 L')⁰ (algebraMap L L' c) ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.mpr hσc_ne
    have hI_ne : I ≠ 0 := mul_ne_zero hspan_ne hIc_ne
    have hIc_recover :
        I_c = FractionalIdeal.spanSingleton (𝓞 L')⁰ ((algebraMap L L' c)⁻¹) * I := by
      dsimp [I]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hσc_ne, map_one, one_mul]
    have hI_set : (I : Set L') = 𝔞 := by
      ext y
      have hσc_ne' : σ c ≠ 0 := hσc_ne
      have h1 := mem_spanSingleton_inv_mul_iff hσc_ne I (y * (algebraMap L L' c)⁻¹)
      rw [← hIc_recover, hIc_set, hset] at h1
      change y * (σ c)⁻¹ * σ c ∈ 𝔞 ↔ y * (σ c)⁻¹ * σ c ∈ (I : Set L') at h1
      rw [inv_mul_cancel_right₀ hσc_ne' y] at h1
      exact h1.symm
    refine ⟨I, hI_ne, hI_set, ?_⟩
    rw [hIc_recover, hideal_shift I hI_ne, harch_shift] at hIc_le
    linarith
  · rintro ⟨I, hI_ne, hI_set, hI_le⟩
    let I_c : FractionalIdeal (𝓞 L')⁰ L' :=
      FractionalIdeal.spanSingleton (𝓞 L')⁰ ((algebraMap L L' c)⁻¹) * I
    have hspan_ne : FractionalIdeal.spanSingleton (𝓞 L')⁰ ((algebraMap L L' c)⁻¹) ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.mpr (inv_ne_zero hσc_ne)
    have hIc_ne : I_c ≠ 0 := mul_ne_zero hspan_ne hI_ne
    have hIc_set : (I_c : Set L') = 𝔞_c := by
      ext x
      rw [hset, ← hI_set]
      exact mem_spanSingleton_inv_mul_iff hσc_ne I x
    refine ⟨I_c, hIc_ne, hIc_set, ?_⟩
    dsimp [I_c]
    rw [hideal_shift I hI_ne, harch_shift]
    linarith

/-- Whenever `(algebraMap K K').comp (algebraMap L K) = (algebraMap L' K').comp σ`, scaling `m` by
`c ∈ L` (`c ≠ 0`) shifts `alpogeSmoothMultipliers` by `(σ c)⁻¹`. -/
theorem mem_smoothMultipliers_scale_iff {L K L' K' : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K']
    {g : ℕ} (m : AlpogeTopFormModel L K g) (σ : L →+* L')
    (hcomm : (algebraMap K K').comp (algebraMap L K) = (algebraMap L' K').comp σ)
    {c : L} (hc : c ≠ 0) (x : L') :
    x ∈ alpogeSmoothMultipliers L' (𝓞 L') ((m.scale c hc).formIn L' K') ↔
      x * σ c ∈ alpogeSmoothMultipliers L' (𝓞 L') (m.formIn L' K') := by
  have hform : (m.scale c hc).formIn L' K' =
      algebraMap L' K' (σ c) • m.formIn L' K' := by
    unfold AlpogeTopFormModel.formIn AlpogeTopFormModel.scale
    dsimp
    rw [map_mul,
      show (algebraMap K K') ((algebraMap L K) c) = (algebraMap L' K') (σ c) from
        RingHom.congr_fun hcomm c,
      mul_smul]
  rw [hform]
  dsimp [alpogeSmoothMultipliers]
  simp only [smul_smul, ← map_mul]

/-- **Differential-Scale Invariance of `alpogeAbelianBounds`**:
for every regular `m : AlpogeTopFormModel L K g` and every `c ≠ 0` in `L`,
`alpogeAbelianBounds (m.scale c hc) = alpogeAbelianBounds m`. -/
theorem alpogeAbelianBounds_scale_eq {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] {g : ℕ}
    (m : AlpogeTopFormModel L K g) (hreg : m.Regular) {c : L} (hc : c ≠ 0) :
    alpogeAbelianBounds (m.scale c hc) = alpogeAbelianBounds m := by
  ext H
  dsimp [alpogeAbelianBounds, AlpogeEventually]
  refine ⟨fun ⟨L₁, hFL₁, hNFL₁, a, hall⟩ => ⟨L₁, hFL₁, hNFL₁, a, ?_⟩,
    fun ⟨L₁, hFL₁, hNFL₁, a, hall⟩ => ⟨L₁, hFL₁, hNFL₁, a, ?_⟩⟩
  · intro L' K' _ _ _ _ _ b hcomp
    have hiff := degreeBelow_scale_iff m hreg (b.comp a) hc
      (mem_smoothMultipliers_scale_iff m (b.comp a) hcomp.1 hc) H
    exact hiff.mp (hall L' K' b hcomp)
  · intro L' K' _ _ _ _ _ b hcomp
    have hiff := degreeBelow_scale_iff m hreg (b.comp a) hc
      (mem_smoothMultipliers_scale_iff m (b.comp a) hcomp.1 hc) H
    exact hiff.mpr (hall L' K' b hcomp)

/-- **Differential-Scale Invariance of `alpogeStableHeight`**:
for every regular `m : AlpogeTopFormModel L K g` and every `c ≠ 0` in `L`,
`alpogeStableHeight (m.scale c hc) = alpogeStableHeight m`. -/
theorem alpogeStableHeight_scale_eq {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] {g : ℕ}
    (m : AlpogeTopFormModel L K g) (hreg : m.Regular) {c : L} (hc : c ≠ 0) :
    alpogeStableHeight (m.scale c hc) = alpogeStableHeight m := by
  unfold alpogeStableHeight
  rw [alpogeAbelianBounds_scale_eq m hreg hc]

/-! ## 3. Fractional-ideal monotonicity of `DegreeBelow` and `IsCompositum` tower transitivity -/

/-- Reverse-inclusion monotonicity of `FractionalIdeal.absNorm`:
if `I₁ ≤ I₂` (`I₁ ⊆ I₂`) and `I₁ ≠ 0` in a number field `L'`, then
`FractionalIdeal.absNorm I₂ ≤ FractionalIdeal.absNorm I₁`. -/
theorem fractionalIdeal_absNorm_anti_of_le {L' : Type} [Field L'] [NumberField L']
    {I₁ I₂ : FractionalIdeal (𝓞 L')⁰ L'} (hI₁ : I₁ ≠ 0) (hle : I₁ ≤ I₂) :
    FractionalIdeal.absNorm I₂ ≤ FractionalIdeal.absNorm I₁ := by
  have hI₂ : I₂ ≠ 0 := by
    rintro rfl
    exact hI₁ (FractionalIdeal.le_zero_iff.mp hle)
  have hquot_le1 : I₁ * I₂⁻¹ ≤ 1 := by
    calc I₁ * I₂⁻¹ ≤ I₂ * I₂⁻¹ := fractionalIdeal_mul_le_mul_right hle I₂⁻¹
      _ = 1 := mul_inv_cancel₀ hI₂
  obtain ⟨J₀, hJ₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hquot_le1
  have hI₁_eq : I₁ = (J₀ : FractionalIdeal (𝓞 L')⁰ L') * I₂ := by
    calc I₁ = (I₁ * I₂⁻¹) * I₂ := by rw [mul_assoc, inv_mul_cancel₀ hI₂, mul_one]
      _ = (J₀ : FractionalIdeal (𝓞 L')⁰ L') * I₂ := by rw [← hJ₀]
  have hJ₀_ne_bot : J₀ ≠ ⊥ := by
    intro hbot
    apply hI₁
    rw [hI₁_eq, hbot, FractionalIdeal.coeIdeal_bot, zero_mul]
  have hJ₀_norm_ge1 : (1 : ℚ) ≤ (Ideal.absNorm J₀ : ℚ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hJ₀_ne_bot)
  rw [hI₁_eq, map_mul, FractionalIdeal.coeIdeal_absNorm]
  exact le_mul_of_one_le_left (FractionalIdeal.absNorm_nonneg I₂) hJ₀_norm_ge1

/-- If `I₁ ≤ I₂` with `I₁ ≠ 0`, then `AlpogeDegreeBelow m (I₂ : Set L') H` unconditionally implies
`AlpogeDegreeBelow m (I₁ : Set L') H`. -/
theorem alpogeDegreeBelow_of_le_fractionalIdeal {L K L' : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ}
    (m : AlpogeTopFormModel L K g)
    {I₁ I₂ : FractionalIdeal (𝓞 L')⁰ L'} (hI₁ : I₁ ≠ 0) (hle : I₁ ≤ I₂)
    {H : ℝ} (hdeg : AlpogeDegreeBelow m (I₂ : Set L') H) :
    AlpogeDegreeBelow m (I₁ : Set L') H := by
  rcases hdeg with ⟨I₂', hI₂'_ne, hI₂'_set, hbound⟩
  have hI₂_eq : I₂' = I₂ := by
    ext x
    exact Set.ext_iff.mp hI₂'_set x
  subst hI₂_eq
  refine ⟨I₁, hI₁, rfl, ?_⟩
  have hnorm_le : (FractionalIdeal.absNorm I₂' : ℝ) ≤ (FractionalIdeal.absNorm I₁ : ℝ) := by
    exact_mod_cast fractionalIdeal_absNorm_anti_of_le hI₁ hle
  have hnorm2_pos : (0 : ℝ) < (FractionalIdeal.absNorm I₂' : ℝ) :=
    Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I₂')
      (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp hI₂'_ne)))
  have hlog_le : Real.log (FractionalIdeal.absNorm I₂' : ℝ) ≤
      Real.log (FractionalIdeal.absNorm I₁ : ℝ) :=
    Real.log_le_log hnorm2_pos hnorm_le
  have hdiv_le :
      Real.log (FractionalIdeal.absNorm I₂' : ℝ) / (Module.finrank ℚ L' : ℝ) ≤
        Real.log (FractionalIdeal.absNorm I₁ : ℝ) / (Module.finrank ℚ L' : ℝ) :=
    div_le_div_of_nonneg_right hlog_le (Nat.cast_nonneg _)
  linarith

/-- Identity base-change satisfaction of `AlpogeIsCompositum`. -/
theorem alpogeIsCompositum_id_base {K E : Type} [Field K] [Field E] (b : K →+* E) :
    AlpogeIsCompositum (RingHom.id K) b b (RingHom.id E) := by
  refine ⟨rfl, ?_, ?_⟩
  · let _ := b.toAlgebra
    intro n x hlin
    exact hlin
  · rw [eq_top_iff]
    intro x _
    exact Subfield.subset_closure (Or.inr ⟨x, rfl⟩)

/-- **Tower Transitivity of `AlpogeIsCompositum`**:
composing two linearly disjoint compositum squares `(K → L₁, E → E₁)` and `(L₁ → L₂, E₁ → E₂)`
produces a valid compositum square `(K → L₂, E → E₂)`. -/
theorem alpogeIsCompositum_tower_base {K L₁ L₂ E E₁ E₂ : Type}
    [Field K] [Field L₁] [Field L₂] [Field E] [Field E₁] [Field E₂]
    {a₁ : K →+* L₁} {a₂ : L₁ →+* L₂} {b : K →+* E}
    {c₁ : L₁ →+* E₁} {c₂ : L₂ →+* E₂} {φ₁ : E →+* E₁} {φ₂ : E₁ →+* E₂}
    (h₁ : AlpogeIsCompositum a₁ b c₁ φ₁) (h₂ : AlpogeIsCompositum a₂ c₁ c₂ φ₂) :
    AlpogeIsCompositum (a₂.comp a₁) b c₂ (φ₂.comp φ₁) := by
  rcases h₁ with ⟨hcomm₁, hlin₁, hcl₁⟩
  rcases h₂ with ⟨hcomm₂, hlin₂, hcl₂⟩
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [RingHom.comp_apply]
    have hx₁ := RingHom.congr_fun hcomm₁ x
    have hx₂ := RingHom.congr_fun hcomm₂ (a₁ x)
    simp only [RingHom.comp_apply] at hx₁ hx₂
    rw [hx₁, hx₂]
  · let _ := b.toAlgebra
    let _ := c₁.toAlgebra
    let _ := c₂.toAlgebra
    intro n x hlin
    exact hlin₂ n (φ₁ ∘ x) (hlin₁ n x hlin)
  · rw [eq_top_iff, ← hcl₂, Subfield.closure_le]
    rintro y (⟨z, rfl⟩ | ⟨w, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
    · have hw_top : w ∈ (⊤ : Subfield E₁) := trivial
      rw [← hcl₁] at hw_top
      have hle : Subfield.closure (Set.range c₁ ∪ Set.range φ₁) ≤
          (Subfield.closure (Set.range c₂ ∪ Set.range (φ₂.comp φ₁))).comap φ₂ := by
        rw [Subfield.closure_le]
        rintro u (⟨l₁, rfl⟩ | ⟨e, rfl⟩)
        · change φ₂ (c₁ l₁) ∈ Subfield.closure _
          have hc := RingHom.congr_fun hcomm₂ l₁
          simp only [RingHom.comp_apply] at hc
          rw [hc]
          exact Subfield.subset_closure (Or.inl ⟨a₂ l₁, rfl⟩)
        · change φ₂ (φ₁ e) ∈ Subfield.closure _
          exact Subfield.subset_closure (Or.inr ⟨e, rfl⟩)
      exact hle hw_top

/-! ## 4. Conductor non-negativity, sub-`g / 2` slope obstruction, and unbounded conductor -/

/-- Logarithmic bad-reduction and discriminant conductor from `HeightConjecture.lean`
(lines 192 and 255). -/
noncomputable def alpogeAbelianConductor (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : ℝ :=
  ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal)) + Real.log |(NumberField.discr K : ℝ)|) /
    (Module.finrank ℚ K : ℝ)

/-- `alpogeAbelianConductor K S` is unconditionally non-negative for every number field `K` and
every finite set of primes `S`. -/
theorem alpogeAbelianConductor_nonneg (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    0 ≤ alpogeAbelianConductor K S := by
  unfold alpogeAbelianConductor
  refine div_nonneg (add_nonneg ?_ ?_) (Nat.cast_nonneg _)
  · refine Finset.sum_nonneg fun w _ => Real.log_nonneg ?_
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot)
  · refine Real.log_nonneg ?_
    have hne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
    have hge1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs hne
    exact_mod_cast hge1

/-- **Sub-`g / 2` Slope Obstruction (`SlopeSharp` Refutes Every Slope `β < g / 2`)**:
for any family `𝒱` of `g`-dimensional varieties (`g ≥ 1`) over a number field `K` satisfying the
`HeightConjecture.SlopeSharp` lower-envelope condition (`∀ a < g / 2, ∀ C, ∃ v S, ...`), **no**
slope `β < (g : ℝ) / 2` and **no** additive constant `C_bound : ℝ` can bound `h v ≤ β * cond + C_bound`. -/
theorem not_subhalf_slope_bound_of_slopeSharp
    (K : Type) [Field K] [NumberField K] {𝒱 : Type*}
    (GoodAt : 𝒱 → HeightOneSpectrum (𝓞 K) → Prop) (h : 𝒱 → ℝ)
    {g : ℕ} (hg : 0 < g)
    (hsharp : ∀ (a C : ℝ), a < (g : ℝ) / 2 →
      ∃ (v : 𝒱) (S : Finset (HeightOneSpectrum (𝓞 K))),
        (∀ w ∉ S, GoodAt v w) ∧ a * alpogeAbelianConductor K S + C < h v)
    {β : ℝ} (hβ : β < (g : ℝ) / 2) (C_bound : ℝ) :
    ¬ (∀ (v : 𝒱) (S : Finset (HeightOneSpectrum (𝓞 K))),
        (∀ w ∉ S, GoodAt v w) → h v ≤ β * alpogeAbelianConductor K S + C_bound) := by
  intro hupper
  let _ := hg
  let a : ℝ := (β + (g : ℝ) / 2) / 2
  have ha_lt : a < (g : ℝ) / 2 := by dsimp [a]; linarith
  have hβ_le_a : β ≤ a := by dsimp [a]; linarith
  obtain ⟨v, S, hgood, hgt⟩ := hsharp a (C_bound + 1) ha_lt
  have hle := hupper v S hgood
  have hcond_nn := alpogeAbelianConductor_nonneg K S
  have hmul_le : β * alpogeAbelianConductor K S ≤ a * alpogeAbelianConductor K S :=
    mul_le_mul_of_nonneg_right hβ_le_a hcond_nn
  linarith

/-- **Unbounded Minimal Bad-Reduction Conductor Deduction**:
combining the `n = 0` upper slope bound `h v ≤ (g / 2 + 1) * cond + C₀` (`StableHeightWith`) with
`SlopeSharp` at dimension `g ≥ 1` exhibits, for **every** real threshold `M : ℝ`, a variety
`v : 𝒱` admitting a finite exceptional set `S` (`∀ w ∉ S, GoodAt v w`) such that
`M < alpogeAbelianConductor K T` for **every** finite place set `T` outside which `v` has good
reduction (`∀ w ∉ T, GoodAt v w`). -/
theorem upperSlope_and_slopeSharp_force_unbounded_conductor
    (K : Type) [Field K] [NumberField K] {𝒱 : Type*}
    (GoodAt : 𝒱 → HeightOneSpectrum (𝓞 K) → Prop) (h : 𝒱 → ℝ)
    {g : ℕ} (hg : 0 < g) {C₀ : ℝ}
    (hupper : ∀ (v : 𝒱) (S : Finset (HeightOneSpectrum (𝓞 K))),
      (∀ w ∉ S, GoodAt v w) → h v ≤ ((g : ℝ) / 2 + 1) * alpogeAbelianConductor K S + C₀)
    (hsharp : ∀ (a C : ℝ), a < (g : ℝ) / 2 →
      ∃ (v : 𝒱) (S : Finset (HeightOneSpectrum (𝓞 K))),
        (∀ w ∉ S, GoodAt v w) ∧ a * alpogeAbelianConductor K S + C < h v)
    (M : ℝ) :
    ∃ (v : 𝒱), (∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, GoodAt v w) ∧
      ∀ (T : Finset (HeightOneSpectrum (𝓞 K))),
        (∀ w ∉ T, GoodAt v w) → M < alpogeAbelianConductor K T := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have ha_lt : (0 : ℝ) < (g : ℝ) / 2 := by linarith
  let slopeGap : ℝ := (g : ℝ) / 2 + 1
  have hgap_pos : 0 < slopeGap := by dsimp [slopeGap]; linarith
  obtain ⟨v, S, hgood, hgt⟩ := hsharp 0 (C₀ + slopeGap * max M 0) ha_lt
  rw [zero_mul, zero_add] at hgt
  refine ⟨v, ⟨S, hgood⟩, fun T hT => ?_⟩
  have hle := hupper v T hT
  have hlt_mul : slopeGap * max M 0 < slopeGap * alpogeAbelianConductor K T := by
    dsimp [slopeGap] at *; linarith
  have hmax_lt : max M 0 < alpogeAbelianConductor K T :=
    lt_of_mul_lt_mul_left hlt_mul (le_of_lt hgap_pos)
  exact lt_of_le_of_lt (le_max_left M 0) hmax_lt

end TruthMines.HeightConjectureAndShafarevichVarieties
