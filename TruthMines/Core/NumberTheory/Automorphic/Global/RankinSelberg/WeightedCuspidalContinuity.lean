/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.WeightedCuspidalAction

/-! # Strong continuity of weighted cuspidal translations -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open scoped Classical ENNReal BoundedContinuousFunction
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
local notation "G₁" => normOneGL (n+1) K
local notation "H" => multiplicativeQuotientHeight
local notation "p₁" => normOneProjection (Nat.succ_pos n)
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
local notation "B" => boundedConstituent χ μ S
variable (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
local notation "ρ" => boundedConstituentAction χ μ (Nat.succ_pos n) S hS

theorem continuous_weightedTranslateBound (k : ℕ) :
    Continuous (weightedTranslateBound (K:=K) (n:=n) k) := by
  exact (continuous_multiplicativeGLHeight.comp
    (continuous_subtype_val.comp (continuous_normOneProjection (Nat.succ_pos n)).inv)).pow _

private def translationBase (a : G) : ℝ := multiplicativeGLHeight (p₁ a)⁻¹.val
local notation "L" => lp (fun _ : G₁=>ℂ) ∞

private theorem continuous_c : Continuous (fun a : G=>translationBase a) :=
  continuous_multiplicativeGLHeight.comp
    (continuous_subtype_val.comp (continuous_normOneProjection (Nat.succ_pos n)).inv)

private theorem one_le_c (a : G) : 1≤translationBase a := one_le_multiplicativeGLHeight _

set_option maxHeartbeats 350000 in
private theorem norm_weightedTranslateFamily_high_le (k : ℕ) (x : weightedCuspGraph μ χ S k)
    {ε C R : ℝ} (hε : 0<ε) (hC : 1≤C)
    (hR : ∀ g : G₁,R<H g.val→‖x.val.2 g‖≤ε/(3*C^k))
    (a : G) (ha : translationBase a≤C) (g : G₁) (hg : max 1 R*C<H g.val) :
    ‖weightedTranslateFamily μ χ S hS k a x g‖≤ε/3 := by
  have hCk : 0<C^k := pow_pos (zero_lt_one.trans_le hC) k
  have hgr : R<H (g*p₁ a).val := by
    have h₀ : R*translationBase a≤max 1 R*translationBase a :=
      mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans (one_le_c _))
    have h₁ : max 1 R*translationBase a≤max 1 R*C :=
      mul_le_mul_of_nonneg_left ha (zero_le_one.trans (le_max_left ..))
    have h₂ : H g.val≤H (g*p₁ a).val*translationBase a := quotientHeight_le_translated a g
    exact lt_of_mul_lt_mul_right ((h₀.trans h₁).trans_lt (hg.trans_le h₂))
      (zero_le_one.trans (one_le_c a))
  change ‖weightedCuspEval μ χ S k (ρ a x.val.1) g‖≤_
  refine (norm_weightedCuspEval_translate_le μ χ S hS k a x.val.1 g).trans ?_
  rw [←(weightedCuspGraph_coordinates μ χ S k x).2]
  have hp : weightedTranslateBound k a≤C^k := pow_le_pow_left₀
    (zero_le_one.trans (one_le_c a)) ha _
  calc
    _ ≤ C^k * (ε/(3*C^k)) := mul_le_mul hp (hR _ hgr) (norm_nonneg _) hCk.le
    _ = _ := by field_simp

private theorem norm_weightedCuspEval_sub_le (k : ℕ) (u v : B) {A : ℝ}
    (g : G₁) (hg : H g.val≤A) :
    ‖weightedCuspEval μ χ S k u g-weightedCuspEval μ χ S k v g‖ ≤
      A^k*‖u-v‖ := by
  have he : weightedCuspEval μ χ S k u g-weightedCuspEval μ χ S k v g =
      weightedCuspEval μ χ S k (u-v) g := by
    change ((H g.val)^k:ℝ) • u.val.val g.val - ((H g.val)^k:ℝ) • v.val.val g.val =
      ((H g.val)^k:ℝ) • (u.val.val g.val-v.val.val g.val)
    exact (smul_sub _ _ _).symm
  rw [he,norm_weightedCuspEval]
  have hnorm : ‖(u-v).val.val g.val‖≤‖u-v‖ := (u-v).val.val.norm_coe_le_norm _
  exact mul_le_mul (pow_le_pow_left₀
    (zero_le_one.trans (one_le_multiplicativeQuotientHeight _)) hg _) hnorm
    (norm_nonneg _) (pow_nonneg (zero_le_one.trans
      ((one_le_multiplicativeQuotientHeight _).trans hg)) _)

private theorem norm_weightedTranslateFamily_low_sub_le (k : ℕ)
    (x : weightedCuspGraph μ χ S k) (a b : G) {A : ℝ}
    (g : G₁) (hg : H g.val≤A) :
    ‖weightedTranslateFamily μ χ S hS k a x g-
      weightedTranslateFamily μ χ S hS k b x g‖ ≤
        A^k*‖ρ a x.val.1-ρ b x.val.1‖ :=
  norm_weightedCuspEval_sub_le μ χ S k (ρ a x.val.1) (ρ b x.val.1) g hg

set_option maxHeartbeats 450000 in
private theorem continuous_weightedTranslateFamily (k : ℕ) (x : weightedCuspGraph μ χ S k) :
    Continuous (fun a : G=>weightedTranslateFamily μ χ S hS k a x) := by
  apply continuous_iff_continuousAt.mpr
  intro a₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C : ℝ := translationBase a₀+1
  have hC : 1≤C := by dsimp only [C]; linarith [one_le_c a₀]
  have hCk : 0<C^k := pow_pos (zero_lt_one.trans_le hC) k
  have hC₀ : translationBase a₀≤C := by dsimp only [C]; linarith
  have hCev : ∀ᶠ a in 𝓝 a₀,translationBase a≤C := by
    have hlt : translationBase a₀<C := by dsimp only [C]; linarith
    exact ((continuous_c (K:=K) (n:=n)).continuousAt.eventually (eventually_lt_nhds hlt)).mono fun _ h=>h.le
  obtain ⟨R,hR⟩ := (weightedCuspGraph_coordinates μ χ S k x).1
    (ε/(3*C^k)) (div_pos hε (by positivity))
  let A := max 1 R*C
  have hA : 1≤A := one_le_mul_of_one_le_of_one_le (le_max_left ..) hC
  have hAk : 0<A^k := pow_pos (zero_lt_one.trans_le hA) _
  have hcB := boundedConstituentAction_strongContinuous χ μ (Nat.succ_pos n) S hS x.val.1
  have hB : ∀ᶠ a in 𝓝 a₀, ‖ρ a x.val.1-ρ a₀ x.val.1‖<ε/(2*A^k) := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hcB.continuousAt _
      (div_pos hε (by positivity))
  filter_upwards [hCev,hB] with a ha hd
  rw [dist_eq_norm]
  have hL : ‖weightedTranslateFamily μ χ S hS k a x-
        weightedTranslateFamily μ χ S hS k a₀ x‖≤2*ε/3 := by
    apply lp.norm_le_of_forall_le (by positivity)
    intro g
    change ‖weightedTranslateFamily μ χ S hS k a x g-
      weightedTranslateFamily μ χ S hS k a₀ x g‖≤_
    by_cases hg : H g.val≤A
    · calc
        _ ≤ A^k*‖ρ a x.val.1-ρ a₀ x.val.1‖ :=
          norm_weightedTranslateFamily_low_sub_le μ χ S hS k x a a₀ g hg
        _ ≤ A^k*(ε/(2*A^k)) := mul_le_mul_of_nonneg_left hd.le hAk.le
        _ = ε/2 := by field_simp
        _ ≤ _ := by linarith
    · have ht₁ := norm_weightedTranslateFamily_high_le μ χ S hS k x hε hC hR a ha g (lt_of_not_ge hg)
      have ht₂ := norm_weightedTranslateFamily_high_le μ χ S hS k x hε hC hR a₀ hC₀ g (lt_of_not_ge hg)
      exact (norm_sub_le _ _).trans (by linarith)
  exact hL.trans_lt (by linarith)

/-- Strong continuity follows from vanishing weighted tails and actual
bounded-constituent continuity; the rational infimum height itself need
not be continuous. -/
theorem weightedCuspAction_strongContinuous (k : ℕ) (x : weightedCuspGraph μ χ S k) :
    Continuous (fun a : G=>weightedCuspAction μ χ S hS k a x) := by
  exact ((boundedConstituentAction_strongContinuous χ μ (Nat.succ_pos n) S hS x.val.1).prodMk
    (continuous_weightedTranslateFamily μ χ S hS k x)).subtype_mk _

end TruthMines.Core.NumberTheory.Automorphic.Global
end
