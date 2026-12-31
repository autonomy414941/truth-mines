/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.ResolventCommutation
public import TruthMines.Core.Analysis.HolderSpaces.Inclusion

/-! # The all-order Euclidean Schauder estimate

The endpoint estimate at order two and commutation with the actual
Fréchet derivative imply the gain of two derivatives at every finite
order in the whole-space bounded Hölder norm.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set
open scoped NNReal Topology ContDiff

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A common constant for the zeroth, first, second and highest Hölder
derivative estimates. -/
def schauderBound (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (lam : ℝ) (α : ℝ≥0) : ℝ :=
  lam⁻¹ + 2 * heatMoment E 1 α * timeMoment lam (((α:ℝ)-1)/2) +
    2 * heatMoment E 2 α * timeMoment lam (((α:ℝ)-2)/2) +
    2 * schauderHolderFactor E α

theorem schauderBound_terms {lam : ℝ} (hlam : 0 < lam)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 ≤ schauderBound E lam α ∧ lam⁻¹ ≤ schauderBound E lam α ∧
    2 * heatMoment E 1 α * timeMoment lam (((α:ℝ)-1)/2) ≤ schauderBound E lam α ∧
    2 * heatMoment E 2 α * timeMoment lam (((α:ℝ)-2)/2) ≤ schauderBound E lam α ∧
    2 * schauderHolderFactor E α ≤ schauderBound E lam α := by
  have h₁ := heatMoment_nonneg (E := E) 1 α
  have h₂ := heatMoment_nonneg (E := E) 2 α
  have ht₁ := timeMoment_nonneg lam (((α:ℝ)-1)/2)
  have ht₂ := timeMoment_nonneg lam (((α:ℝ)-2)/2)
  have h₃ := schauderHolderFactor_nonneg (E := E) hα₀ hα₁
  have hI : 0 ≤ lam⁻¹ := by positivity
  have hA : 0 ≤ 2 * heatMoment E 1 α * timeMoment lam (((α:ℝ)-1)/2) := by positivity
  have hB : 0 ≤ 2 * heatMoment E 2 α * timeMoment lam (((α:ℝ)-2)/2) := by positivity
  have hC : 0 ≤ 2 * schauderHolderFactor E α := by positivity
  unfold schauderBound
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

def schauderNNBound (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {lam : ℝ} (hlam : 0 < lam) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) : ℝ≥0 :=
  ⟨schauderBound E lam α, (schauderBound_terms (E := E) hlam hα₀ hα₁).1⟩

private theorem norm_resolvent_fun_le {lam : ℝ} (hlam : 0 < lam)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) {m : ℕ}
    (U : BoundedHolder E F m α) (x : E) :
    ‖heatResolvent lam (U : E → F) x‖ ≤ schauderBound E lam α * ‖U‖ := by
  have hH := U.holderWith_coe hα₁.le
  have h0 := norm_resolventJet_zero_le hlam U.contDiff.continuous
    (norm_nonneg U) U.norm_apply_le x
  rw [← (continuousMultilinearCurryFin0 ℝ E F).norm_map,
    heatResolvent_eq_jet_zero hlam U.contDiff.continuous (norm_nonneg U)
      U.norm_apply_le hα₀ hα₁.le hH x] at h0
  refine h0.trans ?_
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (schauderBound_terms (E := E) hlam hα₀ hα₁).2.1 (norm_nonneg U)

private theorem resolvent_base_data {lam : ℝ} (hlam : 0 < lam)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) (U : BoundedHolder E F 0 α) :
    ContDiff ℝ 2 (heatResolvent lam (U : E → F)) ∧
      (∀ n : ℕ, n ≤ 2 → ∀ x : E,
        ‖iteratedFDeriv ℝ n (heatResolvent lam (U : E → F)) x‖ ≤
          schauderBound E lam α * ‖U‖) ∧
      HolderWith (schauderNNBound E hlam hα₀ hα₁ * ‖U‖₊) α
        (iteratedFDeriv ℝ 2 (heatResolvent lam (U : E → F))) := by
  have hH := U.holderWith_coe hα₁.le
  have hf := U.contDiff.continuous
  have hB := schauderBound_terms (E := E) hlam hα₀ hα₁
  refine ⟨heatResolvent_contDiff_two hlam hf (norm_nonneg U) U.norm_apply_le hα₀ hα₁ hH, ?_, ?_⟩
  · intro n hn x
    rcases n with _ | n
    · rw [norm_iteratedFDeriv_zero]
      exact norm_resolvent_fun_le hlam hα₀ hα₁ U x
    · rw [iteratedFDeriv_heatResolvent hlam hf (norm_nonneg U) U.norm_apply_le hα₀ hα₁.le hH _ hn]
      have hd := norm_resolventJet_succ_le hlam hf (norm_nonneg U) U.norm_apply_le
        hα₀ hα₁.le hH n (by omega) x
      refine hd.trans ?_
      have h : n = 0 ∨ n = 1 := by omega
      rcases h with rfl | rfl
      · push_cast
        calc
          _ = (2*heatMoment E 1 α*timeMoment lam (((α:ℝ)-1)/2))*‖U‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hB.2.2.1 (norm_nonneg U)
      · push_cast
        calc
          _ = (2*heatMoment E 2 α*timeMoment lam (((α:ℝ)-2)/2))*‖U‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hB.2.2.2.1 (norm_nonneg U)
  · rw [iteratedFDeriv_heatResolvent hlam hf (norm_nonneg U) U.norm_apply_le hα₀ hα₁.le hH 2 le_rfl]
    have hh := resolventJet_two_holderWith hlam hf (norm_nonneg U) U.norm_apply_le hα₀ hα₁ hH
    apply (holderWith_iff_differenceQuotient_le _ α _).2
    intro z
    refine ((holderWith_iff_differenceQuotient_le _ α _).1 hh z).trans ?_
    change (↑(2*‖U‖₊):ℝ)*schauderHolderFactor E α ≤ schauderBound E lam α*‖U‖
    push_cast
    calc
      _ = (2*schauderHolderFactor E α)*‖U‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hB.2.2.2.2 (norm_nonneg U)

/-- The genuine heat resolvent gains two derivatives with the original
Hölder exponent and a uniform norm bound at each finite order. -/
private theorem resolvent_bounded_data_large {lam : ℝ} (hlam : 0 < lam)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) (m : ℕ) :
    ∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (U : BoundedHolder E F m α),
      ContDiff ℝ (m+2:ℕ) (heatResolvent lam (U : E → F)) ∧
      (∀ n : ℕ, n ≤ m+2 → ∀ x : E,
        ‖iteratedFDeriv ℝ n (heatResolvent lam (U : E → F)) x‖ ≤
          schauderBound E lam α * ‖U‖) ∧
      HolderWith (schauderNNBound E hlam hα₀ hα₁ * ‖U‖₊) α
        (iteratedFDeriv ℝ (m+2) (heatResolvent lam (U : E → F))) := by
  induction m with
  | zero =>
    intro F _ _ _ U
    exact resolvent_base_data hlam hα₀ hα₁ U
  | succ m ih =>
    intro F _ _ _ U
    let V := BoundedHolder.fderivHolder U
    have hV : (V : E → (E →L[ℝ] F)) = fderiv ℝ (U : E → F) :=
      BoundedHolder.coe_fderivHolder U
    have hvnorm : ‖V‖ ≤ ‖U‖ := BoundedHolder.norm_fderivHolder_le U
    have hU1 : ContDiff ℝ 1 (U : E → F) := U.contDiff.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
    have hD (x : E) : ‖fderiv ℝ (U : E → F) x‖ ≤ ‖U‖ := by
      rw [← hV]
      exact (V.norm_apply_le x).trans hvnorm
    have h := ih (E →L[ℝ] F) V
    have hcomm : fderiv ℝ (heatResolvent lam (U : E → F)) = heatResolvent lam (V : E → (E →L[ℝ] F)) := by
      rw [hV]
      exact fderiv_heatResolvent_input hlam hU1 (norm_nonneg U) (norm_nonneg U) U.norm_apply_le hD
    have hS : 0 ≤ schauderBound E lam α := (schauderBound_terms (E := E) hlam hα₀ hα₁).1
    refine ⟨?_, ?_, ?_⟩
    · have he : ((m+1+2:ℕ):ℕ∞ω) = ((m+2:ℕ):ℕ∞ω)+1 := by exact_mod_cast (by omega : m+1+2 = m+2+1)
      rw [he, contDiff_succ_iff_fderiv, hcomm]
      refine ⟨fun x => (heatResolvent_hasFDerivAt_input hlam hU1 (norm_nonneg U)
        (norm_nonneg U) U.norm_apply_le hD x).differentiableAt, ?_, h.1⟩
      simp
    · intro n hn x
      rcases n with _ | n
      · rw [norm_iteratedFDeriv_zero]
        exact norm_resolvent_fun_le hlam hα₀ hα₁ U x
      · rw [← norm_iteratedFDeriv_fderiv, hcomm]
        exact (h.2.1 n (by omega) x).trans (mul_le_mul_of_nonneg_left hvnorm hS)
    · have he : iteratedFDeriv ℝ (m+2+1) (heatResolvent lam (U : E → F)) =
          (continuousMultilinearCurryRightEquiv' ℝ (m+2) E F).symm ∘
            iteratedFDeriv ℝ (m+2) (heatResolvent lam (V : E → (E →L[ℝ] F))) := by
        rw [← hcomm]
        funext x
        exact iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := heatResolvent lam (U : E → F))
          (n := m+2) (x := x)
      change HolderWith _ _ (iteratedFDeriv ℝ (m+2+1) (heatResolvent lam (U : E → F)))
      rw [he]
      intro x y
      rw [Function.comp_apply, Function.comp_apply,
        (continuousMultilinearCurryRightEquiv' ℝ (m+2) E F).symm.isometry.edist_eq]
      have hh := h.2.2 x y
      refine hh.trans ?_
      gcongr
      exact_mod_cast hvnorm

/-- The Schauder gain holds for independent source and target universes.
The induction above uses codomains large enough to contain the space of
continuous linear maps from E. Native isometric lifting and descent of
values removes that bookkeeping restriction without changing the norm or
the heat-resolvent formula. -/
theorem resolvent_bounded_data {lam : ℝ} (hlam : 0 < lam)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) (m : ℕ)
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (U : BoundedHolder E F m α) :
    ContDiff ℝ (m+2:ℕ) (heatResolvent lam (U : E → F)) ∧
    (∀ n : ℕ, n ≤ m+2 → ∀ x : E,
      ‖iteratedFDeriv ℝ n (heatResolvent lam (U : E → F)) x‖ ≤ schauderBound E lam α * ‖U‖) ∧
    HolderWith (schauderNNBound E hlam hα₀ hα₁ * ‖U‖₊) α
      (iteratedFDeriv ℝ (m+2) (heatResolvent lam (U : E → F))) := by
  let L : ULift.{u} F ≃ₗᵢ[ℝ] F := LinearIsometryEquiv.ulift ℝ F
  let T : F →L[ℝ] ULift.{u} F := L.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let S : ULift.{u} F →L[ℝ] F := L.toContinuousLinearEquiv.toContinuousLinearMap
  let V := BoundedHolder.postcompHolder T U
  have hT : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
    intro z
    change ‖L.symm z‖ ≤ 1 * ‖z‖
    rw [L.symm.norm_map, one_mul])
  have hS : ‖S‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
    intro z
    change ‖L z‖ ≤ 1 * ‖z‖
    rw [L.norm_map, one_mul])
  have hv : ‖V‖ ≤ ‖U‖ := (BoundedHolder.norm_postcompHolder_le T U).trans (by
    calc
      _ ≤ 1 * ‖U‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg U)
      _ = _ := one_mul _)
  have hV : (V : E → ULift.{u} F) = T ∘ (U : E → F) :=
    BoundedHolder.coe_postcompHolder T U
  have h := resolvent_bounded_data_large (E := E) hlam hα₀ hα₁ m (ULift.{u} F) V
  let W : BoundedHolder E (ULift.{u} F) (m+2) α :=
    BoundedHolder.ofBound (heatResolvent lam V) h.1
      (schauderNNBound E hlam hα₀ hα₁ * ‖V‖₊) h.2.1 h.2.2
  have hw : ‖W‖ ≤ schauderBound E lam α * ‖V‖ := BoundedHolder.norm_ofBound_le _ _ _ _ _
  have hW : (W : E → ULift.{u} F) = heatResolvent lam V := BoundedHolder.coe_ofBound _ _ _ _ _
  let Z := BoundedHolder.postcompHolder S W
  have hz : ‖Z‖ ≤ schauderBound E lam α * ‖U‖ := by
    have h' := BoundedHolder.norm_postcompHolder_le S W
    refine h'.trans ((mul_le_mul_of_nonneg_right hS (norm_nonneg W)).trans ?_)
    rw [one_mul]
    exact hw.trans (mul_le_mul_of_nonneg_left hv (schauderBound_terms (E := E) hlam hα₀ hα₁).1)
  have hZ : (Z : E → F) = heatResolvent lam U := by
    rw [show (Z : E → F) = S ∘ (W : E → ULift.{u} F) from BoundedHolder.coe_postcompHolder _ _,
      hW, hV]
    funext x
    rw [Function.comp_apply, heatResolvent_postcomp hlam T U.contDiff.continuous
      (norm_nonneg U) U.norm_apply_le x]
    exact L.apply_symm_apply _
  have hd := Z.contDiff
  have hdata := (Z.norm_le_iff (schauderNNBound E hlam hα₀ hα₁ * ‖U‖₊)).1 hz
  rw [hZ] at hd hdata
  exact ⟨hd,hdata⟩

/-- The whole-space heat resolvent as an actual bounded Hölder function. -/
@[no_expose] def heatResolventHolder {lam : ℝ} (hlam : 0 < lam) {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {m : ℕ}
    (U : BoundedHolder E F m α) : BoundedHolder E F (m+2) α :=
  BoundedHolder.ofBound (heatResolvent lam U)
    (resolvent_bounded_data hlam hα₀ hα₁ m F U).1
    (schauderNNBound E hlam hα₀ hα₁ * ‖U‖₊)
    (resolvent_bounded_data hlam hα₀ hα₁ m F U).2.1
    (resolvent_bounded_data hlam hα₀ hα₁ m F U).2.2

@[simp] theorem coe_heatResolventHolder {lam : ℝ} (hlam : 0 < lam) {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {m : ℕ} (U : BoundedHolder E F m α) :
    (heatResolventHolder hlam hα₀ hα₁ U : E → F) = heatResolvent lam U :=
  BoundedHolder.coe_ofBound _ _ _ _ _

theorem norm_heatResolventHolder_le {lam : ℝ} (hlam : 0 < lam) {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {m : ℕ} (U : BoundedHolder E F m α) :
    ‖heatResolventHolder hlam hα₀ hα₁ U‖ ≤ schauderBound E lam α * ‖U‖ :=
  BoundedHolder.norm_ofBound_le _ _ _ _ _

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
