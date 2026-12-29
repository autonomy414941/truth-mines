module

public import TruthMines.Results.WilsonElectricTail.Reflection
public import TruthMines.Results.WilsonElectricTail.Schur

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

namespace RP

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Retain the degree-zero term while leaving an RP remainder. -/
theorem exp_rest {K : X → X → ℝ} (h : RP K) :
    RP (fun x y => Real.exp (K x y) - 1) := by
  let A : C(X × X, ℝ) := ⟨_,h.cont⟩
  have he : (fun x y => Real.exp (K x y) - 1) =
      (fun x y => (NormedSpace.exp A - 1) (x,y)) := by
    funext x y
    have e := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ (x,y))
      (continuous_eval_const (x,y)) A
    rw [Real.exp_eq_exp_ℝ, ContinuousMap.sub_apply]
    exact congrArg (· - (1 : ℝ)) e.symm
  rw [he]
  refine ⟨(NormedSpace.exp A - 1).continuous, fun L hL => ?_⟩
  change 0 ≤ L (NormedSpace.exp A - 1)
  rw [map_sub, sub_nonneg]
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map L L.continuous
  rw [← hs.tsum_eq]
  have hn (j : ℕ) (_ : j ≠ 0) :
      0 ≤ L ((j.factorial : ℝ)⁻¹ • A ^ j) := by
    rw [map_smul, smul_eq_mul]
    apply mul_nonneg (by positivity)
    have e : A ^ j = ⟨_,(h.pow j).cont⟩ := by
      ext p
      rw [ContinuousMap.pow_apply]
      rfl
    rw [e]
    exact (h.pow j).test L hL
  simpa using hs.summable.le_tsum 0 hn

theorem spin (n : ℕ) {F : X → G} (hF : Continuous F) :
    RP (fun x y => χ n (F x * (F y)⁻¹)) := by
  have h := gram dg (fun z x => χ n (F x * z⁻¹)) (by unfold Function.uncurry; fun_prop)
  have hp : 0 < (n : ℝ)+1 := by positivity
  have u := h.scale hp.le
  simp_rw [spin_gram, mul_div_cancel₀ _ hp.ne'] at u
  exact u

theorem wilson_rest {b : ℝ} (hb : 0 ≤ b) {F : X → G} (hF : Continuous F) :
    RP (fun x y => W b (F x * (F y)⁻¹) - Real.exp (-b)) := by
  have h := ((spin 1 hF).scale (show 0 ≤ b/2 by positivity)).exp_rest.scale
    (Real.exp_pos (-b)).le
  convert h using 1
  funext x y
  unfold W wilsonPlaquetteKernel χ
  rw [spinCharacter_one, mul_sub (Real.exp _), mul_one, ← Real.exp_add]
  unfold halfTrace
  congr 2
  ring

theorem wilson {b : ℝ} (hb : 0 ≤ b) {F : X → G} (hF : Continuous F) :
    RP (fun x y => W b (F x * (F y)⁻¹)) := by
  have h := (wilson_rest hb hF).add (one.scale (Real.exp_pos (-b)).le)
  simp only [mul_one, sub_add_cancel] at h
  exact h

end RP

end TruthMines.Results.WilsonElectricTail
