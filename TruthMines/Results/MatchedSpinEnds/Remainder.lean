module

public import TruthMines.Results.MatchedSpinEnds.Variations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Abel

/-! Uniform Taylor control when a varying base point approaches the flat data. -/
@[expose] public noncomputable section
open Complex Filter Set
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}

def secondAt (f : E → ℂ) (x v : E) : ℂ :=
  fderiv ℝ (fderiv ℝ f) x v v

lemma second_continuous (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : E × E => secondAt f p.1 p.2) := by
  have hc := ((hf.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)).continuous
  unfold secondAt
  fun_prop

lemma first_error (hf : ContDiff ℝ 2 f) (x v : E) :
    ∃ t ∈ Icc (0:ℝ) 1, ‖f (x+v) - (f x + fderiv ℝ f x v)‖ ≤
      ‖secondAt f (x + t • v) v‖ := by
  let y (t : ℝ) := x + t • v
  let F (t : ℝ) := f (y t) + (1-t) • fderiv ℝ f (y t) v
  let G (t : ℝ) := (1-t) • secondAt f (y t) v
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    have hy : HasDerivAt y v t := by
      simpa [y] using ((hasDerivAt_id' t).smul_const v).const_add x
    have h₁ := ((hf.differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt t hy
    have h₂ := (((hf.fderiv_right (m := 1) (by decide)).differentiable
      (by decide)) _).hasFDerivAt.comp_hasDerivAt t hy
    have hh := h₁.fun_add (((hasDerivAt_id' t).const_sub 1).fun_smul
      (h₂.clm_apply (hasDerivAt_const t v)))
    apply hh.congr_deriv
    simp [G, secondAt]
  have hc : Continuous (fun t => ‖secondAt f (y t) v‖) :=
    ((second_continuous hf).comp (f := fun t => (y t,v)) (by unfold y; fun_prop)).norm
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by exact zero_le_one)) hc.continuousOn
  have hm (r : ℝ) (hr : r ∈ Ico (0:ℝ) 1) : ‖G r‖ ≤ ‖secondAt f (y t) v‖ := by
    unfold G
    rw [norm_smul]
    have he : ‖1-r‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2.le)]
      exact sub_le_self _ hr.1
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (hmax (Ico_subset_Icc_self hr))
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun r _ => (hd r).hasDerivWithinAt) hm
  exact ⟨t, ht, by simpa [F, y] using he⟩

end TruthMines.Results.MatchedSpinEnds
