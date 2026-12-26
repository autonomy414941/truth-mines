module

public import TruthMines.Results.TwistClusters.Middle
public import TruthMines.Results.TwistClusters.Interpolation

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Matching the exponential weights on the boundary lines -/

open HybridDensity.LogFree

variable {d r : ℕ} {F : Family d} {S : Finset Twist} {P : Cutoff}
  {Q τ κ t H C B K D R : ℝ}

theorem edge_left (hg : Crude F P τ C) (hc : 1 ≤ C) (hτ : 0 ≤ τ)
    (hQ : 2 ≤ Q) (ht : |t| ≤ Q^τ) (hb : Budget F S Q) (hr : 2*d ≤ r)
    (hD : expense d P τ ≤ 3*D/8) (hK : C+1 ≤ K) :
    Edge (G F P Q 0) S t (Real.log Q) D (K*Q) r (1/8) := by
  intro z hz
  have hq : 0 < Q := by linarith
  have hl := Real.log_pos (by linarith : 1 < Q)
  have h : Real.exp (D*Real.log Q*(z.re-1/2)) * Q ^ expense d P τ ≤ 1 := by
    rw [Real.rpow_def_of_pos hq,← Real.exp_add,Real.exp_le_one_iff,hz]
    linarith [mul_le_mul_of_nonneg_right hD hl.le]
  have hcp : 0 ≤ C := by linarith
  refine (mul_le_mul_of_nonneg_left
    (deviation_growth hg hc hτ hQ ht hb hr z hz.ge) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← mul_assoc,mul_right_comm _ _ (Q ^ expense d P τ)]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (by positivity) h).trans
    (mul_le_mul_of_nonneg_right hK hq.le)) (by positivity)

theorem edge_middle (h : Scale H Q) (hD : κ ≤ D)
    (hK : B * Real.exp (D*H/2) ≤ K)
    (hg : ∀ z : ℂ, z.re = abscissa H Q → size S (G F P Q 0) z ≤ B * Q * (1+|z.im-t|)^r) :
    Edge (G F P Q 0) S t (Real.log Q) κ (K*Q) r (abscissa H Q) := by
  intro z hz
  have hq : 0 ≤ Q := by linarith [h.large]
  have he : Real.exp (κ*Real.log Q*(z.re-1/2)) ≤ Real.exp (D*H/2) := by
    apply Real.exp_le_exp.mpr
    rw [hz,abscissa,add_sub_cancel_left]
    calc
      _ = κ*H/2 := by linear_combination κ/2*h.cancel
      _ ≤ _ := by have := h.pos;gcongr
  refine (mul_le_mul he (hg z hz) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← mul_assoc,mul_comm _ B]
  gcongr

theorem edge_right (hf : F.Admissible) (P : Cutoff) (hQ : 1 < Q)
    (hb : Budget F S Q) (hR : 2 ≤ R) (hκ : κ*(R-1/2) ≤ P.a*(R-2))
    (hK : weightTwo F.a * (weightTwo F.b * 2) ≤ K) :
    Edge (G F P Q 0) S t (Real.log Q) κ (K*Q) r R := by
  intro z hz
  have hq : 0 < Q := by linarith
  have he : Real.exp (κ*Real.log Q*(z.re-1/2)) *
      Real.exp (-P.a*(z.re-2)*Real.log Q) ≤ 1 := by
    rw [← Real.exp_add,Real.exp_le_one_iff,hz]
    linarith [mul_le_mul_of_nonneg_right hκ (Real.log_pos hQ).le]
  have ha := weightTwo_nonneg F.a
  have ha' := weightTwo_nonneg F.b
  have hkp : 0 ≤ K := le_trans (by positivity) hK
  refine (mul_le_mul_of_nonneg_left
    (deviation_gap hf P hQ hb z (hR.trans hz.ge)) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,mul_right_comm]
  exact ((mul_le_of_le_one_left (by positivity) he).trans (mul_le_mul_of_nonneg_right hK hq.le)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))

theorem right_line (hκ : 0 < κ) (hp : κ < P.a) :
    ∃ R : ℝ, 2 ≤ R ∧ κ*(R-1/2) ≤ P.a*(R-2) := by
  have hh := sub_pos.mpr hp
  refine ⟨2+2*κ/(P.a-κ),le_add_of_nonneg_right (by positivity),?_⟩
  linarith [div_mul_cancel₀ (2*κ) hh.ne']

end TruthMines.Results.TwistClusters
