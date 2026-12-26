module

public import TruthMines.Results.TwistDisks.Strip

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Cancellation after twisting by a short multiplier

The width of the height interval will be set equal to the allowed
exponent of the multiplier. There is still ample room for summing
the inverse coefficients at this length.
-/

open TwistClusters

variable {F : Family 3} {δ ε Q C t : ℝ} {m : ℕ}

def center (t : ℝ) : ℂ := 1/2 + t*I

@[simp] theorem re_center (t : ℝ) : (center t).re = 1/2 := by simp [center]
@[simp] theorem im_center (t : ℝ) : (center t).im = t := by simp [center]

theorem interpolate (hf : F.Admissible) (ha : ∀ x, x ∈ F.twists)
    (hδ : 0 < δ) (hδ' : δ < 1/4) (hε : 0 < ε) (hε' : ε < 1/4)
    (hC : 0 < C) (hQ : 1 ≤ Q) (ht : |t| ≤ Q^ε) (h : Weighted F δ ε C Q m) :
    ‖remainder F Q m (center t)‖ ≤ (C*2^6*3^6) * Q^(2-14*ε) := by
  obtain ⟨B,hB,hb⟩ := crude hf ha hε hε' hQ m
  let f (z : ℂ) := remainder F Q m (z-ε)
  have hp : 0 < Q := by linarith
  have hd : Differentiable ℂ f := (diff hf ha Q m).comp (differentiable_id.sub_const _)
  have hu (z : ℂ) (hz : 0 ≤ z.re) (hz' : z.re ≤ 1-δ/2+ε) :
      ‖f z‖ ≤ B * (1+|z.im|)^6 := by
    simpa [f] using hb (z-ε) (by simp;linarith) (by simp;linarith)
  have he (z : ℂ) (hz : z.re = 0 ∨ z.re = 1-δ/2+ε) :
      Real.exp ((2+δ)*Real.log Q*(z.re-(1/2+ε))) * ‖f z‖ ≤
        C * Q^(2-20*ε) * (1+|z.im|)^6 := by
    have h' : (z-ε).re = -ε ∨ (z-ε).re = 1-δ/2 := by
      rw [sub_re,ofReal_re]
      rcases hz with hz|hz
      · left; linarith
      right; linarith
    rw [show z.re-(1/2+ε) = (z-ε).re-1/2 by simp;ring]
    simpa [f] using h _ h'
  let w := center t + ε
  have hw : w.re = 1/2+ε := by simp [w]
  have hu' : ‖1+w‖ ≤ 3*Q^ε := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [add_re,add_im,one_re,one_im,hw,show w.im = t by simp [w],zero_add,
      abs_of_pos (by positivity : 0 < 1+(1/2+ε))]
    linarith [Real.one_le_rpow hQ hε.le]
  have hh := weighted_strip hd le_rfl (by linarith : 0 < 1-δ/2+ε)
    (mul_nonneg (by positivity) (Real.log_nonneg hQ)) hB (by positivity) hu he
    (z := w) (by linarith) (by linarith)
  rw [hw,sub_self,mul_zero,Real.exp_zero,one_mul,show f w = remainder F Q m (center t)
    by simp [f,w]] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hu' 6) (by positivity)).trans (le_of_eq ?_))
  rw [mul_pow,← Real.rpow_mul_natCast hp.le,
    show (2:ℝ)-14*ε = (2-20*ε)+ε*(6:ℕ) by push_cast;ring,
    Real.rpow_add hp (2-20*ε)]
  ring

theorem first (hf : F.Admissible) (ha : ∀ x, x ∈ F.twists)
    (hs : spectral F) (hr : RootCancellation F.root) {B : ℝ}
    (h : Correlation F.a δ B) (hB : 0 < B) (hδ : 0 < δ) (hδ' : δ < 1/4)
    (hε : 0 < ε) (hε' : ε ≤ δ/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ t : ℝ, |t| ≤ Q^ε →
      ∀ m : ℕ, 0 < m → (m:ℝ) ≤ Q^ε →
        ‖remainder F Q m (center t)‖ ≤ C * Q^(2-14*ε) := by
  obtain ⟨D,hD,hd⟩ := edges hf ha hs hr h hB hδ hδ' hε hε'
  exact ⟨D*2^6*3^6,by positivity,fun Q hQ t ht m hm hM =>
    interpolate hf ha hδ hδ' hε (by linarith) hD hQ ht (hd _ hQ _ hm hM)⟩

end TruthMines.Results.TwistDisks
