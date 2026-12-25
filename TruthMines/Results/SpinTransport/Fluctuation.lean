module

public import TruthMines.Results.SpinTransport.Scales
public import TruthMines.Results.SpinTransport.Doubling

/-!
# Power-law obstruction to diffusive spin fluctuations

All observables in the conclusion are supported at time zero within a
prescribed interior window. Only finitely many times, lengths, and relative
positions are tested at each scale, independently of the size of the chain.
-/

open Matrix Finset
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport

variable {n p m l r : ℕ} {b : ℝ}

private lemma impossible (h : p+6*m < n) (h₁ : 0 < m) (h₂ : l ≤ m) (h₃ : 0 < l)
    (hr : 100 ≤ r) (he : b = 2^r) (hm : (m:ℝ) = b^12) (hl : (l:ℝ) = b^8)
    (hs : ∀ j ≤ 10*r, Slow n p m (gain r) (2^j)) : False := by
  have hb : 2^30 ≤ b := by rw [he]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hg : 1 ≤ gain r := by linarith [gain_large hr]
  have ht : (2:ℝ)^(10*r) = b^10 := by rw [he, ← pow_mul, Nat.mul_comm]
  have hsqrt : Real.sqrt ((2:ℝ)^(10*r)) = b^5 := by
    rw [ht, show b^10 = (b^5)^2 by ring, Real.sqrt_sq (by positivity)]
  have he' : pair (rate (generator n) (probe n p m)) (test n p m l) ≤
      8*gain r*b^27 + (64*b^27 + ((10*r:ℕ):ℝ) * (16*gain r*b^27)) := by
    apply dyadic_bound (generator_adj n)
    · intro t h₀
      have hh := scale_step h h₁ h₂ h₃ hr he hm hl h₀.1 (w := 1) (by simpa using h₀.2.le)
        le_rfl (one_le_pow₀ hb1) (scale_short h h₂ hr hl h₀)
      refine (mul_le_mul (scale_rate h hm) hh (size_nn _) (by positivity)).trans_eq ?_
      ring
    · intro j hj
      have ht' : (0:ℝ) < 2^j := by positivity
      have hw : 1 ≤ Real.sqrt ((2:ℝ)^j) := Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))
      have hw' : Real.sqrt ((2:ℝ)^j) ≤ b^5 :=
        (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hj.le)).trans_eq hsqrt
      have hh := scale_step h h₁ h₂ h₃ hr he hm hl ht' (Real.sq_sqrt ht'.le).symm.le
        hw hw' ((hs j hj.le).quiet h₂ h₃ hr hl ht')
      refine (mul_le_mul ((hs j hj.le).probe_step h₁ hr hm ht') hh
        (size_nn _) (by positivity)).trans_eq ?_
      rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt ht'.le]
      ring
    · refine (mul_le_mul ((hs _ le_rfl).probe_step h₁ hr hm (by positivity))
        (scale_test h h₁ h₂ hb hm hl) (size_nn _) (by positivity)).trans_eq ?_
      rw [hsqrt, ht]
      ring
  have hh := (scale_overlap h h₁ h₂ hb hm hl).trans he'
  have hr' : (100:ℝ) ≤ r := by exact_mod_cast hr
  have hc : 2 * (8*gain r + (64 + ((10*r:ℕ):ℝ)*(16*gain r))) < b := by
    push_cast
    linarith only [gain_mul hr he, mul_le_mul_of_nonneg_right hr' (zero_le_one.trans hg), hg]
  linarith only [hh, mul_lt_mul_of_pos_right hc (by positivity : 0 < b^27)]

private lemma onset {c : Axis} {q k : ℕ} {t : ℝ} (h : q+k+l < n)
    (hl : 0 < l) (ht : 0 < t)
    (hf : b^2 * t * l < size (step (generator n) t (box n c q k l))^2) :
    b^2 < 16*t := by
  have he := hf.trans_le (pow_le_pow_left₀ (size_nn _) (box_step_size c h ht) 2)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at he
  apply (mul_lt_mul_iff_left₀ (show 0 < t*l by positivity)).mp
  linarith only [he]

/-- At every large scale, some compact spin profile has superdiffusive
variance growth at a dyadic time. Both margins to the ends can be arbitrarily
large. The lower bound on time prevents recurrence to fixed short times. -/
theorem fast_box (hr : 100 ≤ r) (h : p + 6*((2^r)^12) < n) :
    ∃ (j : ℕ) (c : Axis) (q k l : ℕ), j ≤ 10*r ∧ (gain r)^2 < 16*2^j ∧
      p ≤ q ∧ q+k+l ≤ p+6*((2^r)^12) ∧ 0 < l ∧
      (gain r)^2 * 2^j * l < size (step (generator n) (2^j) (box n c q k l))^2 := by
  have hh : ¬ ∀ j ≤ 10*r, Slow n p ((2^r)^12) (gain r) (2^j) :=
    impossible (l := (2^r)^8) h (by positivity)
      (pow_le_pow_right₀ (by exact one_le_pow₀ (by norm_num)) (by norm_num))
      (by positivity) hr rfl (by push_cast; rfl) (by push_cast; rfl)
  unfold Slow at hh
  push Not at hh
  obtain ⟨j,hj,c,q,k,l,hq,hk,hl,hf⟩ := hh
  exact ⟨j,c,q,k,l,hj,onset (by omega) hl (by positivity) hf,hq,hk,hl,hf⟩

end TruthMines.Results.SpinTransport
