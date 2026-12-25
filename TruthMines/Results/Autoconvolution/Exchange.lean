module

public import TruthMines.Results.Autoconvolution.Peaks

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

variable {u v : ℝ → ℝ}

private lemma outer_bound (P : Profile p d M f) (hg : Good g)
    (ng : ∀ t, 0 ≤ g t) (hu : ∀ t, g t ≤ 2*f t) (x : ℝ) :
    p * selfConv g x ^ (p-1) ≤ outerC p * M * selfConv f x ^ (p-2) := by
  have hp := P.hp
  have hh : selfConv g x ≤ 4*selfConv f x := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using sc_le P.prob.toGood hg ng hu x
  have hs : selfConv f x ≤ M := (conv_le_sq P.prob.toGood _).trans_eq P.norm
  have hf := P.prob.sc x
  calc
    _ ≤ p*(4*selfConv f x)^(p-1) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (conv_nonneg ng ng x) hh (by linarith)) (by linarith)
    _ = outerC p * selfConv f x * selfConv f x^(p-2) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hf,
        ← rp_step (by linarith : 1 < p-1) hf, show p-1-1 = p-2 by ring]
      unfold outerC
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (outerC_pos hp).le) (Real.rpow_nonneg hf _)

private lemma inner_bound (P : Profile p d M f) (H : Pair d M u v) (hg : Good g)
    (hl : ∀ t, f t/2 ≤ g t) (x : ℝ) :
    saving p * M^(p-1) * conv v u x ≤ 2*p * selfConv g x ^ (p-1) * conv v u x := by
  have hp := P.hp
  by_cases hx : d < |x|
  · rw [H.mixed _ hx, mul_zero, mul_zero]
  have low := sc_le hg P.prob.toGood P.prob.nn (a := 2)
    (fun t => by linarith [hl t]) x
  have he : (1/16:ℝ) * M ≤ selfConv g x := by
    linarith only [low, P.center x (not_lt.mp hx)]
  have hm := P.hM
  apply mul_le_mul_of_nonneg_right _ (conv_nonneg H.nv H.nu _)
  unfold saving
  rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/16) hm.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) he (by linarith))
    (by linarith)

private lemma exchanged_at (P : Profile p d M f) (H : Pair d M u v)
    (hg : Good g) (hl : ∀ t, f t/2 ≤ g t) (hu : ∀ t, g t ≤ 2*f t)
    (hw : ∀ t, u t + v t ≤ f t/2) (x : ℝ) :
    selfConv (fun t => g t + (u t - v t)) x ^ p + selfConv (fun t => g t - (u t - v t)) x ^ p ≤
    2*selfConv g x ^ p + 2*(selfConv f x ^ (p-2)*penalty p M f u v x) -
      2 * (saving p * M^(p-1)) * conv v u x := by
  have ha (t : ℝ) : |u t-v t| ≤ u t + v t :=
    abs_le.mpr ⟨by linarith [H.nu t], by linarith [H.nv t]⟩
  have hh : Change f g (fun t => u t - v t) (fun t => u t + v t) :=
    ⟨P.prob.toGood, hg, H.gu.sub H.gv, H.gu.add H.gv,
      fun t => (ha _).trans ((hw _).trans (hl _)), hu, ha,
      fun t => by linarith [hw t, P.prob.nn t]⟩
  have a := hh.at_point P.hp x
  rw [minus_sc H.gu H.gv] at a
  have b := mul_le_mul_of_nonneg_right (outer_bound P hg hh.ng hu x)
    (show 0 ≤ selfConv u x + selfConv v x from
      add_nonneg (conv_nonneg H.nu H.nu x) (conv_nonneg H.nv H.nv x))
  unfold penalty mixC
  linarith only [a, b, inner_bound P H hg hl x]

def balance (p M : ℝ) (f u v : ℝ → ℝ) :=
  fee p M f u v - saving p * M^(p-1) * (∫ x, u x)^2

/-- Either orientation of an exchange is legal. The average cost is at most
the balance, independently of the earlier exchanges. -/
lemma exchange (P : Profile p d M f) (H : Pair d M u v)
    (hg : Good g) (hl : ∀ t, f t/2 ≤ g t) (hu : ∀ t, g t ≤ 2*f t)
    (hw : ∀ t, u t + v t ≤ f t/2) :
    energy p (fun t => g t + (u t - v t)) + energy p (fun t => g t - (u t - v t)) ≤
    2 * (energy p g + balance p M f u v) := by
  have hp := P.hp
  have hp₀ : 0 < p := by linarith
  have ng (x : ℝ) : 0 ≤ g x := by linarith [hl x, P.prob.nn x]
  have n₁ (x : ℝ) : 0 ≤ g x + (u x - v x) := by linarith [hl x, hw x, H.nu x]
  have n₂ (x : ℝ) : 0 ≤ g x - (u x - v x) := by linarith [hl x, hw x, H.nv x]
  have i₁ := ((hg.add (H.gu.sub H.gv)).self.rp (conv_nonneg n₁ n₁) hp₀).int
  have i₂ := ((hg.sub (H.gu.sub H.gv)).self.rp (conv_nonneg n₂ n₂) hp₀).int
  have i₃ := (hg.self.rp (conv_nonneg ng ng) hp₀).int
  have i₄ := ((P.prob.self.rp P.prob.sc (by linarith : 0 < p-2)).mul
    (H.good P.prob.toGood p)).int
  have i₅ := (H.gv.convolve H.gu).int
  have hh := integral_mono (addInt i₁ i₂)
    ((addInt (i₃.const_mul 2) (i₄.const_mul 2)).sub' (i₅.const_mul (2 * (saving p * M^(p-1)))))
    (exchanged_at P H hg hl hu hw)
  rw [integral_add i₁ i₂, integral_sub (addInt (i₃.const_mul 2) (i₄.const_mul 2))
    (i₅.const_mul _), integral_add (i₃.const_mul 2) (i₄.const_mul 2), integral_const_mul,
    integral_const_mul, integral_const_mul, conv_mass H.gv H.gu, H.equal] at hh
  unfold balance energy fee
  linarith only [hh]

end TruthMines.Results.Autoconvolution
