module

public import TruthMines.Results.Autoconvolution.BoundaryCost

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

/-- The density on the part outside radius r. -/
def tail (f : ℝ → ℝ) (r : ℝ) := {x | r < |x|}.indicator f

variable {r b K : ℝ}

lemma Good.tail (hf : Good f) (r : ℝ) : Good (tail f r) :=
  hf.ind (measurableSet_lt measurable_const continuous_abs.measurable)

lemma tail_eq (f : ℝ → ℝ) (r x : ℝ) : tail f r x = if r < |x| then f x else 0 := by
  simp only [tail, indicator, mem_ofPred_eq]

lemma Prob.tail_nn (hf : Prob f R) (r x : ℝ) : 0 ≤ tail f r x := by
  rw [tail_eq]
  split <;> first | exact hf.nn _ | exact le_rfl

/-- Renormalizing after deleting a strip gives one sign of a mass-preserving
change. The other sign is still feasible when the strip mass is at most 1/2. -/
private lemma remove_strip (hf : Prob f R) (r : ℝ)
    (hb : b ≤ 1/2) (hm : (∫ x, tail f r x) ≤ b) :
    ∃ h, Good h ∧ (∀ t, |h t| ≤ f t) ∧ (∫ t, |h t|) ≤ 4*b ∧
      Prob (fun x => f x + h x) r ∧ Prob (fun x => f x - h x) R := by
  let m := ∫ x, tail f r x
  have m₀ : 0 ≤ m := integral_nonneg (hf.tail_nn _)
  have mb : m ≤ 1/2 := hm.trans hb
  have mp : 0 < 1-m := by linarith
  let h (x : ℝ) := (1-m)⁻¹ * (m * f x - tail f r x)
  have ht := hf.toGood.tail r
  have hh : Good h := ((hf.toGood.scale m).sub ht).scale _
  have he (x : ℝ) (hx : r < |x|) : h x = -f x := by
    unfold h
    rw [tail_eq, ite_eq_left hx]
    field_simp
    ring
  have hle (x : ℝ) : |h x| ≤ f x := by
    by_cases hlt : r < |x|
    · rw [he x hlt, abs_neg, abs_of_nonneg (hf.nn x)]
    unfold h
    rw [tail_eq, ite_eq_right hlt, sub_zero, abs_of_nonneg
      (mul_nonneg (inv_nonneg.mpr mp.le) (mul_nonneg m₀ (hf.nn x))), inv_mul_le_iff₀ mp]
    exact mul_le_mul_of_nonneg_right (by linarith) (hf.nn x)
  have hm₀ : (∫ t, h t) = 0 := by
    unfold h
    rw [integral_const_mul, integral_sub (hf.int.const_mul _) ht.int, integral_const_mul, hf.mass]
    change (1-m)⁻¹ * (m*1-m) = 0
    ring
  refine ⟨h, hh, hle, ?_, ⟨hf.toGood.add hh, ?_, ?_, ?_⟩,
    ⟨hf.toGood.sub hh, ?_, ?_, ?_⟩⟩
  · have u : (∫ x, |h x|) ≤ ∫ x, 2 * (m * f x + tail f r x) := by
      refine integral_mono hh.abs.int (((hf.toGood.scale m).add ht).scale 2).int ?_
      intro x
      have h₁ := hf.nn x
      have h₂ := hf.tail_nn r x
      change |(1-m)⁻¹ * (m * f x - tail f r x)| ≤ 2 * (m * f x + tail f r x)
      rw [abs_mul, abs_of_pos (inv_pos.mpr mp)]
      apply mul_le_mul _ _ (abs_nonneg _) (by norm_num)
      · rw [inv_le_iff_one_le_mul₀ mp]
        linarith
      · exact abs_le.mpr ⟨by linarith [mul_nonneg m₀ h₁], by linarith⟩
    rw [integral_const_mul, integral_add (hf.int.const_mul _) ht.int, integral_const_mul,
      hf.mass, mul_one] at u
    change (∫ x, |h x|) ≤ 2*(m+m) at u
    change m ≤ b at hm
    linarith
  · intro x
    linarith [(abs_le.mp (hle x)).1]
  · intro x hx
    simp [he x hx]
  · rw [integral_add hf.int hh.int, hf.mass, hm₀, add_zero]
  · exact fun x => sub_nonneg.mpr (abs_le.mp (hle x)).2
  · intro x hx
    have hc := hle x
    rw [hf.supp x hx, abs_nonpos_iff] at hc
    simp [hf.supp x hx, hc]
  · rw [integral_sub hf.int hh.int, hf.mass, hm₀, sub_zero]

lemma strip_price (hp : 2 < p) (hd : 0 < d) (hf : Prob f (1+d))
    (hf₀ : energy p f ≤ base p + d) (hK : (∫ x, f x ^ 2) ≤ K) (hr : 0 < r)
    (hb : 0 < b) (hbs : b ≤ 1/2) (hm : (∫ x, tail f r x) ≤ b) :
    rate p * (1+d-r) ≤ (2+2*rate p)*d + 16 * loss p K * b^2 := by
  obtain ⟨h, hh, hle, hab, hs, hu⟩ := remove_strip hf r hbs hm
  have e := small_change hp hf hh hle hK (show 0 < 4*b by positivity) hab
  linarith only [e, hf₀, support_bound hp hs hr, support_bound hp hu (by linarith)]

end TruthMines.Results.Autoconvolution
