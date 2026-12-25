module

public import TruthMines.Results.AbcDensity.Optimization
public import TruthMines.Core.NumberTheory.AbcCounting.SignedTriples

/-!
# Secondary exponential lower bounds for counts of abc triples

The main power of X is accompanied by a factor at the scale of
exp(√(log X / log log X)). All exponents are fixed, and the main
power must be strictly positive. In particular the product result
does not extend to the boundary exponent 1.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {a b c X r t : ℝ} {u : Signed}

lemma Eligible.weak (h : Eligible a b c X u) : u ∈ mazur a b c X :=
  ⟨h.1,h.2.1,h.2.2.1.le,h.2.2.2.1.le,h.2.2.2.2.le⟩

lemma Eligible.strict (h : Eligible a b c X u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (productRad u:ℝ) < (peak u:ℝ)^(a+b+c) := by
  obtain ⟨hp,_,ha',hb',hc'⟩ := h
  have hh : 0 < (peak u : ℝ) := Nat.cast_pos.mpr (peak_pos hp.1)
  obtain ⟨h₁,h₂,h₃⟩ := peak_le.mp (le_refl (peak u : ℝ))
  rw [rpow_add hh,rpow_add hh]
  apply (productRad_le _).trans_lt
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul (ha'.le.trans (rpow_le_rpow (by positivity) h₁ ha))
      (hb'.le.trans (rpow_le_rpow (by positivity) h₂ hb))
      (by positivity) (by positivity)) (by positivity)).trans_lt
    (mul_lt_mul_of_pos_left (hc'.trans_le (rpow_le_rpow (by positivity) h₃ hc)) (by positivity))

lemma product_projection {s : Finset Signed} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ u ∈ s, Eligible a b c X u) : #s ≤ 6 * (box (a+b+c) X).ncard := by
  have hf := box_finite (a+b+c) X
  rw [Set.ncard_eq_toFinset_card _ hf]
  apply (signed_card s fun i hi => (h i hi).1.1).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  have he := h u hu
  apply hf.mem_toFinset.mpr
  refine ⟨⟨unsigned_ok he.1,?_⟩,?_⟩
  · rw [unsigned_height he.1.1,unsigned_rad]
    exact he.strict ha hb hc
  · rw [unsigned_height he.1.1]
    exact he.2.1

/-- Kane's count of primitive signed triples, for every fixed positive
D = a+b+c−1. The secondary exponent can approach
2√2 (√(1−a) + √(1−b) + √(1−c)) from below. -/
theorem mazur_lower_aux (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : 1 < a+b+c) (hr : r < exponent a b c) :
    ∀ᶠ X : ℝ in atTop, X^(a+b+c-1) * exp (r * √(log X / log (log X))) <
      ((mazur a b c X).ncard : ℝ) := by
  filter_upwards [many_eligible signed_count ha ha' hb hb' hc hc' hd hr zero_lt_one] with X hx
  obtain ⟨s,hs,hu⟩ := hx
  rw [one_mul] at hs
  have hf := mazur_finite a b c X
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact hs.trans_le (Nat.cast_le.mpr (card_le_card fun i hi =>
    hf.mem_toFinset.mpr (hu i hi).weak))

lemma equal_exponents (t : ℝ) : exponent (t/3) (t/3) (t/3) = 2*√(6*(3-t)) := by
  unfold exponent
  rw [show 6*(3-t) = 3^2*(2*(1-t/3)) by ring,Real.sqrt_mul (sq_nonneg (3:ℝ)),sqrt_sq (by norm_num)]
  ring

/-- Count by the strict inequality rad(abc) < c^t. The secondary
exponent can approach 2√(6(3−t)) for every fixed 1 < t < 3. -/
theorem product_lower_aux (ht : 1 < t) (ht' : t ≤ 3) (hr : r < 2*√(6*(3-t))) :
    ∀ᶠ X : ℝ in atTop, X^(t-1) * exp (r * √(log X / log (log X))) <
      ((box t X).ncard : ℝ) := by
  have ha : 0 < t/3 := by linarith
  have ha' : t/3 ≤ 1 := by linarith
  have he : t/3+t/3+t/3 = t := by ring
  rw [← equal_exponents] at hr
  filter_upwards [many_eligible signed_count ha ha' ha ha' ha ha' (he.symm ▸ ht) hr
    (by norm_num : (0:ℝ) < 6)] with X hx
  obtain ⟨s,hs,hu⟩ := hx
  have h := product_projection ha.le ha.le ha.le hu
  rw [he] at h hs
  rw [mul_assoc] at hs
  have h' : (s.card:ℝ) ≤ 6 * ((box t X).ncard : ℝ) := by exact_mod_cast h
  exact lt_of_mul_lt_mul_left (hs.trans_le h') (by norm_num)

end TruthMines.Results.AbcDensity
