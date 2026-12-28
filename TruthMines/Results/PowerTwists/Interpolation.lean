module

public import TruthMines.Results.PowerTwists.Exponents

/-!
# The cutoff for the congruence and radical estimates

Write z for the relative label budget, truncated at one. Use the
congruence estimate when y^m ≤ H z. On the other side, trading
H^δ for (y^m/z)^δ pays for the loss in the radical estimate.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {m : ℕ} {A B H z y l β δ : ℝ}

lemma interpolation_room (hm : 0 < m) (h : 1 < (m:ℝ)*(1-β)) :
    ∃ δ : ℝ, 0 < δ ∧ β+δ ≤ 1 ∧ (m:ℝ)*(β+δ)+1+m*δ ≤ m := by
  let δ := ((m:ℝ)*(1-β)-1) / (2*m)
  have he : δ * (2*m) = (m:ℝ)*(1-β)-1 := div_mul_cancel₀ _ (by positivity)
  have hd : 0 < δ := div_pos (by linarith) (by positivity)
  refine ⟨δ,hd,?_,by linarith only [he]⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hm)
  linarith only [he,h]

lemma interpolate (hb : 0 ≤ B) (hz : 0 < z) (hy : 0 < y)
    (h₁ : A ≤ B) (h₂ : A ≤ B*z*y^m) (ha : 0 ≤ β) (ha' : β ≤ 1) :
    A ≤ B*z^β*y^((m:ℝ)*β) := by
  rw [mul_assoc,rpow_natCast_mul hy.le,← mul_rpow hz.le (by positivity)]
  rcases le_total 1 (z*y^m) with h|h
  · exact h₁.trans (le_mul_of_one_le_right hb (one_le_rpow h ha))
  rw [mul_assoc] at h₂
  apply h₂.trans
  apply mul_le_mul_of_nonneg_left _ hb
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge (by positivity) h ha'

lemma radical_discount (hb : 0 ≤ B) (hz : 0 < z) (hy : 1 ≤ y)
    (hp : 0 ≤ H) (h : H*z ≤ y^m) (h₁ : l*y^m ≤ B) (h₂ : l*y^m ≤ B*z*y^m)
    (ha : 0 ≤ β) (hd : 0 < δ) (hu : β+δ ≤ 1)
    (hg : (m:ℝ)*(β+δ)+1+m*δ ≤ m) :
    l*y*H^δ ≤ B*z^β := by
  have hy' := zero_lt_one.trans_le hy
  have hi := interpolate hb hz hy' h₁ h₂ (by positivity) hu
  have hv := rpow_le_rpow hp ((le_div_iff₀ hz).mpr h) hd.le
  rw [div_rpow (by positivity) hz.le,← rpow_natCast_mul hy'.le] at hv
  apply le_of_mul_le_mul_right _ (pow_pos hy' m)
  calc
    _ = l*y^m * (y*H^δ) := by ring
    _ ≤ B*z^(β+δ)*y^((m:ℝ)*(β+δ)) * (y*(y^((m:ℝ)*δ)/z^δ)) := by gcongr
    _ = B*z^β * y^((m:ℝ)*(β+δ)+1+m*δ) := by
      rw [rpow_add hz,rpow_add hy',rpow_add_one hy'.ne']
      field_simp
    _ ≤ _ := by
      rw [← rpow_natCast y m]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hy hg) (by positivity)

end PowerTwists
