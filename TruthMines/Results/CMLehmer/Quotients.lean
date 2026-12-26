module

public import TruthMines.Results.CMLehmer.Progression

/-!
# Using the powers of all candidate quotients

At an off-circle embedding some quotient is the square of the modulus.
It contributes on every off-diagonal entry of its progression.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CMLehmer

open RelativeLehmer Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset Emb Real
open scoped Classical
open scoped ComplexConjugate

variable {x y : A}

private lemma quotient_charge (hx : x ≠ 0) (v : Emb A) {m : ℕ} (hm : 0 < m) :
    (m:ℝ)*(m-1:ℝ)*mark x v ≤ ∑ y ∈ packet x, test (x/y) m v := by
  have hn := fun y (_ : y ∈ packet x) ↦ test_nonneg (x/y) hm v
  unfold mark
  split
  case isFalse => rw [mul_zero]; exact sum_nonneg hn
  case isTrue h =>
    rw [mul_one]
    obtain ⟨q,σ⟩ := v
    obtain ⟨hv,ho⟩ := h
    change q = none at hv
    subst q
    change ‖σ x‖ ≠ 1 at ho
    have hh : x ∈ packet x := mem_union_left _ (mem_orbit.mpr IsConjRoot.refl)
    obtain ⟨y,hy,he⟩ := packet_reflect σ hh
    refine le_trans ?_ (single_le_sum (f := fun z ↦ test (x/z) m ⟨none,σ⟩) hn hy)
    have hpos := norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)
    apply test_positive σ (a := ‖σ x‖^2) (by positivity) (fun h ↦ ho (by nlinarith))
    rw [map_div₀,he,div_inv_eq_mul,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem quotient_estimate (hx : x ≠ 0) {m : ℕ} (hm : 0 < m) :
    ((m:ℝ)-1)*offFraction x ≤
      (4 * degreeOver cm x:ℝ) * (1+log (m+1:ℝ)+12*m^2*height x) := by
  have H := mean_mono ((mark_light x).const_mul ((m:ℝ)*(m-1:ℝ)))
    (light_sum (s := packet x) fun y _ ↦ test_light (x/y) m)
    (fun v ↦ quotient_charge hx v hm)
  have he : mean A (mark x) = offFraction x := (packet_stats
    (show x ∈ packet x from mem_union_left _ (mem_orbit.mpr IsConjRoot.refl))).2
  rw [mean_const_mul,he,mean_sum] at H
  have hh (y) (hy : y ∈ packet x) :
      mean A (test (x/y) m) ≤ allowance m + 12*(m:ℝ)^3*height x := by
    have h := height_div_le x y
    rw [(packet_stats hy).1] at h
    linarith [mean_test (x/y) m,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (m:ℝ)^3)]
  have hs := H.trans (sum_le_sum hh)
  rw [sum_const,nsmul_eq_mul] at hs
  have hc : (#(packet x):ℝ) ≤ 4 * (degreeOver cm x:ℝ) := by exact_mod_cast card_bound x
  have ht := hs.trans (mul_le_mul_of_nonneg_right hc (add_nonneg (allowance_nonneg m)
    (mul_nonneg (by positivity) (height_nonneg x))))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))
  unfold allowance at ht
  linarith

end TruthMines.Results.CMLehmer
