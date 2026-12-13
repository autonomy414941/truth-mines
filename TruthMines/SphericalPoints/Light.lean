import TruthMines.SphericalPoints.Tail
import TruthMines.SquarefulTriples.Geometric

/-!
# Small residual coefficients

There are at most T³ labels of product at most T. The choice of radius
makes the normalized error per label at most 3^degree / T^4.
-/

open Finset SquarefulTriples Real

noncomputable section

namespace SphericalPoints

variable {s : Signature} {T : ℝ} {S : Finset Form}

lemma power_scale (s : Signature) (hT : 1 ≤ T) :
    (T^radiusPower s)^(3/2 : ℝ) = (T^(degree s+4))^3 := by
  have ht := zero_lt_one.trans_le hT
  rw [radiusPower,mul_comm 2,pow_mul,← Real.rpow_natCast_mul (by positivity),
    show (↑(2 : ℕ) : ℝ) * (3/2) = ↑(3 : ℕ) by norm_num,Real.rpow_natCast]

lemma per_label (s : Signature) (hT : 1 ≤ T) (f : Form) (hf : (f.weight : ℝ) ≤ T) :
    |normalized s T f - coefficient s f| ≤ 3^degree s / T^4 := by
  have ht := zero_lt_one.trans_le hT
  by_cases hr : Reduced s f
  · have h := (uniform_count s).choose_spec (eqn f) (T^radiusPower s) (by positivity)
    rw [power_scale _ hT,← pow_mul] at h
    have hb : (eqn f).W ≤ 3*T := by rw [weight_eq]; linarith
    rw [normalized, stratum_card hr, coefficient, ite_eq_left hr, div_sub' (by positivity),
      mul_comm _ (leading s (eqn f)),abs_div,abs_of_pos (by positivity : 0 < (T^radiusPower s)^2)]
    calc
      _ ≤ ((3*T)^degree s * (T^(degree s+4))^3) / (T^radiusPower s)^2 := by
        exact div_le_div_of_nonneg_right (h.trans (by rw [← degree]; gcongr; exact (eqn f).pos.le)) (sq_nonneg _)
      _ = _ := by
        rw [radiusPower,mul_comm 2 (degree s + 4),pow_mul T,mul_pow,pow_add T]
        field_simp
  · simp only [normalized,stratum_empty hr,card_empty,Nat.cast_zero,zero_div,
      coefficient,ite_eq_right hr,sub_zero,abs_zero]
    positivity

lemma light (s : Signature) (hT : 1 ≤ T) (hS : ∀ f ∈ S, (f.weight : ℝ) ≤ T) :
    ∑ f ∈ S, |normalized s T f - coefficient s f| ≤ 3^degree s / T := by
  have ht := zero_lt_one.trans_le hT
  refine (sum_le_sum (fun f hf => per_label s hT f (hS f hf))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ T^3 * (3^degree s / T^4) := mul_le_mul_of_nonneg_right (labels_bound hT hS) (by positivity)
    _ = _ := by field_simp

end SphericalPoints
