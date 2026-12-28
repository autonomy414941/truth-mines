module

public import TruthMines.Results.IntegralTwists.Height

/-!
# An integral determinant bound independent of the twist height

In a dyadic interval of heights the four coordinates in two
collisions approximate a rank-one matrix. In each product one
factor's size pays for the other factor's error. Only the ratio of
the two extraction scales remains.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

def distortion (a b : ℝ) := a/b + b/a

lemma distortion_comm (a b : ℝ) : distortion a b = distortion b a := add_comm ..

lemma distortion_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 1 ≤ distortion a b := by
  unfold distortion
  rcases le_total a b with h | h
  · exact le_add_of_nonneg_of_le (by positivity) ((one_le_div ha).mpr h)
  · exact le_add_of_le_of_nonneg ((one_le_div hb).mpr h) (by positivity)

variable {A C B H G a b x z s t : ℝ}

private lemma product_gap (hA : 0 < A) (hC : 0 < C) (hB : 1 ≤ B)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hH : B ≤ H) (hH' : H ≤ 2*B)
    (hG : B ≤ G) (hG' : G ≤ 2*B)
    (hx : |x - A*(H*a)| * (H*a) ≤ C) (hz : |z - A*(G*b)| * (G*b) ≤ C) :
    |x*z - A^2*H*G*a*b| ≤ 2*C*(A+C) * distortion a b := by
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  have hB' := zero_lt_one.trans_le hB
  have hH₀ := hB'.trans_le hH
  have hG₀ := hB'.trans_le hG
  have hx' : |x - A*(H*a)| ≤ C/(B*a) :=
    (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hH ha'.le) (abs_nonneg _)).trans hx)
  have hz' : |z - A*(G*b)| ≤ C/(B*b) :=
    (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hG hb'.le) (abs_nonneg _)).trans hz)
  have hzu : |z| ≤ (A+C)*(2*B*b) := by
    have hu : 1 ≤ G*b := one_le_mul_of_one_le_of_one_le (hB.trans hG) hb
    have hh := (le_mul_of_one_le_right (abs_nonneg _) hu).trans hz
    have hf := abs_sub_abs_le_abs_sub z (A*(G*b))
    rw [abs_of_pos (by positivity : 0 < A*(G*b))] at hf
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hG' hb'.le) (by positivity : 0 ≤ A+C))
    rw [add_mul]
    linarith [le_mul_of_one_le_right hC.le hu]
  have hxu : |A*(H*a)| ≤ (A+C)*(2*B*a) := by
    rw [abs_of_pos (by positivity)]
    exact mul_le_mul (le_add_of_nonneg_right hC.le)
      (mul_le_mul_of_nonneg_right hH' ha'.le) (by positivity) (by positivity)
  calc
    _ = |(x-A*(H*a))*z + A*(H*a)*(z-A*(G*b))| := by congr 1; ring
    _ ≤ _ := abs_add_le ..
    _ ≤ C/(B*a) * ((A+C)*(2*B*b)) + ((A+C)*(2*B*a)) * (C/(B*b)) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hx' hzu (abs_nonneg _) (by positivity))
        (mul_le_mul hxu hz' (abs_nonneg _) (by positivity))
    _ = _ := by unfold distortion; field_simp; ring

lemma determinant_gap (hA : 0 < A) (hC : 0 < C) (hB : 1 ≤ B)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hH : B ≤ H) (hH' : H ≤ 2*B)
    (hG : B ≤ G) (hG' : G ≤ 2*B)
    (hx : |x - A*(H*a)| * (H*a) ≤ C) (hz : |z - A*(H*b)| * (H*b) ≤ C)
    (hs : |s - A*(G*a)| * (G*a) ≤ C) (ht : |t - A*(G*b)| * (G*b) ≤ C) :
    |x*t - z*s| ≤ 4*C*(A+C) * distortion a b := by
  have hf := product_gap hA hC hB ha hb hH hH' hG hG' hx ht
  have hg := product_gap hA hC hB hb ha hH hH' hG hG' hz hs
  rw [distortion_comm b, mul_right_comm (A^2*H*G) b a, abs_sub_comm] at hg
  exact (abs_sub_le _ _ _).trans ((add_le_add hf hg).trans_eq (by ring))

end IntegralTwists
