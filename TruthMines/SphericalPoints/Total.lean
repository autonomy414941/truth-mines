import TruthMines.SphericalPoints.Distribution

/-!
# Summing all coefficient triples and undoing the change of height
-/

open Finset SquarefulTriples Real

noncomputable section

namespace SphericalPoints

variable {s : Signature} {B : ℝ}

lemma stratum_sum (s : Signature) (B : ℝ) :
    HasSum (fun f : Form => (#(stratum s B f) : ℝ)) (#(s.points B) : ℝ) := by
  let S := (s.points B).image (label s)
  have he : #(s.points B) = ∑ f ∈ S, #(stratum s B f) :=
    card_eq_sum_card_fiberwise (f := label s) (fun _ ht => mem_image_of_mem _ ht)
  rw [he,Nat.cast_sum]
  apply hasSum_sum_of_ne_finset_zero
  intro f hf
  have h : stratum s B f = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨ht,he'⟩ := mem_stratum.mp ht
    exact hf (mem_image.mpr ⟨t,ht,he'⟩)
  simp [h]

lemma total_error (s : Signature) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T →
      |(#(s.points (T^heightPower s)) : ℝ) / (T^radiusPower s)^2 - constant s| ≤
        K * T^(-(gain s / 2)) := by
  obtain ⟨K,hK,h⟩ := finite_error s
  refine ⟨K,hK,?_⟩
  intro T hT
  have he := ((stratum_sum s (T^heightPower s)).div_const ((T^radiusPower s)^2)).sub
    (summable_coefficient s).hasSum
  rw [constant,← he.tsum_eq,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm he.summable.norm).trans ?_
  simpa only [Real.norm_eq_abs,normalized] using!
    (Real.tsum_le_of_sum_le (fun f => abs_nonneg (normalized s T f - coefficient s f)) (h T hT))

lemma scaled_height (s : Signature) (hB : 1 ≤ B) :
    ((B^(heightPower s : ℝ)⁻¹)^radiusPower s)^2 = B^(2/(s.m : ℝ)) := by
  have hb := zero_lt_one.trans_le hB
  have hr := radiusPower_pos s
  have hm := s.mpos
  rw [← pow_mul,← Real.rpow_mul_natCast hb.le]
  congr 1
  unfold heightPower
  push_cast
  field_simp

theorem saving (s : Signature) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B →
      |(#(s.points B) : ℝ) - constant s * B^(2/(s.m : ℝ))| ≤ K * B^(2/(s.m : ℝ)-δ) := by
  obtain ⟨K,hK,h⟩ := total_error s
  have hp := heightPower_pos s
  have hg := gain_pos s
  refine ⟨(heightPower s : ℝ)⁻¹ * (gain s/2),by positivity,K,hK,?_⟩
  intro B hB
  have hb := zero_lt_one.trans_le hB
  have ht := Real.one_le_rpow hB (by positivity : (0 : ℝ) ≤ (heightPower s : ℝ)⁻¹)
  have he := h _ ht
  have hq : 0 < B^(2/(s.m : ℝ)) := by positivity
  rw [Real.rpow_inv_natCast_pow hb.le hp.ne',scaled_height s hB,div_sub' hq.ne',
    mul_comm _ (constant s),abs_div,abs_of_pos hq,div_le_iff₀ hq] at he
  refine he.trans_eq ?_
  rw [← Real.rpow_mul hb.le,mul_assoc,← Real.rpow_add hb,mul_neg,add_comm,sub_eq_add_neg]

end SphericalPoints
