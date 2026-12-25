module

public import TruthMines.Results.NikodymNeighborhoods.BlockArea

/-!
# Uniform bounds between successive blocks
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

variable {k : ℕ} {δ : ℝ}

lemma log_size (k : ℕ) : (k:ℝ) ≤ log ((4:ℝ)^k) := by
  have h₄ : 1 ≤ log 4 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at H
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith
  rw [Real.log_pow]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h₄

lemma logs (hlo : radius (k+2) ≤ δ) (hhi : δ ≤ radius (k+1)) :
    (k:ℝ) ≤ log (log (1/δ)) ∧ (size k:ℝ) ≤ log (1/δ) ∧ log (1/δ) ≤ 16 * size k := by
  have hd := (radius_pos _).trans_le hlo
  have h₂ : (1:ℝ)/2 ≤ log 2 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at H
    linarith
  have h₂' : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hs : 0 < (size k:ℝ) := by exact_mod_cast size_pos k
  have hl : (size k:ℝ) ≤ log (1/δ) := by
    have H := Real.log_le_log (one_div_pos.mpr (radius_pos _)) (one_div_le_one_div_of_le hd hhi)
    rw [radius,log_dyad] at H
    have hb : (3:ℝ) * size k ≤ bits (k+1) := by
      exact_mod_cast (show 3 * size k ≤ bits (k+1) by rw [bits_succ]; omega)
    nlinarith
  refine ⟨?_,hl,?_⟩
  · apply le_trans _ (Real.log_le_log hs hl)
    simpa [size] using log_size k
  have H := Real.log_le_log (one_div_pos.mpr hd) (one_div_le_one_div_of_le (radius_pos _) hlo)
  rw [radius,log_dyad] at H
  have hb : (bits (k+2):ℝ) ≤ 16*size k := by
    exact_mod_cast (show bits (k+2) ≤ 16*size k by unfold bits; rw [size_succ,size_succ]; omega)
  exact H.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) h₂').trans hb)

namespace Schedule

variable (s : Schedule)

theorem scaled_between {ε R : ℝ} (hR : 0 ≤ R) (h : s.Visible ε k)
    (h' : s.Visible ε (k+1)) (hlo : radius (k+3) ≤ δ) (hhi : δ ≤ radius (k+2)) :
    scaledLines s.velocity ε R δ ≤ ENNReal.ofReal (80 * spread R * s.count (k+1)) := by
  apply (mul_le_mul' (ENNReal.ofReal_le_ofReal (logs hlo hhi).2.2)
    ((measure_mono (neighborhood_subset _ _)).trans (s.area_pair hR h h' hhi))).trans
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hs : 0 < (size (k+1):ℝ) := by exact_mod_cast size_pos _
  apply le_of_eq
  congr 1
  field_simp
  ring

theorem whole_null (hsmall : Tendsto (fun k => (s.count k:ℝ) / size k) atTop (𝓝 0)) :
    volume (whole s.velocity) = 0 := by
  have H (ε R : ℝ) (he : 0 < ε) (hR : 0 ≤ R) : volume (both s.velocity ε R) = 0 := by
    have hh := hsmall.comp (tendsto_add_atTop_nat 1)
    have h0 : Tendsto (fun k => ENNReal.ofReal (5 * spread R * s.count (k+1) / size (k+1)))
        atTop (𝓝 0) := by
      simpa [Function.comp_def,← mul_div_assoc] using
        ENNReal.tendsto_ofReal (hh.const_mul (5 * spread R))
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto h0
    filter_upwards [s.visible he,(tendsto_add_atTop_nat 1).eventually (s.visible he)]
      with j hj hj'
    exact (measure_mono (self_subset_thickening (radius_pos (j+2)) _)).trans
      (s.area_pair hR hj hj' le_rfl)
  apply measure_mono_null (t := ⋃ m : ℕ, ⋃ n : ℕ, both s.velocity (1/((m:ℝ)+1)) n)
  · rintro q ⟨p,hp,t,ht,rfl⟩
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (abs_pos.mpr ht)
    obtain ⟨n,hn⟩ := exists_nat_gt |t|
    exact mem_iUnion₂.mpr ⟨m,n,p,hp,t,⟨hm.le,hn.le⟩,rfl⟩
  exact measure_iUnion_null fun _ => measure_iUnion_null fun _ => H _ _ (by positivity)
    (Nat.cast_nonneg _)

theorem isNikodym (hsmall : Tendsto (fun k => (s.count k:ℝ) / size k) atTop (𝓝 0)) :
    IsNikodym s.velocity := by
  refine ⟨s.measurable_velocity.aemeasurable,measure_mono_null ?_ (s.whole_null hsmall)⟩
  rintro q ⟨p,hp,t,ht,rfl⟩
  exact ⟨p,hp,t,ht.1.ne',rfl⟩

end Schedule

end TruthMines.Results.NikodymNeighborhoods.Uniform
