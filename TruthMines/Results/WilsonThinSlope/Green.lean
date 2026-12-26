module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Cubature


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

lemma slab_zero (n : ℕ) : 0 ∈ slab n := mem_slab.mpr fun _ => band_zero _

lemma slab_card {n : ℕ} (hn : 2 ≤ n) : (slab n).card = n^3 := by
  have h : slab n = Fintype.piFinset (fun _ : Fin 3 => band n) := by
    ext f
    rw [mem_slab, Fintype.mem_piFinset]
  simp [h, Fintype.card_piFinset, band_card hn]

lemma grid_floor {n : ℕ} (hn : 2 ≤ n) {f : L3 → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h0 : 0 ≤ f 0) (hf : ∀ j ∈ slab n, j ≠ 0 → a ≤ f j) :
    a/2 ≤ gridMean n f := by
  have hn' := cast_pos hn
  have hn₃ : 2 ≤ n^3 := by
    exact hn.trans (Nat.le_self_pow (by decide : 3 ≠ 0) n)
  rw [gridMean, smul_eq_mul, le_inv_mul_iff₀ (by positivity),
    ← Finset.sum_erase_add _ _ (slab_zero n)]
  refine le_add_of_le_of_nonneg (le_trans ?_
    (Finset.card_nsmul_le_sum _ f a fun j hj => hf j (Finset.mem_erase.mp hj).2
      (Finset.mem_erase.mp hj).1)) h0
  rw [nsmul_eq_mul, Finset.card_erase_of_mem (slab_zero n), slab_card hn,
    Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_pow]
  nlinarith [mul_nonneg (sub_nonneg.mpr (show 2 ≤ (n:ℝ)^3 by exact_mod_cast hn₃)) ha]

lemma one_wave (t : ℝ) : (2*Real.sin (t/2))^2 ≤ 4 := by
  rw [mul_pow]
  nlinarith [Real.sin_sq_add_cos_sq (t/2), sq_nonneg (Real.cos (t/2))]

lemma disp₃_le (y : Y) : disp₃ y ≤ 12 := by
  rw [show (12:ℝ) = 3*4 by norm_num]
  simpa [disp₃] using Finset.sum_le_card_nsmul Finset.univ
    (fun t => (2*Real.sin (y t/2))^2) 4 (fun _ _ => one_wave _)

lemma dispersion_le (p : X) : dispersion p ≤ 16 := by
  rw [show (16:ℝ) = 4*4 by norm_num]
  simpa [Axis, dispersion] using Finset.sum_le_card_nsmul Finset.univ
    (fun t => (2*Real.sin (p t/2))^2) 4 (fun _ _ => one_wave _)

lemma green_strict {n : ℕ} (hn : 2 ≤ n) {j : L3} (hj : j ∈ slab n) (h0 : j ≠ 0) :
    0 < disp₃ (foot n j) := by
  obtain ⟨c,hc,_,hs⟩ := sinc_floor
  have h := span_pos hn j
  rw [span_eq hn h0] at h
  exact (pow_pos (mul_pos hc h) _).trans_le (disp₃_lower hc hs (foot_le hn hj))

def gPart (n : ℕ) := gridMean n (green₃ n)
def gLimit := ∫ y in cube, (disp₃ (rays y))⁻¹

lemma gPart_lower {n : ℕ} (hn : 2 ≤ n) : 1/24 ≤ gPart n := by
  rw [show (1:ℝ)/24 = (1/12)/2 by norm_num]
  refine grid_floor hn (by norm_num) (by simp) ?_
  intro j hj h0
  rw [green₃, ← one_div]
  exact one_div_le_one_div_of_le (green_strict hn hj h0) (disp₃_le _)

lemma gPart_lim : Tendsto gPart atTop (𝓝 gLimit) := by
  obtain ⟨c,hc,_,hs⟩ := sinc_floor
  apply grid_limit green₃ (fun y => (disp₃ (rays y))⁻¹) (A := (c^2)⁻¹) (by positivity)
  · intro n hn j hj
    by_cases h0 : j = 0
    · rw [h0, green_zero, abs_zero]
      positivity
    rw [green₃, abs_of_pos (inv_pos.mpr (green_strict hn hj h0)), div_eq_mul_inv,
      ← mul_inv, span_eq hn h0, ← mul_pow]
    exact inv_anti₀ (by rw [← span_eq hn h0]; exact pow_pos (mul_pos hc (span_pos hn j)) 2)
      (disp₃_lower hc hs (foot_le hn hj))
  · intro y hy h0
    have hd : Continuous disp₃ := by unfold disp₃; fun_prop
    exact (hd.continuousAt.tendsto.comp (foot_limit y)).inv₀ (rays_disp hy h0).ne'

lemma gLimit_pos : 0 < gLimit :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/24)
    (ge_of_tendsto gPart_lim (by
      filter_upwards [eventually_ge_atTop 2] with _ hn using gPart_lower hn))

lemma limit_bound {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {a : E}
    (h : Tendsto f atTop (𝓝 a)) : ∃ C : ℝ, 0 < C ∧ ∀ n, ‖f n‖ ≤ C := by
  have hh := h.norm
  rw [← Nat.cofinite_eq_atTop] at hh
  obtain ⟨C,hC⟩ := hh.bddAbove_range_of_cofinite
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun n => (hC (mem_range_self n)).trans (le_max_left _ _)⟩
end

end TruthMines.Results.WilsonThinSlope
