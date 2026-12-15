module

public import TruthMines.NikodymNeighborhoods.Upper
public import TruthMines.NikodymNeighborhoods.Lower

/-!
# Sharp logarithmic behavior for Euclidean neighborhoods

The divergence holds for every admissible field. The failure of
any prescribed divergent gain holds along a single sequence of
radii simultaneously for all fixed positive truncations.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.NikodymNeighborhoods

def neighborhood (δ : ℝ) (S : Set Plane) : Set Plane :=
  {u | ∃ p ∈ S, √((u.1-p.1)^2 + (u.2-p.2)^2) < δ}

def scaledArea (z : Plane → ℝ) (ε δ : ℝ) :=
  ENNReal.ofReal (log (1/δ)) * volume (neighborhood δ (truncated z ε))

lemma neighborhood_subset (S : Set Plane) (δ : ℝ) :
    neighborhood δ S ⊆ thickening δ S := by
  rintro u ⟨p,hp,hd⟩
  apply mem_thickening_iff.mpr
  refine ⟨p,hp,?_⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
  exact ⟨(Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans_lt hd,
    (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans_lt hd⟩

lemma euclidean_upper (z : Plane → ℝ) (ε δ : ℝ) : scaledArea z ε δ ≤ weighted z ε δ := by
  apply mul_le_mul_right _ _
  exact measure_mono (neighborhood_subset _ _)

lemma euclidean_lower (z : Plane → ℝ) (ε : ℝ) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1/2) :
    weighted z ε (δ/2) ≤ 2 * scaledArea z ε δ := by
  have hh : log (1/(δ/2)) ≤ 2 * log (1/δ) := by
    have H := Real.log_le_log (show (0:ℝ)<2 by norm_num)
      (show 2 ≤ 1/δ by field_simp; linarith)
    rw [show 1/(δ/2) = 2*(1/δ) by ring,Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hh' : ENNReal.ofReal (log (1/(δ/2))) ≤ 2 * ENNReal.ofReal (log (1/δ)) := by
    apply (ENNReal.ofReal_le_ofReal hh).trans
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
  unfold scaledArea weighted
  rw [← mul_assoc]
  apply mul_le_mul' hh'
  apply measure_mono
  intro u hu
  obtain ⟨p,hp,h⟩ := mem_thickening_iff.mp hu
  refine ⟨p,hp,(Real.sqrt_lt' hd).mpr ?_⟩
  have h1 := pow_lt_pow_left₀ (abs_fst h) (abs_nonneg _) (by decide : 2 ≠ 0)
  have h2 := pow_lt_pow_left₀ (abs_snd h) (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at h1 h2
  nlinarith

theorem euclidean_divergence {z : Plane → ℝ} (hz : IsNikodym z) {ε : ℝ}
    (he : 0 < ε) (he' : ε < 1) : Tendsto (scaledArea z ε) (𝓝[>] 0) (𝓝 ⊤) := by
  have ht : Tendsto (fun δ : ℝ => δ/2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).div_const 2
    filter_upwards [self_mem_nhdsWithin] with δ hd
    exact div_pos hd (by norm_num)
  apply ENNReal.tendsto_nhds_top
  intro n
  have H := (divergence hz he he').comp ht
  have hu := (tendsto_order.mp H).1 (2 * (n:ℝ≥0∞)) (by finiteness)
  filter_upwards [hu,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with δ h hd hd'
  by_contra! hle
  exact h.not_ge ((euclidean_lower z ε hd hd').trans (mul_le_mul_right hle _))

theorem euclidean_sharp (G : ℝ → ℝ) (hG : Tendsto G (𝓝[>] 0) atTop) :
    ∃ (z : Plane → ℝ) (δ : ℕ → ℝ), IsNikodym z ∧ Measurable z ∧ (∀ p, |z p| ≤ 2) ∧
    StrictAnti δ ∧ Tendsto δ atTop (𝓝[>] 0) ∧
    ∀ ε > 0, Tendsto (fun j => scaledArea z ε (δ j) / ENNReal.ofReal (G (δ j))) atTop (𝓝 0) := by
  obtain ⟨z,δ,hz,hm,hb,hδ,ht,H⟩ := sharp G hG
  refine ⟨z,δ,hz,hm,hb,hδ,ht,?_⟩
  intro ε he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (H ε he)
    (fun _ => bot_le) (fun j => ENNReal.div_le_div_right (euclidean_upper z ε (δ j)) _)

end TruthMines.NikodymNeighborhoods
