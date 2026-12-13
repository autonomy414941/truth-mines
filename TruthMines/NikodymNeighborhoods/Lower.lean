module

public import TruthMines.NikodymNeighborhoods.Dyadic

/-!
# Divergence at every sufficiently small scale
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.NikodymNeighborhoods

lemma bracket (N : ℕ) {δ : ℝ} (hd : 0 < δ) (h : δ < dyad N) :
    ∃ n ≥ N, dyad (n+1) ≤ δ ∧ δ < dyad n := by
  have H := ((tendsto_nhdsWithin_iff.mp dyad_tendsto).1.eventually_le_const hd).exists
  have hu := Nat.find_spec H
  have hN : N < Nat.find H := by
    by_contra! hle
    exact h.not_ge ((dyad_strict.antitone hle).trans hu)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find H ≠ 0 by omega)
  rw [hn] at hu
  exact ⟨n,by omega,hu,lt_of_not_ge (Nat.find_min H (m := n) (by omega))⟩

lemma between_scales {z : Plane → ℝ} {ε δ R : ℝ} {n : ℕ} (hR : 0 < R)
    (hn : 1 ≤ n) (h : dyad (n+1) ≤ δ) (h' : δ < dyad n)
    (ha : ENNReal.ofReal ((2*R/log 2) / ((n+1:ℕ):ℝ)) ≤ area z ε (dyad (n+1))) :
    ENNReal.ofReal R ≤ weighted z ε δ := by
  have hd := (dyad_pos (n+1)).trans_le h
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  have hl : n * log 2 ≤ log (1/δ) := by
    rw [← log_dyad]
    exact Real.log_le_log (one_div_pos.mpr (dyad_pos n)) (one_div_le_one_div_of_le hd h'.le)
  unfold weighted
  apply le_trans _ (mul_le_mul' (ENNReal.ofReal_le_ofReal hl) (ha.trans (area_mono z ε h)))
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  push_cast
  field_simp
  linarith

/-- For every admissible slope field and every fixed truncation strictly
between zero and one, the logarithmically rescaled area diverges. -/
theorem divergence {z : Plane → ℝ} (hz : IsNikodym z) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    Tendsto (weighted z ε) (𝓝[>] 0) (𝓝 ⊤) := by
  obtain ⟨F⟩ := has_family hz
  apply ENNReal.tendsto_nhds_top
  intro m
  let R := (m:ℝ)+1
  have hr : 0 < R := by unfold R; positivity
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (F.dyadic (show 0 < 2*R/log 2 by positivity) he he')
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (dyad_pos (N+1)))] with δ hd h
  obtain ⟨n,hn,hu,hl⟩ := bracket (N+1) hd h
  have hlt : (m:ℝ≥0∞) < ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff hr]
    exact lt_add_one _
  exact hlt.trans_le (between_scales hr (by omega) hu hl (hN (n+1) (by omega)))

end TruthMines.NikodymNeighborhoods
