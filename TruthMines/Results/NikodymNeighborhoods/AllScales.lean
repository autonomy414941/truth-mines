module

public import TruthMines.Results.NikodymNeighborhoods.Gauge

/-!
# Bounds at all sufficiently small radii

The inner radius can shrink with the neighborhood thickness. A single
field works for every fixed multiplier of this inner radius and
every fixed outer radius. Its entire punctured lines form a null set.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

variable {U F : ℝ → ℝ} (hu : ∀ x ≥ 1, 1 ≤ U x) (hf : ∀ x ≥ 1, 0 < F x)
  (hU : MonotoneOn U (Ici 1)) (hF : MonotoneOn F (Ici 1))

include hu hf hU hF in
private lemma between (s : Schedule) {k : ℕ} {ε R δ : ℝ} (hR : 0 ≤ R)
    (h : speed U k / s.v k ≤ ε/2) (h' : speed U (k+1) / s.v (k+1) ≤ ε/2)
    (hlo : radius (k+3) ≤ δ) (hhi : δ ≤ radius (k+2)) :
    scaledLines s.velocity (ε / U (log (1/δ))) R δ / ENNReal.ofReal (F (log (1/δ))) ≤
      ENNReal.ofReal (80 * spread R * ((s.count (k+1):ℝ) / target F (k+1))) := by
  obtain ⟨hl,hh⟩ := (logs hlo hhi).2
  have hX := (one_le_size (k+1)).trans hl
  have hu₁ : log (1/δ) ≤ 64*size k := by
    rw [size_succ,Nat.cast_mul,Nat.cast_ofNat] at hh
    linarith
  have hu₂ : log (1/δ) ≤ 64*size (k+1) := by linarith [one_le_size (k+1)]
  have he := s.scaled_between hR (s.reach hu hU hX hu₁ h) (s.reach hu hU hX hu₂ h') hlo hhi
  have hp : 0 < target F (k+1) := hf _ (one_le_size (k+1))
  have hm : target F (k+1) ≤ F (log (1/δ)) := hF (one_le_size (k+1)) hX hl
  rw [← mul_div_assoc,ENNReal.ofReal_div_of_pos hp]
  exact (ENNReal.div_le_div_right he _).trans
    (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hm) _)

include hu hf hU hF in
private lemma uniform_limit (s : Schedule)
    (hs : Tendsto (fun k => speed U k / s.v k) atTop (𝓝 0))
    (ht : Tendsto (fun k => (s.count k:ℝ) / target F k) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun δ => scaledLines s.velocity (ε / U (log (1/δ))) R δ /
      ENNReal.ofReal (F (log (1/δ)))) (𝓝[>] 0) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro b hb
  have h₀ : Tendsto (fun k =>
      ENNReal.ofReal (80 * spread R * ((s.count k:ℝ) / target F k))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (ht.const_mul (80 * spread R))
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((hs.eventually_le_const (show 0 < ε/2 by positivity)).and (h₀.eventually_le_const hb))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (radius_pos (N+2)))] with δ hd hd'
  obtain ⟨m,hm,hl,hh⟩ := scale_bracket radius_strict radius_tendsto (N+2) hd hd'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
  exact (between hu hf hU hF s hR (hN k (by omega)).1 (hN (k+1) (by omega)).1 hl
    hh.le).trans (hN (k+1) (by omega)).2

include hu hf hU hF in
theorem all_scales
    (hs : Summable (fun k : ℕ => U (64 * 4^k) / F (4^k)))
    (ht : Summable (fun k : ℕ => U (64 * 4^k) / 4^k)) :
    ∃ z : Plane → ℝ, IsNikodym z ∧ Measurable z ∧ (∀ p, |z p| ≤ 4) ∧ volume (whole z) = 0 ∧
      ∀ ε > 0, ∀ R ≥ 0, Tendsto (fun δ => scaledLines z (ε / U (log (1/δ))) R δ /
        ENNReal.ofReal (F (log (1/δ)))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨s,h₁,h₂,h₃⟩ := select hu hf hF (by simpa [speed,target,size] using hs)
    (by simpa [speed,size] using ht)
  exact ⟨s.velocity,s.isNikodym h₂,s.measurable_velocity,s.velocity_bound,s.whole_null h₂,
    uniform_limit hu hf hU hF s h₁ h₃⟩

end TruthMines.Results.NikodymNeighborhoods.Uniform
