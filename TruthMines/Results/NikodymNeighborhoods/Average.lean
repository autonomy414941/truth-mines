module

public import TruthMines.Results.NikodymNeighborhoods.Kernel

/-!
# Summing the overlap contributions across scales
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

namespace Family

variable {z : Plane → ℝ} (F : Family z)

lemma term_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ p ∈ F.S, ENNReal.ofReal ((2:ℝ)^(n+1)) * F.μ (F.near p (dyad n))
      ≤ ENNReal.ofReal (η/2) := by
  obtain ⟨d,hd,H⟩ := F.density (show 0 < η/32 by positivity)
  filter_upwards [(tendsto_nhdsWithin_iff.mp dyad_tendsto).1.eventually_lt_const hd] with n hn
  intro p hp
  apply (mul_le_mul_right (H p hp _ (dyad_pos _) hn) _).trans
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  unfold dyad
  rw [pow_succ]
  field_simp
  ring

theorem sublinear {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ p ∈ F.S,
      (∫⁻ q, F.kernel p q n ∂F.μ) ≤ ENNReal.ofReal (η*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (F.term_small hη)
  let C := (2:ℝ)^(N+1)
  have hc : 0 < C := by unfold C; positivity
  have H (p : Plane) (hp : p ∈ F.S) (n : ℕ) (hn : N ≤ n) :
      (∫⁻ q, F.kernel p q n ∂F.μ) ≤ ENNReal.ofReal (C+(η/2)*n) := by
    induction n, hn using Nat.le_induction with
    | base =>
      apply (F.kernel_avg_bound p N).trans
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
    | succ n hn ih =>
      rw [kernel_avg_succ]
      apply (add_le_add ih (hN n hn p hp)).trans
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      push_cast
      linarith
  filter_upwards [eventually_ge_atTop N, tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (2*C/η)] with n hn h
  intro p hp
  apply (H p hp n hn).trans
  apply ENNReal.ofReal_le_ofReal
  linarith [(div_le_iff₀ hη).mp h]

theorem small_pairs {η ε : ℝ} (hη : 0 < η) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n in atTop,
      (∫⁻ p, ∫⁻ q, volume (tube F.v ε (dyad n) p ∩ tube F.v ε (dyad n) q) ∂F.μ ∂F.μ)
        ≤ ENNReal.ofReal (η*n*(dyad n)^2) := by
  filter_upwards [F.sublinear (show 0 < η/64 by positivity)] with n hn
  apply le_trans (b := ∫⁻ _ : Plane, ENNReal.ofReal (η*n*(dyad n)^2) ∂F.μ)
  · apply lintegral_mono_ae
    filter_upwards [F.supported] with p hp
    apply (lintegral_mono (μ := F.μ) (fun q => F.overlap_kernel hp q he he' n)).trans
    rw [lintegral_const_mul _ (F.kernel_measurable p n)]
    apply (mul_le_mul_right (hn p hp) _).trans
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    ring
  rw [lintegral_const]
  exact mul_le_of_le_one_right (by positivity) F.mass_le

end Family

end TruthMines.Results.NikodymNeighborhoods
