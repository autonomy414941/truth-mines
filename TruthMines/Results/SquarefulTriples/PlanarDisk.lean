module

public import TruthMines.Results.SquarefulTriples.PlanarBasis

/-!
# Lattice density in a disk
-/

open Filter MeasureTheory Metric Pointwise Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Planar

variable (b : PlaneBasis) {r : ℝ} {n : ℕ}

def disk (r : ℝ) : Set Dir := {w | ‖place b w‖ ≤ r}

lemma finite_disk (r : ℝ) : (disk b r).Finite := by
  apply Set.Finite.of_finite_image _ (place_inj b).injOn
  apply (ZSpan.setFinite_inter b (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r))).subset
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨mem_closedBall_zero_iff.mpr hw,place_mem b w⟩

lemma count_disk (hn : 0 < n) (r : ℝ) :
    (disk b (n*r)).ncard = Nat.card (closedBall (0 : ℂ) r ∩
      (n : ℝ)⁻¹ • (lattice b : Set ℂ) : Set ℂ) := by
  have hp : (0 : ℝ) < n := by positivity
  have he (z : ℂ) : (n : ℝ)⁻¹ • z ∈ closedBall (0 : ℂ) r ↔ ‖z‖ ≤ n*r := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hp]
  rw [Nat.card_coe_set_eq]
  refine Set.ncard_congr (fun w _ => (n : ℝ)⁻¹ • place b w) ?_ ?_ ?_
  · intro w hw
    exact ⟨(he _).mpr hw,place b w,place_mem b w,rfl⟩
  · intro u v _ _ huv
    have he := congrArg (fun z : ℂ => (n : ℝ) • z) huv
    exact place_inj b (by simpa only [smul_inv_smul₀ hp.ne'] using he)
  · rintro _ ⟨hz,z,hz',rfl⟩
    obtain ⟨w,rfl⟩ := place_onto b hz'
    exact ⟨w,(he _).mp hz,rfl⟩

theorem disk_limit (hr : 0 < r) :
    Tendsto (fun n : ℕ => ((disk b (n*r)).ncard : ℝ) / (n : ℝ)^2) atTop
      (𝓝 (r^2 * π / |Complex.basisOneI.det b|)) := by
  have hf : volume (frontier (closedBall (0 : ℂ) r)) = 0 := by
    rw [frontier_closedBall',Measure.addHaar_sphere]
  have hl := ZLattice.covolume.tendsto_card_div_pow' (lattice b) isBounded_closedBall
    measurableSet_closedBall hf
  have hv : volume.real (closedBall (0 : ℂ) r) = r^2 * π := by
    rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le,ENNReal.coe_toReal]
    rfl
  rw [Complex.finrank_real_complex,covolume b,hv] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [count_disk b hn]

end SquarefulTriples.Planar
