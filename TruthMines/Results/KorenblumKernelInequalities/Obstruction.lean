module

public import TruthMines.Results.KorenblumKernelInequalities.BergmanWitness

/-!
# An obstruction to the coefficient method for Korenblum's problem

The same finite sequence works at every larger inner radius. The conclusion
concerns only the relaxation on coefficient differences. There is no claim
that the witness is realized by an analytically dominated pair.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TruthMines.Results.KorenblumKernelInequalities

variable {c b : ℝ} {d : ℕ → ℝ}

/-- The kernel conditions propagate outwards even without analytic data. -/
theorem kernel_mono_proof (hc : 0 < c) (hcb : c ≤ b) (hb : b < 1)
    (hsum : Summable (fun k => d k * (b^2)^k)) (hd : KernelTests c d) :
    KernelTests b d := by
  rcases hcb.eq_or_lt with h | hcb
  · exact h ▸ hd
  have hb0 := hc.trans hcb
  have hc1 := hcb.trans hb
  have ht : c^2 < b^2 := by nlinarith
  have ht1 : b^2 < 1 := by nlinarith
  have hx : (fun k : ℕ => (b^2)^k) ∈ closure (mixtures c) := by
    apply circle_interpolation hc hc1 ht ht1 _ (fun _ => le_rfl)
    exact fun k => mul_le_of_le_one_left (by positivity) (beta_bounds hc hc1 ht ht1).2.le
  intro s hs
  have hw := transform_comparison hc ht hd hsum (le_refl 0) hs hx
    (fun k => by positivity) (fun k => le_rfl)
  have he (k : ℕ) : d k * hardy b s k =
      (1+s) * (d k * transformed c 0 s (fun i => (b^2)^i) k) := by
    simp only [hardy, transformed, zero_mul, add_zero, one_mul, add_comm s]
    ring
  simp_rw [he]
  rw [tsum_mul_left]
  exact mul_nonneg (by positivity) hw

open BergmanWitness

/-- The certified cutoff improves the previous rational obstruction at 0.527558. -/
theorem cutoff_bounds_proof : (0.527557251 : ℝ) < 6911 / 13100 ∧
    (6911 / 13100 : ℝ) < 0.527557252 ∧ (6911 / 13100 : ℝ) < 0.527558 := by
  norm_num

/-- A single sequence supported in degrees 0 through 30 passes every kernel,
sharp circle and three-circle test throughout the indicated range, yet its
signed Bergman moment is strictly negative. -/
theorem coefficient_obstruction_proof :
    ∃ d : ℕ → ℝ, (∀ k, 30 < k → d k = 0) ∧ (∑' k, d k / (k + 1 : ℝ)) < 0 ∧
      ∀ c : ℝ, 6911 / 13100 ≤ c → c < 1 →
        KernelTests c d ∧ CircleTests c d ∧ ThreeCircleTests c d := by
  refine ⟨data, fun k hk => data_zero (by simp; omega), bergman_negative, ?_⟩
  intro c hc hc1
  have hc0 : 0 < c := radius_pos.trans_le hc
  exact (kernel_iff_all_tests_proof hc0 hc1 (fun t _ _ => data_summable t)).mp
    (kernel_mono_proof radius_pos hc hc1 (data_summable _) kernel)

end TruthMines.Results.KorenblumKernelInequalities
