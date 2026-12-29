module

public import TruthMines.Results.SquarefulTriples.Statement
public import TruthMines.Results.SquarefulTriples.MomentSlices

/-!
# Integral constants of the additive convolution
-/

open Filter Finset Real Topology MeasureTheory

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {p : ℕ} {r : ℝ}

lemma kernel_continuous (p : ℕ) (hr : 0 ≤ r) :
    Continuous (fun u : ℝ => (1-u^p)^r) := by
  exact (continuous_const.sub (continuous_id.pow _)).rpow_const (by intro; exact .inr hr)

lemma kernel_integrable (p : ℕ) (hr : 0 ≤ r) :
    IntervalIntegrable (fun u : ℝ => (1-u^p)^r) volume 0 1 :=
  (kernel_continuous p hr).intervalIntegrable _ _

lemma kernel_pos (hp : 0 < p) (hr : 0 ≤ r) : 0 < kernel p r := by
  refine intervalIntegral.integral_pos zero_lt_one (kernel_continuous p hr).continuousOn
    (fun u hu => rpow_nonneg (slice_limits ⟨hu.1.le,hu.2⟩ p).1 _) ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
  simp [zero_pow hp.ne']

lemma kernel_le (p : ℕ) (hr : 0 ≤ r) : kernel p r ≤ 1 := by
  have h := intervalIntegral.integral_mono_on zero_le_one (kernel_integrable p hr)
    (intervalIntegrable_const (c := (1:ℝ)))
    (fun u hu => rpow_le_one (slice_limits hu p).1 (slice_limits hu p).2 hr)
  simpa [kernel] using h

lemma kernel_scaled (p : ℕ) (hr : 0 ≤ r) (a : ℝ) :
    IntervalIntegrable (fun u : ℝ => a * (1-u^p)^r) volume 0 1 :=
  (kernel_integrable p hr).const_mul a

end SquarefulTriples.Hyperbola
