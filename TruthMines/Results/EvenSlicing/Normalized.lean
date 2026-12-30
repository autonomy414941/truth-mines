module

public import TruthMines.Results.EvenSlicing.Reconstruction
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Normalization with a universal constant per order
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.Analysis.SlicedTransport

open TruthMines.Core.MeasureTheory.OrthogonalHaar

namespace Slice

variable {d j : ℕ} [NeZero d] (A : Slice d j)

/-- Signed inverse of the moving-plane average at scale r. -/
def inverse (r : ℝ) : Operator d := (A.factor r)⁻¹ • stencil d j r

lemma inverse_apply (r : ℝ) (f : Test d) (x : Space d) :
    A.inverse r f x = (A.factor r)⁻¹ * stencil d j r f x := rfl

lemma inverse_one (r : ℝ) : A.inverse r 1 = 0 := by
  simp only [inverse, LinearMap.smul_apply, stencil_one A.hj, smul_zero]

lemma inverse_vanishes {r : ℝ} (hr : 0 ≤ r) {f : Test d} {B : ℝ} (hf : vanishes f B) :
    vanishes (A.inverse r f) (B+r) := by
  intro x hx
  rw [inverse_apply, stencil_vanishes A.hj hr hf _ hx, mul_zero]

lemma inverse_comm (r s : ℝ) (f : Test d) :
    A.inverse r (A.inverse s f) = A.inverse s (A.inverse r f) := by
  simp only [inverse, LinearMap.smul_apply, map_smul]
  rw [stencil_comm, smul_comm]

lemma inverse_fiber {f k : Test d} {B : ℝ} (hf : vanishes f B)
    (hk : ∀ x, k x = fiber A.V f x) {r : ℝ} (hr : 0 < r) (x : Space d) :
    A.inverse r k x = fiber A.V (A.inverse r f) x := by
  rw [inverse_apply, stencil_fiber A.V hf hk A.hj hr.le, inverse, LinearMap.smul_apply,
    fiber_smul]

lemma inverse_bounds {r : ℝ} (hr : 0 < r) {f : Test d} {B : ℝ} (hB : 0 ≤ B)
    (hf : vanishes f B) {x : Space d} {a b : ℝ}
    (h : ∀ z : Space d, ‖z‖ ≤ r → f (x+z) ∈ Icc a b) :
    fiber A.V (A.inverse r f) x ∈ Icc a b := by
  have he := A.fiber_bounds hr.le hB hf h
  have hp := A.factor_pos hr
  rw [inverse, LinearMap.smul_apply, fiber_smul]
  exact ⟨(le_inv_mul_iff₀ hp).mpr he.1, (inv_mul_le_iff₀ hp).mpr he.2⟩

private lemma factorial_bound (j : ℕ) :
    (j : ℝ)^j ≤ (4:ℝ)^j * j.factorial := by
  have h := Real.pow_div_factorial_le_exp j (by positivity) j
  have e : Real.exp j ≤ (4:ℝ)^j := by
    simpa only [mul_one] using (show Real.exp (j * 1) ≤ (4:ℝ)^j by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (by linarith [Real.exp_one_lt_three]) _)
  exact (div_le_iff₀ (by positivity)).mp (h.trans e)

lemma scale_bound (hj : 0 < j) (r : ℝ) :
    r^(2*j) ≤ (4:ℝ)^j * ((j.factorial:ℝ) * step j r ^ j) := by
  rw [pow_mul, ← step_eq hj r, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (factorial_bound _) (pow_nonneg (step_nn _ _) _)

lemma factor_bound (r : ℝ) :
    unitVolume A.V * (2^j * r^(2*j)) ≤ 64^(2*j+1) * A.factor r := by
  have hj := A.hj
  have hvol := unitVolume_pos A.V
  have hm := moment_lower A.V (by omega : 0 < 2*j) A.hv A.hd
  have m : (2:ℝ)^j * 4^j ≤ 64^(2*j+1) * moment A.V (2*j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (64:ℝ)^(2*j+1)))
    rw [pow_succ, pow_succ (1/4:ℝ), pow_mul, pow_mul, pow_mul]
    have h : (8:ℝ)^j ≤ 64^j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    convert h.trans (show (64:ℝ)^j ≤ 16 * 64^j by nlinarith [show 0 ≤ (64:ℝ)^j by positivity])
      using 1
    · rw [← mul_pow]; norm_num
    · rw [show ∀ x y z : ℝ, x * 64 * (y * (z * (1/4))) = 16 * (x*y*z) by
           intro x y z; ring, ← mul_pow, ← mul_pow]
      norm_num
  have hst := step_nn j r
  calc
    _ ≤ unitVolume A.V * (2^j * ((4:ℝ)^j * (j.factorial * step j r^j))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (scale_bound hj r) (by positivity))
        hvol.le
    _ = unitVolume A.V * (j.factorial * step j r^j) * (2^j * 4^j) := by ring
    _ ≤ unitVolume A.V * (j.factorial * step j r^j) *
        (64^(2*j+1) * moment A.V (2*j)) := mul_le_mul_of_nonneg_left m (by positivity)
    _ = _ := by unfold factor; ring

lemma inverse_bound {r : ℝ} (hr : 0 < r) (f : Test d) (x : Space d)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ z : Space d, ‖z‖ ≤ r → |f (x+z)| ≤ r^(2*j) * K) :
    unitVolume A.V * |A.inverse r f x| ≤ 64^(2*j+1) * K := by
  have e := stencil_bound A.hj hr.le f x h
  have hp := A.factor_pos hr
  rw [inverse_apply, abs_mul, abs_of_pos (inv_pos.mpr hp), mul_left_comm, inv_mul_le_iff₀ hp]
  calc
    _ ≤ unitVolume A.V * (2^j * (r^(2*j)*K)) := mul_le_mul_of_nonneg_left e
      (unitVolume_pos _).le
    _ = unitVolume A.V * (2^j*r^(2*j)) * K := by ring
    _ ≤ 64^(2*j+1) * A.factor r * K := mul_le_mul_of_nonneg_right (A.factor_bound _) hK
    _ = _ := by ring

end Slice

end TruthMines.EvenSlicing
