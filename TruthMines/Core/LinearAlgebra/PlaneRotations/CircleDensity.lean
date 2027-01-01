module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The irrational Pythagorean rotation

The exact unit complex number `(3 + 4i)/5` has infinite order:
a hypothetical root of unity and its inverse would both be integral
over the integers, whereas their sum is the nonintegral rational `6/5`.
The native dense-subgroup theorem for the additive circle therefore gives
density of its integer powers (the circle case of Kronecker density).
-/

@[expose] public section

noncomputable section

open Complex Metric
open scoped Real

namespace TruthMines.Core.LinearAlgebra.PlaneRotations

/-- The complex 3-4-5 rotation. -/
def pythagoreanComplex : ℂ := ⟨3/5, 4/5⟩

theorem pythagoreanComplex_norm : ‖pythagoreanComplex‖ = 1 := by
  have h : Complex.normSq pythagoreanComplex = 1 := by
    norm_num [pythagoreanComplex, Complex.normSq_apply]
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg pythagoreanComplex]

/-- The actual element of the native unit circle. -/
def pythagoreanCircle : Circle :=
  ⟨pythagoreanComplex, mem_sphere_zero_iff_norm.2 pythagoreanComplex_norm⟩

theorem coe_pythagoreanCircle : (pythagoreanCircle : ℂ) = pythagoreanComplex := rfl

theorem pythagoreanCircle_re : (pythagoreanCircle : ℂ).re = 3/5 := rfl

theorem pythagoreanCircle_im : (pythagoreanCircle : ℂ).im = 4/5 := rfl

/-- A unit complex number whose trace with its inverse is a rational
noninteger has infinite order. This is the algebraic-integer obstruction
for roots of unity, independent of the particular Pythagorean triple. -/
theorem circle_pow_ne_one_of_nonintegral_rat_trace (z : Circle) (q : ℚ)
    (htrace : (z : ℂ) + (z : ℂ)⁻¹ = (q : ℂ))
    (hq : ∀ m : ℤ, (m : ℚ) ≠ q) (n : ℕ) (hn : 0 < n) :
    z ^ n ≠ 1 := by
  intro h
  have hc : (z : ℂ) ^ n = 1 := by
    simpa using congrArg (fun w : Circle ↦ (w : ℂ)) h
  have hci : (z : ℂ)⁻¹ ^ n = 1 := by
    rw [inv_pow, hc, inv_one]
  have hint : IsIntegral ℤ (z : ℂ) :=
    IsIntegral.of_pow hn (by rw [hc]; exact isIntegral_one)
  have hinv : IsIntegral ℤ (z : ℂ)⁻¹ :=
    IsIntegral.of_pow hn (by rw [hci]; exact isIntegral_one)
  have hqi : IsIntegral ℤ (q : ℂ) := htrace ▸ hint.add hinv
  have hrat : IsIntegral ℤ q := isIntegral_ratCast_iff.mp hqi
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
  exact hq m hm

/-- Kronecker density in the actual multiplicative unit circle. -/
theorem denseRange_circle_zpow_of_infinite_order (z : Circle)
    (hz : ∀ n : ℕ, 0 < n → z ^ n ≠ 1) :
    DenseRange (fun n : ℤ ↦ z ^ n) := by
  let T : ℝ := 2 * Real.pi
  let : Fact (0 < T) := ⟨by dsimp [T]; positivity⟩
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  let e := AddCircle.homeomorphCircle hT
  let a : AddCircle T := e.symm z
  have ha : AddCircle.toCircle a = z := by
    rw [← AddCircle.homeomorphCircle_apply hT]
    exact e.apply_symm_apply z
  have horder : addOrderOf a = 0 := by
    rw [addOrderOf_eq_zero_iff']
    intro n hn hn0
    apply hz n hn
    have hh := congrArg (@AddCircle.toCircle T) hn0
    simpa [AddCircle.toCircle_nsmul, ha] using hh
  have hd : DenseRange (fun n : ℤ ↦ n • a) :=
    AddCircle.denseRange_zsmul_iff.mpr horder
  have hsurj : Function.Surjective (@AddCircle.toCircle T) := by
    intro w
    refine ⟨e.symm w, ?_⟩
    rw [← AddCircle.homeomorphCircle_apply hT]
    exact e.apply_symm_apply w
  simpa only [Function.comp_def, AddCircle.toCircle_zsmul, ha] using
    hsurj.denseRange.comp hd AddCircle.continuous_toCircle

/-- Exact 3-4-5 specialization of the nonintegral-trace criterion. -/
theorem pythagoreanCircle_pow_ne_one (n : ℕ) (hn : 0 < n) :
    pythagoreanCircle ^ n ≠ 1 := by
  apply circle_pow_ne_one_of_nonintegral_rat_trace pythagoreanCircle (6/5) _ _ n hn
  · rw [← Circle.coe_inv, Circle.coe_inv_eq_conj, coe_pythagoreanCircle]
    apply Complex.ext <;> norm_num [pythagoreanComplex]
  · intro m hm
    have hm2 : (5 : ℚ) * m = 6 := by linarith
    have hmZ : (5 : ℤ) * m = 6 := by exact_mod_cast hm2
    omega

theorem denseRange_pythagoreanCircle_zpow :
    DenseRange (fun n : ℤ ↦ pythagoreanCircle ^ n) :=
  denseRange_circle_zpow_of_infinite_order _ pythagoreanCircle_pow_ne_one

end TruthMines.Core.LinearAlgebra.PlaneRotations

end
