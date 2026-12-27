module

public import TruthMines.Results.RingSpinMoments.Series
import Mathlib.Tactic.Ring

/-! On the null cone every physical derivative yields the same injective scalar operator. -/
@[expose] public noncomputable section
open Filter PowerSeries
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


def Null (n : Vec) : Prop := ∑ i, n i ^ 2 = 0

lemma Null.jet_t {n : Vec} (hn : Null n) : jet n t = 0 := by
  simp only [t, map_sum, map_pow, jet_coord, mul_pow, ← Finset.sum_mul]
  simp only [← map_pow, ← map_sum, show ∑ i, n i ^ 2 = 0 from hn, map_zero, zero_mul]

lemma jet_euler (n : Vec) (f : FieldFn) :
    jet n (euler f) = X * derivative (jet n f) := by
  rw [← jet_dir, dir_sum]
  simp only [euler, map_sum, map_mul, jet_coord, map_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def]
  change C (n i) * X * _ = X * (C (n i) * _)
  ring

/-- Differentiate the field with the radial factor restored and remove
that same factor from the result. -/
def step : Series →ₗ[ℂ] Series where
  toFun f := (-2 : ℂ) • (X * derivative (X * f))
  map_add' f g := by simp only [mul_add, map_add, smul_add]
  map_smul' a f := by
    have h : derivative (a • (X * f)) = a • derivative (X * f) :=
      derivative.toLinearMap.map_smul a (X * f)
    rw [mul_smul_comm, h, mul_smul_comm]
    exact smul_comm (-2 : ℂ) a (X * derivative (X * f))

lemma coeff_step (k : ℕ) (f : Series) :
    coeff (k+1) (step f) = -2*((k : ℂ)+1)*coeff k f := by
  change coeff (k+1) ((-2 : ℂ) • (X * derivative (X * f))) = _
  rw [coeff_smul, coeff_succ_X_mul, coeff_derivative, coeff_succ_X_mul, smul_eq_mul]
  ring

lemma step_injective : Function.Injective step := by
  intro f g h
  ext k
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have e := congrArg (coeff (k+1)) h
  rw [coeff_step, coeff_step] at e
  exact mul_left_cancel₀ (mul_ne_zero (by simp) hk) e

lemma Null.jet_act {n : Vec} (hn : Null n) (i : Axis) (f : FieldFn) :
    jet n (act i f) = n i • step (jet n f) := by
  simp only [act, cart, map_sub, map_mul, hn.jet_t, zero_mul, map_ofNat, jet_coord,
    jet_euler]
  change _ = n i • ((-2 : ℂ) • (X * derivative (X * jet n f)))
  rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul,
    Algebra.smul_def, Algebra.smul_def, map_neg, map_ofNat]
  change _ = C (n i) * _
  ring

end Kelvin

end TruthMines.Results.RingSpinMoments
