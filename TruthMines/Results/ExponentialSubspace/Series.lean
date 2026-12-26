module

public import TruthMines.Results.ExponentialSubspace.Auxiliary
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.BigOperators.Field

/-! # Evaluation of the transformed jets by absolutely convergent series -/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Module Finset
open scoped Nat

variable {V J : Type} [AddCommGroup V] [Module ℚ V] [Fintype J]

/-- Linear combination of rational test rows, allowing complex coefficients. -/
def combine (f : J → Dual ℚ V) (z : J → ℂ) : V →ₗ[ℚ] ℂ where
  toFun x := ∑ j, z j * (f j x : ℂ)
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' r x := by
    simp only [map_smul, smul_eq_mul, Rat.cast_mul, RingHom.id_apply, Rat.smul_def, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma combine_apply (f : J → Dual ℚ V) (z : J → ℂ) (v : V) :
    combine f z v = ∑ j, z j * (f j v : ℂ) := rfl

/-- In coordinates this is the identity y = w exp(A). -/
def Represents (A : End ℚ V) (w : V →ₗ[ℚ] ℂ) (y : Dual ℚ V) : Prop :=
  ∀ v, HasSum (fun n : ℕ => w ((A ^ n) v) / n !) (y v : ℂ)

variable {A : End ℚ V} {w : V →ₗ[ℚ] ℂ} {y : Dual ℚ V} {p : ℕ → V} {N : ℕ}

lemma Represents.restrict (h : Represents A w y) {U : Submodule ℚ V}
    (hu : ∀ v ∈ U, A v ∈ U) :
    Represents (A.restrict hu) (w.comp U.subtype) (y.comp U.subtype) := by
  intro v
  apply (h v).congr_fun
  intro n
  rw [End.pow_restrict]
  rfl

private lemma Represents.monomial (h : Represents A w y) (m : ℕ) (v : V) :
    HasSum (fun n : ℕ => (n.choose m : ℂ) * w ((A ^ (n-m)) v) / n !)
      ((y v : ℂ) / m !) := by
  rw [← hasSum_nat_add_iff' m, sum_eq_zero (fun i hi => by
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi), Nat.cast_zero, zero_mul, zero_div]), sub_zero]
  apply ((h v).div_const (m ! : ℂ)).congr_fun
  intro n
  have he : ((n+m).choose m : ℂ) / (n+m)! = (m ! : ℂ)⁻¹ * (n ! : ℂ)⁻¹ := by
    have hu := fact_identity (Nat.le_add_left m n)
    rw [Nat.add_sub_cancel] at hu
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_inv, Rat.cast_mul] using
      congrArg (fun r : ℚ => (r : ℂ)) hu
  rw [Nat.add_sub_cancel, mul_comm, mul_div_assoc, he]
  ring

lemma Represents.polynomial (h : Represents A w y) (hp : Bounded N p) :
    HasSum (fun n : ℕ => w ((D A ^ n) p 0) / n !) (y (value N 1 p) : ℂ) := by
  have hu := hasSum_sum (s := univ) (fun i (_ : i ∈ (univ : Finset (Fin (N+1)))) =>
    h.monomial i.val (p i.val))
  have he : (y (value N 1 p) : ℂ) =
      ∑ i : Fin (N+1), (y (p i.val) : ℂ) / i.val ! := by
    rw [value_apply, map_sum, Rat.cast_sum, Fin.sum_univ_eq_sum_range
      (fun i : ℕ => (y (p i) : ℂ) / i !) (N+1)]
    simp [div_eq_mul_inv, mul_comm]
  rw [he]
  apply hu.congr_fun
  intro n
  rw [hp.jet, map_sum, sum_div]
  exact sum_congr rfl fun i _ => by rw [map_smul, Rat.smul_def, Rat.cast_natCast]

lemma Represents.derivative (h : Represents A w y) (hp : Bounded N p) (k : ℕ) :
    HasSum (fun n : ℕ => w ((D A ^ (n+k)) p 0) / n !)
      (y (value N 1 ((D A ^ k) p)) : ℂ) := by
  simpa only [pow_add, End.mul_apply] using h.polynomial (hp.pow A k)

lemma complex_norm_rat (q : ℚ) : ‖(q : ℂ)‖ = ‖q‖ := by
  rw [Complex.norm_ratCast, ← Real.norm_eq_abs, Rat.norm_cast_real]

end TruthMines.ExponentialSubspace
