module

public import TruthMines.KugaSatakeContractions.Metric
public import Mathlib.LinearAlgebra.Trace

/-!
# The two summands of an orthogonal involution

An involution has integral trace. When its trace is zero, each of the two
signs occurs with multiplicity half the dimension.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS.Descent

open CliffordAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {q : QuadraticForm ℝ U}

namespace Switch

def block (S : q.IsometryEquiv q) (a : ℝ) : Submodule ℝ U :=
  LinearMap.ker (S.toLinearEquiv.toLinearMap - a • LinearMap.id)

theorem mem {S : q.IsometryEquiv q} {a : ℝ} {x : U} :
    x ∈ block S a ↔ S x = a • x := by
  rw [block, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

def projection (S : q.IsometryEquiv q) (a : ℝ) : Module.End ℝ U :=
  (1 / 2 : ℝ) • (LinearMap.id + a • S.toLinearEquiv.toLinearMap)

theorem projection_apply (S : q.IsometryEquiv q) (a : ℝ) (x : U) :
    projection S a x = (1 / 2 : ℝ) • (x + a • S x) := rfl

theorem is_projection (S : q.IsometryEquiv q) (hs : ∀ x, S (S x) = x)
    {a : ℝ} (ha : a ^ 2 = 1) :
    LinearMap.IsProj (block S a) (projection S a) where
  map_mem x := by
    rw [mem, projection_apply, map_smul, map_add, map_smul, hs,
      smul_comm a (1 / 2 : ℝ), smul_add a, smul_smul, ← sq, ha, one_smul, add_comm]
  map_id x hx := by
    rw [projection_apply, mem.mp hx, smul_smul, ← sq, ha, one_smul]
    module

theorem separate (S : q.IsometryEquiv q) (x : U) :
    projection S 1 x + projection S (-1) x = x := by
  rw [projection_apply, projection_apply]
  module

theorem perpendicular (S : q.IsometryEquiv q) {x y : U}
    (hx : x ∈ block S 1) (hy : y ∈ block S (-1)) :
    QuadraticMap.polar q x y = 0 := by
  have h : QuadraticMap.polar q (S x) (S y) = QuadraticMap.polar q x y := by
    rw [QuadraticMap.polar, ← map_add, S.map_app, S.map_app, S.map_app]
    rfl
  rw [mem.mp hx, mem.mp hy, one_smul, neg_one_smul, QuadraticMap.polar_neg_right] at h
  linarith

variable [FiniteDimensional ℝ U]

theorem trace_eq (S : q.IsometryEquiv q) (hs : ∀ x, S (S x) = x)
    {a : ℝ} (ha : a ^ 2 = 1) :
    a * LinearMap.trace ℝ U S.toLinearEquiv.toLinearMap =
      2 * (Module.finrank ℝ (block S a) : ℝ) - Module.finrank ℝ U := by
  have h := (is_projection S hs ha).trace
  rw [projection, map_smul, map_add, map_smul, LinearMap.trace_id, smul_eq_mul, smul_eq_mul] at h
  linarith

theorem trace_rat (S : q.IsometryEquiv q) (hs : ∀ x, S (S x) = x) :
    ∃ b : ℚ, LinearMap.trace ℝ U S.toLinearEquiv.toLinearMap = b := by
  refine ⟨2 * (Module.finrank ℝ (block S 1) : ℚ) - Module.finrank ℝ U, ?_⟩
  simpa using trace_eq S hs (a := 1) (by norm_num)

theorem three (S : q.IsometryEquiv q) (hs : ∀ x, S (S x) = x)
    (ht : LinearMap.trace ℝ U S.toLinearEquiv.toLinearMap = 0)
    (hd : 6 ≤ Module.finrank ℝ U) {a : ℝ} (ha : a ^ 2 = 1) :
    3 ≤ Module.finrank ℝ (block S a) := by
  have e := trace_eq S hs ha
  rw [ht, mul_zero] at e
  have h : (6 : ℝ) ≤ Module.finrank ℝ U := by exact_mod_cast hd
  have : (3 : ℝ) ≤ Module.finrank ℝ (block S a) := by linarith
  exact_mod_cast this

end Switch

end KS.Descent

end TruthMines.KugaSatakeContractions
