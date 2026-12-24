module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Maximal positive subspaces of signature (3,1) and the ternary period disc
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

open Module

abbrev V := Fin 4 → ℝ

def lorentz : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => x 0 * y 0 + x 1 * y 1 + x 2 * y 2 - x 3 * y 3)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp] theorem lorentz_apply (x y : V) :
    lorentz x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 - x 3 * y 3 := rfl

def positiveSpace (P : Submodule ℝ V) (n : ℕ) : Prop :=
  finrank ℝ P = n ∧ ∀ x ∈ P, x ≠ 0 → 0 < lorentz x x

def height (a b t : ℝ) : V →ₗ[ℝ] ℝ where
  toFun x := x 3 - (a * x 0 + b * x 1 + t * x 2)
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

/-- Three-dimensional graph over the spacelike coordinates. -/
def triple (a b t : ℝ) : Submodule ℝ V := LinearMap.ker (height a b t)

@[simp] theorem mem_triple {x : V} {a b t : ℝ} :
    x ∈ triple a b t ↔ x 3 = a * x 0 + b * x 1 + t * x 2 := by
  rw [triple, LinearMap.mem_ker]
  exact sub_eq_zero

def ternary : Submodule ℝ V := LinearMap.ker (LinearMap.proj 2)

/-- Positive planes in the fixed three-space have this chart. -/
def period (a b : ℝ) : Submodule ℝ V := triple a b 0 ⊓ ternary

@[simp] theorem mem_period {x : V} {a b : ℝ} :
    x ∈ period a b ↔ x 3 = a * x 0 + b * x 1 ∧ x 2 = 0 := by
  simp [period, ternary, Submodule.mem_inf]

theorem period_le (a b t : ℝ) : period a b ≤ triple a b t := by
  intro x hx
  obtain ⟨h, h'⟩ := mem_period.mp hx
  simp [h, h']

theorem full_dim : finrank ℝ V = 4 := by simp [V]

theorem dim_triple (a b t : ℝ) : finrank ℝ (triple a b t) = 3 := by
  have hs : Function.Surjective (height a b t) := by
    intro q
    refine ⟨![0, 0, 0, q], ?_⟩
    change q - (a * 0 + b * 0 + t * 0) = q
    ring
  have e := (height a b t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top_of_surjective _ hs, finrank_top, finrank_self, full_dim] at e
  exact Nat.add_left_cancel (show 1 + finrank ℝ (triple a b t) = 1 + 3 from e)

theorem dim_period (a b : ℝ) : finrank ℝ (period a b) = 2 := by
  let f := (height a b 0).prod (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2)
  have hs : Function.Surjective f := by
    rintro ⟨q, z⟩
    refine ⟨![0, 0, z, q], Prod.ext ?_ rfl⟩
    change q - (a * 0 + b * 0 + 0 * z) = q
    ring
  have e := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top_of_surjective _ hs, finrank_top, finrank_prod,
    finrank_self, full_dim] at e
  have he : LinearMap.ker f = period a b := by
    ext x
    simp [f, period, ternary, LinearMap.mem_ker, height, sub_eq_zero]
  rw [he] at e
  omega

end

end TruthMines.OddRotation
