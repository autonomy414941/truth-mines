module

public import TruthMines.OddRamifiedKugaSatake.Kappa
public import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Tactic.Module

/-!
# Rational points in the real even Clifford algebra

The scalar extension map is an injective algebra homomorphism.
In particular an identity between rational Clifford expressions can
be tested after extending scalars to the reals.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The scalar extension of the vector space. -/
abbrev Space (V : Type*) [AddCommGroup V] [Module ℚ V] := ℝ ⊗[ℚ] V

/-- The standard rational inclusion into the real vector space. -/
def inc : V →ₗ[ℚ] Space V := TensorProduct.mk ℚ ℝ V 1

theorem inc_injective : Function.Injective (inc (V := V)) := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  intro x y h
  change (1 : ℝ) ⊗ₜ[ℚ] x = (1 : ℝ) ⊗ₜ[ℚ] y at h
  have e := congrArg (fun t => TensorProduct.lid ℚ V
    (TensorProduct.map f (LinearMap.id : V →ₗ[ℚ] V) t)) h
  simpa [hf] using e

/-- The real polarization. -/
abbrev realForm (q : QuadraticForm ℚ V) := q.baseChange ℝ

@[simp] theorem realForm_inc (q : QuadraticForm ℚ V) (x : V) :
    realForm q (inc x) = (q x : ℝ) := by
  change q.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℚ] x) = _
  rw [QuadraticForm.baseChange_tmul, Rat.smul_def, one_mul, mul_one]

theorem evenExtension (q : QuadraticForm ℚ V) (c : even q) :
    ofBaseChangeAux ℝ q c ∈ even (realForm q) := by
  obtain ⟨c, hc⟩ := c
  change ofBaseChangeAux ℝ q c ∈ even (realForm q)
  change c ∈ evenOdd q 0 at hc
  induction c, hc using even_induction with
  | algebraMap a =>
    rw [AlgHom.commutes]
    rw [IsScalarTower.algebraMap_apply ℚ ℝ]
    exact (even (realForm q)).algebraMap_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | ι_mul_ι_mul x y c _ hc =>
    rw [map_mul, map_mul, ofBaseChangeAux_ι, ofBaseChangeAux_ι]
    exact (even (realForm q)).mul_mem (ι_mul_ι_mem_evenOdd_zero _ _ _) hc

/-- Inclusion of the rational weight-one space in its real realization. -/
def realize (q : QuadraticForm ℚ V) : even q →ₐ[ℚ] even (realForm q) :=
  ((ofBaseChangeAux ℝ q).comp (even q).val).codRestrict
    ((even (realForm q)).restrictScalars ℚ) (evenExtension q)

theorem realize_val {q : QuadraticForm ℚ V} (c : even q) :
    (realize q c : CliffordAlgebra (realForm q)) = ofBaseChangeAux ℝ q c := rfl

@[simp] theorem realize_pair (q : QuadraticForm ℚ V) (x y : V) :
    realize q ((even.ι q).bilin x y) = (even.ι (realForm q)).bilin (inc x) (inc y) := by
  apply Subtype.ext
  change ofBaseChangeAux ℝ q (ι q x * ι q y) = _
  rw [map_mul, ofBaseChangeAux_ι, ofBaseChangeAux_ι]
  rfl

@[simp] theorem realize_kappa (q : QuadraticForm ℚ V) (e x : V) (c : even q) :
    realize q (Spin.kappa q e x c) =
      Spin.kappa (realForm q) (inc e) (inc x) (realize q c) := by
  apply Subtype.ext
  rw [realize_val, Spin.kappa_val, map_mul, map_mul, ofBaseChangeAux_ι, ofBaseChangeAux_ι]
  rfl

theorem realize_injective (q : QuadraticForm ℚ V) : Function.Injective (realize q) := by
  intro c d h
  have e := congrArg (fun a : even (realForm q) => toBaseChange ℝ q a.val) h
  have aux (a : even q) :
      toBaseChange ℝ q (realize q a) = inc a.val := by
    have he : ofBaseChange ℝ q ((1 : ℝ) ⊗ₜ[ℚ] a.val) =
        (realize q a : CliffordAlgebra (realForm q)) := by
      change algebraMap ℝ _ 1 * ofBaseChangeAux ℝ q a.val = ofBaseChangeAux ℝ q a.val
      rw [map_one, one_mul]
    rw [← he, toBaseChange_ofBaseChange]
    rfl
  change toBaseChange ℝ q (realize q c) = toBaseChange ℝ q (realize q d) at e
  rw [aux, aux] at e
  exact Subtype.ext (inc_injective e)

end KS

end TruthMines.OddRamifiedKugaSatake
