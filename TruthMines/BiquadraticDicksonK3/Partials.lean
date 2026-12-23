module

public import TruthMines.BiquadraticDicksonK3.Product
public import Mathlib.FieldTheory.Differential.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Coordinate derivations at the generic point

Two independent partial derivations witness that the displayed
differential is nonzero. First extend a polynomial derivation over the
fraction field using dual numbers, then use separability of the monic
simple extension.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

variable {K : Type*} [Field K]

/-- Use the canonical integer algebra on each field in the tower. -/
abbrev Tangent (L : Type*) [Field L] := Derivation ℤ L L

/-- Constant on the image of the specified ground field. -/
def Kills {L : Type*} [Field L] (i : K →+* L) (D : Derivation ℤ L L) : Prop :=
  ∀ c, D (i c) = 0

open TrivSqZeroExt in
private theorem fraction_deriv {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] (D : Derivation ℤ R R) :
    ∃ E : Derivation ℤ F F, ∀ p, E (algebraMap R F p) = algebraMap R F (D p) := by
  let j := algebraMap R F
  let g : R →+* TrivSqZeroExt F F :=
    { toFun := fun p => ⟨j p, j (D p)⟩
      map_zero' := by ext <;> simp
      map_one' := by ext <;> simp
      map_add' := by
        intro p q
        ext
        · exact map_add j p q
        · change j (D (p + q)) = j (D p) + j (D q)
          rw [map_add, map_add]
      map_mul' := by
        intro p q
        ext
        · exact map_mul j p q
        · change j (D (p * q)) = j p * j (D q) + j (D p) * j q
          rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, mul_comm (j q)] }
  have hu : ∀ p : nonZeroDivisors R, IsUnit (g p) := by
    intro p
    rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    change j p ≠ 0
    simp [j]
  let f : F →+* TrivSqZeroExt F F := IsLocalization.lift hu
  have hf (p : R) : f (algebraMap R F p) = g p := IsLocalization.lift_eq hu _
  have h : (fstHom ℤ F F).toRingHom.comp f = RingHom.id F := by
    apply IsFractionRing.ringHom_ext (A := R)
    intro p
    rw [RingHom.comp_apply, hf]
    rfl
  have first (x : F) : (f x).fst = x := DFunLike.congr_fun h x
  let t : F →+ F :=
    { toFun := fun x => (f x).snd
      map_zero' := by simp
      map_add' := by simp }
  have law (x y : F) : t.toIntLinearMap (x * y) =
      x • t.toIntLinearMap y + y • t.toIntLinearMap x := by
    change (f (x * y)).snd = x * (f y).snd + y * (f x).snd
    rw [map_mul, snd_mul, first, first, smul_eq_mul, op_smul_eq_mul, mul_comm _ y]
  refine ⟨Derivation.mk' t.toIntLinearMap law, fun p => ?_⟩
  change (f (algebraMap R F p)).snd = _
  rw [hf]
  rfl

theorem ratfunc_deriv (D : Derivation ℤ K K) (s : K) :
    ∃ E : Tangent (RatFunc K),
      (∀ k, E (RatFunc.C k) = RatFunc.C (D k)) ∧ E RatFunc.X = RatFunc.C s := by
  let _ : Differential K := ⟨D⟩
  obtain ⟨E, hE⟩ := fraction_deriv (F := RatFunc K) (Differential.implicitDeriv (C s))
  refine ⟨E, fun k => ?_, ?_⟩
  · rw [← RatFunc.algebraMap_C, hE, ← RatFunc.algebraMap_C]
    apply congrArg (algebraMap K[X] (RatFunc K))
    exact Differential.implicitDeriv_C _ _
  · rw [← RatFunc.algebraMap_X, hE, ← RatFunc.algebraMap_C]
    apply congrArg (algebraMap K[X] (RatFunc K))
    exact Differential.implicitDeriv_X _

variable [CharZero K]

theorem Mark.extend (a : Mark K) (D : Derivation ℤ K K) (s : K) :
    ∃ E : Tangent a.Model, (∀ c, E (a.coef c) = a.coef (D c)) ∧
      E a.x = a.coef s := by
  obtain ⟨d, hd, hx⟩ := ratfunc_deriv D s
  let _ : Differential (RatFunc K) := ⟨d⟩
  have e (u : RatFunc K) : Differential.deriv (a.i u) = a.i (d u) :=
    DifferentialAlgebra.deriv_algebraMap (B := a.Model) u
  refine ⟨Differential.deriv, fun c => ?_, ?_⟩
  · rw [coef, RingHom.comp_apply, RingHom.comp_apply, e, hd]
  · rw [x, e, hx]
    rfl

namespace Parameters

variable (p : Parameters K)

theorem coordinate_derivations :
    ∃ D E : Tangent p.Product, Kills p.const D ∧ Kills p.const E ∧
      D p.generic.x = 1 ∧ D p.generic.y = 0 ∧ E p.generic.x = 0 ∧ E p.generic.y = 1 := by
  obtain ⟨a, ha, ax⟩ := p.left.extend 0 1
  obtain ⟨D, hD, dy⟩ := p.right.extend a 0
  obtain ⟨E, hE, ey⟩ := p.right.extend 0 1
  refine ⟨D, E, fun c => ?_, fun c => ?_, ?_, ?_, ?_, ?_⟩
  · simp [const, hD, ha]
  · simp [const, hE]
  · simp [generic, hD, ax]
  · simpa [generic] using dy
  · simp [generic, hE]
  · simpa [generic] using ey

end Parameters


end TruthMines.BiquadraticDicksonK3
