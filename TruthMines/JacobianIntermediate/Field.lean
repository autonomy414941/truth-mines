import TruthMines.Results.JacobianConjecture.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The fields of the source and the base
-/

set_option autoImplicit false

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

variable {K : Type*} [Field K]

/-- The function field of the source plane. -/
abbrev Plane (K : Type*) [Field K] := FractionRing (MvPolynomial (Fin 2) K)

/-- Regard a polynomial as a rational function on the source. -/
noncomputable abbrev inc : MvPolynomial (Fin 2) K →+* Plane K := algebraMap _ _

/-- The subfield K(P) in the function field of the plane. -/
noncomputable abbrev ground (P : MvPolynomial (Fin 2) K) :=
  IntermediateField.adjoin K ({inc P} : Set (Plane K))

/-- A simple extension in the plane with base K(P). -/
noncomputable abbrev generated (P : MvPolynomial (Fin 2) K) (x : Plane K) :=
  IntermediateField.adjoin (ground P) ({x} : Set (Plane K))

variable {P Q F G : MvPolynomial (Fin 2) K} {x y : Plane K}

theorem inc_inj : Function.Injective (inc (K:=K)) :=
  IsFractionRing.injective _ _

theorem inc_ne (hf : F≠0) : inc F≠0 := (map_ne_zero_iff inc inc_inj).mpr hf

theorem base_eval (P : MvPolynomial (Fin 2) K) (p : Polynomial K) :
    Polynomial.aeval (inc P) p=inc (Polynomial.aeval P p) :=
  Polynomial.aeval_algebraMap_apply _ P p

theorem ground_le (x : Plane K) {y : Plane K} (hy : y∈ground P) : y∈generated P x :=
  (generated P x).algebraMap_mem (⟨y,hy⟩ : ground P)

theorem gen_var (P : MvPolynomial (Fin 2) K) (x : Plane K) : x∈generated P x :=
  IntermediateField.mem_adjoin_simple_self (ground P) x

theorem gen_iff : y∈generated P x ↔
    y∈IntermediateField.adjoin K ({inc P,x} : Set (Plane K)) := by
  rw [← IntermediateField.adjoin_simple_adjoin_simple,IntermediateField.mem_restrictScalars]

/-- A putative larger simple intermediate field. -/
structure Larger (P Q : MvPolynomial (Fin 2) K) (x : Plane K) : Prop where
  inside : inc Q ∈ generated P x
  outside : x ∉ generated P (inc Q)

theorem Larger.ne (h : Larger P Q x) : x≠0 := fun e =>
  h.outside (e.symm ▸ (generated P (inc Q)).zero_mem)

theorem Larger.inv (h : Larger P Q x) : Larger P Q x⁻¹ := by
  refine ⟨?_,fun e => h.outside ?_⟩
  · apply (show generated P x ≤ generated P x⁻¹ from ?_) h.inside
    rw [generated,IntermediateField.adjoin_simple_le_iff]
    simpa only [inv_inv] using (generated P x⁻¹).inv_mem (gen_var P x⁻¹)
  simpa only [inv_inv] using (generated P (inc Q)).inv_mem e

theorem Larger.sub (h : Larger P Q x) (hy : y∈ground P) : Larger P Q (x-y) := by
  refine ⟨?_,fun e => h.outside ?_⟩
  · apply (show generated P x ≤ generated P (x-y) from ?_) h.inside
    rw [generated,IntermediateField.adjoin_simple_le_iff]
    simpa only [sub_add_cancel] using
      (generated P (x-y)).add_mem (gen_var P (x-y)) (ground_le (x-y) hy)
  simpa only [sub_add_cancel] using (generated P (inc Q)).add_mem e (ground_le _ hy)

end TruthMines.JacobianIntermediate
