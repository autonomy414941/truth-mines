/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Separable simple subfields in a finite division algebra

A singly generated commutative subalgebra of a finite-dimensional
division algebra is an actual field. If its generator is separable,
the entire subfield is separable; a nonscalar generator makes the
degree strictly greater than one. These facts are used in growing
separable subfields in the actual centralizer.
-/

@[expose] public noncomputable section

open IntermediateField

namespace TruthMines.Core.Algebra.CentralSimple

universe u
variable {K D : Type u} [Field K] [DivisionRing D] [Algebra K D] [FiniteDimensional K D]

/-- A genuinely commutative subalgebra of a finite-dimensional
division algebra is a field with the existing ring operations. -/
@[instance_reducible] def finiteCommutativeSubalgebraField (S : Subalgebra K D) [IsMulCommutative S] : Field S := by
  let : CommRing S := { (inferInstance : Ring S) with mul_comm := mul_comm' }
  exact fieldOfFiniteDimensional K S

/-- Adjoining a genuinely separable element to the base field inside
a noncommutative division algebra gives a separable subfield. -/
theorem separable_adjoin_singleton {x : D} (hx : IsSeparable K x) :
    Algebra.IsSeparable K (Algebra.adjoin K ({x} : Set D)) := by
  let S := Algebra.adjoin K ({x} : Set D)
  let : Field S := finiteCommutativeSubalgebraField S
  let x' : S := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩
  have hx' : IsSeparable K x' := (isSeparable_map_iff S.val Subtype.val_injective).1 hx
  have htop : Algebra.adjoin K ({x'} : Set S) = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [AlgHom.map_adjoin_singleton]
    ext y
    change y ∈ S ↔ ∃ s : S, s ∈ (⊤ : Subalgebra K S) ∧ s.val = y
    exact ⟨fun hy => ⟨⟨y,hy⟩,(by simp),rfl⟩,fun ⟨s,_,hs⟩ => hs ▸ s.prop⟩
  have hsub : Algebra.adjoin K ({x'} : Set S) ≤ (separableClosure K S).toSubalgebra :=
    Algebra.adjoin_le fun y hy => by
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact mem_separableClosure_iff.2 hx'
  rw [htop] at hsub
  apply (separableClosure.eq_top_iff K S).1
  exact top_unique (fun y _ => hsub ((by simp)))

/-- A nonscalar element generates a subfield of degree at least two. -/
theorem two_le_finrank_adjoin_singleton {x : D}
    (hx : x ∉ Set.range (algebraMap K D)) :
    2 ≤ Module.finrank K (Algebra.adjoin K ({x} : Set D)) := by
  let S := Algebra.adjoin K ({x} : Set D)
  let : Field S := finiteCommutativeSubalgebraField S
  let x' : S := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩
  have hx' : x' ∉ Set.range (algebraMap K S) := by
    rintro ⟨k,hk⟩
    exact hx ⟨k,congrArg Subtype.val hk⟩
  have hdeg := (minpoly.two_le_natDegree_iff (Algebra.IsIntegral.isIntegral (R := K) x')).2 hx'
  exact hdeg.trans (minpoly.natDegree_le (A := K) x')

/-- The degree of an actual separable commutative subfield in the
finite division algebra attains a maximum. -/
theorem exists_maximal_separable_commutative_subalgebra :
    ∃ S : Subalgebra K D, IsMulCommutative S ∧ Algebra.IsSeparable K S ∧
      ∀ T : Subalgebra K D, IsMulCommutative T → Algebra.IsSeparable K T →
        Module.finrank K T ≤ Module.finrank K S := by
  classical
  let P (n : ℕ) : Prop := ∃ S : Subalgebra K D,
    IsMulCommutative S ∧ Algebra.IsSeparable K S ∧ Module.finrank K S = n
  let B : Subalgebra K D := ⊥
  let e := Algebra.botEquiv K D
  have hc : IsMulCommutative B := IsMulCommutative.of_comm (fun a b => e.injective (by simp [map_mul,mul_comm]))
  have hs : Algebra.IsSeparable K B := AlgEquiv.Algebra.isSeparable e.symm
  have hb : P (Module.finrank K B) := ⟨B,hc,hs,rfl⟩
  have bound (T : Subalgebra K D) : Module.finrank K T ≤ Module.finrank K D :=
    Submodule.finrank_le T.toSubmodule
  obtain ⟨S,hcS,hsS,heS⟩ := Nat.findGreatest_spec (P := P) (bound B) hb
  refine ⟨S,hcS,hsS,?_⟩
  intro T hcT hsT
  rw [heS]
  exact Nat.le_findGreatest (P := P) (bound T) ⟨T,hcT,hsT,rfl⟩

end TruthMines.Core.Algebra.CentralSimple
