/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.FieldTheory.JacobsonNoether
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Algebra.Central.Matrix
public import Mathlib.Algebra.Central.Basic

/-!
# Central simple algebras over separably closed fields

A finite-dimensional central division algebra over a separably
closed field must equal the scalar field. Use the existing
Jacobson–Noether theorem: otherwise there is a nonscalar separable
element, contrary to pure inseparability. Artin–Wedderburn then gives
splitting of every finite-dimensional central simple algebra over
the separably closed field.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open TensorProduct Module

namespace TruthMines.Core.Algebra.CentralSimple

variable (K D : Type*) [Field K] [IsSepClosed K] [DivisionRing D]
  [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]

/-- A finite central division algebra over a separably closed field
is the field itself. This covers imperfect separably closed fields
as well as algebraically closed fields. -/
private theorem division_algebraMap_bijective_of_isSepClosed :
    Function.Bijective (algebraMap K D) := by
  refine ⟨FaithfulSMul.algebraMap_injective K D, ?_⟩
  have hbot : (⊥ : Subalgebra K D) = ⊤ := by
    by_contra h
    obtain ⟨x,hx,hs⟩ := JacobsonNoether.exists_separable_and_not_isCentral' h
    have hr := IsPurelyInseparable.inseparable K x hs
    exact hx hr
  intro x
  have hx : x ∈ (⊥ : Subalgebra K D) := by rw [hbot]; simp
  exact hx

/-- A central simple algebra over a separably closed field is split,
without any perfectness assumption on the field. -/
theorem centralSimple_split_of_isSepClosed (A : Type*) [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    ∃ (n : ℕ), n ≠ 0 ∧ Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
  classical
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨n,hn,E,hE,halg,hfin,⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
  let : DivisionRing E := hE
  let : Algebra K E := halg
  let : FiniteDimensional K E := hfin
  let : Algebra.IsCentral K (Matrix (Fin n) (Fin n) E) := Algebra.IsCentral.of_algEquiv K A (Matrix (Fin n) (Fin n) E) e
  let : Algebra.IsCentral K E := by
    constructor
    intro z hz
    have hz' : Matrix.scalarAlgHom (Fin n) K z ∈
        Subalgebra.center K (Matrix (Fin n) (Fin n) E) := by
      rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]
      exact ⟨z,hz,rfl⟩
    have h := Algebra.IsCentral.out hz'
    change Matrix.scalarAlgHom (Fin n) K z ∈ Set.range (algebraMap K (Matrix (Fin n) (Fin n) E)) at h
    obtain ⟨k,hk⟩ := h
    change z ∈ Set.range (algebraMap K E)
    refine ⟨k,?_⟩
    have hh := congrArg (fun T : Matrix (Fin n) (Fin n) E => T 0 0) hk
    simpa [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply] using hh
  let eE : K ≃ₐ[K] E :=
    AlgEquiv.ofBijective (Algebra.ofId K E) (division_algebraMap_bijective_of_isSepClosed K E)
  exact ⟨n,hn.out,⟨e.trans eE.symm.mapMatrix⟩⟩

end TruthMines.Core.Algebra.CentralSimple
