/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Artinian.Module

/-!
# Finite-dimensional representations of a simple Artinian algebra

Finite-dimensional modules over a finite-dimensional simple algebra
are determined up to linear equivalence by their dimensions over
the central field. This is the module comparison used in the
Skolem–Noether theorem.
-/

@[expose] public noncomputable section

open Module

namespace TruthMines.Core.Algebra.CentralSimple

universe u v w

variable (K : Type u) (R : Type v) (M N : Type w) [Field K] [Ring R] [Algebra K R]
  [IsSimpleRing R] [FiniteDimensional K R]
  [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
  [AddCommGroup N] [Module R N] [Module K N] [IsScalarTower K R N]
  [FiniteDimensional K M] [FiniteDimensional K N]

/-- Equal finite dimensions over the central field determine
isomorphism of modules over a finite-dimensional simple algebra. -/
theorem simpleArtinian_exists_linearEquiv_of_finrank_eq
    (h : Module.finrank K M = Module.finrank K N) :
    Nonempty (M ≃ₗ[R] N) := by
  classical
  let : IsArtinianRing R := IsArtinianRing.of_finite K R
  let : Module.Finite R M := Module.Finite.of_restrictScalars_finite K R M
  let : Module.Finite R N := Module.Finite.of_restrictScalars_finite K R N
  obtain ⟨I,hI⟩ := IsAtomic.exists_atom (Ideal R)
  have : IsSimpleModule R I := isSimpleModule_iff_isAtom.mpr hI
  have hs (W : Type w) [AddCommGroup W] [Module R W] : IsIsotypicOfType R W I := by
    intro J hJ
    obtain ⟨J',⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule R J
    have : IsSimpleModule R J' := IsSimpleModule.congr e.symm
    exact ⟨e.trans ((IsSimpleRing.isIsotypic R R) I J').some⟩
  obtain ⟨m,⟨eM⟩⟩ := (hs M).linearEquiv_fun
  obtain ⟨n,⟨eN⟩⟩ := (hs N).linearEquiv_fun
  have hm := (eM.restrictScalars K).finrank_eq
  have hn := (eN.restrictScalars K).finrank_eq
  have hmn : m * Module.finrank K I = n * Module.finrank K I := by
    rw [h,hn] at hm
    simpa [Module.finrank_pi_fintype] using hm.symm
  let : Nontrivial I := IsSimpleModule.nontrivial R I
  have hpos : 0 < Module.finrank K I := Module.finrank_pos
  have heq : m = n := Nat.eq_of_mul_eq_mul_right hpos hmn
  subst n
  exact ⟨eM.trans eN.symm⟩

end TruthMines.Core.Algebra.CentralSimple
