/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.SimpleArtinianModules
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Commutants of finite modules over a simple finite algebra

For a nonzero finite module over a simple finite-dimensional algebra,
the actual endomorphism algebra is simple and its dimension times the
algebra dimension is the square of the module dimension. Both the
regular module and the given module are sums of one common simple
left ideal; use the native matrix endomorphism equivalences.
-/

@[expose] public noncomputable section

open Module MulOpposite

namespace TruthMines.Core.Algebra.CentralSimple

universe u v
variable (K : Type u) (R M : Type v) [Field K] [Ring R] [Algebra K R]
  [FiniteDimensional K R] [IsSimpleRing R]
  [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
  [FiniteDimensional K M] [Nontrivial M]

/-- A nonzero finite module over a finite-dimensional simple algebra
has a simple endomorphism algebra, with the complementary square
formula for its dimension over the ground field. -/
theorem simpleArtinian_end_simple_finrank : IsSimpleRing (Module.End R M) ∧
    Module.finrank K R * Module.finrank K (Module.End R M) = Module.finrank K M ^ 2 := by
  classical
  let : IsArtinianRing R := IsArtinianRing.of_finite K R
  let : Module.Finite R M := Module.Finite.of_restrictScalars_finite K R M
  obtain ⟨I,hI⟩ := IsAtomic.exists_atom (Ideal R)
  let : IsSimpleModule R I := isSimpleModule_iff_isAtom.mpr hI
  have hs (W : Type v) [AddCommGroup W] [Module R W] : IsIsotypicOfType R W I := by
    intro J hJ
    obtain ⟨J',⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule R J
    have : IsSimpleModule R J' := IsSimpleModule.congr e.symm
    exact ⟨e.trans ((IsSimpleRing.isIsotypic R R) I J').some⟩
  obtain ⟨n,⟨eR⟩⟩ := (hs R).linearEquiv_fun
  obtain ⟨m,⟨eM⟩⟩ := (hs M).linearEquiv_fun
  let D := Module.End R I
  let q : D →ₗ[K] Module.End K I := {
    toFun := fun f => f.restrictScalars K
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let : FiniteDimensional K D := FiniteDimensional.of_injective q (by
    intro f g h
    apply LinearMap.ext
    intro x
    exact congrArg (fun f : Module.End K I => f x) h)
  let eRE : Rᵐᵒᵖ ≃ₐ[K] Matrix (Fin n) (Fin n) D :=
    (AlgEquiv.moduleEndSelf K (A := R)).trans ((eR.conjAlgEquiv K).trans (endVecAlgEquivMatrixEnd ..))
  let eME : Module.End R M ≃ₐ[K] Matrix (Fin m) (Fin m) D :=
    (eM.conjAlgEquiv K).trans (endVecAlgEquivMatrixEnd ..)
  have hR₁ : Module.finrank K R = n * Module.finrank K I := by
    simpa [Module.finrank_pi_fintype] using (eR.restrictScalars K).finrank_eq
  have hM : Module.finrank K M = m * Module.finrank K I := by
    simpa [Module.finrank_pi_fintype] using (eM.restrictScalars K).finrank_eq
  have hn : n ≠ 0 := by
    intro h
    rw [h,zero_mul] at hR₁
    exact (Module.finrank_pos (R := K) (M := R)).ne' hR₁
  have hm : m ≠ 0 := by
    intro h
    rw [h,zero_mul] at hM
    exact (Module.finrank_pos (R := K) (M := M)).ne' hM
  let : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
  let : IsSimpleRing (Module.End R M) := IsSimpleRing.of_ringEquiv eME.symm.toRingEquiv inferInstance
  refine ⟨inferInstance,?_⟩
  have hR₂ := eRE.toLinearEquiv.finrank_eq
  have hE := eME.toLinearEquiv.finrank_eq
  rw [← (MulOpposite.opLinearEquiv K (M := R)).finrank_eq] at hR₂
  simp only [Module.finrank_matrix,Fintype.card_fin] at hR₂ hE
  have hI' : Module.finrank K I = n * Module.finrank K D := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
    rw [← hR₁,hR₂,mul_assoc]
  rw [hR₂,hE,hM,hI']
  ring

end TruthMines.Core.Algebra.CentralSimple
