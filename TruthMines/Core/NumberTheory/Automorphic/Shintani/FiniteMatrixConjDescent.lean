module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FiniteModuleCancellation
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FiniteCentralizers
public import TruthMines.Core.LinearAlgebra.Matrix.CyclicMatrixForm
import Mathlib.LinearAlgebra.StdBasis

/-!
# Matrix conjugacy descends through finite free scalar change

Restriction of scalars identifies the extended polynomial module of a
matrix with a finite power of its original polynomial module.
Finite-module cancellation gives similarity over the original field.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix Module Polynomial

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

section

variable {k K : Type*} [CommRing k] [Finite k] [CommRing K] [Algebra k K]

private abbrev MatrixModule {n : ℕ} (A : Matrix (Fin n) (Fin n) k) :=
  TruthMines.Core.LinearAlgebra.CyclicModules.MatrixModule A

private def extendedEnd {n : ℕ} (A : Matrix (Fin n) (Fin n) k) :
    Module.End k (Fin n → K) :=
  (Matrix.mulVecLin ((algebraMap k K).mapMatrix A)).restrictScalars k

variable {I : Type*} [Fintype I]

private def coordinateEquiv {n : ℕ} (b : Basis I k K) (A : Matrix (Fin n) (Fin n) k) :
    (Fin n → K) ≃ₗ[k] (I → MatrixModule A) := by
  let e := Module.AEval.of k (Fin n → k) (Matrix.toLin' A)
  exact
    { toFun := fun v i ↦ e (fun j ↦ b.equivFun (v j) i)
      invFun := fun w j ↦ b.equivFun.symm (fun i ↦ e.symm (w i) j)
      left_inv := fun v ↦ funext fun j ↦ by simp
      right_inv := fun w ↦ funext fun i ↦ e.symm.injective (funext fun j ↦ by
        change b.equivFun (b.equivFun.symm (fun z ↦ e.symm (w z) j)) i = e.symm (w i) j
        rw [b.equivFun.apply_symm_apply])
      map_add' := fun x y ↦ funext fun i ↦ e.symm.injective (funext fun j ↦ by
        simp [Pi.add_apply])
      map_smul' := fun a x ↦ funext fun i ↦ e.symm.injective (funext fun j ↦ by
        simp [Pi.smul_apply]) }

private def extendedModuleEquiv {n : ℕ} (b : Basis I k K) (A : Matrix (Fin n) (Fin n) k) :
    Module.AEval k (Fin n → K) (extendedEnd (K := K) A) ≃ₗ[k[X]]
      (I → MatrixModule A) :=
  LinearEquiv.ofAEval (extendedEnd (K := K) A) (coordinateEquiv b A) fun v ↦ by
    let e := Module.AEval.of k (Fin n → k) (Matrix.toLin' A)
    funext i
    change e (fun j ↦ b.equivFun (((algebraMap k K).mapMatrix A *ᵥ v) j) i) =
      (Polynomial.X : k[X]) • e (fun j ↦ b.equivFun (v j) i)
    rw [Module.AEval.X_smul_of]
    apply e.injective
    funext j
    change b.equivFun (((algebraMap k K).mapMatrix A *ᵥ v) j) i =
      (A *ᵥ fun t ↦ b.equivFun (v t) i) j
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Algebra.smul_def, map_smul]
    rfl

/-- Matrix conjugacy descends from a nonzero finite free extension of a finite ring. -/
theorem isConj_generalLinear_of_isConj_map_of_basis {n : ℕ} [Nonempty I]
    (b : Basis I k K) (A B : GeneralLinearGroup (Fin n) k)
    (h : IsConj (GeneralLinearGroup.map (algebraMap k K) A)
      (GeneralLinearGroup.map (algebraMap k K) B)) :
    IsConj A B := by
  obtain ⟨u, hu⟩ := isConj_iff.mp h
  have hAB := mul_inv_eq_iff_eq_mul.mp hu
  let A₀ : Matrix (Fin n) (Fin n) k := A
  let B₀ : Matrix (Fin n) (Fin n) k := B
  let f := (GeneralLinearGroup.toLin u).toLinearEquiv.restrictScalars k
  have hf (v : Fin n → K) : f (extendedEnd (K := K) A₀ v) = extendedEnd (K := K) B₀ (f v) := by
    change (↑u : Matrix (Fin n) (Fin n) K) *ᵥ ((algebraMap k K).mapMatrix A₀ *ᵥ v) =
      ((algebraMap k K).mapMatrix B₀) *ᵥ ((↑u : Matrix (Fin n) (Fin n) K) *ᵥ v)
    rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ v) (congrArg Units.val hAB)
  let j := Module.AEval.of k (Fin n → K) (extendedEnd (K := K) B₀)
  let fP : Module.AEval k (Fin n → K) (extendedEnd (K := K) A₀) ≃ₗ[k[X]]
      Module.AEval k (Fin n → K) (extendedEnd (K := K) B₀) :=
    LinearEquiv.ofAEval _ (f.trans j) fun v ↦ by
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Module.AEval.X_smul_of]
      exact congrArg j (hf v)
  let e := (extendedModuleEquiv b A₀).symm.trans
    (fP.trans (extendedModuleEquiv b B₀))
  let : Finite (MatrixModule A₀) :=
    Finite.of_equiv (Fin n → k) (Module.AEval.of k _ (Matrix.toLin' A₀)).toEquiv
  let : Finite (MatrixModule B₀) :=
    Finite.of_equiv (Fin n → k) (Module.AEval.of k _ (Matrix.toLin' B₀)).toEquiv
  obtain ⟨g⟩ := finite_modules_cancel_pi _ e
  let i := Module.AEval.of k (Fin n → k) (Matrix.toLin' A₀)
  let l := Module.AEval.of k (Fin n → k) (Matrix.toLin' B₀)
  let G := (i.trans (g.restrictScalars k)).trans l.symm
  have hG (v : Fin n → k) : G (A₀ *ᵥ v) = B₀ *ᵥ G v := by
    have hh := congrArg l.symm (g.map_smul (Polynomial.X : k[X]) (i v))
    change l.symm (g ((Polynomial.X : k[X]) • Module.AEval.of k _ (Matrix.toLin' A₀) v)) =
      l.symm ((Polynomial.X : k[X]) • g (i v)) at hh
    rw [Module.AEval.X_smul_of, Module.AEval.of_symm_X_smul] at hh
    exact hh
  let U := GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv G)
  have hU : GeneralLinearGroup.toLin U = LinearMap.GeneralLinearGroup.ofLinearEquiv G :=
    GeneralLinearGroup.toLin.apply_symm_apply _
  have hc : U * A = B * U := by
    apply GeneralLinearGroup.toLin.injective
    rw [map_mul, map_mul, hU]
    apply Units.ext
    apply LinearMap.ext
    exact hG
  exact isConj_iff.mpr ⟨U, mul_inv_eq_iff_eq_mul.mpr hc⟩

end

variable {k K : Type*} [Field k] [Fintype k] [Field K] [Finite K] [Algebra k K]

omit [Fintype k] [Finite K] in
/-- The finite-field case is the field-extension reflection for actual
matrix units. The finite-ring theorem above still covers non-field rings. -/
theorem isConj_generalLinear_of_isConj_map {n : ℕ} (A B : GeneralLinearGroup (Fin n) k)
    (h : IsConj (GeneralLinearGroup.map (algebraMap k K) A)
      (GeneralLinearGroup.map (algebraMap k K) B)) : IsConj A B := by
  exact (TruthMines.Core.LinearAlgebra.CyclicModules.generalLinear_isConj_map_iff
    (algebraMap k K) A B).mp h

/-- The bijection is intrinsically characterized by the ordinary
conjugacy class of every base-field representative of the norm. -/
theorem residueShintaniNorm_eq_mk_of_isConj {n : ℕ} (X : GeneralLinearGroup (Fin n) K)
    (Y : GeneralLinearGroup (Fin n) k)
    (h : IsConj (twistedNorm (glFrobenius k K n) (Module.finrank k K) X)
      (GeneralLinearGroup.map (algebraMap k K) Y)) :
    residueShintaniNorm k K n (Quotient.mk _ X) = ConjClasses.mk Y := by
  obtain ⟨Z, hZ, hnorm, _⟩ := residueShintaniNorm_matching (k := k) n X
  rw [hZ, ConjClasses.mk_eq_mk_iff_isConj]
  exact isConj_generalLinear_of_isConj_map Z Y (hnorm.symm.trans h)

end TruthMines.Core.NumberTheory.Automorphic.Shintani
