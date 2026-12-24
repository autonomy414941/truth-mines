/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.EllipticNorm
public import TruthMines.Core.LinearAlgebra.Matrix.PrimaryModules
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Base change of polynomial quotient algebras

The native tensor equivalence for a polynomial quotient is compatible
with its root and the actual coefficient automorphism.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Polynomial Algebra
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence
open scoped TensorProduct
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Order
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.TensorNorm
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The actual base change of an adjoined-root algebra, using Mathlib's
native tensor equivalence followed by its coefficient ring unit. -/
def rootBaseChangeLeft (p : F[X]) :
    E ⊗[F] AdjoinRoot p ≃ₐ[E] AdjoinRoot (p.map (algebraMap F E)) :=
  (AdjoinRoot.tensorAlgEquiv (T:=E) p (p.map Algebra.TensorProduct.includeRight.toRingHom) rfl).trans
    (AdjoinRoot.mapAlgEquiv (Algebra.TensorProduct.rid F E E) _ _ (by
      rw [Polynomial.map_map]
      have he : ((Algebra.TensorProduct.rid F E E : E ⊗[F] F ≃ₐ[E] E) : E ⊗[F] F →+* E).comp
        (Algebra.TensorProduct.includeRight : F →ₐ[F] E ⊗[F] F).toRingHom = algebraMap F E := by
        ext r
        simp [Algebra.TensorProduct.rid_tmul,Algebra.smul_def]
      rw [he]))

def rootBaseChange (p : F[X]) :
    AdjoinRoot p ⊗[F] E ≃ₐ[F] AdjoinRoot (p.map (algebraMap F E)) :=
  (Algebra.TensorProduct.comm F (AdjoinRoot p) E).trans
    ((rootBaseChangeLeft (E:=E) p).restrictScalars F)

@[simp] theorem rootBaseChange_root (p : F[X]) :
    rootBaseChange (E:=E) p (AdjoinRoot.root p ⊗ₜ[F] (1:E)) =
      AdjoinRoot.root (p.map (algebraMap F E)) := by
  change rootBaseChangeLeft p ((1:E) ⊗ₜ[F] AdjoinRoot.root p) = _
  unfold rootBaseChangeLeft
  rw [AlgEquiv.trans_apply,AdjoinRoot.tensorAlgEquiv_root]
  exact AdjoinRoot.map_root (Algebra.TensorProduct.rid F E E).toRingHom
    (p.map (Algebra.TensorProduct.includeRight : F →ₐ[F] E ⊗[F] F).toRingHom)
    (p.map (algebraMap F E)) (by
      rw [Polynomial.map_map]
      have h : (Algebra.TensorProduct.rid F E E).toRingHom.comp
          (Algebra.TensorProduct.includeRight : F →ₐ[F] E ⊗[F] F).toRingHom =
          algebraMap F E := by ext r; simp [Algebra.TensorProduct.rid_tmul,Algebra.smul_def]
      rw [h])

@[simp] theorem rootBaseChange_coeff (p : F[X]) (a : E) :
    rootBaseChange (E:=E) p ((1:AdjoinRoot p) ⊗ₜ[F] a) =
      AdjoinRoot.of _ a := by
  change rootBaseChangeLeft p (a ⊗ₜ[F] (1:AdjoinRoot p)) = _
  exact AlgEquiv.commutes _ a

theorem rootBaseChange_mk (p q : F[X]) :
    rootBaseChange (E:=E) p (AdjoinRoot.mk p q ⊗ₜ[F] (1:E)) =
      AdjoinRoot.mk _ (q.map (algebraMap F E)) := by
  let f := ((rootBaseChange (E:=E) p).toRingHom.comp
      (Algebra.TensorProduct.includeLeft : AdjoinRoot p →ₐ[F] AdjoinRoot p ⊗[F] E).toRingHom).comp
      (AdjoinRoot.mk p)
  let g := (AdjoinRoot.mk (p.map (algebraMap F E))).comp (Polynomial.mapRingHom (algebraMap F E))
  have hfg : f = g := by
    apply Polynomial.ringHom_ext
    · intro r
      change rootBaseChange (E:=E) p (AdjoinRoot.mk p (C r) ⊗ₜ[F] (1:E)) = _
      rw [AdjoinRoot.mk_C]
      change rootBaseChange (E:=E) p (algebraMap F (AdjoinRoot p ⊗[F] E) r) = _
      rw [AlgEquiv.commutes]
      rw [IsScalarTower.algebraMap_apply F E (AdjoinRoot (p.map (algebraMap F E)))]
      simp [g,AdjoinRoot.algebraMap_eq]
    · change rootBaseChange p (AdjoinRoot.root p ⊗ₜ[F] (1:E)) =
        AdjoinRoot.mk _ ((X : F[X]).map (algebraMap F E))
      rw [Polynomial.map_X,← AdjoinRoot.root,rootBaseChange_root]
  exact RingHom.congr_fun hfg q

def quotientCoefficients (p : F[X]) (σ : Gal(E/F)) :
    AdjoinRoot (p.map (algebraMap F E)) ≃+* AdjoinRoot (p.map (algebraMap F E)) :=
  monicCoefficientAut σ.toRingEquiv _ (map_monicBase_fixed (algebraMap F E) σ.toRingEquiv
    (fun a => σ.commutes a) p)

theorem quotientCoefficients_mk (p : F[X]) (σ : Gal(E/F)) (q : E[X]) :
    quotientCoefficients p σ (AdjoinRoot.mk _ q) =
      AdjoinRoot.mk _ (q.map σ.toRingHom) :=
  monicCoefficientAut_mk σ.toRingEquiv _ (map_monicBase_fixed (algebraMap F E)
    σ.toRingEquiv (fun a => σ.commutes a) p) q

theorem rootBaseChange_galois (p : F[X]) (σ : Gal(E/F)) (x : AdjoinRoot p ⊗[F] E) :
    rootBaseChange p (tensorRightAut (A:=AdjoinRoot p) σ x) =
      quotientCoefficients p σ (rootBaseChange p x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx,hy]
  | tmul a b =>
    obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective a
    rw [tensorRightAut_tmul]
    have split (c : E) : AdjoinRoot.mk p q ⊗ₜ[F] c =
      (AdjoinRoot.mk p q ⊗ₜ[F] (1:E)) * ((1:AdjoinRoot p) ⊗ₜ[F] c) := by simp
    rw [split (σ b),split b,map_mul,map_mul,map_mul,rootBaseChange_mk,
      rootBaseChange_coeff,quotientCoefficients_mk]
    have hσ : σ.toRingEquiv.toRingHom.comp (algebraMap F E) = algebraMap F E := by ext r; simp
    rw [Polynomial.map_map,hσ,rootBaseChange_coeff]
    have hc : quotientCoefficients p σ (AdjoinRoot.of _ b) = AdjoinRoot.of _ (σ b) := by
      rw [← AdjoinRoot.mk_C,quotientCoefficients_mk,Polynomial.map_C,AdjoinRoot.mk_C]
      rfl
    rw [hc]
end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.TensorNorm
