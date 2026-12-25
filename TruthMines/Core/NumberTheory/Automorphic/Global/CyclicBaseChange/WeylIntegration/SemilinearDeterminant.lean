/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.CyclicBlockDeterminant
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.TensorNorm
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Determinant transfer for a semilinear cyclic operator

The fixed-field linear determinant of identity minus a semilinear
operator becomes the determinant of identity minus its ordered cyclic
matrix norm over the extension field. The proof splits the existing
Galois tensor algebra and applies the actual ordered block identity.
-/

@[expose] public section
noncomputable section

open Matrix Module
open scoped TensorProduct

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A coefficient Galois automorphism followed by a matrix, viewed
as a genuinely fixed-field linear endomorphism. -/
def semilinearMatrix (σ : Gal(E/F)) (M : Matrix ι ι E) : End F (ι → E) :=
  M.toLin'.restrictScalars F ∘ₗ LinearMap.pi (fun i => σ.toLinearMap.comp (LinearMap.proj i))

theorem semilinearMatrix_apply (σ : Gal(E/F)) (M : Matrix ι ι E) (x : ι → E) :
    semilinearMatrix σ M x = M.mulVec (fun j => σ (x j)) := rfl

variable [FiniteDimensional F E] [IsGalois F E]
variable {d : ℕ} (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (hd : orderOf σ = d+1)

private def powerEquiv : Fin (d+1) ≃ Gal(E/F) := by
  classical
  refine Equiv.ofBijective (fun i => σ^(i.val)) ⟨?_,?_⟩
  · intro i j he
    exact Fin.ext (pow_injOn_Iio_orderOf (by rw [hd]; exact i.isLt)
      (by rw [hd]; exact j.isLt) he)
  · intro g
    have hm : g ∈ Subgroup.zpowers σ := hσ.symm ▸ Subgroup.mem_top g
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hm)
    exact ⟨⟨k,by rw [← hd]; exact Finset.mem_range.mp hk⟩,rfl⟩

omit [IsGalois F E] in
private theorem powerEquiv_apply (i : Fin (d+1)) :
    powerEquiv σ hσ hd i = σ ^ i.val := rfl

private def swapSplitCoordinates :
    (ι → Gal(E/F) → E) ≃ₗ[E] ((Fin (d+1) × ι) → E) where
  toFun x j := x j.2 (powerEquiv σ hσ hd j.1)
  invFun x i τ := x ((powerEquiv σ hσ hd).symm τ,i)
  left_inv := by intro x; funext i τ; simp
  right_inv := by intro x; funext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def splitCoordinates :
    E ⊗[F] (ι → E) ≃ₗ[E] ((Fin (d+1) × ι) → E) := by
  classical
  exact (TensorProduct.piRight F E E (fun _ : ι => E)).trans
    ((LinearEquiv.piCongrRight fun _ : ι => (TensorNorm.splitEquiv F E E).toLinearEquiv).trans
      (swapSplitCoordinates σ hσ hd))

private theorem splitCoordinates_tmul (a : E) (x : ι → E) (i : Fin (d+1)) (j : ι) :
    splitCoordinates σ hσ hd (a ⊗ₜ[F] x) (i,j) = a * (σ ^ i.val) (x j) := by
  classical
  change (TensorNorm.splitEquiv F E E (a ⊗ₜ[F] x j)) (powerEquiv σ hσ hd i) = _
  rw [powerEquiv_apply]
  change TensorNorm.tensorEvaluation (T:=E) (M:=E) (σ ^ i.val) (a ⊗ₜ[F] x j) = _
  rw [TensorNorm.eval_tmul]
  simp

omit [FiniteDimensional F E] [IsGalois F E] in
include hd in
private theorem pow_cyclic_next (i : Fin (d+1)) :
    σ ^ (Fin.lastCases (motive := fun _ => Fin (d+1)) (0 : Fin (d+1)) (fun j : Fin d => j.succ) i).val = (σ ^ i.val) * σ := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last,Fin.val_zero,Fin.val_last,pow_zero,← pow_succ]
    rw [← hd,pow_orderOf_eq_one]
  · simp only [Fin.lastCases_castSucc,Fin.val_succ,Fin.val_castSucc,pow_succ]

/-- After splitting by all Galois embeddings, the actual fixed-field
operator becomes the ordered cyclic block matrix. -/
private theorem baseChange_semilinearMatrix_split (M : Matrix ι ι E) :
    let e := splitCoordinates σ hσ hd (ι:=ι)
    (e.toLinearMap ∘ₗ (semilinearMatrix σ M).baseChange E ∘ₗ e.symm.toLinearMap) =
      (cyclicBlock (fun i : Fin (d+1) => M.map (σ ^ i.val).toRingHom)).toLin' := by
  let e := splitCoordinates σ hσ hd (ι:=ι)
  let B := cyclicBlock (fun i : Fin (d+1) => M.map (σ ^ i.val).toRingHom)
  have h : ∀ t : E ⊗[F] (ι → E),
      e ((semilinearMatrix σ M).baseChange E t) = B.mulVec (e t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp [ha,hb,Matrix.mulVec_add]
    | tmul a x =>
      ext ⟨i,j⟩
      rw [LinearMap.baseChange_tmul]
      change splitCoordinates σ hσ hd (a ⊗ₜ[F] semilinearMatrix σ M x) (i,j) =
        B.mulVec (splitCoordinates σ hσ hd (a ⊗ₜ[F] x)) (i,j)
      rw [splitCoordinates_tmul,semilinearMatrix_apply]
      unfold B
      rw [cyclicBlock_mulVec]
      simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,splitCoordinates_tmul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      change a * ((σ ^ i.val) (M j k) * (σ ^ i.val) (σ (x k))) =
        (σ ^ i.val) (M j k) * (a * (σ ^ (Fin.lastCases (motive := fun _ => Fin (d+1)) (0 : Fin (d+1)) (fun l : Fin d => l.succ) i).val) (x k))
      rw [pow_cyclic_next σ hd i,AlgEquiv.mul_apply]
      ring
  apply LinearMap.ext
  intro y
  have H := h (e.symm y)
  rw [e.apply_symm_apply] at H
  exact H

include hσ hd in
/-- The actual scalar-extension determinant identity for the cyclic
semilinear matrix. No commutativity of the matrix coefficients is used. -/
theorem det_one_sub_semilinearMatrix (M : Matrix ι ι E) :
    algebraMap F E ((LinearMap.id - semilinearMatrix σ M).det) =
      (1 - (List.ofFn (fun i : Fin (d+1) => M.map (σ ^ i.val).toRingHom)).prod).det := by
  let e := splitCoordinates σ hσ hd (ι:=ι)
  let B := cyclicBlock (fun i : Fin (d+1) => M.map (σ ^ i.val).toRingHom)
  have h : e.toLinearMap ∘ₗ (LinearMap.id - semilinearMatrix σ M).baseChange E ∘ₗ
      e.symm.toLinearMap = (1 - B).toLin' := by
    rw [LinearMap.baseChange_sub,LinearMap.baseChange_id]
    change e.toLinearMap ∘ₗ (LinearMap.id - (semilinearMatrix σ M).baseChange E) ∘ₗ e.symm.toLinearMap = _
    rw [LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.id_comp,
      LinearEquiv.comp_coe,LinearEquiv.symm_trans_self,LinearEquiv.refl_toLinearMap,
      baseChange_semilinearMatrix_split σ hσ hd]
    rw [← Matrix.toLin'_one,← map_sub]
  rw [← LinearMap.det_baseChange,← LinearMap.det_conj _ e,h,LinearMap.det_toLin']
  exact det_one_sub_cyclicBlock d _

omit [FiniteDimensional F E] [IsGalois F E] in
/-- Powers of the fixed-field linear operator multiply the successive
Galois images of its matrix, in the same order as the cyclic norm. -/
theorem semilinearMatrix_pow_apply (M : Matrix ι ι E) (k : ℕ) (x : ι → E) :
    (semilinearMatrix σ M ^ k) x =
      (List.ofFn (fun i : Fin k => M.map (σ ^ i.val).toRingHom)).prod.mulVec
        (fun j => (σ ^ k) (x j)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply,ih,semilinearMatrix_apply,List.ofFn_succ',List.prod_concat,
      ← Matrix.mulVec_mulVec]
    congr 1
    ext j
    change (σ^k).toRingHom (M.mulVec (fun j => σ (x j)) j) = _
    rw [RingHom.map_mulVec]
    rfl


section Intrinsic

variable {V : Type*} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
variable [FiniteDimensional E V]

include hσ hd in
/-- Intrinsic semilinear determinant transfer, independent of any
coordinate choice. The cyclic power is a genuine extension-field linear
map provided by its actual action, not an assumed determinant identity. -/
theorem det_one_sub_semilinear (f : End F V) (g : End E V)
    (hf : ∀ (a : E) (x : V), f (a • x) = σ a • f x)
    (hg : ∀ x : V, (f^(d+1)) x = g x) :
    algebraMap F E ((LinearMap.id - f).det) = (LinearMap.id - g).det := by
  classical
  let b := Module.finBasis E V
  let m := Module.finrank E V
  let e := b.equivFun
  let eF := e.restrictScalars F
  let M : Matrix (Fin m) (Fin m) E := fun i j => e (f (b j)) i
  have hM : eF.conj f = semilinearMatrix σ M := by
    apply LinearMap.ext
    intro x
    ext i
    rw [LinearEquiv.conj_apply_apply,semilinearMatrix_apply]
    change e (f (b.equivFun.symm x)) i = M.mulVec (fun j => σ (x j)) i
    rw [Basis.equivFun_symm_apply,map_sum,map_sum]
    simp only [hf,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,M,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j hj
    exact mul_comm _ _
  let P := (List.ofFn (fun i : Fin (d+1) => M.map (σ ^ i.val).toRingHom)).prod
  have hP : P.toLin' = e.conj g := by
    apply LinearMap.ext
    intro x
    have hp := semilinearMatrix_pow_apply σ M (d+1) x
    rw [← hM] at hp
    change (eF.conjRingEquiv f ^ (d+1)) x = _ at hp
    rw [← map_pow] at hp
    have hperiod : σ^(d+1) = 1 := by rw [← hd,pow_orderOf_eq_one]
    rw [hperiod] at hp
    change eF ((f^(d+1)) (eF.symm x)) = P.mulVec x at hp
    rw [hg] at hp
    exact hp.symm
  have hfdet : (LinearMap.id - eF.conj f).det = (LinearMap.id - f).det := by
    change (1 - eF.conjRingEquiv f).det = (1-f).det
    rw [← map_one eF.conjRingEquiv,← map_sub]
    change (eF.toLinearMap ∘ₗ (1-f) ∘ₗ eF.symm.toLinearMap).det = _
    exact LinearMap.det_conj (1-f) eF
  have hgdet : (LinearMap.id - e.conj g).det = (LinearMap.id - g).det := by
    change (1 - e.conjRingEquiv g).det = (1 - g).det
    rw [← map_one e.conjRingEquiv,← map_sub]
    change (e.toLinearMap ∘ₗ (1-g) ∘ₗ e.symm.toLinearMap).det = _
    exact LinearMap.det_conj (1-g) e
  rw [← hfdet,hM,det_one_sub_semilinearMatrix σ hσ hd]
  change (1 - P).det = _
  rw [← LinearMap.det_toLin',map_sub,Matrix.toLin'_one,hP,hgdet]

end Intrinsic

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
