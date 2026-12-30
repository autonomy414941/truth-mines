module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Choi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Construct the orthogonal rejection projector and verify the inverse sandwich. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Core.OperatorTheory.ManyBody.Detectability.Internal.WindowKernels

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {m k : ℕ} {ε : ℝ} {D : ChoiTest α}


public theorem row_herm (C : Op α) : (rowProjector C).IsHermitian :=
  (Matrix.isHermitian_one).sub (kernelProjector_hermitian _)

public theorem row_idem (C : Op α) : rowProjector C * rowProjector C = rowProjector C := by
  rw [rowProjector, sub_mul, one_mul, mul_sub, mul_one, kernelProjector_idempotent,
    sub_self, sub_zero]

open scoped ComplexOrder in
public theorem row_kernel (C : Op α) (v : α → ℂ) :
    rowProjector C *ᵥ v = 0 ↔ C *ᵥ v = 0 := by
  rw [← Matrix.conjTranspose_mul_self_mulVec_eq_zero C v]
  let h := Matrix.isHermitian_conjTranspose_mul_self C
  change (1 - kernelProjector h) *ᵥ v = 0 ↔ _
  constructor
  · intro hv
    have he : Cᴴ * C * (1-kernelProjector h) = Cᴴ * C := by
      rw [mul_sub, mul_one, mul_kernelProjector, sub_zero]
    exact (congrArg (fun U => U *ᵥ v) he.symm).trans (by
      rw [← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero])
  · intro hv
    obtain ⟨Z,hZ⟩ := exists_kernel_complement_factor h
    rw [← hZ, ← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]

omit [DecidableEq α] in
private theorem columns (D : ChoiTest α) (hU : D.gateᴴ * D.gate = 1) :
    D.Jᴴ * D.J = (D.h * D.i : ℂ) • (1 : Op (Fin D.t)) := by
  have unit (h : Fin D.h) (x : Fin D.i) :
      (∑ y, (starRingEnd ℂ) (D.gate y (h,x)) * D.gate y (h,x)) = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrArg (fun M => M (h,x) (h,x)) hU
  ext a b
  rw [Matrix.mul_apply, ← D.loc.symm.sum_comp (fun p => D.Jᴴ a p * D.J p b)]
  by_cases hab : a = b
  · subst b
    simp only [Fintype.sum_prod_type, ChoiTest.J, Matrix.conjTranspose_apply,
      Matrix.of_apply, Equiv.apply_symm_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, mul_one]
    have hs (h : Fin D.h) :
        (∑ y, ∑ x : Fin D.i, (starRingEnd ℂ) (D.gate y (h,x)) * D.gate y (h,x)) = (D.i : ℂ) := by
      rw [sum_comm]
      simp [unit]
    simp [apply_ite, ite_mul, sum_ite_irrel, hs]
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hab, smul_zero]
    apply sum_eq_zero
    rintro ⟨⟨h,z⟩,y,x⟩ _
    by_cases ha : z = a
    · simp [ChoiTest.J, Matrix.conjTranspose_apply, ha, hab]
    · simp [ChoiTest.J, Matrix.conjTranspose_apply, ha]

omit [DecidableEq α] in
public theorem raw_projection (hD : D.valid) :
    D.raw.IsHermitian ∧ D.raw * D.raw = D.raw := by
  obtain ⟨hh,hi,hU,_,hR,hR',_⟩ := hD
  have nn : (D.h * D.i : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hh.ne') (by exact_mod_cast hi.ne')
  constructor
  · change D.rawᴴ = D.raw
    simp [ChoiTest.raw, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      hR.eq, Matrix.mul_assoc]
  · let a := (D.h * D.i : ℂ)
    have he : D.J * D.rest * D.Jᴴ * (D.J * D.rest * D.Jᴴ) =
        a • (D.J * D.rest * D.Jᴴ) := by
      rw [Matrix.mul_assoc (D.J * D.rest), ← Matrix.mul_assoc D.Jᴴ,
        ← Matrix.mul_assoc D.Jᴴ, columns D hU, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc D.J,
        hR']
    rw [ChoiTest.raw, Matrix.smul_mul, Matrix.mul_smul, he]
    unfold a
    rw [smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ nn, mul_one]

public theorem sandwich (hD : D.valid) :
    (D.pre * D.removeTilt)ᴴ * (D.pre * D.removeTilt) =
      D.filteredᴴ * (1-D.raw) * D.filtered := by
  obtain ⟨hh,hp⟩ := raw_projection hD
  have hs : (1-D.raw) * (1-D.raw) = 1-D.raw := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]
  have he : D.pre * D.removeTilt = (1-D.raw) * D.filtered := by
    rw [ChoiTest.pre, ChoiTest.filtered, Matrix.mul_assoc]
  rw [he, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    hh.eq, ← Matrix.mul_assoc, Matrix.mul_assoc D.filteredᴴ, hs]

end
end TruthMines.Results.DistributedReadoutBarrier
