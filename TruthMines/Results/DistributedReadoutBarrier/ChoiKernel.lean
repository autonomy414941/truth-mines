module
public import TruthMines.Results.DistributedReadoutBarrier.ChoiProjector

/-! Expand the kernel of the actual projector along the open terminal
inputs. All dependence on the remaining raw constraints and their inverse
filters is carried by the boundary coefficients. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Core.OperatorTheory.ManyBody.Detectability.Internal.WindowKernels

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {m k : ℕ} {ε : ℝ} {D : ChoiTest α}


omit [DecidableEq α] in
private theorem applied (D : ChoiTest α) (F : Op (Fin D.h × Fin D.t))
    (v : α → ℂ) (a : Fin D.h × Fin D.t) (y : Fin D.o) (x : Fin D.i) :
    (inflate D.loc F *ᵥ v) (D.loc.symm (a,y,x)) =
      ∑ h, ∑ z, F a (h,z) * v (D.loc.symm ((h,z),y,x)) := by
  change (∑ p, inflate D.loc F (D.loc.symm (a,y,x)) p * v p) = _
  rw [← D.loc.symm.sum_comp (fun p => inflate D.loc F (D.loc.symm (a,y,x)) p * v p)]
  simp [Fintype.sum_prod_type, inflate_apply, ite_mul]

private theorem raw_columns (D : ChoiTest α) (v : α → ℂ)
    (hv : (1-D.raw) *ᵥ v = 0) :
    ∃ c : Fin D.t → ℂ, v = D.J *ᵥ c := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
  refine ⟨(D.h * D.i : ℂ)⁻¹ • (D.rest *ᵥ D.Jᴴ *ᵥ v),hv.trans ?_⟩
  rw [ChoiTest.raw, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [Fintype α] [DecidableEq α] in
private theorem column_value (D : ChoiTest α) (c : Fin D.t → ℂ)
    (h : Fin D.h) (z : Fin D.t) (y : Fin D.o) (x : Fin D.i) :
    (D.J *ᵥ c) (D.loc.symm ((h,z),y,x)) = D.gate y (h,x) * c z := by
  simp [ChoiTest.J, Matrix.mulVec, dotProduct, ite_mul]

public theorem boundary_expansion (hD : D.valid) {u : α → ℂ}
    (hu : rowProjector D.pre *ᵥ u = 0) :
    ∃ b : Fin D.h → (Fin D.h × Fin D.t) → ℂ,
      ∀ y z x, u (D.loc.symm (z,y,x)) = ∑ h, b h z * D.gate y (h,x) := by
  obtain ⟨_,_,_,_,_,_,⟨F,hF⟩,_⟩ := hD
  rw [row_kernel, ChoiTest.pre, ← Matrix.mulVec_mulVec] at hu
  obtain ⟨c,hc⟩ := raw_columns D _ hu
  have hu' : u = inflate D.loc F *ᵥ (D.J *ᵥ c) := by
    rw [← hc, Matrix.mulVec_mulVec, ← inflate_mul, hF, inflate_one, Matrix.one_mulVec]
  refine ⟨fun h z => ∑ r, F z (h,r) * c r,?_⟩
  intro y z x
  rw [hu', applied]
  apply sum_congr rfl
  intro h _
  rw [sum_mul]
  exact sum_congr rfl fun r _ => by rw [column_value]; ring

public theorem tilted_boundary (hD : D.valid) (v : α → ℂ) :
    D.parent *ᵥ v = 0 ↔ ∃ u, rowProjector D.pre *ᵥ u = 0 ∧
      v = fun x => D.tilt (D.word x) * u x := by
  obtain ⟨_,_,_,_,_,_,_,ha,_⟩ := hD
  rw [ChoiTest.parent, row_kernel, ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    refine ⟨D.removeTilt *ᵥ v,(row_kernel D.pre _).mpr h,?_⟩
    funext x
    rw [ChoiTest.removeTilt, Matrix.mulVec_diagonal, mul_inv_cancel_left₀ (ha _)]
  · rintro ⟨u,hu,rfl⟩
    have h : D.removeTilt *ᵥ (fun x => D.tilt (D.word x) * u x) = u := by
      funext x
      rw [ChoiTest.removeTilt, Matrix.mulVec_diagonal, inv_mul_cancel_left₀ (ha _)]
    rw [h]
    exact (row_kernel _ _).mp hu

end
end TruthMines.Results.DistributedReadoutBarrier
