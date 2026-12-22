import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace CasselsRightScalarDefectScratch

variable {C X M : Type} [Group C] [Group X] [Group M]
variable (S : GroupExtension C X M)

/-- The genuine scalar coefficient of two lifts of the same point.
Exactness of the extension supplies the scalar, and injectivity makes
it unique. The order here agrees with the right-positioned split defect. -/
theorem existsUnique_rightScalar (u v : X) (h : S.rightHom u = S.rightHom v) :
    ∃! a, u = S.inl a * v := by
  have hx : u * v⁻¹ ∈ S.rightHom.ker := by
    exact MonoidHom.mem_ker.2 (by rw [map_mul,map_inv,h,mul_inv_cancel])
  rw [← S.range_inl_eq_ker_rightHom] at hx
  obtain ⟨a,ha⟩ := hx
  have hEq : S.inl a * v = u := by rw [ha,mul_assoc,inv_mul_cancel,mul_one]
  refine ⟨a,hEq.symm,fun b hb => S.inl_injective ?_⟩
  exact mul_right_cancel (hb.symm.trans hEq.symm)

/-- Extending by the identity off the equal-projection locus lets one
take the pointwise scalar of locally constant cochains without choosing
any additional continuity witness on an ambient theta group. -/
def rightScalar (u v : X) : C :=
  if h : S.rightHom u = S.rightHom v then
    (existsUnique_rightScalar S u v h).exists.choose
  else 1

theorem rightScalar_spec (u v : X) (h : S.rightHom u = S.rightHom v) :
    u = S.inl (rightScalar S u v) * v := by
  unfold rightScalar
  rw [dif_pos h]
  exact (existsUnique_rightScalar S u v h).exists.choose_spec

theorem rightScalar_locallyConstant {Z : Type} [TopologicalSpace Z] (u v : Z → X)
    (hu : IsLocallyConstant u) (hv : IsLocallyConstant v) :
    IsLocallyConstant (fun x => rightScalar S (u x) (v x)) :=
  (hu.prodMk hv).comp (fun p : X × X => rightScalar S p.1 p.2)

#print axioms existsUnique_rightScalar
#print axioms rightScalar_spec
#print axioms rightScalar_locallyConstant

end CasselsRightScalarDefectScratch
