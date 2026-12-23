module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.Jacquet
public import Mathlib.Data.Matrix.Basis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Measure
/-! # The real Whittaker law with the coordinate Haar normalization

Right translation in the strict upper entries is affine. Its linear part
is block triangular, with identity diagonal blocks. In particular, the
measure in the defining Jacquet integral is truly invariant, with no hidden
Haar normalization or assumption about Jacobians.
-/
@[expose] public section
noncomputable section
open Matrix MeasureTheory
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}
local notation "Root" => Unitriangular.UpperIndex n
local notation "U" => inversionUnipotent ℝ (Fin.revPerm (n:=n))
local notation "Coord" => UpperCoordinates n
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

private def strictMatrix (x:Coord):Mat:= Matrix.of fun i j=>if h:i<j then x ⟨(i,j),h⟩ else 0
private theorem strictMatrix_add (x y:Coord):
    strictMatrix (x+y)=strictMatrix x+strictMatrix y:=by
  ext i j;by_cases h:i<j <;> simp [strictMatrix,h]
private theorem strictMatrix_smul (r:ℝ)(x:Coord):
    strictMatrix (r • x)=r • strictMatrix x:=by
  ext i j;by_cases h:i<j <;> simp [strictMatrix,h]

private theorem chart_matrix (x:Coord):(rootChart n x).val.val=1+strictMatrix x:=by
  ext i j
  change (Unitriangular.ofUpper x) i j=(1+strictMatrix x:Mat) i j
  by_cases h:i<j
  · simp [Unitriangular.ofUpper,strictMatrix,h,h.ne]
  · by_cases he:i=j
    · subst j;simp [strictMatrix]
    · simp [Unitriangular.ofUpper,strictMatrix,h,he]

@[simp] theorem rootChart_symm_entry (u:U)(p:Root):
    (rootChart n).symm u p=u.val.val p.val.1 p.val.2:=rfl

/-- Strict upper coordinates of right translation by the actual group element. -/
def coordinateRight (u:U)(x:Coord):Coord:=(rootChart n).symm (rootChart n x*u)
@[simp] theorem rootChart_coordinateRight (u:U)(x:Coord):
    rootChart n (coordinateRight u x)=rootChart n x*u:=(rootChart n).apply_symm_apply _

private def rightLinear (u:U):Coord→ₗ[ℝ]Coord where
  toFun x p:=(strictMatrix x*u.val.val) p.val.1 p.val.2
  map_add' x y:=by
    ext p
    change (strictMatrix (x+y)*u.val.val) _ _=_
    rw [strictMatrix_add,add_mul];rfl
  map_smul' r x:=by
    ext p
    change (strictMatrix (r • x)*u.val.val) _ _=_
    rw [strictMatrix_smul,Matrix.smul_mul];rfl

private theorem right_affine (u:U) (x:Coord):
    coordinateRight u x=rightLinear u x+(rootChart n).symm u:=by
  ext p
  change ((rootChart n x).val.val*u.val.val) p.val.1 p.val.2=
    (strictMatrix x*u.val.val) p.val.1 p.val.2+u.val.val p.val.1 p.val.2
  rw [chart_matrix,add_mul,one_mul,Matrix.add_apply,add_comm]

private theorem strictMatrix_single (q:Root):
    strictMatrix (Pi.single q (1:ℝ))=Matrix.single q.val.1 q.val.2 1:=by
  ext i j
  by_cases h:i<j
  · let p:Root:=⟨(i,j),h⟩
    have P:(p=q) ↔ (q.val.1=i ∧ q.val.2=j):=by
      constructor
      · intro e; subst q;exact ⟨rfl,rfl⟩
      · rintro ⟨e,f⟩;exact Subtype.ext (Prod.ext e.symm f.symm)
    change (if H:i<j then (Pi.single q (1:ℝ):Coord) ⟨(i,j),H⟩ else (0:ℝ))=_
    rw [dite_eq_left h,Matrix.single_apply]
    change (Pi.single q (1:ℝ):Coord) p=_
    by_cases hp:p=q
    · rw [ite_eq_left (P.mp hp),hp,Pi.single_eq_same]
    · rw [ite_eq_right (P.not.mp hp),Pi.single_eq_of_ne hp]
  · have neq:¬(q.val.1=i ∧ q.val.2=j):=by
      rintro ⟨e,f⟩;exact h (e ▸ f ▸ q.2)
    simp [strictMatrix,h,neq]

private theorem right_matrix_entry (u:U)(p q:Root):
    LinearMap.toMatrix' (rightLinear u) p q=
      if p.val.1=q.val.1 then u.val.val q.val.2 p.val.2 else 0:=by
  rw [LinearMap.toMatrix'_apply]
  change (strictMatrix (Pi.single q 1)*u.val.val) p.val.1 p.val.2=_
  rw [strictMatrix_single]
  by_cases h:p.val.1=q.val.1
  · rw [ite_eq_left h,h,Matrix.single_mul_apply_same,one_mul]
  · rw [ite_eq_right h,Matrix.single_mul_apply_of_ne _ _ _ _ _ h]

private theorem right_det (u:U): (LinearMap.toMatrix' (rightLinear u)).det=1:=by
  classical
  let M:=LinearMap.toMatrix' (rightLinear u)
  let b:Root → (Fin n)ᵒᵈ:=fun p=>OrderDual.toDual p.val.2
  have tri:M.BlockTriangular b:=by
    intro p q hpq
    change p.val.2<q.val.2 at hpq
    rw [show M p q=_ from right_matrix_entry u p q]
    split
    · exact ((mem_inversionUnipotent_iff _ _).mp u.2).1 _ _ hpq
    · rfl
  change M.det=1
  rw [tri.det]
  refine Finset.prod_eq_one fun j _=>?_
  have diag:M.toSquareBlock b j=1:=by
    ext p q
    change M p.val q.val=(1:Matrix {k // b k=j} {k // b k=j} ℝ) p q
    rw [show M p.val q.val=_ from right_matrix_entry u _ _]
    have eqcols:p.val.val.2=q.val.val.2:=congrArg OrderDual.ofDual (p.2.trans q.2.symm)
    by_cases hr:p.val.val.1=q.val.val.1
    · have eq:p=q:=Subtype.ext (Subtype.ext (Prod.ext hr eqcols))
      subst q
      rw [ite_eq_left rfl,Matrix.one_apply_eq]
      exact ((mem_inversionUnipotent_iff _ _).mp u.2).2.1 _
    · have ne:p≠q:=fun e=>hr (congrArg (fun t:{k // b k=j}=>t.val.val.1) e)
      rw [ite_eq_right hr,Matrix.one_apply_ne ne]
  rw [diag,Matrix.det_one]

private theorem continuous_coordinateRight (u:U): Continuous (coordinateRight u):=by
  simp_rw [funext (right_affine u)]
  exact (rightLinear u).continuous_of_finiteDimensional.add continuous_const

theorem coordinateRight_preserves_volume (u:U):
    MeasurePreserving (coordinateRight u) volume volume:=by
  have H : MeasurePreserving (rightLinear u) volume volume:=by
    refine ⟨(rightLinear u).continuous_of_finiteDimensional.measurable,?_⟩
    let M:=LinearMap.toMatrix' (rightLinear u)
    have hd:M.det=1:=right_det u
    have e:=Real.map_matrix_volume_pi_eq_smul_volume_pi (M:=M) (hd ▸ one_ne_zero)
    simpa [M,hd,Matrix.toLin'_toMatrix'] using e
  have he : coordinateRight u=(fun z:Coord=>z+(rootChart n).symm u) ∘ (rightLinear u) := funext (right_affine u)
  rw [he]
  exact (measurePreserving_add_right (volume:Measure Coord) ((rootChart n).symm u)).comp H

private def rightHomeomorph (u:U):Coord≃ₜCoord where
  toFun:=coordinateRight u
  invFun:=coordinateRight u⁻¹
  left_inv x:=by simp [coordinateRight,mul_assoc]
  right_inv x:=by simp [coordinateRight,mul_assoc]
  continuous_toFun:=continuous_coordinateRight u
  continuous_invFun:=continuous_coordinateRight u⁻¹

theorem sphericalJacquet_left_unipotent (a:Fin n→ℂ)(u:U)(g:Gn n ℝ):
    sphericalJacquet a (u.val*g)=(realGenericCharacter n u:ℂ)*sphericalJacquet a g:=by
  have fe (x:Coord):
      jacquetIntegrand a (u.val*g) x=
      (realGenericCharacter n u:ℂ)*jacquetIntegrand a g (coordinateRight u x):=by
    unfold jacquetIntegrand
    rw [rootChart_coordinateRight,map_mul]
    simp only [Subgroup.coe_mul,_root_.mul_inv_rev,Circle.coe_mul,Circle.coe_inv,mul_assoc]
    have hz : ((realGenericCharacter n u:Circle):ℂ)≠0:=Circle.coe_ne_zero _
    field_simp [hz]
  unfold sphericalJacquet
  simp_rw [fe]
  rw [integral_const_mul]
  congr 1
  exact (coordinateRight_preserves_volume u).integral_comp (rightHomeomorph u).measurableEmbedding _

theorem sphericalWhittaker_left_unipotent (a:Fin n→ℂ)(u:U)(g:Gn n ℝ):
    sphericalWhittaker a (u.val*g)=(realGenericCharacter n u:ℂ)*sphericalWhittaker a g:=by
  unfold sphericalWhittaker
  rw [sphericalJacquet_left_unipotent]
  ring

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.coordinateRight_preserves_volume
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.sphericalWhittaker_left_unipotent
