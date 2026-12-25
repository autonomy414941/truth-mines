/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.NativeLocalChart
public import Mathlib.Topology.Algebra.Group.Matrix

@[expose] public section
noncomputable section

open Set Matrix Module Metric NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.Matrix.RegularCentralizer
open scoped Matrix.Norms.Operator

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

section Projection
variable {k X : Type*} [Field k] [AddCommGroup X] [Module k X] [FiniteDimensional k X]

/-- The determinant of the identity on the fixed space plus the
adjoint difference on its complement is the quotient determinant. -/
theorem det_fixed_projection (A P : End k X) (H : Submodule k X)
    (hA : ∀ x∈H, A x=x) (hP : ∀ x∈H, P x=x) (hPmem : ∀ x, P x∈H) :
    (LinearMap.id-A.comp (LinearMap.id-P)).det = (LinearMap.id-quotientOfFixed A H hA).det := by
  let L := LinearMap.id-A.comp (LinearMap.id-P)
  have hfix (x : X) (hx : x∈H) : L x=x := by simp [L,hP x hx]
  have hstable : H≤H.comap L := fun x hx => by change L x∈H; rwa [hfix x hx]
  have hr : L.restrict hstable=LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (hfix x.val x.prop)
  have hq : H.mapQ H L hstable = LinearMap.id-quotientOfFixed A H hA := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := H.mkQ_surjective y
    change H.mkQ (L x) = H.mkQ x-H.mkQ (A x)
    have hz : H.mkQ (P x)=0 := (Submodule.Quotient.mk_eq_zero _).mpr (hPmem x)
    simp only [L,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply,
      map_sub,hA _ (hPmem x),hz,sub_zero]
  change L.det=_
  rw [LinearMap.det_eq_det_mul_det H L hstable,hr,hq,LinearMap.det_id,one_mul]

end Projection

variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] {n : ℕ}
local notation "G" => GeneralLinearGroup (Fin n) F
local notation "M" => Matrix (Fin n) (Fin n) F

omit [CompleteSpace F] in
theorem lieTorus_eq_of_mem {u t : G} (hu : u.val.charpoly.Separable)
    (ht : t.val.charpoly.Separable) (hm : t∈rationalTorus u) :
    lieTorus u=lieTorus t := by
  have hc : Commute t.val u.val :=
    congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp hm)
  ext X
  rw [mem_lieTorus_iff,mem_lieTorus_iff]
  exact ⟨fun hx => commute_matrix_of_charpoly_separable u.val X t.val hu hx hc,
    fun hx => commute_matrix_of_charpoly_separable t.val X u.val ht hx hc.symm⟩

/-- The ordinary discriminant on a fixed torus extends continuously as
the determinant on one fixed complement (including singular elements). -/
def fixedTorusDiscriminant (u t : G) : F :=
  let H := lieTorus u
  let p := (Submodule.exists_isCompl H).choose
  let P := H.projection p (Submodule.exists_isCompl H).choose_spec
  (LinearMap.id-(matrixAdjoint t).comp (LinearMap.id-P)).det

theorem fixedTorusDiscriminant_eq {u t : G} (hu : u.val.charpoly.Separable)
    (ht : t.val.charpoly.Separable) (hm : t∈rationalTorus u) :
    fixedTorusDiscriminant u t=ordinaryWeylDiscriminant t := by
  let H := lieTorus u
  let p := (Submodule.exists_isCompl H).choose
  let P := H.projection p (Submodule.exists_isCompl H).choose_spec
  have he : H=lieTorus t := lieTorus_eq_of_mem hu ht hm
  have hA : ∀ x∈H, matrixAdjoint t x=x := fun x hx=> matrixAdjoint_fixes_lieTorus t x (he ▸ hx)
  have hd := det_fixed_projection (matrixAdjoint t) P H hA
    (fun _ hx=>Submodule.projection_apply_of_mem_left _ hx)
    (fun x=>Submodule.projection_apply_mem _ x)
  change (LinearMap.id-(matrixAdjoint t).comp (LinearMap.id-P)).det=_
  rw [hd]
  have hEq (H' : Submodule F M) (h' : ∀ x∈H', matrixAdjoint t x=x) (hh : H'=lieTorus t) :
      (LinearMap.id-quotientOfFixed (matrixAdjoint t) H' h').det=ordinaryWeylDiscriminant t := by
    subst H'
    rfl
  exact hEq H hA he

theorem continuous_fixedTorusDiscriminant (u : G) : Continuous (fixedTorusDiscriminant u) := by
  let H := lieTorus u
  let p := (Submodule.exists_isCompl H).choose
  let P := H.projection p (Submodule.exists_isCompl H).choose_spec
  let b := Module.finBasis F M
  let Lm (t : G) : End F M := LinearMap.id-(matrixAdjoint t).comp (LinearMap.id-P)
  let f (t : G) := (Lm t).toMatrix b b
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    let L := b.equivFun.toContinuousLinearEquiv
    simp only [f,LinearMap.toMatrix_apply]
    change Continuous (fun t : G => L (Lm t (b j)) i)
    apply (continuous_apply i).comp
    apply L.continuous.comp
    change Continuous (fun t : G => b j-t.val*(b j-P (b j))*t⁻¹.val)
    exact continuous_const.sub ((Units.continuous_val.mul continuous_const).mul
      (Units.continuous_val.comp continuous_inv))
  exact hf.matrix_det.congr (fun t => LinearMap.det_toMatrix b _)

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
/-- The ordinary determinant module is locally constant on genuine
regular elements of a fixed rational torus. -/
theorem discriminantModule_local (u : GeneralLinearGroup (Fin n) v.place.Completion)
    (hu : u.val.charpoly.Separable) (t : rationalTorus u) (ht : t.val.val.charpoly.Separable) :
    ∃ U : Set (rationalTorus u), IsOpen U ∧ t∈U ∧ ∀ a∈U,
      a.val.val.charpoly.Separable →
        v.place.moduleCharacter (ordinaryWeylDiscriminant a.val) =
          v.place.moduleCharacter (ordinaryWeylDiscriminant t.val) := by
  let f := fixedTorusDiscriminant u ∘ (Subtype.val : rationalTorus u→_)
  have hf : Continuous f := (continuous_fixedTorusDiscriminant u).comp continuous_subtype_val
  let r := ‖f t‖
  have hr : 0<r := by
    apply norm_pos_iff.mpr
    rw [show f t=fixedTorusDiscriminant u t.val from rfl,fixedTorusDiscriminant_eq hu ht t.prop]
    exact ordinaryWeylDiscriminant_ne_zero t.val ht
  let U := f ⁻¹' sphere 0 r
  refine ⟨U,(IsUltrametricDist.isOpen_sphere _ hr.ne').preimage hf,by simp [U,r],?_⟩
  intro a ha ha'
  have he : ‖f a‖=‖f t‖ := by simpa [dist_zero_right,r] using (mem_sphere.mp ha)
  rw [Place.moduleCharacter_def,Place.moduleCharacter_def,
    ← fixedTorusDiscriminant_eq hu ha' a.prop,← fixedTorusDiscriminant_eq hu ht t.prop]
  exact congrArg (· ^ v.place.deg) he

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
