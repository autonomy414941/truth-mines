module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.HaarCovariance
public import Mathlib.MeasureTheory.Constructions.Pi
/-! # Opposite unipotent coordinates and left invariance of real root volume

Transposition in the antidiagonal reverses multiplication and permutes the
actual strict upper entries. Thus the known, exactly normalized right Haar
change of variables gives its left counterpart without a second Jacobian. -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}
local notation "U" => inversionUnipotent ℝ (Fin.revPerm (n:=n))
local notation "Root" => Unitriangular.UpperIndex n
local notation "Coord" => UpperCoordinates n

def flipRoot (n:ℕ):Unitriangular.UpperIndex n ≃ Unitriangular.UpperIndex n where
  toFun p:=⟨(p.val.2.rev,p.val.1.rev),Fin.rev_lt_rev.mpr p.2⟩
  invFun p:=⟨(p.val.2.rev,p.val.1.rev),Fin.rev_lt_rev.mpr p.2⟩
  left_inv p:=by apply Subtype.ext;exact Prod.ext (Fin.rev_rev _) (Fin.rev_rev _)
  right_inv p:=by apply Subtype.ext;exact Prod.ext (Fin.rev_rev _) (Fin.rev_rev _)

def flipRootCoordinates (n:ℕ):UpperCoordinates n ≃ᵐ UpperCoordinates n:=
  MeasurableEquiv.piCongrLeft (fun _:Unitriangular.UpperIndex n=>ℝ) (flipRoot n)

theorem flipCoordinates_preserves (n:ℕ):MeasurePreserving (flipRootCoordinates n) volume volume:=
  volume_measurePreserving_piCongrLeft _ _

private theorem flip_apply (x:Coord)(p:Root):flipRootCoordinates n x p=x (flipRoot n p):=by
  obtain ⟨q,rfl⟩:=(flipRoot n).surjective p
  change MeasurableEquiv.piCongrLeft (fun _:Root=>ℝ) (flipRoot n) x (flipRoot n q)=_
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  change x q=x ((flipRoot n).symm (flipRoot n q))
  rw [Equiv.symm_apply_apply]

private theorem flip_twice (x:Coord):flipRootCoordinates n (flipRootCoordinates n x)=x:=by
  funext p
  rw [flip_apply,flip_apply]
  change x ((flipRoot n).symm (flipRoot n p))=x p
  rw [Equiv.symm_apply_apply]

private theorem chart_flip (x:Coord)(i j:Fin n):
    (rootChart n (flipRootCoordinates n x)).val.val i j=(rootChart n x).val.val j.rev i.rev:=by
  by_cases h:i<j
  · calc
      _=flipRootCoordinates n x ⟨(i,j),h⟩:=rootChart_apply_entry _ _
      _=x ⟨(j.rev,i.rev),Fin.rev_lt_rev.mpr h⟩:=flip_apply _ _
      _=_:=(rootChart_apply_entry _ _).symm
  · rcases (le_of_not_gt h).eq_or_lt with eq|lt
    · subst j
      change (Unitriangular.ofUpper _) i i=(Unitriangular.ofUpper _) i.rev i.rev
      simp
    · change (Unitriangular.ofUpper _) i j=(Unitriangular.ofUpper _) j.rev i.rev
      rw [(Unitriangular.ofUpper _).below_diag_zero lt,
        (Unitriangular.ofUpper _).below_diag_zero (Fin.rev_lt_rev.mpr lt)]

private theorem flip_product (u v:U):
    flipRootCoordinates n ((rootChart n).symm (u*v))=
      (rootChart n).symm (rootChart n (flipRootCoordinates n ((rootChart n).symm v))*
        rootChart n (flipRootCoordinates n ((rootChart n).symm u))):=by
  funext p
  simp only [flip_apply,rootChart_symm_entry,Subgroup.coe_mul,Units.val_mul,Matrix.mul_apply]
  simp_rw [chart_flip,Equiv.apply_symm_apply]
  change (∑k:Fin n,u.val.val p.val.2.rev k*v.val.val k p.val.1.rev)=
    ∑k:Fin n,v.val.val k.rev p.val.1.rev*u.val.val p.val.2.rev k.rev
  rw [←Equiv.sum_comp (Fin.revPerm (n:=n)) (fun k=>u.val.val p.val.2.rev k*v.val.val k p.val.1.rev)]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

def coordinateLeft (u:U)(x:Coord):Coord:=(rootChart n).symm (u*rootChart n x)

@[simp] theorem rootChart_coordinateLeft (u:U)(x:Coord):
    rootChart n (coordinateLeft u x)=u*rootChart n x:=(rootChart n).apply_symm_apply _

/-- Lebesgue measure in the original real strict upper entries is
invariant under actual left multiplication by every upper unipotent. -/
theorem coordinateLeft_preserves_volume (u:U):
    MeasurePreserving (coordinateLeft u) volume volume:=by
  let flip:=flipRootCoordinates n
  let v:=rootChart n (flip ((rootChart n).symm u))
  have he:coordinateLeft u=flip ∘ coordinateRight v ∘ flip:=by
    funext x
    have h:=flip_product u (rootChart n x)
    rw [Equiv.symm_apply_apply] at h
    change coordinateLeft u x=flip ((rootChart n).symm (rootChart n (flip x)*v))
    rw [←h,flip_twice]
    rfl
  rw [he]
  exact (flipCoordinates_preserves n).comp ((coordinateRight_preserves_volume v).comp (flipCoordinates_preserves n))

def coordinateLeftEquiv (u:U):Coord ≃ᵐ Coord where
  toFun:=coordinateLeft u
  invFun:=coordinateLeft u⁻¹
  left_inv x:=by simp [coordinateLeft]
  right_inv x:=by simp [coordinateLeft]
  measurable_toFun:=(coordinateLeft_preserves_volume u).measurable
  measurable_invFun:=(coordinateLeft_preserves_volume u⁻¹).measurable

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.coordinateLeft_preserves_volume
