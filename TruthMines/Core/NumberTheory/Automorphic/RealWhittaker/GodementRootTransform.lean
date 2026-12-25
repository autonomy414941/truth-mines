module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GodementMatrix
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.OppositeCoordinates
/-! # Root Fourier transform for an arbitrary invertible rectangular multiplier

Decompose the inverse of the square multiplier by the real Iwasawa theorem.
Its compact part drops out, the unipotent part translates the true Fourier
character, and the positive diagonal gives the positive two-sided Gaussian
kernel. All substitutions preserve the given coordinate Haar measure. -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}
local notation "U" => inversionUnipotent ℝ (Fin.revPerm (n:=n))

/-- Leading block inclusion in the existing full unipotent group. -/
def leadingUnipotent (u:U):inversionUnipotent ℝ (Fin.revPerm (n:=n+1)):=
  (longestUnipotentEquiv (n+1) ℝ) (((longestUnipotentEquiv n ℝ).symm u).snoc 0)

@[simp] theorem leadingUnipotent_cast (u:U)(i j:Fin n):
    (leadingUnipotent u).val.val i.castSucc j.castSucc=u.val.val i j:=by
  change (((longestUnipotentEquiv n ℝ).symm u).snoc 0) i.castSucc j.castSucc=_
  rw [Unitriangular.snoc_cast];rfl

@[simp] theorem leadingUnipotent_last (u:U)(i:Fin n):
    (leadingUnipotent u).val.val i.castSucc (Fin.last n)=0:=by
  exact Unitriangular.snoc_last _ _ _

/-- The generic character restricts to exactly the lower-rank generic
character on the leading block, without reversing its sign. -/
theorem leadingUnipotent_character (u:U):
    realGenericCharacter (n+1) (leadingUnipotent u)=realGenericCharacter n u:=by
  have ss {m:ℕ}(v:inversionUnipotent ℝ (Fin.revPerm (n:=m))):
      StandardCharacter.simpleRootSum v=
        ∑p:Unitriangular.UpperIndex m,rootFrequency p*v.val.val p.val.1 p.val.2:=by
    simpa only [Equiv.apply_symm_apply,rootChart_symm_entry] using
      simpleRootSum_coordinates ((rootChart m).symm v)
  change Real.fourierChar (StandardCharacter.simpleRootSum _)=Real.fourierChar (StandardCharacter.simpleRootSum _)
  congr 1
  rw [ss,ss]
  rw [←Equiv.sum_comp (appendRootEquiv n) (fun p:Unitriangular.UpperIndex (n+1)=>
    rootFrequency p*(leadingUnipotent u).val.val p.val.1 p.val.2),Fintype.sum_sum_type]
  change (∑p:Unitriangular.UpperIndex n,rootFrequency p*(leadingUnipotent u).val.val
    p.val.1.castSucc p.val.2.castSucc)+(∑i:Fin n,rootFrequency (newRoot i)*(leadingUnipotent u).val.val
    i.castSucc (Fin.last n))=_
  simp only [leadingUnipotent_cast,leadingUnipotent_last,mul_zero,Finset.sum_const_zero,add_zero]

private theorem leading_mul (u:U){κ:Type*}(X:Matrix (Fin (n+1)) κ ℝ):
    u.val.val*leadingRows X=leadingRows ((leadingUnipotent u).val.val*X):=by
  ext i j
  change (∑k:Fin n,u.val.val i k*X k.castSucc j)=
    ∑k:Fin (n+1),(leadingUnipotent u).val.val i.castSucc k*X k j
  rw [Fin.sum_univ_castSucc]
  simp only [leadingUnipotent_cast,leadingUnipotent_last,zero_mul,add_zero]

def rootRectSeed (B:Gn n ℝ)(r:Fin (n+1)→ℝ)(x:UpperCoordinates (n+1)):
    Matrix (Fin n) (Fin (n+1)) ℝ:=
  B.val*leadingRows ((rootChart (n+1) x).val.val*Matrix.diagonal r)

/-- Explicit source kernel before returning to logarithmic torus coordinates. -/
def rootRectValue (l:Fin n→ℝ)(r:Fin (n+1)→ℝ):ℂ:=
  (Real.exp (-Real.pi*∑i:Fin n,(l i*r i.castSucc)^2):ℂ)*
  (∏p:Unitriangular.UpperIndex (n+1),((l (rootRow p)*r p.val.2:ℝ):ℂ)⁻¹)*
  ∏i:Fin n,(Real.exp (-Real.pi*((l i*r i.succ)⁻¹)^2):ℂ)

private theorem diagonal_leading (l:Fin n→ℝ)(r:Fin (n+1)→ℝ)(x:UpperCoordinates (n+1)):
    Matrix.diagonal l*leadingRows ((rootChart (n+1) x).val.val*Matrix.diagonal r)=
      godementRectangle l r x:=by
  ext i j
  change (Matrix.diagonal l*leadingRows ((rootChart (n+1) x).val.val*Matrix.diagonal r)) i j=
    ((Matrix.diagonal (Fin.snoc l 1)*(rootChart (n+1) x).val.val)*Matrix.diagonal r) i.castSucc j
  simp only [Matrix.diagonal_mul,leadingRows,Matrix.submatrix_apply,id_eq,Matrix.mul_diagonal,Fin.snoc_castSucc]
  ring

private theorem compact_remove (u:U)(d:Fin n→ℝˣ)(K:Gn n ℝ)
    (hK:K.val∈Matrix.orthogonalGroup (Fin n) ℝ)(r:Fin (n+1)→ℝ)(x:UpperCoordinates (n+1)):
    GodementJacquet.rectangularGaussian (rootRectSeed ((u.val*Gn.diag d*K)⁻¹) r x)=
      GodementJacquet.rectangularGaussian (godementRectangle (fun i=>(d i:ℝ)⁻¹) r
        (coordinateLeft (leadingUnipotent u⁻¹) x)):=by
  let B:=(u.val*Gn.diag d*K)⁻¹
  let Ux:=(rootChart (n+1) x).val.val
  let v:=leadingUnipotent u⁻¹
  have kg:K*B=(Gn.diag d)⁻¹*u.val⁻¹:=by
    dsimp only [B];simp only [_root_.mul_inv_rev,←mul_assoc,mul_inv_cancel,one_mul]
  have mat:K.val*rootRectSeed B r x=godementRectangle (fun i=>(d i:ℝ)⁻¹) r (coordinateLeft v x):=by
    unfold rootRectSeed
    rw [←Matrix.mul_assoc,←Units.val_mul,kg,←map_inv,Units.val_mul,Matrix.mul_assoc]
    change (Gn.diag (d⁻¹)).val*((u⁻¹).val.val*leadingRows (Ux*Matrix.diagonal r))=_
    rw [leading_mul,←Matrix.mul_assoc (leadingUnipotent u⁻¹).val.val Ux (Matrix.diagonal r)]
    have cc:(rootChart (n+1) (coordinateLeft v x)).val.val=v.val.val*Ux:=by
      rw [rootChart_coordinateLeft];rfl
    rw [←cc]
    rw [Gn.val_diag]
    simp only [Pi.inv_apply,Units.val_inv_eq_inv_val]
    exact diagonal_leading _ _ _
  rw [←GodementJacquet.rectangularGaussian_mul_left K.val hK (rootRectSeed B r x),mat]

/-- The Fourier integral with an arbitrary square multiplier, expressed in
the Iwasawa data of its inverse. All factors on the right besides the
unitary root phase are real and positive. -/
theorem root_rectangular_fourier_iwasawa (u:U)(d:Fin n→ℝˣ)(K:Gn n ℝ)
    (hK:K.val∈Matrix.orthogonalGroup (Fin n) ℝ)(hd:∀i,0<(d i:ℝ))
    (r:Fin (n+1)→ℝ)(hr:∀i,0<r i):
    let B:=(u.val*Gn.diag d*K)⁻¹
    let phase:=((realGenericCharacter (n+1) (leadingUnipotent u⁻¹)):ℂ)
    let F:=fun x:UpperCoordinates (n+1)=>GodementJacquet.rectangularGaussian (rootRectSeed B r x)*
      (((realGenericCharacter (n+1) (rootChart (n+1) x))⁻¹:Circle):ℂ)
    Integrable F ∧ (∫x:UpperCoordinates (n+1),F x)=phase*rootRectValue (fun i=>(d i:ℝ)⁻¹) r:=by
  dsimp only
  let l:=fun i=>(d i:ℝ)⁻¹
  let v:=leadingUnipotent u⁻¹
  let phase:=((realGenericCharacter (n+1) v):ℂ)
  let G:=fun x:UpperCoordinates (n+1)=>GodementJacquet.rectangularGaussian (godementRectangle l r x)*
    (((realGenericCharacter (n+1) (rootChart (n+1) x))⁻¹:Circle):ℂ)
  have HH:=godement_rectangle_fourier l r (fun i=>inv_pos.mpr (hd i)) hr
  have hi:Integrable G:=HH.1
  have he:(∫x,G x)=rootRectValue l r:=HH.2
  let e:=coordinateLeftEquiv v
  have eq (x:UpperCoordinates (n+1)):
      GodementJacquet.rectangularGaussian (rootRectSeed ((u.val*Gn.diag d*K)⁻¹) r x)*
        (((realGenericCharacter (n+1) (rootChart (n+1) x))⁻¹:Circle):ℂ)=phase*G (e x):=by
    rw [compact_remove _ _ _ hK]
    change _=((realGenericCharacter (n+1) v):ℂ)*(GodementJacquet.rectangularGaussian (godementRectangle l r (coordinateLeft v x))*
      (((realGenericCharacter (n+1) (rootChart (n+1) (coordinateLeft v x)))⁻¹:Circle):ℂ))
    rw [rootChart_coordinateLeft,map_mul]
    simp only [_root_.mul_inv_rev,Circle.coe_mul,Circle.coe_inv]
    have hn:((realGenericCharacter (n+1) v:Circle):ℂ)≠0:=Circle.coe_ne_zero _
    dsimp only [v,l] at *
    field_simp [hn] <;> ring
  simp_rw [eq]
  constructor
  · exact (((coordinateLeft_preserves_volume v).integrable_comp_emb e.measurableEmbedding).mpr hi).const_mul phase
  · rw [integral_const_mul]
    have hv:(∫x,G (e x))=∫x,G x:=(coordinateLeft_preserves_volume v).integral_comp e.measurableEmbedding G
    rw [hv,he]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
