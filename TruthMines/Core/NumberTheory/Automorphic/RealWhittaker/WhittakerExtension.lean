module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.JacquetGivental
/-! # Givental's normalized Whittaker function on the real group

Use the unique native Iwasawa coordinates to extend off the radial diagonal.
The whole signature has the actual generic character and compact group. -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix Set
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}
local notation "U" => inversionUnipotent ℝ (Fin.revPerm (n:=n))

def giventalWhittaker (n:ℕ)(a:Fin n→ℂ)(g:Gn n ℝ):ℂ:=
  let c:=(realIwasawaHomeomorph n).symm g
  let h:=fun i=>Real.log (c.1.val i)
  (realGenericCharacter n (rootChart n c.2.1):ℂ)*(radialDelta h*radialGivental n a h)

theorem giventalWhittaker_NAK (a:Fin n→ℂ)(v:U)(t:positiveDiagonal n)(k:orthInGL n):
    giventalWhittaker n a (v.val*positiveDiagonalGL t*k.val)=
      (realGenericCharacter n v:ℂ)*(radialDelta (fun i=>Real.log (t.val i))*
        radialGivental n a (fun i=>Real.log (t.val i))):=by
  let c:=(t,(rootChart n).symm v,k)
  have eq:realIwasawaHomeomorph n c=v.val*positiveDiagonalGL t*k.val:=by
    rw [realIwasawaHomeomorph_apply];unfold realIwasawaMap c;rw [Equiv.apply_symm_apply]
  unfold giventalWhittaker
  rw [←eq,(realIwasawaHomeomorph n).symm_apply_apply]
  dsimp only [c]
  rw [Equiv.apply_symm_apply]

theorem giventalWhittaker_diagonal (a:Fin n→ℂ)(x:Fin n→ℝ):
    giventalWhittaker n a (positiveDiagonalGL (expPositive x))=radialDelta x*radialGivental n a x:=by
  have H:=giventalWhittaker_NAK a (1:U) (expPositive x) (1:orthInGL n)
  simpa only [expPositive,Real.log_exp,Subgroup.coe_one,one_mul,mul_one,map_one,Circle.coe_one] using H

theorem giventalWhittaker_unipotent (a:Fin n→ℂ)(v:U)(g:Gn n ℝ):
    giventalWhittaker n a (v.val*g)=(realGenericCharacter n v:ℂ)*giventalWhittaker n a g:=by
  obtain ⟨⟨t,u,k⟩,hg⟩:=(realIwasawaHomeomorph n).surjective g
  rw [realIwasawaHomeomorph_apply] at hg
  change (rootChart n u).val*positiveDiagonalGL t*k.val=g at hg
  rw [←hg,←mul_assoc,←mul_assoc,←Subgroup.coe_mul,giventalWhittaker_NAK,giventalWhittaker_NAK,
    map_mul,Circle.coe_mul,mul_assoc]

theorem giventalWhittaker_compact (a:Fin n→ℂ)(g k:Gn n ℝ)
    (hk:k.val∈Matrix.orthogonalGroup (Fin n) ℝ):
    giventalWhittaker n a (g*k)=giventalWhittaker n a g:=by
  let k':orthInGL n:=⟨k,(orthInGL_iff n k).mpr hk⟩
  obtain ⟨⟨t,u,l⟩,hg⟩:=(realIwasawaHomeomorph n).surjective g
  rw [realIwasawaHomeomorph_apply] at hg
  change (rootChart n u).val*positiveDiagonalGL t*l.val=g at hg
  rw [←hg,mul_assoc]
  change giventalWhittaker n a ((rootChart n u).val*positiveDiagonalGL t*(l*k').val)=_
  rw [giventalWhittaker_NAK,giventalWhittaker_NAK]

/-- Equality on every actual real invertible matrix, not just equality of
spectral transforms or of radial surrogates. -/
theorem giventalWhittaker_chamber (a:Fin n→ℂ)(ha:StrictAnti (fun i=>(a i).re))(g:Gn n ℝ):
    Integrable (jacquetIntegrand a g) ∧ giventalWhittaker n a g=sphericalWhittaker a g:=by
  refine ⟨(realJacquet_converges a ha g).1,?_⟩
  obtain ⟨⟨t,u,k⟩,hg⟩:=(realIwasawaHomeomorph n).surjective g
  rw [realIwasawaHomeomorph_apply] at hg
  change (rootChart n u).val*positiveDiagonalGL t*k.val=g at hg
  have ht:expPositive (fun i=>Real.log (t.val i))=t:=Subtype.ext (funext (fun i=>Real.exp_log (t.property i)))
  have H:=sphericalWhittaker_givental n a ha (fun i=>Real.log (t.val i))
  rw [ht] at H
  rw [←hg,giventalWhittaker_NAK,sphericalWhittaker_right_orthogonal _ _ _ ((orthInGL_iff n k.val).mp k.property),
    sphericalWhittaker_left_unipotent,H]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.giventalWhittaker_chamber
