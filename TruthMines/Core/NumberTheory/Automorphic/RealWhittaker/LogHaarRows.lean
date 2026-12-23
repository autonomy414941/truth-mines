module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RealGLHaarSymmetry
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GodementLowerSection
public import Mathlib.MeasureTheory.Function.Jacobian
/-! # The logarithmic lower Iwasawa chart of the actual Godement rows

The normalized real Haar measure on the group, tested against left-orthogonal
invariant functions, has precisely the measure used in the Gaussian Jacquet
unfolding (including the signed-diagonal factor). -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix Set
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def expPositive (h:Fin n→ℝ):positiveDiagonal n:=
  ⟨fun i=>Real.exp (h i),fun i=>Real.exp_pos _⟩

private def expJac (h:Fin n→ℝ):(Fin n→ℝ) →L[ℝ] (Fin n→ℝ):=
  (Matrix.toLin' (Matrix.diagonal (fun i=>Real.exp (h i)))).toContinuousLinearMap

private theorem expJac_apply (h u:Fin n→ℝ)(i:Fin n):expJac h u i=Real.exp (h i)*u i:=by
  change (Matrix.toLin' (Matrix.diagonal (fun i=>Real.exp (h i)))) u i=_
  rw [Matrix.toLin'_apply',Matrix.mulVecLin_apply,Matrix.mulVec_diagonal]

private theorem expJac_det (h:Fin n→ℝ):(expJac h).det=∏i,Real.exp (h i):=by
  change LinearMap.det (Matrix.toLin' (Matrix.diagonal (fun i=>Real.exp (h i))))=_
  rw [LinearMap.det_toLin',Matrix.det_diagonal]

private theorem expJac_deriv (h:Fin n→ℝ):
    HasFDerivAt (fun x:Fin n→ℝ=>fun i=>Real.exp (x i)) (expJac h) h:=by
  apply hasFDerivAt_pi''
  intro i
  let q:=ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin n=>ℝ) i
  have e:q.comp (expJac h)=Real.exp (h i) • q:=by
    ext u;exact expJac_apply h u i
  change HasFDerivAt (fun x:Fin n→ℝ=>Real.exp (x i)) (q.comp (expJac h)) h
  rw [e]
  exact (hasFDerivAt_apply i h).exp

theorem positiveDiagonal_log_lintegral (F:positiveDiagonal n→ℝ≥0∞):
    (∫⁻ a,F a ∂positiveDiagonalLebesgue n)=
      ∫⁻h:Fin n→ℝ,ENNReal.ofReal (∏i,Real.exp (h i))*F (expPositive h):=by
  classical
  let e:=fun x:Fin n→ℝ=>fun i=>Real.exp (x i)
  let g:=fun x:Fin n→ℝ=>if hx:x∈positiveDiagonal n then F ⟨x,hx⟩ else 0
  have he:e '' univ=positiveDiagonal n:=by
    ext x
    constructor
    · rintro ⟨y,_,rfl⟩;exact fun i=>Real.exp_pos _
    · intro hx;refine ⟨fun i=>Real.log (x i),mem_univ _,?_⟩
      exact funext (fun i=>Real.exp_log (hx i))
  have hi:InjOn e univ:=fun x _ y _ h=>funext (fun i=>Real.exp_injective (congrFun h i))
  have H:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
    (fun x _=>(expJac_deriv x).hasFDerivWithinAt) hi g
  rw [he,Measure.restrict_univ] at H
  change (∫⁻a,F a ∂(volume:Measure (Fin n→ℝ)).comap Subtype.val)=_
  calc
    _=∫⁻a:positiveDiagonal n,g a.val ∂(volume:Measure (Fin n→ℝ)).comap Subtype.val:=by
      apply lintegral_congr;intro a;simp [g,a.property]
    _=∫⁻x in positiveDiagonal n,g x:=lintegral_subtype_comap (isOpen_positiveDiagonal n).measurableSet _
    _= _:=H.trans (lintegral_congr (fun h=>by
      rw [expJac_det,abs_of_pos (Finset.prod_pos (fun i _=>Real.exp_pos _))]
      have hpos:(fun i=>Real.exp (h i))∈positiveDiagonal n:=fun i=>Real.exp_pos _
      simp only [g,dite_eq_left hpos];rfl))

/-- Split the logarithmic diagonal entries from the strict entries in the
Gaussian rows. With no scaling this is a product-volume equivalence. -/
def godementRowSplit (p:GodementRows n):(Fin n→ℝ)×UpperCoordinates n:=
  (fun i=>(p i).1,fun q=>(p q.val.2).2 ⟨q.val.1.val,q.property⟩)

theorem godementRowSplit_volume (n:ℕ):MeasurePreserving (godementRowSplit (n:=n)):=by
  let e (j:Fin n): (ℝ×(Fin j.val→ℝ)) ≃ᵐ (Fin (j.val+1)→ℝ):=
    (MeasurableEquiv.piFinSuccAbove (fun _:Fin (j.val+1)=>ℝ) (Fin.last j.val)).symm
  have h (j:Fin n):MeasurePreserving (e j):=
    (volume_preserving_piFinSuccAbove (fun _:Fin (j.val+1)=>ℝ) (Fin.last j.val)).symm
  have H:MeasurePreserving (fun p:GodementRows n=>fun j=>e j (p j)):=volume_preserving_pi h
  have eq:((splitColumns n) ∘ (fun p:GodementRows n=>fun j=>e j (p j)))=godementRowSplit:=by
    funext p;apply Prod.ext
    · funext j
      change @Fin.insertNth j.val (fun _=>ℝ) (Fin.last j.val) (p j).1 (p j).2 (Fin.last j.val)=_
      rw [Fin.insertNth_apply_same]
      rfl
    · funext q
      let j:=q.val.2
      let i:Fin j.val:=⟨q.val.1.val,q.property⟩
      change @Fin.insertNth j.val (fun _=>ℝ) (Fin.last j.val) (p j).1 (p j).2 i.castSucc=_
      rw [Fin.insertNth_last',Fin.snoc_castSucc]
      rfl
  rw [←eq]
  exact (splitColumns_measurePreserving n).comp H

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.positiveDiagonal_log_lintegral
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.godementRowSplit_volume
