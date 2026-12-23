module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GiventalEntire
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
/-! # The genuine left-unipotent quotient of real GL and its Haar measure

The positive-diagonal/orthogonal section defines a measure on the actual
Mathlib coset quotient. Its normalization is characterized here by the
Weil integration formula with the previously constructed real GL Haar and
ordinary Lebesgue measure on the strict upper entries. -/
@[expose] public noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}
local notation "U" => inversionUnipotent ℝ (Fin.revPerm (n:=n))
abbrev RealUnipotentQuotient (n:ℕ):=Quotient (QuotientGroup.rightRel (inversionUnipotent ℝ (Fin.revPerm (n:=n))))
def unipotentClass (g:Gn n ℝ):RealUnipotentQuotient n:=Quotient.mk _ g

def unipotentDescend {β:Type*}(F:Gn n ℝ→β)
    (h:∀(u:U)(g:Gn n ℝ),F (u.val*g)=F g):RealUnipotentQuotient n→β:=
  Quotient.lift F (fun x y he=>by
    have hy:y*x⁻¹∈U:=QuotientGroup.rightRel_apply.mp he
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using (h (⟨y*x⁻¹,hy⟩:U) x).symm)

@[simp] theorem unipotentDescend_class {β:Type*}(F:Gn n ℝ→β)
    (h:∀(u:U)(g:Gn n ℝ),F (u.val*g)=F g)(g:Gn n ℝ):
    unipotentDescend F h (unipotentClass g)=F g:=rfl

theorem unipotentDescend_measurable {β:Type*}[MeasurableSpace β](F:Gn n ℝ→β)
    (h:∀(u:U)(g:Gn n ℝ),F (u.val*g)=F g)(hF:Measurable F):
    Measurable (unipotentDescend F h):=measurable_from_quotient.mpr hF

def quotientSection (p:positiveDiagonal n×orthInGL n):Gn n ℝ:=
  realIwasawaMap n (p.1,((rootChart n).symm 1,p.2))

@[simp] theorem quotientSection_apply (p:positiveDiagonal n×orthInGL n):
    quotientSection p=positiveDiagonalGL p.1*p.2.val:=by simp [quotientSection,realIwasawaMap]

theorem continuous_quotientSection (n:ℕ):Continuous (@quotientSection n):=
  (continuous_realIwasawaMap n).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

def realUnipotentQuotientHaar (n:ℕ):Measure (RealUnipotentQuotient n):=
  Measure.map (fun p:positiveDiagonal n×orthInGL n=>unipotentClass (quotientSection p))
    (((positiveDiagonalLebesgue n).withDensity realIwasawaDensity).prod (realCompactHaar n))

theorem quotientHaar_lintegral (f:RealUnipotentQuotient n→ℝ≥0∞)(hf:Measurable f):
    (∫⁻q,f q ∂realUnipotentQuotientHaar n)=
      ∫⁻a,realIwasawaDensity a*(∫⁻k:orthInGL n,f (unipotentClass (positiveDiagonalGL a*k.val)) ∂realCompactHaar n) ∂positiveDiagonalLebesgue n:=by
  letI : IsProbabilityMeasure (realCompactHaar n):=realCompactHaar_isProbability n
  have hC:Measurable (fun p:positiveDiagonal n×orthInGL n=>unipotentClass (quotientSection p)):=
    measurable_quotient_mk''.comp (continuous_quotientSection n).measurable
  have hF : Measurable (fun p:positiveDiagonal n×orthInGL n=>f (unipotentClass (quotientSection p))):=hf.comp hC
  rw [realUnipotentQuotientHaar,lintegral_map hf hC,lintegral_prod _ hF.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (realIwasawaDensity_measurable n) hF.lintegral_prod_right']
  simp only [quotientSection_apply,Pi.mul_apply]

private theorem continuous_rootGL (n:ℕ):Continuous (fun x:UpperCoordinates n=>(rootChart n x).val):=
  (generalLinearGroup_val_isEmbedding (F:=ℝ) n).isInducing.continuous_iff.mpr (continuous_rootMatrix n)

def unipotentAverage (F:Gn n ℝ→ℝ≥0∞)(g:Gn n ℝ):ℝ≥0∞:=
  ∫⁻u:UpperCoordinates n,F ((rootChart n u).val*g)

theorem unipotentAverage_measurable (F:Gn n ℝ→ℝ≥0∞)(hF:Measurable F):
    Measurable (unipotentAverage F):=by
  letI : SecondCountableTopology (Gn n ℝ):=generalLinearGroup_secondCountable n
  have h:Continuous (fun p:Gn n ℝ×UpperCoordinates n=>(rootChart n p.2).val*p.1):=
    ((continuous_rootGL n).comp continuous_snd).mul continuous_fst
  exact (hF.comp h.measurable).lintegral_prod_right'

theorem unipotentAverage_invariant (F:Gn n ℝ→ℝ≥0∞)(hF:Measurable F)(v:U)(g:Gn n ℝ):
    unipotentAverage F (v.val*g)=unipotentAverage F g:=by
  let H:=fun x:UpperCoordinates n=>F ((rootChart n x).val*g)
  have hm:Measurable H:=hF.comp ((continuous_rootGL n).mul continuous_const).measurable
  have e (x:UpperCoordinates n):F ((rootChart n x).val*(v.val*g))=H (coordinateRight v x):=by
    simp only [H,rootChart_coordinateRight,Subgroup.coe_mul,mul_assoc]
  unfold unipotentAverage
  simp_rw [e]
  rw [←lintegral_map hm (coordinateRight_preserves_volume v).measurable,(coordinateRight_preserves_volume v).map_eq]

/-- Weil's formula fixes the quotient normalization relative to real GL Haar
and the actual Haar measure in upper-entry coordinates. -/
theorem realUnipotentQuotientHaar_weil (F:Gn n ℝ→ℝ≥0∞)(hF:Measurable F):
    (∫⁻g,F g ∂realGLHaar n)=
      ∫⁻q,unipotentDescend (unipotentAverage F) (unipotentAverage_invariant F hF) q ∂realUnipotentQuotientHaar n:=by
  letI : SecondCountableTopology (Gn n ℝ):=generalLinearGroup_secondCountable n
  letI : IsProbabilityMeasure (realCompactHaar n):=realCompactHaar_isProbability n
  rw [realGLHaar_iwasawa_lintegral _ _ hF,quotientHaar_lintegral _ (unipotentDescend_measurable _ _ (unipotentAverage_measurable F hF))]
  apply lintegral_congr;intro a;congr 1
  let T:=fun p:UpperCoordinates n×orthInGL n=>(rootChart n p.1).val*positiveDiagonalGL a*p.2.val
  have hT:Continuous T:=(((continuous_rootGL n).comp continuous_fst).mul continuous_const).mul
    (continuous_subtype_val.comp continuous_snd)
  have h:=lintegral_lintegral_swap (μ:=(volume:Measure (UpperCoordinates n))) (ν:=realCompactHaar n)
    (f:=fun u k=>F ((rootChart n u).val*positiveDiagonalGL a*k.val)) (hF.comp hT.measurable).aemeasurable
  simpa only [unipotentDescend_class,unipotentAverage,mul_assoc] using h

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
