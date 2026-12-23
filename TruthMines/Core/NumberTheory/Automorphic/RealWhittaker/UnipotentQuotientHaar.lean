module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GiventalEntire
public import TruthMines.Core.MeasureTheory.WeilIntegration
/-! # The genuine left-unipotent quotient of real GL and its Haar measure

The positive-diagonal/orthogonal section defines a measure on the actual
Mathlib coset quotient. Its normalization is characterized here by the
Weil integration formula with the previously constructed real GL Haar and
ordinary Lebesgue measure on the strict upper entries. -/
@[expose] public noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}
local notation "U" => inversionUnipotent ℝ (Fin.revPerm (n:=n))
/-- The same inverse-coset presentation as the finite-place Rankin–Selberg integral. -/
abbrev RealUnipotentQuotient (n:ℕ):=Gn n ℝ ⧸ Gn.N n ℝ

def quotientSection (p:positiveDiagonal n×orthInGL n):Gn n ℝ:=
  realIwasawaMap n (p.1,((rootChart n).symm 1,p.2))

@[simp] theorem quotientSection_apply (p:positiveDiagonal n×orthInGL n):
    quotientSection p=positiveDiagonalGL p.1*p.2.val:=by simp [quotientSection,realIwasawaMap]

theorem continuous_quotientSection (n:ℕ):Continuous (@quotientSection n):=
  (continuous_realIwasawaMap n).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

def realUnipotentQuotientHaar (n:ℕ):Measure (RealUnipotentQuotient n):=
  Measure.map (fun p:positiveDiagonal n×orthInGL n=>inverseCoset (Gn.N _ ℝ) (quotientSection p))
    (((positiveDiagonalLebesgue n).withDensity realIwasawaDensity).prod (realCompactHaar n))

theorem quotientHaar_lintegral (f:RealUnipotentQuotient n→ℝ≥0∞)(hf:Measurable f):
    (∫⁻q,f q ∂realUnipotentQuotientHaar n)=
      ∫⁻a,realIwasawaDensity a*(∫⁻k:orthInGL n,f (inverseCoset (Gn.N _ ℝ) (positiveDiagonalGL a*k.val)) ∂realCompactHaar n) ∂positiveDiagonalLebesgue n:=by
  letI : IsProbabilityMeasure (realCompactHaar n):=realCompactHaar_isProbability n
  have hC:Measurable (fun p:positiveDiagonal n×orthInGL n=>inverseCoset (Gn.N _ ℝ) (quotientSection p)):=
    (measurable_inverseCoset (Gn.N n ℝ)).comp (continuous_quotientSection n).measurable
  have hF : Measurable (fun p:positiveDiagonal n×orthInGL n=>f (inverseCoset (Gn.N _ ℝ) (quotientSection p))):=hf.comp hC
  rw [realUnipotentQuotientHaar,lintegral_map hf hC,lintegral_prod _ hF.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (realIwasawaDensity_measurable n) hF.lintegral_prod_right']
  simp only [quotientSection_apply,Pi.mul_apply]

private theorem continuous_rootGL (n:ℕ):Continuous (fun x:UpperCoordinates n=>(rootChart n x).val):=
  (generalLinearGroup_val_isEmbedding (F:=ℝ) n).isInducing.continuous_iff.mpr (continuous_rootMatrix n)

def upperEntryMatrix (x:UpperCoordinates n):Gn.N n ℝ:=
  (Subgroup.inclusion Exhaustion.longestInversion_eq_upperUnipotent.le) (rootChart n x)

private theorem upperEntryMatrix_measurable (n:ℕ):Measurable (@upperEntryMatrix n):=
  ((continuous_rootGL n).subtype_mk (fun x=>(upperEntryMatrix x).property)).measurable

/-- Ordinary Lebesgue measure on all strict upper entries of the native unipotent. -/
def realUpperEntryHaar (n:ℕ):Measure (Gn.N n ℝ):=Measure.map (@upperEntryMatrix n) volume

instance realUpperEntryHaar_rightInvariant : Measure.IsMulRightInvariant (realUpperEntryHaar n) where
  map_mul_right_eq_self v:=by
    let w:U:=(Subgroup.inclusion Exhaustion.longestInversion_eq_upperUnipotent.ge) v
    have E:(fun u:Gn.N n ℝ=>u*v) ∘ upperEntryMatrix=upperEntryMatrix ∘ coordinateRight w:=by
      funext x;apply Subtype.ext
      change (rootChart n x).val*v.val=(rootChart n (coordinateRight w x)).val
      rw [rootChart_coordinateRight];rfl
    rw [realUpperEntryHaar,Measure.map_map (measurable_mul_const v) (upperEntryMatrix_measurable n),E,
      ←Measure.map_map (upperEntryMatrix_measurable n) (coordinateRight_preserves_volume w).measurable,
      (coordinateRight_preserves_volume w).map_eq]

theorem realUpperAverage_projection (F:Gn n ℝ→ℝ≥0∞)(hF:Measurable F)(g:Gn n ℝ):
    leftAverage (Gn.N n ℝ) (realUpperEntryHaar n) F (inverseCoset (Gn.N n ℝ) g)=
      ∫⁻u:UpperCoordinates n,F ((rootChart n u).val*g):=by
  letI : SecondCountableTopology (Gn n ℝ):=generalLinearGroup_secondCountable n
  have hm : Measurable (fun u:Gn.N n ℝ=>F (u.val*g)):=hF.comp (measurable_subtype_coe.mul measurable_const)
  rw [leftAverage_projection _ hF,realUpperEntryHaar,lintegral_map hm (upperEntryMatrix_measurable n)]
  rfl

theorem realUpperAverage_measurable (F:Gn n ℝ→ℝ≥0∞)(hF:Measurable F):
    Measurable (leftAverage (Gn.N n ℝ) (realUpperEntryHaar n) F):=by
  apply QuotientGroup.measurable_from_quotient.mpr
  letI : SecondCountableTopology (Gn n ℝ):=generalLinearGroup_secondCountable n
  have h:Continuous (fun p:Gn n ℝ×UpperCoordinates n=>(rootChart n p.2).val*p.1⁻¹):=
    ((continuous_rootGL n).comp continuous_snd).mul continuous_fst.inv
  have e (g:Gn n ℝ):leftAverage (Gn.N n ℝ) (realUpperEntryHaar n) F (QuotientGroup.mk g)=
      ∫⁻u:UpperCoordinates n,F ((rootChart n u).val*g⁻¹):=by
    simpa only [inverseCoset,inv_inv] using realUpperAverage_projection F hF g⁻¹
  exact (show Measurable (fun g:Gn n ℝ=>leftAverage (Gn.N n ℝ) (realUpperEntryHaar n) F (QuotientGroup.mk g)) from
    by simp_rw [e];exact (hF.comp h.measurable).lintegral_prod_right')

/-- Weil's formula fixes the quotient normalization relative to real GL Haar
and the actual Haar measure in upper-entry coordinates. -/
theorem realUnipotentQuotientHaar_weil (F:Gn n ℝ→ℝ≥0∞)(hF:Measurable F):
    (∫⁻g,F g ∂realGLHaar n)=
      ∫⁻q,leftAverage (Gn.N n ℝ) (realUpperEntryHaar n) F q ∂realUnipotentQuotientHaar n:=by
  letI : SecondCountableTopology (Gn n ℝ):=generalLinearGroup_secondCountable n
  letI : IsProbabilityMeasure (realCompactHaar n):=realCompactHaar_isProbability n
  rw [realGLHaar_iwasawa_lintegral _ _ hF,quotientHaar_lintegral _ (realUpperAverage_measurable F hF)]
  apply lintegral_congr;intro a;congr 1
  let T:=fun p:UpperCoordinates n×orthInGL n=>(rootChart n p.1).val*positiveDiagonalGL a*p.2.val
  have hT:Continuous T:=(((continuous_rootGL n).comp continuous_fst).mul continuous_const).mul
    (continuous_subtype_val.comp continuous_snd)
  have h:=lintegral_lintegral_swap (μ:=(volume:Measure (UpperCoordinates n))) (ν:=realCompactHaar n)
    (f:=fun u k=>F ((rootChart n u).val*positiveDiagonalGL a*k.val)) (hF.comp hT.measurable).aemeasurable
  simpa only [realUpperAverage_projection F hF,mul_assoc] using h

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
