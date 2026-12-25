module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GiventalEntire
public import TruthMines.Core.MeasureTheory.WeilIntegration
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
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

/-- The inverse-coset carrier has its genuine quotient Borel structure. -/
instance realUnipotentQuotient_borelSpace : BorelSpace (RealUnipotentQuotient n):=by
  let f:Gn n ℝ→Matrix (Fin n) (Fin n) ℝ:=fun g=>g.val
  have he:Topology.IsOpenEmbedding f:=realGL_chart n
  letI : PolishSpace (Matrix (Fin n) (Fin n) ℝ):=inferInstanceAs (PolishSpace (Fin n→Fin n→ℝ))
  letI : PolishSpace (Set.range f):=he.isOpen_range.polishSpace
  letI : PolishSpace (Gn n ℝ):=he.isEmbedding.toHomeomorph.isClosedEmbedding.polishSpace
  letI : IsClosed (Gn.N n ℝ : Set (Gn n ℝ)):=by
    have e : (Gn.N n ℝ : Set (Gn n ℝ)) = {g : Gn n ℝ | ∀ (i j : Fin n), (j ≤ i) → g.val i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j} :=
      Set.ext (fun g=>Gn.mem_N g)
    rw [e];simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun i=>isClosed_iInter (fun j=>isClosed_iInter (fun _=>
      isClosed_eq ((Units.continuous_val (M:=Matrix (Fin n) (Fin n) ℝ)).matrix_elem i j) continuous_const)))
  exact CosetSpace.borelSpace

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

private def upperEntryHomeomorph (n:ℕ):UpperCoordinates n ≃ₜ Gn.N n ℝ where
  toFun:=upperEntryMatrix
  invFun u p:=u.val.val p.val.1 p.val.2
  left_inv x:=funext (rootChart_apply_entry x)
  right_inv u:=by
    let w:inversionUnipotent ℝ (Fin.revPerm (n:=n)):=(Subgroup.inclusion Exhaustion.longestInversion_eq_upperUnipotent.ge) u
    obtain ⟨x,hx⟩:=(rootChart n).surjective w
    have he:upperEntryMatrix x=u:=Subtype.ext (congrArg (fun z:inversionUnipotent ℝ (Fin.revPerm (n:=n))=>z.val) hx)
    rw [←he]
    exact congrArg upperEntryMatrix (funext (rootChart_apply_entry x))
  continuous_toFun:=(continuous_rootGL n).subtype_mk (fun x=>(upperEntryMatrix x).property)
  continuous_invFun:=continuous_pi (fun p=>
    (Units.continuous_val.comp (continuous_subtype_val (p:=fun g:Gn n ℝ=>g∈Gn.N n ℝ))).matrix_elem _ _)

private theorem upperEntryMatrix_measurable (n:ℕ):Measurable (@upperEntryMatrix n):=
  (upperEntryHomeomorph n).continuous.measurable

/-- Ordinary Lebesgue measure on all strict upper entries of the native unipotent. -/
def realUpperEntryHaar (n:ℕ):Measure (Gn.N n ℝ):=Measure.map (@upperEntryMatrix n) volume

instance realUpperEntryHaar_sigmaFinite : SigmaFinite (realUpperEntryHaar n):=
  (upperEntryHomeomorph n).isOpenEmbedding.measurableEmbedding.sigmaFinite_map

instance realUpperEntryHaar_leftInvariant : Measure.IsMulLeftInvariant (realUpperEntryHaar n) where
  map_mul_left_eq_self v:=by
    let w:U:=(Subgroup.inclusion Exhaustion.longestInversion_eq_upperUnipotent.ge) v
    have E:(fun u:Gn.N n ℝ=>v*u) ∘ upperEntryMatrix=upperEntryMatrix ∘ coordinateLeft w:=by
      funext x;apply Subtype.ext
      change v.val*(rootChart n x).val=(rootChart n (coordinateLeft w x)).val
      rw [rootChart_coordinateLeft];rfl
    rw [realUpperEntryHaar,Measure.map_map (measurable_const_mul v) (upperEntryMatrix_measurable n),E,
      ←Measure.map_map (upperEntryMatrix_measurable n) (coordinateLeft_preserves_volume w).measurable,
      (coordinateLeft_preserves_volume w).map_eq]

/-- The actual upper-entry measure is Haar, not merely right translation invariant. -/
instance realUpperEntryHaar_isHaar : Measure.IsHaarMeasure (realUpperEntryHaar n) where
  toIsOpenPosMeasure:=(upperEntryHomeomorph n).continuous.isOpenPosMeasure_map (upperEntryHomeomorph n).surjective
  lt_top_of_isCompact:=by
    intro K hK
    rw [realUpperEntryHaar,Measure.map_apply (upperEntryMatrix_measurable n) hK.isClosed.measurableSet]
    exact ((upperEntryHomeomorph n).isCompact_preimage.mpr hK).measure_lt_top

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
  letI : SecondCountableTopology (Gn n ℝ):=generalLinearGroup_secondCountable n
  exact measurable_leftAverage _ hF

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

/-- The same normalized real quotient disintegrates every integrable Bochner
test, in particular complex-valued local zeta tests. -/
theorem realUnipotentQuotientHaar_integral_weil {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {F:Gn n ℝ→E}
    (hF:Measurable F)(hi:Integrable F (realGLHaar n)):
    (∫q,leftBochnerAverage (Gn.N n ℝ) (realUpperEntryHaar n) F q ∂realUnipotentQuotientHaar n)=
      ∫g,F g ∂realGLHaar n:=by
  letI : SecondCountableTopology (Gn n ℝ):=generalLinearGroup_secondCountable n
  letI : IsProbabilityMeasure (realCompactHaar n):=realCompactHaar_isProbability n
  letI : SigmaFinite (positiveDiagonalLebesgue n):=by
    have he:MeasurableEmbedding (Subtype.val:positiveDiagonal n→(Fin n→ℝ)):=
      (isOpen_positiveDiagonal n).isOpenEmbedding_subtypeVal.measurableEmbedding
    apply SigmaFinite.of_map _ he.measurable.aemeasurable
    rw [positiveDiagonalLebesgue,he.map_comap,Subtype.range_coe]
    infer_instance
  exact integral_leftBochnerAverage_of_weil (realGLHaar n) (realUpperEntryHaar n)
    (((positiveDiagonalLebesgue n).withDensity realIwasawaDensity).prod (realCompactHaar n))
    quotientSection (continuous_quotientSection n).measurable
    (fun {t} ht=>(realUnipotentQuotientHaar_weil t ht).symm) hF hi

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
