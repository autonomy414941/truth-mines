module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.UnipotentQuotientHaar
/-! # Uniqueness and ambient right invariance of the real Weil quotient

The real general linear group has no usable compact-open subgroup. Instead
of such a subgroup, its global Iwasawa chart supplies a normalized Borel
cutoff: the unit cube in the actual upper-unipotent entry coordinates. -/
@[expose] public noncomputable section
open Set MeasureTheory Matrix
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open scoped BigOperators ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

private def upperCube : UpperCoordinates n→ℝ≥0∞ := (Icc 0 1).indicator 1
private theorem measurable_upperCube (n:ℕ):Measurable (@upperCube n):=measurable_const.indicator measurableSet_Icc
private theorem lintegral_upperCube (n:ℕ):(∫⁻u:UpperCoordinates n,upperCube u)=1:=by
  rw [upperCube,lintegral_indicator_one measurableSet_Icc,Real.volume_Icc_pi]
  simp

private def nativeCutoff (g:Gn n ℝ):ℝ≥0∞:=upperCube (((realIwasawaHomeomorph n).symm g).2.1)
private theorem measurable_nativeCutoff (n:ℕ):Measurable (@nativeCutoff n):=
  (measurable_upperCube n).comp ((realIwasawaHomeomorph n).symm.continuous.measurable.snd.fst)

private theorem nativeCutoff_average (g:Gn n ℝ):
    (∫⁻x:UpperCoordinates n,nativeCutoff ((rootChart n x).val*g))=1:=by
  obtain ⟨⟨a,y,k⟩,rfl⟩:=(realIwasawaHomeomorph n).surjective g
  have e (x:UpperCoordinates n):(rootChart n x).val*realIwasawaHomeomorph n (a,y,k)=
      realIwasawaHomeomorph n (a,coordinateRight (rootChart n y) x,k):=by
    simp only [realIwasawaHomeomorph_apply,realIwasawaMap,rootChart_coordinateRight,Subgroup.coe_mul,mul_assoc]
  simp only [e,nativeCutoff,(realIwasawaHomeomorph n).symm_apply_apply]
  exact ((coordinateRight_preserves_volume (rootChart n y)).lintegral_comp (measurable_upperCube n)).trans (lintegral_upperCube n)

private theorem realize_average (f:RealUnipotentQuotient n→ℝ≥0∞)(hf:Measurable f):
    ∃ F:Gn n ℝ→ℝ≥0∞,Measurable F ∧ leftAverage (Gn.N n ℝ) (realUpperEntryHaar n) F=f:=by
  let H:=Gn.N n ℝ
  let F:=fun g:Gn n ℝ=>nativeCutoff g*f (inverseCoset H g)
  have hF:Measurable F:=(measurable_nativeCutoff n).mul (hf.comp (measurable_inverseCoset H))
  refine ⟨F,hF,?_⟩
  funext q;obtain ⟨g,rfl⟩:=inverseCoset_surj H q
  rw [realUpperAverage_projection _ hF]
  have e (x:UpperCoordinates n):inverseCoset H ((rootChart n x).val*g)=inverseCoset H g:=
    inverseCoset_subgroup_mul H ((Subgroup.inclusion Exhaustion.longestInversion_eq_upperUnipotent.le) (rootChart n x)) g
  have hc:Continuous (fun x:UpperCoordinates n=>(rootChart n x).val):=
    (generalLinearGroup_val_isEmbedding (F:=ℝ) n).isInducing.continuous_iff.mpr (continuous_rootMatrix n)
  have hm:Measurable (fun x:UpperCoordinates n=>nativeCutoff ((rootChart n x).val*g)):=
    (measurable_nativeCutoff n).comp (hc.mul continuous_const).measurable
  simp only [F,e]
  rw [lintegral_mul_const _ hm,nativeCutoff_average,one_mul]

/-- The two input Haar normalizations determine the quotient measure
uniquely on its Borel sigma algebra. -/
theorem realUnipotentQuotientHaar_unique (ν:Measure (RealUnipotentQuotient n))
    (hν:∀ (F:Gn n ℝ→ℝ≥0∞),Measurable F→
      (∫⁻q,leftAverage (Gn.N n ℝ) (realUpperEntryHaar n) F q ∂ν)=∫⁻g,F g ∂realGLHaar n):
    ν=realUnipotentQuotientHaar n:=by
  apply Measure.ext_of_lintegral;intro f hf
  obtain ⟨F,hF,rfl⟩:=realize_average f hf
  exact (hν F hF).trans (realUnipotentQuotientHaar_weil F hF)

/-- Genuine right action of GL on its left-unipotent quotient. Under the
shared inverse-coset presentation it is left action by the inverse. -/
theorem realUnipotentQuotientHaar_rightTranslation (a:Gn n ℝ):
    Measure.map (fun q:RealUnipotentQuotient n=>a⁻¹ • q) (realUnipotentQuotientHaar n)=
      realUnipotentQuotientHaar n:=by
  letI : Measure.IsMulRightInvariant (realGLHaar n):=realGLHaar_rightInvariant n
  apply realUnipotentQuotientHaar_unique
  intro F hF
  let H:=Gn.N n ℝ
  let T:=fun g:Gn n ℝ=>F (g*a)
  have hT:Measurable T:=hF.comp (measurable_mul_const a)
  have eq (q:RealUnipotentQuotient n):leftAverage H (realUpperEntryHaar n) F (a⁻¹ • q)=
      leftAverage H (realUpperEntryHaar n) T q:=by
    obtain ⟨g,rfl⟩:=inverseCoset_surj H q
    rw [←inverseCoset_mul,realUpperAverage_projection _ hF,realUpperAverage_projection _ hT]
    simp only [T,mul_assoc]
  have hm:Measurable (fun q:RealUnipotentQuotient n=>a⁻¹ • q):=
    QuotientGroup.measurable_from_quotient.mpr (by
      change Measurable (fun g:Gn n ℝ=>(QuotientGroup.mk (a⁻¹*g):RealUnipotentQuotient n))
      exact QuotientGroup.measurable_coe.comp (measurable_const_mul _))
  calc
    _ = ∫⁻q,leftAverage H (realUpperEntryHaar n) F (a⁻¹ • q) ∂realUnipotentQuotientHaar n :=
      lintegral_map (realUpperAverage_measurable F hF) hm
    _ = ∫⁻q,leftAverage H (realUpperEntryHaar n) T q ∂realUnipotentQuotientHaar n :=lintegral_congr eq
    _ = ∫⁻g,T g ∂realGLHaar n :=(realUnipotentQuotientHaar_weil T hT).symm
    _ = _ :=(measurePreserving_mul_right (realGLHaar n) a).lintegral_comp hF

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
