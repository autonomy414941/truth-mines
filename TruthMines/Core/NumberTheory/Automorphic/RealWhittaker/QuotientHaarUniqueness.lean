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
  letI : SecondCountableTopology (Gn n ℝ):=generalLinearGroup_secondCountable n
  refine ⟨_,(measurable_nativeCutoff n).mul (hf.comp (measurable_inverseCoset _)),
    leftAverage_mul_pullback_of_cutoff _ (measurable_nativeCutoff n) (fun g=>?_) hf⟩
  rw [←leftAverage_projection _ (measurable_nativeCutoff n) g,realUpperAverage_projection _ (measurable_nativeCutoff n)]
  exact nativeCutoff_average g

/-- The two input Haar normalizations determine the quotient measure
uniquely on its Borel sigma algebra. -/
theorem realUnipotentQuotientHaar_unique (ν:Measure (RealUnipotentQuotient n))
    (hν:∀ (F:Gn n ℝ→ℝ≥0∞),Measurable F→
      (∫⁻q,leftAverage (Gn.N n ℝ) (realUpperEntryHaar n) F q ∂ν)=∫⁻g,F g ∂realGLHaar n):
    ν=realUnipotentQuotientHaar n:=
  eq_of_weil_leftAverage (realGLHaar n) (realUpperEntryHaar n) realize_average
    (fun {f} hf=>hν f hf) (fun {f} hf=>(realUnipotentQuotientHaar_weil f hf).symm)

/-- Genuine right action of GL on its left-unipotent quotient. Under the
shared inverse-coset presentation it is left action by the inverse. -/
theorem realUnipotentQuotientHaar_rightTranslation (a:Gn n ℝ):
    Measure.map (fun q:RealUnipotentQuotient n=>a⁻¹ • q) (realUnipotentQuotientHaar n)=
      realUnipotentQuotientHaar n:=by
  letI : SecondCountableTopology (Gn n ℝ):=generalLinearGroup_secondCountable n
  letI : Measure.IsMulRightInvariant (realGLHaar n):=realGLHaar_rightInvariant n
  exact rightTranslation_of_weil_leftAverage (realGLHaar n) (realUpperEntryHaar n) _
    (fun {f} hf=>(realUnipotentQuotientHaar_weil f hf).symm)
    (fun ξ hξ=>realUnipotentQuotientHaar_unique ξ (fun f hf=>hξ hf)) a

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
