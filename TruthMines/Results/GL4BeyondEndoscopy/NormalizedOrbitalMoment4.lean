-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.UniformNormalizedOrbital4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticEllipticTraceSupport4

/-! # Integrability of all genuine fixed-determinant orbital discriminant moments -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Matrix Filter
open scoped Classical ENNReal Matrix BigOperators Polynomial
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Results.HigherRankBeyondEndoscopy

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3→ℝ
local notation "N6" => Fin 6→ℝ
local notation "K4" => orthInGL 4
local notation "P4" => V3×(N6×K4)

/-- Split contribution: the exact Vieta determinant multiplied by the
root product equals the square root of the genuine discriminant. The
compact principal parameter support gives one bound for every root tuple. -/
theorem splitNormalized_uniform4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (he : |ε|=1) :
    ∃ C : ℝ,0<C ∧ ∀ b : V3,IsSplitQuarticPoint b ε→quarticDiscPoly b ε≠0→
      ‖archNormalizedOrbital4 f ε b‖≤C := by
  let : IsProbabilityMeasure (realCompactHaar 4) := realCompactHaar_isProbability 4
  let μ := (volume:Measure N6).prod (realCompactHaar 4)
  obtain ⟨L,hL,hLD,hLsupport⟩ := admissibleArchTest4_compact_principalParameters f hf ε he
  let T : Set (N6×K4) := Prod.snd '' L
  have hT : IsCompact T := hL.image continuous_snd
  let F (p : P4) : ℂ := |splitRootProduct4 p.1| • principalJoint4 f ε he p
  have hF : ContinuousOn F principalParameterDomain4 := by
    have h : Continuous (fun p : P4=>|splitRootProduct4 p.1|) := by unfold splitRootProduct4; fun_prop
    exact h.continuousOn.smul (continuousOn_principalJoint4 f hf ε he)
  obtain ⟨M,hM⟩ := hL.bddAbove_image (hF.mono hLD).norm
  let B := max 1 M
  have hB : 0<B := zero_lt_one.trans_le (le_max_left _ _)
  have hsupp (p : P4) (hn : F p≠0) : p∈L := by
    unfold F principalJoint4 at hn
    split_ifs at hn with h
    · apply hLsupport p.1 h p.2.1 p.2.2
      intro hz
      apply hn
      simp [hz]
    · exact False.elim (hn (by simp))
  have hbound (u : V3) : ‖∫ q,F (u,q) ∂μ‖≤B*(μ T).toReal := by
    apply (norm_integral_le_lintegral_norm _).trans
    have hle : (∫⁻ q,ENNReal.ofReal ‖F (u,q)‖ ∂μ)≤ENNReal.ofReal B*μ T := by
      calc
        _ ≤ ∫⁻ q,T.indicator (fun _=>ENNReal.ofReal B) q ∂μ := by
          apply lintegral_mono
          intro q
          by_cases hn : F (u,q)=0
          · change ENNReal.ofReal ‖F (u,q)‖≤_
            simp [hn]
          · rw [indicator_of_mem (show q∈T from ⟨(u,q),hsupp _ hn,rfl⟩)]
            exact ENNReal.ofReal_le_ofReal ((hM ⟨(u,q),hsupp _ hn,rfl⟩).trans (le_max_right _ _))
        _ = _ := lintegral_indicator_const hT.measurableSet _
    have hm : μ T≠⊤ := hT.measure_ne_top
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) hle).trans_eq
      (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB.le])
  have hε : ε≠0 := abs_pos.mp (by rw [he]; norm_num)
  refine ⟨1+2*Real.pi^4*B*(μ T).toReal,by positivity,fun b hb hd=>?_⟩
  have hb' : b∈splitVieta4 ε '' splitRootChamber4 ε 1 := by rw [splitVieta4_image_chamber ε hε 1]; exact hb
  obtain ⟨u,hu,rfl⟩ := hb'
  have hu' := splitRootChamber4_regular ε 1 hu
  have hv := splitVieta4_orbital_weight f hf ε he u hu'
  have hprod : splitRootProduct4 u≠0 := mul_ne_zero (mul_ne_zero hu'.1.1 hu'.1.2.1) hu'.1.2.2
  have hD : Real.sqrt |quarticDiscPoly (splitVieta4 ε u) ε|=|splitRootProduct4 u| *|(splitVietaDerivative4 ε u).det| := by
    rw [splitVieta4_discriminant ε u hu'.1,abs_of_nonneg (sq_nonneg _),Real.sqrt_sq_eq_abs,
      splitVietaDerivative4_det ε u hu'.1,abs_div]
    field_simp [abs_ne_zero.mpr hprod]
  have heq : archNormalizedOrbital4 f ε (splitVieta4 ε u)=(2*Real.pi^4:ℝ) • (∫ q,F (u,q) ∂μ) := by
    rw [archNormalizedOrbital4,ite_eq_left hd,hD,←Complex.real_smul,←smul_smul,hv]
    change |splitRootProduct4 u| • ((2*Real.pi^4:ℝ) • principalRootIntegral4 f ε he u)=_
    rw [smul_comm,principalRootIntegral4,←integral_smul]
  rw [heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hbound u) (by positivity)).trans (by linarith)

/-- Every actual real signature, including the approach to the
nonregular locus, admits a uniform bound on the normalized orbital
integral. No assumption on its derivatives is made. -/
theorem archNormalizedOrbital4_uniform (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (he : |ε|=1) : ∃ C : ℝ,0<C ∧ ∀ b : V3,‖archNormalizedOrbital4 f ε b‖≤C := by
  obtain ⟨M,hM,hB⟩ := admissible_uniform_testBound4 f hf
  obtain ⟨R,hR,hS⟩ := admissible_uniform_entries4 f hf
  obtain ⟨C₀,hC₀,h0⟩ := splitNormalized_uniform4 f hf ε he
  let C₁ := (((ENNReal.ofReal (8*Real.pi))⁻¹*(ENNReal.ofReal (2*Real.pi^4)*16)*(2:ℝ≥0∞)⁻¹).toReal)*
      2*M*(8*R)*(4*R)*(realMatrixMeasure 2 (entryBox2_4 R)).toReal
  let C₂ := (((ENNReal.ofReal (4*Real.pi^2))⁻¹*(ENNReal.ofReal (2*Real.pi^4)*16)*(4:ℝ≥0∞)⁻¹).toReal)*
      4*M*(4*R)*(4*R)*(realMatrixMeasure 2 (entryBox2_4 R)).toReal
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  have hC₂ : 0≤C₂ := by unfold C₂; positivity
  refine ⟨C₀+C₁+C₂,by positivity,fun b=>?_⟩
  by_cases hd : quarticDiscPoly b ε=0
  · simp [archNormalizedOrbital4,hd]; positivity
  have hc : ε≠0 := abs_pos.mp (by rw [he]; norm_num)
  obtain ⟨_,hex,_,_,_⟩ := clause3_quarticSignature_partition f b ε hd hc
  rcases hex with ⟨hs,_,_⟩|⟨_,⟨_,⟨a,c,z⟩,rfl⟩,ht⟩|⟨_,⟨_,⟨z,w⟩,rfl⟩,ht⟩
  · exact (h0 b hs hd).trans (by linarith)
  · exact (mixedNormalized_uniform4 f hf M R hM hR hB hS ε he b hd a c z ht).trans (by linarith)
  · exact (ellipticNormalized_uniform4 f hf M R hM hR hB hS ε he b hd z w ht).trans (by linarith)

/-- The exponent −3/4 is the actual four-root collision threshold.
The full-dimensional root-chart result is transported to determinant
±1, then multiplied by the uniformly bounded native orbital density. -/
theorem archDiscMoment_integrable4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (he : |ε|=1) (r₂ : ℕ) (w : ℂ) (hw : -(3:ℝ)/4<w.re) :
    Integrable (fun b : V3=>if quarticRealSignatureR2 b ε=r₂ ∧ quarticDiscPoly b ε≠0 then
      archNormalizedOrbital4 f ε b * ((|quarticDiscPoly b ε|:ℝ):ℂ)^w else 0) volume := by
  obtain ⟨C,hC,hθ⟩ := archNormalizedOrbital4_uniform f hf ε he
  obtain ⟨L,hL,hLs⟩ := normalizedOrbital_compactCoefficients4 f hf ε he
  let V := ⋃ i : Fin 3,(fun b : V3=>|b i|) '' L
  have hV : IsCompact V := isCompact_iUnion fun i=>hL.image (continuous_apply i).abs
  obtain ⟨R,hR⟩ := hV.bddAbove
  let B := max 1 R
  have hB : 0<B := zero_lt_one.trans_le (le_max_left _ _)
  let S : Set V3 := Icc (fun _=>-B) (fun _=>B)
  have hLS : L⊆S := by
    intro b hb
    have hb' (i : Fin 3) : |b i|≤B := (hR (mem_iUnion.mpr ⟨i,⟨b,hb,rfl⟩⟩ : |b i|∈V)).trans (le_max_right _ _)
    exact ⟨fun i=>(abs_le.mp (hb' i)).1,fun i=>(abs_le.mp (hb' i)).2⟩
  let J (b : V3) := regularRpow4 (quarticDiscPoly b ε) w.re
  have hJ : Integrable (S.indicator J) volume :=
    (quarticDisc_fixedSign_integrableBox4 ε B w.re he hB.le hw).integrable_indicator measurableSet_Icc
  have hε : ε≠0 := abs_pos.mp (by rw [he]; norm_num)
  let F (b : V3) := if quarticRealSignatureR2 b ε=r₂ ∧ quarticDiscPoly b ε≠0 then
      archNormalizedOrbital4 f ε b * ((|quarticDiscPoly b ε|:ℝ):ℂ)^w else 0
  have hF : Measurable F := by
    unfold F
    apply Measurable.ite
    · exact ((measurable_quarticRealSignature4 ε hε) (measurableSet_singleton r₂)).inter
        ((continuous_quarticDiscriminant4 ε).measurable (measurableSet_singleton 0)).compl
    · let D (b : V3) := ((|quarticDiscPoly b ε|:ℝ):ℂ)
      have hD : Measurable D := Complex.continuous_ofReal.measurable.comp (continuous_quarticDiscriminant4 ε).abs.measurable
      have heq : (fun b : V3=>D b^w)=fun b=>if D b=0 then (0:ℂ)^w else Complex.exp (Complex.log (D b)*w) := by
        funext b
        by_cases hb : D b=0
        · simp [hb]
        · rw [ite_eq_right hb,Complex.cpow_def_of_ne_zero hb]
      have hp : Measurable (fun b=>D b^w) := by
        rw [heq]
        exact Measurable.ite (hD (measurableSet_singleton 0)) measurable_const
          (Complex.measurable_exp.comp ((Complex.measurable_log.comp hD).mul_const w))
      exact (normalizedOrbital_measurable4 f (admissibleArchTest4_continuous f hf).measurable ε hε).mul hp
    · exact measurable_const
  apply (hJ.const_mul C).mono' hF.aestronglyMeasurable
  filter_upwards with b
  by_cases hb : b∈S
  · rw [indicator_of_mem hb]
    by_cases hd : quarticRealSignatureR2 b ε=r₂ ∧ quarticDiscPoly b ε≠0
    · dsimp only [F,J]
      rw [ite_eq_left hd,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hd.2),regularRpow4,ite_eq_right hd.2]
      exact mul_le_mul_of_nonneg_right (hθ b) (Real.rpow_nonneg (abs_nonneg _) _)
    · dsimp only [F,J]
      rw [ite_eq_right hd,norm_zero]
      exact mul_nonneg hC.le (regularRpow4_nonneg _ _)
  · have hz : archNormalizedOrbital4 f ε b=0 := hLs b (fun h=>hb (hLS h))
    rw [indicator_of_notMem hb]
    simp [F,hz]

end TruthMines.Results.GL4BeyondEndoscopy
