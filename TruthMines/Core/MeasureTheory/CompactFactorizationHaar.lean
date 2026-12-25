/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.FactorizationHaar
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Haar integration for transitive actions with compact fibers -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Topology Function
open scoped ENNReal Pointwise

namespace TruthMines.Core.MeasureTheory.HaarFactorization

variable {P X : Type*}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [LocallyCompactSpace P] [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MulAction P X] [ContinuousSMul P X]

/-- Uniqueness on a genuine transitive homogeneous space with proper orbit
projection. The proof compares the invariant measure and orbit Haar by
Fubini; it does not assume that the acting group is unimodular. -/
theorem properOrbit_measure_eq_smul (η : Measure P) [η.IsHaarMeasure] [η.InnerRegular]
    [SigmaFinite η] (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    [SigmaFinite μ] (x₀ : X)
    (hs : Surjective (fun p : P => p • x₀))
    (hp : ∀ C : Set X, IsCompact C → IsCompact ((fun p : P => p • x₀) ⁻¹' C))
    (hμ : ∀ p : P, μ.map (p • ·) = μ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • η.map (fun p : P => p • x₀) := by
  let φ : P→X := fun p=>p • x₀
  have hφ : Continuous φ := continuous_id.smul continuous_const
  obtain ⟨C,hC,hCx⟩ := exists_compact_mem_nhds x₀
  have hCi : (interior C).Nonempty := ⟨x₀,mem_interior_iff_mem_nhds.mpr hCx⟩
  let χ : X→ℝ≥0∞ := C.indicator (fun _=>1)
  have hχ : Measurable χ := measurable_const.indicator hC.measurableSet
  let U (f : X→ℝ≥0∞) := ∫⁻ p,f (φ p) ∂η
  let B (f : X→ℝ≥0∞) (x : X) := ∫⁻ p,f (p • x) ∂η
  let Z := ∫⁻ p,χ (φ p⁻¹) ∂η
  have hfinite (F : P→X) (hF : Continuous F) (hsF : Surjective F)
      (hCF : IsCompact (F ⁻¹' C)) :
      (∫⁻ p,χ (F p) ∂η) ≠ 0 ∧ (∫⁻ p,χ (F p) ∂η) ≠ ⊤ := by
    have he : (∫⁻ p,χ (F p) ∂η) = η (F ⁻¹' C) := by
      rw [← lintegral_indicator_one hCF.measurableSet]
      apply lintegral_congr
      intro p
      rfl
    have hni : (interior (F ⁻¹' C)).Nonempty :=
      (hCi.preimage hsF).mono (interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage hF))
    rw [he]
    exact ⟨(measure_pos_of_nonempty_interior η hni).ne',hCF.measure_ne_top⟩
  have hU := hfinite φ hφ hs (hp C hC)
  have hZ := hfinite (fun p => φ p⁻¹) (hφ.comp continuous_inv)
    (hs.comp inv_involutive.surjective) ((Homeomorph.inv P).isCompact_preimage.mpr (hp C hC))
  have hμχ : (∫⁻ x,χ x ∂μ) = μ C := lintegral_indicator_one hC.measurableSet
  have hCμ : μ C ≠ 0 := (measure_pos_of_nonempty_interior μ hCi).ne'
  have hCμ' : μ C ≠ ⊤ := hC.measure_ne_top
  have hA (x : X) : (∫⁻ p,χ (p⁻¹ • x) ∂η)=Z := by
    obtain ⟨a,ha⟩ := hs x
    calc
      _ = ∫⁻ p,χ ((a*p)⁻¹ • x) ∂η :=
        (lintegral_mul_left_eq_self (fun p=>χ (p⁻¹ • x)) a).symm
      _ = _ := by
        apply lintegral_congr
        intro p
        rw [← ha,mul_inv_rev]
        change χ ((p⁻¹*a⁻¹) • (a • x₀))=χ (p⁻¹ • x₀)
        rw [mul_smul,← mul_smul a⁻¹ a x₀,inv_mul_cancel,one_smul]
  have hcross (f : X→ℝ≥0∞) (hf : Measurable f) (x : X) :
      U χ * B f x = U f * B χ x := by
    obtain ⟨a,ha⟩ := hs x
    have hb (g : X→ℝ≥0∞) (hg : Measurable g) :
        B g x = (modularCharacterFun a : ℝ≥0∞) * U g := by
      calc
        _ = ∫⁻ p,g (φ (p*a)) ∂η := by
          apply lintegral_congr
          intro p
          dsimp [B,φ]
          rw [← ha,mul_smul]
        _ = ∫⁻ p,g (φ p) ∂η.map (·*a) :=
          (lintegral_map (hg.comp hφ.measurable) (measurable_mul_const a)).symm
        _ = _ := by
          rw [map_right_mul_eq_modularCharacterFun_smul,lintegral_smul_measure]
          rfl
    rw [hb f hf,hb χ hχ]
    ac_rfl
  have hBmeas (f : X→ℝ≥0∞) (hf : Measurable f) : Measurable (B f) := by
    unfold B
    exact Measurable.lintegral_prod_right' (hf.comp (continuous_snd.smul continuous_fst).measurable)
  have hFubini (f : X→ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ x,f x ∂μ)*Z = ∫⁻ x,χ x * B f x ∂μ := by
    have hmeas₁ : Measurable (fun p : X×P => f p.1*χ (p.2⁻¹ • p.1)) :=
      (hf.comp measurable_fst).mul (hχ.comp (continuous_snd.inv.smul continuous_fst).measurable)
    have hmeas₂ : Measurable (fun p : P×X => f (p.1 • p.2)*χ p.2) :=
      (hf.comp (continuous_fst.smul continuous_snd).measurable).mul (hχ.comp measurable_snd)
    calc
      _ = ∫⁻ x,f x*Z ∂μ := (lintegral_mul_const Z hf).symm
      _ = ∫⁻ x,∫⁻ p,f x*χ (p⁻¹ • x) ∂η ∂μ := by
        apply lintegral_congr
        intro x
        have hx : Measurable (fun p : P => χ (p⁻¹ • x)) :=
          hχ.comp (continuous_inv.smul continuous_const).measurable
        rw [← hA x]
        exact (lintegral_const_mul _ hx).symm
      _ = ∫⁻ p,∫⁻ x,f x*χ (p⁻¹ • x) ∂μ ∂η :=
        lintegral_lintegral_swap hmeas₁.aemeasurable
      _ = ∫⁻ p,∫⁻ x,f (p • x)*χ x ∂μ ∂η := by
        apply lintegral_congr
        intro p
        let g (x : X) := f x*χ (p⁻¹ • x)
        have hg : Measurable g := hf.mul (hχ.comp (continuous_const_smul _).measurable)
        have h := lintegral_map hg (continuous_const_smul p).measurable (μ:=μ)
        rw [hμ p] at h
        simpa only [g,smul_smul,inv_mul_cancel,one_smul] using h
      _ = ∫⁻ x,∫⁻ p,f (p • x)*χ x ∂η ∂μ :=
        lintegral_lintegral_swap hmeas₂.aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro x
        have hx : Measurable (fun p : P => f (p • x)) :=
          hf.comp (continuous_id.smul continuous_const).measurable
        exact (lintegral_mul_const _ hx).trans (mul_comm _ _)
  have hmul (f : X→ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ x,f x ∂μ)*U χ = U f * μ C := by
    have H : ((∫⁻ x,f x ∂μ)*U χ)*Z = (U f*μ C)*Z := calc
      _ = U χ * ((∫⁻ x,f x ∂μ)*Z) := by ac_rfl
      _ = ∫⁻ x,U χ*(χ x * B f x) ∂μ := by
        rw [hFubini f hf]
        have hm : Measurable (fun x => χ x * B f x) := hχ.mul (hBmeas f hf)
        exact (lintegral_const_mul _ hm).symm
      _ = ∫⁻ x,U f*(χ x * B χ x) ∂μ := by
        apply lintegral_congr
        intro x
        rw [mul_left_comm,hcross f hf,mul_left_comm]
      _ = U f *((∫⁻ x,χ x ∂μ)*Z) := by
        have hm : Measurable (fun x => χ x * B χ x) := hχ.mul (hBmeas χ hχ)
        rw [lintegral_const_mul _ hm,← hFubini χ hχ]
      _ = _ := by rw [hμχ,mul_assoc]
    have H' := congrArg (· * Z⁻¹) H
    have hcancel : Z*Z⁻¹=1 := ENNReal.mul_inv_cancel hZ.1 hZ.2
    simpa only [mul_assoc,hcancel,mul_one] using H'
  let c : ℝ≥0∞ := μ C*(U χ)⁻¹
  refine ⟨c,mul_ne_zero hCμ (ENNReal.inv_ne_zero.mpr hU.2),
    ENNReal.mul_ne_top hCμ' (ENNReal.inv_ne_top.mpr hU.1),?_⟩
  ext S hS
  let f : X→ℝ≥0∞ := S.indicator (fun _=>1)
  have hf : Measurable f := measurable_const.indicator hS
  have hUf : U f = (η.map φ) S := by
    change (∫⁻ p,f (φ p) ∂η) = (η.map φ) S
    rw [← lintegral_indicator_one hS]
    exact (lintegral_map hf hφ.measurable).symm
  have h := hmul f hf
  rw [show (∫⁻ x,f x ∂μ) = μ S from lintegral_indicator_one hS,hUf] at h
  rw [Measure.smul_apply,smul_eq_mul]
  have hi := congrArg (·*(U χ)⁻¹) h
  rw [mul_assoc,ENNReal.mul_inv_cancel hU.1 hU.2,mul_one,mul_assoc] at hi
  exact hi.trans (mul_comm _ _)

section CompactProduct

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The non-unique closed-subgroup times compact-subgroup factorization
gives ambient Haar up to a positive finite normalization. The compact
fiber is retained, rather than incorrectly asserting bijectivity. -/
theorem compactFactorization_measure_eq_smul (H K : Subgroup G)
    (hH : IsClosed (H:Set G)) (hK : IsCompact (K:Set G))
    (hs : Surjective (fun p : H×K => p.1.val*p.2.val⁻¹))
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (μH : Measure H) [μH.IsHaarMeasure] (μK : Measure K) [μK.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, c≠0 ∧ c≠⊤ ∧ μ=c • (μH.prod μK).map (fun p : H×K => p.1.val*p.2.val⁻¹) := by
  let S := H×K
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  let : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology K := IsEmbedding.subtypeVal.secondCountableTopology
  let : SigmaCompactSpace H := inferInstance
  let : SigmaCompactSpace K := inferInstance
  let : SigmaFinite μH := IsHaarMeasure.sigmaFinite μH
  let : SigmaFinite μK := IsHaarMeasure.sigmaFinite μK
  let : SigmaCompactSpace G := inferInstance
  let : SigmaFinite μ := IsHaarMeasure.sigmaFinite μ
  let act : MulAction S G :=
    { smul := fun p x => p.1.val*x*p.2.val⁻¹
      one_smul := by
        intro x
        change ((1:H):G)*x*((1:K):G)⁻¹=x
        simp
      mul_smul := by
        intro p q x
        change (p.1.val*q.1.val)*x*(p.2.val*q.2.val)⁻¹=p.1.val*(q.1.val*x*q.2.val⁻¹)*p.2.val⁻¹
        simp only [mul_inv_rev]
        group }
  let := act
  let : ContinuousSMul S G := ⟨by
    change Continuous (fun p : S×G => p.1.1.val*p.2*p.1.2.val⁻¹)
    exact (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul continuous_snd).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).inv)⟩
  let η := μH.prod μK
  let : IsHaarMeasure η := inferInstance
  let : InnerRegular η := inferInstance
  have hact (p:S) (x:G) : p • x=p.1.val*x*p.2.val⁻¹ := rfl
  have hs' : Surjective (fun p : S => p • (1:G)) := by simpa only [hact,mul_one] using hs
  have hp (C : Set G) (hC : IsCompact C) :
      IsCompact ((fun p : S => p • (1:G)) ⁻¹' C) := by
    let D : Set H := Subtype.val ⁻¹' (C*(K:Set G))
    have hD : IsCompact D := hH.isClosedEmbedding_subtypeVal.isCompact_preimage (hC.mul hK)
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    refine (hD.prod isCompact_univ).of_isClosed_subset
      (hC.isClosed.preimage (continuous_id.smul continuous_const)) ?_
    intro p hp
    refine ⟨?_,mem_univ _⟩
    change p.1.val∈C*(K:Set G)
    change p.1.val*1*p.2.val⁻¹∈C at hp
    exact ⟨_,hp,p.2.val,p.2.prop,by group⟩
  have hinv (p : S) : μ.map (p • ·)=μ := by
    change μ.map (fun x => p.1.val*x*p.2.val⁻¹)=μ
    rw [show (fun x => p.1.val*x*p.2.val⁻¹) =
      (fun x => x*p.2.val⁻¹) ∘ (fun x => p.1.val*x) from rfl,
      ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      map_mul_left_eq_self,map_mul_right_eq_self]
  simpa only [hact,mul_one,η] using properOrbit_measure_eq_smul η μ (1:G) hs' hp hinv

end CompactProduct

end TruthMines.Core.MeasureTheory.HaarFactorization
