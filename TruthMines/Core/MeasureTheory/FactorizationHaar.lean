/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.Group.Compact

/-!
# Haar measure for a closed-times-compact group factorization

The inverse on the compact factor makes the product group action genuine.
This supplies the measure-theoretic part of the real Iwasawa formula.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Topology TopologicalSpace
open scoped Pointwise

namespace TruthMines.Core.MeasureTheory.HaarFactorization

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A bijective closed-times-compact factorization has continuous inverse.
Use the inverse on the right so that the product action is by genuine left
translations of the two factors. -/
def factorization (H K : Subgroup G) (hH : IsClosed (H : Set G)) [CompactSpace K]
    (hbij : Function.Bijective (fun p : H × K => p.1.val * (p.2.val)⁻¹)) :
    (H × K) ≃ₜ G := by
  let mulRightInFiber : (G × K) ≃ₜ (G × K) := {
    toFun p := (p.1 * (p.2.val)⁻¹, p.2)
    invFun p := (p.1 * p.2.val, p.2)
    left_inv p := by simp
    right_inv p := by simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let i : H × K → G × K := Prod.map Subtype.val id
  have hi : IsClosedEmbedding i :=
    hH.isClosedEmbedding_subtypeVal.prodMap (Homeomorph.refl K).isClosedEmbedding
  let φ : H × K → G := fun p => p.1.val * (p.2.val)⁻¹
  have hφ : IsClosedMap φ :=
    isClosedMap_fst_of_compactSpace.comp (mulRightInFiber.isClosedMap.comp hi.isClosedMap)
  have hc : Continuous φ := by unfold φ; fun_prop
  exact (Equiv.ofBijective φ hbij).toHomeomorphOfContinuousClosed hc hφ

@[simp] theorem factorization_apply (H K : Subgroup G) (hH : IsClosed (H : Set G))
    [CompactSpace K]
    (hbij : Function.Bijective (fun p : H × K => p.1.val * (p.2.val)⁻¹)) (p : H × K) :
    factorization H K hH hbij p = p.1.val * (p.2.val)⁻¹ := rfl

variable [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G]

/-- Left Haar measure on the ambient group is invariant under right
translation by a compact subgroup, including in the non-unimodular case. -/
theorem map_compactSubgroup_mul_right (μ : Measure G) [IsHaarMeasure μ]
    (K : Subgroup G) (hK : IsCompact (K : Set G)) (C : PositiveCompacts G) (k : K) :
    μ.map (· * k.val) = μ := by
  have hCK : IsCompact ((C : Set G) * (K : Set G)) := C.isCompact.mul hK
  have hsub : (C : Set G) ⊆ (C : Set G) * (K : Set G) := by
    intro x hx
    exact ⟨x, hx, 1, K.one_mem, mul_one x⟩
  let P : PositiveCompacts G :=
    ⟨⟨_, hCK⟩, C.interior_nonempty.mono (interior_mono hsub)⟩
  let t : G → G := (· * k.val)
  have hP : t ⁻¹' (P : Set G) = P := by
    ext x
    change x * k.val ∈ ((C : Set G) * (K : Set G)) ↔ _
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      exact ⟨a, ha, b * k.val⁻¹, K.mul_mem hb (K.inv_mem k.property), by
        change a * b = x * k.val at hab
        change a * (b * k.val⁻¹) = x
        rw [← mul_assoc, hab, mul_inv_cancel_right]⟩
    · rintro ⟨a, ha, b, hb, hab⟩
      exact ⟨a, ha, b * k.val, K.mul_mem hb k.property, by
        change a * b = x at hab
        change a * (b * k.val) = x * k.val
        rw [← mul_assoc, hab]⟩
  have ht : Measurable t := (continuous_mul_const k.val).measurable
  have h₁ := haarMeasure_unique (μ.map t) P
  have h₂ := haarMeasure_unique μ P
  rw [Measure.map_apply ht P.isCompact.measurableSet, hP] at h₁
  exact h₁.trans h₂.symm

omit [LocallyCompactSpace G] [T2Space G] in
/-- A sigma-finite bi-invariant measure is inversion invariant. Compare it
with its inversion pushforward on the symmetric compact set C ∪ C⁻¹. -/
theorem invInvariant_of_left_right (μ : Measure G) [SigmaFinite μ]
    [IsMulLeftInvariant μ] [IsMulRightInvariant μ] (C : PositiveCompacts G) :
    IsInvInvariant μ := by
  let P : PositiveCompacts G :=
    ⟨⟨(C : Set G) ∪ (C : Set G)⁻¹, C.isCompact.union C.isCompact.inv⟩,
      C.interior_nonempty.mono (interior_mono subset_union_left)⟩
  let _ : SigmaFinite μ.inv := (MeasurableEquiv.inv G).sigmaFinite_map
  have hp : μ.inv (P : Set G) = μ P := by
    rw [Measure.inv_apply]
    congr 1
    ext x
    change (x⁻¹ ∈ (C : Set G) ∨ (x⁻¹)⁻¹ ∈ (C : Set G)) ↔
      (x ∈ (C : Set G) ∨ x⁻¹ ∈ (C : Set G))
    rw [inv_inv, or_comm]
  exact ⟨(haarMeasure_unique μ.inv P).trans (hp ▸ (haarMeasure_unique μ P).symm)⟩

/-- In Iwasawa coordinates, pulling back genuine group Haar gives
a genuine Haar measure of the product group. The right factor is inverted
in the multiplication map. -/
theorem factorization_pullback_isHaar (μ : Measure G) [IsHaarMeasure μ]
    (H K : Subgroup G) [BorelSpace (H × K)] (hK : IsCompact (K : Set G))
    (C : PositiveCompacts G) (e : (H × K) ≃ₜ G) (he : ∀ p : H × K, e p = p.1.val * (p.2.val)⁻¹) :
    IsHaarMeasure (μ.map e.symm) := by
  refine { toIsMulLeftInvariant := ?_, lt_top_of_isCompact := ?_, toIsOpenPosMeasure := ?_ }
  · intro S hS
    have hpre : e.symm ⁻¹' S = e '' S := by
      ext x
      constructor
      · intro hx
        exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
    rw [Measure.map_apply e.symm.continuous.measurable hS.measurableSet, hpre]
    exact (hS.image e.continuous).measure_lt_top
  · constructor
    intro p
    let t : G → G := fun g => p.1.val * g * p.2.val⁻¹
    have ht : Measurable t := by fun_prop
    have hpt : Measurable ((p * ·) : (H × K) → H × K) := by fun_prop
    have htμ : μ.map t = μ := by
      have hL : Measurable ((p.1.val * ·) : G → G) := by fun_prop
      have hR : Measurable ((· * p.2.val⁻¹) : G → G) := by fun_prop
      change μ.map (((· * p.2.val⁻¹) : G → G) ∘ (p.1.val * ·)) = μ
      rw [← Measure.map_map hR hL, map_mul_left_eq_self]
      exact map_compactSubgroup_mul_right μ K hK C p.2⁻¹
    have hcomp : ((p * ·) : (H × K) → H × K) ∘ e.symm = e.symm ∘ t := by
      funext x
      apply e.injective
      calc
        e (p * e.symm x) = p.1.val * e (e.symm x) * p.2.val⁻¹ := by
          rw [he, he]
          change (p.1.val * (e.symm x).1.val) *
            (p.2.val * (e.symm x).2.val)⁻¹ = _
          simp only [mul_inv_rev, mul_assoc]
        _ = t x := by rw [e.apply_symm_apply]
        _ = e (e.symm (t x)) := (e.apply_symm_apply _).symm
    rw [Measure.map_map hpt e.symm.continuous.measurable, hcomp,
      ← Measure.map_map e.symm.continuous.measurable ht, htμ]
  · exact e.symm.continuous.isOpenPosMeasure_map e.symm.surjective

/-- The product Haar in the actual two Iwasawa factors pushes forward to
a Haar measure on the ambient group, not merely to a coordinate measure. -/
theorem factorization_pushforward_isHaar (H K : Subgroup G) [BorelSpace (H × K)]
    [MeasurableMul₂ H] [MeasurableMul₂ K] (hK : IsCompact (K : Set G))
    (C : PositiveCompacts G) (e : (H × K) ≃ₜ G)
    (he : ∀ p : H × K, e p = p.1.val * (p.2.val)⁻¹)
    (μH : Measure H) (μK : Measure K) [IsHaarMeasure μH] [IsHaarMeasure μK]
    [SigmaFinite μH] [SigmaFinite μK] :
    IsHaarMeasure ((μH.prod μK).map e) := by
  let μ := haarMeasure C
  let ν := μ.map e.symm
  let productHaar := μH.prod μK
  let : LocallyCompactSpace (H × K) := e.locallyCompactSpace_iff.mpr inferInstance
  let : SigmaCompactSpace (H × K) := e.isClosedEmbedding.sigmaCompactSpace
  let : IsHaarMeasure ν := factorization_pullback_isHaar μ H K hK C e he
  let P := C.map e.symm e.symm.continuous e.symm.isOpenMap
  let c := ν (P : Set (H × K)) * (productHaar (P : Set (H × K)))⁻¹
  have hproductHaar : productHaar (P : Set (H × K)) ≠ 0 :=
    (measure_pos_of_nonempty_interior productHaar P.interior_nonempty).ne'
  have hProdTop : productHaar (P : Set (H × K)) ≠ ⊤ := P.isCompact.measure_ne_top
  have hc : c ≠ 0 :=
    mul_ne_zero (measure_pos_of_nonempty_interior ν P.interior_nonempty).ne'
      (ENNReal.inv_ne_zero.mpr hProdTop)
  have hctop : c ≠ ⊤ :=
    ENNReal.mul_ne_top P.isCompact.measure_ne_top (ENNReal.inv_ne_top.mpr hproductHaar)
  let : MeasurableMul₂ (H × K) :=
    ⟨((measurable_fst.comp measurable_fst).mul (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).mul (measurable_snd.comp measurable_snd))⟩
  have hν : ν = c • productHaar := by
    simpa only [c, div_eq_mul_inv] using measure_eq_div_smul ν productHaar hproductHaar hProdTop
  have hcomp : (e : (H × K) → G) ∘ (e.symm : G → (H × K)) = id := by
    funext x
    simp
  have hμ : μ = c • productHaar.map e := by
    have h := congrArg (Measure.map e) hν
    change (μ.map e.symm).map e = (c • productHaar).map e at h
    rwa [Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
      hcomp, Measure.map_id, Measure.map_smul _ e.continuous.measurable.aemeasurable] at h
  have hProdMap : productHaar.map e = c⁻¹ • μ := by
    rw [hμ, smul_smul, ENNReal.inv_mul_cancel hc hctop, one_smul]
  rw [hProdMap]
  exact IsHaarMeasure.smul μ (ENNReal.inv_ne_zero.mpr hctop) (ENNReal.inv_ne_top.mpr hc)

end TruthMines.Core.MeasureTheory.HaarFactorization

/-! ## Non-injective homogeneous-space factorization -/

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
    (μ : Measure G) [μ.IsHaarMeasure]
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
      map_mul_left_eq_self]
    exact map_compactSubgroup_mul_right μ K hK (Classical.choice inferInstance) p.2⁻¹
  simpa only [hact,mul_one,η] using properOrbit_measure_eq_smul η μ (1:G) hs' hp hinv

end CompactProduct

end TruthMines.Core.MeasureTheory.HaarFactorization
