/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic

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

namespace TruthMines.Core.HaarFactorization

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

end TruthMines.Core.HaarFactorization
