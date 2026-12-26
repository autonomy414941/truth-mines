/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Thesis.Integration
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Restricted-product integration with a finite joint exceptional block -/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Classical RestrictedProduct Topology

namespace TruthMines.Core.NumberTheory.Arith.RProd

variable {ι : Type*} {X : ι → Type*}

private def rest (S T : Finset ι) : Finset {i : ι // i ∉ S} :=
  T.subtype (fun i => i ∉ S)

@[simp] private theorem mem_rest {S T : Finset ι} (i : {i : ι // i ∉ S}) :
    i ∈ rest S T ↔ i.val ∈ T := Finset.mem_subtype

private def splitIndex {S T : Finset ι} (h : S ⊆ T) :
    S ⊕ rest S T ≃ T :=
  Equiv.ofBijective (Sum.elim
    (fun s => ⟨s.val, h s.property⟩)
    (fun j => ⟨j.val.val, (mem_rest j.val).mp j.property⟩)) (by
      constructor
      · intro x y he
        have he' := congrArg Subtype.val he
        cases x with
        | inl i =>
          cases y with
          | inl j => exact congrArg Sum.inl (Subtype.ext he')
          | inr j =>
            exact (j.val.property (he' ▸ i.property)).elim
        | inr i =>
          cases y with
          | inl j =>
            exact (i.val.property (he'.symm ▸ j.property)).elim
          | inr j => exact congrArg Sum.inr (Subtype.ext (Subtype.ext he'))
      · rintro ⟨i,hi⟩
        by_cases hs : i ∈ S
        · exact ⟨Sum.inl ⟨i,hs⟩,rfl⟩
        · exact ⟨Sum.inr ⟨⟨i,hs⟩,(mem_rest ⟨i,hs⟩).mpr hi⟩,rfl⟩)

private def splitBlock {S T : Finset ι} (h : S ⊆ T)
    (x : (i : T) → X i.val) :
    ((i : S) → X i.val) × ((j : rest S T) → X j.val.val) :=
  (fun i => x (splitIndex h (Sum.inl i)), fun j => x (splitIndex h (Sum.inr j)))

variable [∀ i, MeasurableSpace (X i)]
  (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)]

private theorem splitBlock_preserving {S T : Finset ι} (h : S ⊆ T) :
    MeasurePreserving (splitBlock (X:=X) h)
      (Measure.pi fun i : T => ν i.val)
      ((Measure.pi fun i : S => ν i.val).prod
        (Measure.pi fun j : rest S T => ν j.val.val)) := by
  let e := splitIndex h
  let μ (i : T) := ν i.val
  have h₁ := (measurePreserving_piCongrLeft μ e).symm
  have h₂ := measurePreserving_sumPiEquivProdPi (fun v => μ (e v))
  exact h₂.comp h₁

private theorem tendsto_rest (S : Finset ι) :
    Tendsto (rest S) atTop atTop := by
  apply tendsto_atTop.mpr
  intro U
  filter_upwards [eventually_ge_atTop (U.image Subtype.val)] with T hT
  intro j hj
  exact (mem_rest j).mpr (hT (Finset.mem_image.mpr ⟨j,hj,rfl⟩))

variable {A : ∀ i, Set (X i)}
  [MeasurableSpace (Πʳ i, [X i, A i])]

/-- A restricted-product test may have arbitrary dependence on the
finitely many exceptional coordinates, and separate normalized factors
on all remaining coordinates. -/
def jointBlockTensor (S : Finset ι) (F : ((i : S) → X i.val) → ℂ)
    (f : (i : {i : ι // i ∉ S}) → X i.val → ℂ)
    (x : Πʳ i, [X i, A i]) : ℂ :=
  F (block S x) * ∏ᶠ i : {i : ι // i ∉ S}, f i (x i.val)

private theorem jointBlockTensor_slice {S T : Finset ι} (hST : S ⊆ T)
    (F : ((i : S) → X i.val) → ℂ)
    (f : (i : {i : ι // i ∉ S}) → X i.val → ℂ)
    (hf : ∀ (i : {i : ι // i ∉ S}) (x : X i.val), x ∈ A i.val → f i x=1)
    (x : Πʳ i, [X i, A i]) (hx : x ∈ slice T) :
    jointBlockTensor S F f x =
      F (splitBlock hST (block T x)).1 *
        ∏ j : rest S T, f j.val ((splitBlock hST (block T x)).2 j) := by
  change F (block S x)* (∏ᶠ i : {i : ι // i ∉ S}, f i (x i.val)) =
    F (block S x)* ∏ j : rest S T, f j.val (x j.val.val)
  congr 1
  calc
    _ = ∏ j ∈ rest S T, f j (x j.val) := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro j hj
      apply (mem_rest j).mpr
      by_contra hno
      exact hj (hf j _ (hx j.val hno))
    _ = _ := ((rest S T).prod_attach fun j => f j (x j.val)).symm

private theorem jointBlockTensor_integrable_split {μ : Measure (Πʳ i, [X i, A i])}
    {S T : Finset ι} (hST : S ⊆ T)
    (hT : MeasurePreserving (block T) (μ.restrict (slice T))
        (Measure.pi fun i : T => ν i.val))
    (hTm : MeasurableSet (slice (A:=A) T))
    (F : ((i : S) → X i.val) → ℂ) (hFm : Measurable F)
    (f : (i : {i : ι // i ∉ S}) → X i.val → ℂ)
    (hfm : ∀ i, Measurable (f i))
    (hf : ∀ (i : {i : ι // i ∉ S}) (x : X i.val), x ∈ A i.val → f i x=1)
    (hI : Integrable (jointBlockTensor S F f) μ) :
    Integrable (fun p : ((i : S) → X i.val) × ((j : rest S T) → X j.val.val) =>
      F p.1 * ∏ j : rest S T, f j.val (p.2 j))
      ((Measure.pi fun i : S => ν i.val).prod
        (Measure.pi fun j : rest S T => ν j.val.val)) := by
  let G : ((i : S) → X i.val) × ((j : rest S T) → X j.val.val) → ℂ :=
    fun p => F p.1 * ∏ j : rest S T, f j.val (p.2 j)
  have hGm : Measurable G := (hFm.comp measurable_fst).mul
    (Finset.measurable_prod _ fun j _ => (hfm j.val).comp
      ((measurable_pi_apply j).comp measurable_snd))
  have hpres := (splitBlock_preserving ν hST).comp hT
  apply (hpres.integrable_comp hGm.aestronglyMeasurable).mp
  refine hI.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem hTm] with x hx
  exact jointBlockTensor_slice hST F f hf x hx

/-- Absolute integrability of the actual restricted-product test implies
absolute integrability of its joint exceptional factor, provided the
normalized reference sets outside the block have mass one. -/
theorem integrable_jointBlockComponent
    {μ : Measure (Πʳ i, [X i, A i])} (hμ : Projective μ ν)
    (S : Finset ι) (F : ((i : S) → X i.val) → ℂ) (hFm : Measurable F)
    (f : (i : {i : ι // i ∉ S}) → X i.val → ℂ)
    (hfm : ∀ i, Measurable (f i))
    (hf : ∀ (i : {i : ι // i ∉ S}) (x : X i.val), x ∈ A i.val → f i x=1)
    (hmass : ∀ (i : {i : ι // i ∉ S}), ν i.val (A i.val)=1)
    (hI : Integrable (jointBlockTensor S F f) μ) :
    Integrable F (Measure.pi fun i : S => ν i.val) := by
  obtain ⟨T,hT,hST⟩ := (hμ.eventually.and (eventually_ge_atTop S)).exists
  have hJ := jointBlockTensor_integrable_split ν hST hT (hμ.slice T) F hFm f hfm hf hI
  let μR := Measure.pi fun j : rest S T => ν j.val.val
  let B : Set ((j : rest S T) → X j.val.val) := univ.pi fun j => A j.val.val
  have hB : μR B=1 := by
    rw [show μR B=(Measure.pi fun j : rest S T => ν j.val.val) B from rfl,
      show B=univ.pi (fun j : rest S T => A j.val.val) from rfl,
      Measure.pi_pi]
    exact Finset.prod_eq_one fun j _ => hmass j.val
  obtain ⟨y,hy,hyI⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show μR B ≠ 0 by rw [hB]; exact one_ne_zero)
    (ae_mono Measure.restrict_le_self hJ.prod_left_ae)
  have hprod : (∏ j : rest S T, f j.val (y j))=1 :=
    Finset.prod_eq_one fun j _ => hf j.val _ (hy j (mem_univ j))
  simpa only [hprod,mul_one] using hyI

private theorem jointBlockTensor_setIntegral
    {μ : Measure (Πʳ i, [X i, A i])} {S T : Finset ι} (hST : S ⊆ T)
    (hT : MeasurePreserving (block T) (μ.restrict (slice T))
        (Measure.pi fun i : T => ν i.val))
    (hTm : MeasurableSet (slice (A:=A) T))
    (F : ((i : S) → X i.val) → ℂ) (hFm : Measurable F)
    (f : (i : {i : ι // i ∉ S}) → X i.val → ℂ)
    (hfm : ∀ i, Measurable (f i))
    (hf : ∀ (i : {i : ι // i ∉ S}) (x : X i.val), x ∈ A i.val → f i x=1)
    (hI : Integrable (jointBlockTensor S F f) μ) :
    (∫ x in slice T, jointBlockTensor S F f x ∂μ) =
      (∫ y, F y ∂Measure.pi (fun i : S => ν i.val)) *
        ∏ j ∈ rest S T, ∫ z, f j z ∂ν j.val := by
  let μS := Measure.pi fun i : S => ν i.val
  let μR := Measure.pi fun j : rest S T => ν j.val.val
  let G (p : ((i : S) → X i.val) × ((j : rest S T) → X j.val.val)) :=
    F p.1 * ∏ j : rest S T, f j.val (p.2 j)
  have hpres := (splitBlock_preserving ν hST).comp hT
  have hJ : Integrable G (μS.prod μR) :=
    jointBlockTensor_integrable_split ν hST hT hTm F hFm f hfm hf hI
  have he : jointBlockTensor S F f =ᵐ[μ.restrict (slice T)]
      G ∘ (splitBlock hST ∘ block T) := by
    filter_upwards [ae_restrict_mem hTm] with x hx
    exact jointBlockTensor_slice hST F f hf x hx
  rw [integral_congr_ae he]
  change (∫ x, G ((splitBlock hST ∘ block T) x) ∂μ.restrict (slice T)) = _
  rw [← integral_map hpres.measurable.aemeasurable
    (hpres.map_eq.symm ▸ hJ.1),hpres.map_eq]
  change (∫ p, F p.1 * (∏ j : rest S T, f j.val (p.2 j)) ∂μS.prod μR) = _
  calc
    _ = (∫ y, F y ∂μS) *
        (∫ y, ∏ j : rest S T, f j.val (y j) ∂μR) :=
      integral_prod_mul F (fun (y : (j : rest S T) → X j.val.val) => ∏ j : rest S T, f j.val (y j))
    _ = (∫ y, F y ∂μS) * (∏ j : rest S T, ∫ z, f j.val z ∂ν j.val.val) :=
      congrArg ((∫ y, F y ∂μS) * ·)
        (integral_fintype_prod_eq_prod fun j : rest S T => f j.val)
    _ = _ := congrArg ((∫ y, F y ∂μS) * ·)
      ((rest S T).prod_attach fun j => ∫ z, f j z ∂ν j.val)

/-- Exact Euler integration with a joint finite block. Absolute global
integrability suffices: in particular it is unnecessary to assume a
separate absolute-convergence statement for an exceptional joint factor. -/
theorem Projective.integral_jointBlock [Countable ι]
    {μ : Measure (Πʳ i, [X i, A i])} (hμ : Projective μ ν)
    (S : Finset ι) (F : ((i : S) → X i.val) → ℂ) (hFm : Measurable F)
    (f : (i : {i : ι // i ∉ S}) → X i.val → ℂ)
    (hfm : ∀ i, Measurable (f i))
    (hf : ∀ (i : {i : ι // i ∉ S}) (x : X i.val), x ∈ A i.val → f i x=1)
    (hmass : ∀ (i : {i : ι // i ∉ S}), ν i.val (A i.val)=1)
    (hI : Integrable (jointBlockTensor S F f) μ)
    {L : ℂ} (hL : HasProd (fun i => ∫ z, f i z ∂ν i.val) L) :
    Integrable F (Measure.pi fun i : S => ν i.val) ∧
      (∫ x, jointBlockTensor S F f x ∂μ) =
        (∫ y, F y ∂Measure.pi (fun i : S => ν i.val)) * L := by
  refine ⟨integrable_jointBlockComponent ν hμ S F hFm f hfm hf hmass hI,?_⟩
  have hc : AECover μ atTop (RProd.slice (A:=A)) :=
    ⟨.of_forall fun x => eventually_outside x.2, hμ.slice⟩
  have he : ∀ᶠ T : Finset ι in atTop,
      (∫ x in RProd.slice T, jointBlockTensor S F f x ∂μ) =
        (∫ y, F y ∂Measure.pi (fun i : S => ν i.val)) *
          ∏ j ∈ rest S T, ∫ z, f j z ∂ν j.val := by
    filter_upwards [eventually_ge_atTop S, hμ.eventually] with T hST hT
    exact jointBlockTensor_setIntegral ν hST hT (hμ.slice T) F hFm f hfm hf hI
  have hP : Tendsto (fun T : Finset ι =>
      ∏ j ∈ rest S T, ∫ z, f j z ∂ν j.val) atTop (𝓝 L) :=
    hL.comp (tendsto_rest S)
  exact tendsto_nhds_unique (hc.integral_tendsto_of_countably_generated hI)
    ((tendsto_const_nhds.mul hP).congr' (he.mono fun _ h => h.symm))

end TruthMines.Core.NumberTheory.Arith.RProd
end
