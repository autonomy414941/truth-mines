/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.MeasureTheory.DiscreteQuotient.Nested

/-! # Exact-domain discrete quotient integration, including Bochner integrals. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Function _root_.MeasureTheory Topology
open scoped ENNReal
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil
namespace TruthMines.Core.MeasureTheory.DiscreteQuotient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
/-- Transport the chosen exact domain across equality of discrete subgroups.
The discreteness proofs are propositions, so the choice is unchanged. -/
theorem exactDomain_congr {H J : Subgroup G} [DiscreteTopology H]
    [DiscreteTopology J] (h : H=J) : exactDomain H=exactDomain J := by
  subst J
  rfl

variable {B : Type*} [Group B] [Countable B]
variable (i : B→*G) (hi : Function.Injective i)
variable [DiscreteTopology i.range] [Countable i.range]
variable (J : Subgroup B)
variable [DiscreteTopology (J.map i)] [Countable (J.map i)]
variable (μ : Measure G) [μ.IsHaarMeasure]
local notation "D₀" => exactDomain i.range
local notation "D₁" => exactDomain (J.map i)
local notation "Q" => B ⧸ J
local notation "X" => G ⧸ J.map i

include hi in
omit [Countable B] [Countable (J.map i)] in
/-- The adopted nested quotient identity, in exact-domain coordinates.
No special compatibility of the two domains is needed. -/
theorem lintegral_nested_exactDomain (f : G→ℝ≥0∞) (hf : Measurable f)
    (hInv : ∀ (j : J.map i) g,f (j.val*g)=f g) :
    (∫⁻ g in D₁,f g ∂μ)=∫⁻ g in D₀,∑' q : Q,f (i q.out⁻¹*g) ∂μ := by
  have h := lintegral_nested_quotient i J μ f hf hInv
  let F := (exactDomain (J.map i)).indicator f
  have hF : Measurable F := hf.indicator (measurableSet_exactDomain (J.map i))
  rw [leftQuotientMeasure,lintegral_map (measurable_descend _ hf hInv) (measurable_inverseCoset _),
    leftQuotientMeasure,lintegral_map (measurable_leftAverage (H:=i.range) Measure.count hF)
      (measurable_inverseCoset _)] at h
  simp_rw [descend_inverseCoset] at h
  dsimp only [F] at h
  simpa only [nested_leftAverage_projection i hi J f hf hInv] using h

include hi in
omit [Countable (J.map i)] in
/-- Exact Bochner integration in nested rational domains, with the
relative quotient counted using its genuine representatives. -/
theorem integral_nested_exactDomain (f : G→ℂ) (hf : Measurable f)
    (hInv : ∀ (j : J.map i) g,f (j.val*g)=f g)
    (hInt : Integrable f (μ.restrict D₁)) :
    (∫ g in D₁,f g ∂μ)=∫ g in D₀,∑' q : Q,f (i q.out⁻¹*g) ∂μ := by
  let : Countable Q := QuotientGroup.mk_surjective.countable
  let : MeasurableSpace Q := ⊤
  let : MeasurableSingletonClass Q := ⟨fun _=>by trivial⟩
  let a (p : G×Q) : X := inverseCoset (J.map i) (i p.2.out⁻¹*p.1)
  have ha : Measurable a := by
    intro s hs
    have he : a ⁻¹' s = ⋃ q : Q,
        ((fun g : G=>inverseCoset (J.map i) (i q.out⁻¹*g)) ⁻¹' s) ×ˢ {q} := by
      ext p
      rcases p with ⟨g,q⟩
      simp [a]
    rw [he]
    exact MeasurableSet.iUnion fun q=>((measurable_inverseCoset _).comp
      (measurable_const_mul _) hs).prod (measurableSet_singleton q)
  let ν := (μ.restrict D₀).prod (Measure.count : Measure Q)
  have hmap : ν.map a=(μ.restrict D₁).map (inverseCoset (J.map i)) := by
    apply Measure.ext
    intro s hs
    let F := s.indicator (fun _ : X=>(1:ℝ≥0∞))
    have hF : Measurable F := measurable_const.indicator hs
    let k := F ∘ inverseCoset (J.map i)
    have hk : Measurable k := hF.comp (measurable_inverseCoset _)
    have hkInv (j : J.map i) g : k (j.val*g)=k g := by
      dsimp [k]
      rw [inverseCoset_subgroup_mul]
    have h := lintegral_nested_exactDomain i hi J μ k hk hkInv
    have h1 : (∫⁻ g in D₁,k g ∂μ)=((μ.restrict D₁).map (inverseCoset (J.map i))) s := by
      calc
        _ = ∫⁻ q,F q ∂(μ.restrict D₁).map (inverseCoset (J.map i)) :=
          (lintegral_map hF (measurable_inverseCoset (J.map i))).symm
        _ = _ := lintegral_indicator_one hs
    have h2 : (∫⁻ g in D₀,∑' q : Q,k (i q.out⁻¹*g) ∂μ)= (ν.map a) s := by
      calc
        _ = ∫⁻ p,F (a p) ∂ν := by
          symm
          calc
            _ = ∫⁻ g in D₀,∫⁻ q : Q,F (a (g,q)) ∂Measure.count ∂μ :=
              lintegral_prod (fun p=>F (a p)) ((hF.comp ha).aemeasurable)
            _ = _ := by
              simp_rw [lintegral_count]
              rfl
        _ = ∫⁻ q,F q ∂ν.map a := (lintegral_map hF ha).symm
        _ = _ := lintegral_indicator_one hs
    exact h2.symm.trans (h.symm.trans h1)
  let F := descend (J.map i) f hInv
  have hF : Measurable F := measurable_descend _ hf hInv
  have hqeq (g : G) : F (inverseCoset (J.map i) g)=f g := descend_inverseCoset _ _ _ _
  have hE (p : G×Q) : F (a p)=f (i p.2.out⁻¹*p.1) := hqeq _
  have hIF : Integrable F ((μ.restrict D₁).map (inverseCoset (J.map i))) :=
    (integrable_map_measure hF.aestronglyMeasurable (measurable_inverseCoset _).aemeasurable).mpr
      (by simpa [Function.comp_def,hqeq] using hInt)
  have hI : Integrable (fun p : G×Q=>f (i p.2.out⁻¹*p.1)) ν := by
    rw [←hmap] at hIF
    simpa [Function.comp_def,hE] using
      (integrable_map_measure hF.aestronglyMeasurable ha.aemeasurable).mp hIF
  calc
    _ = ∫ z,F z ∂((μ.restrict D₁).map (inverseCoset (J.map i))) := by
      simpa [hqeq] using (integral_map (measurable_inverseCoset _).aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ z,F z ∂ν.map a := by rw [hmap]
    _ = ∫ p : G×Q,f (i p.2.out⁻¹*p.1) ∂ν := by
      simpa [hE] using integral_map ha.aemeasurable hF.aestronglyMeasurable
    _ = ∫ g in D₀,∫ q : Q,f (i q.out⁻¹*g) ∂Measure.count ∂μ := integral_prod _ hI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hI.prod_right_ae] with g hg
      rw [integral_countable hg]
      simp [Measure.real]

end TruthMines.Core.MeasureTheory.DiscreteQuotient
end
