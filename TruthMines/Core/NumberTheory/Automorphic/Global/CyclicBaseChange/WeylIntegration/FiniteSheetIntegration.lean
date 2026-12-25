/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Map

/-!
# Countable local measure charts of finite constant multiplicity

Disjointifying a countable covering of injective charts and counting
the sheets gives the global pushforward formula. This applies to the
actual regular twisted conjugation map.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Classical Function

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (f : X→Y) (μ : Measure X) (ν : Measure Y)

/-- A countable partition into actual measure-preserving injective charts
with exactly N preimages on the image yields N times the image restriction. -/
theorem finiteSheet_pushforward (hf : Measurable f) (S₀ : Set X) (U : ℕ→Set X)
    (hU : ∀ i, MeasurableSet (U i)) (hcover : ⋃ i, U i=S₀)
    (hinj : ∀ i, Set.InjOn f (U i))
    (hlocal : ∀ i (S : Set X), MeasurableSet S → S⊆U i →
      MeasurableSet (f '' S) ∧ (μ.restrict S).map f=ν.restrict (f '' S))
    (N : ℕ) (hN : ∀ y∈f '' S₀, Nonempty ({x : X // x∈S₀ ∧ f x=y} ≃ Fin N)) :
    (μ.restrict S₀).map f = (N:ℝ≥0∞) • ν.restrict (f '' S₀) := by
  let V := disjointed U
  let A : ℕ→Set Y := fun i => f '' V i
  have hV : ∀ i, MeasurableSet (V i) := MeasurableSet.disjointed hU
  have hVU : ∀ i, V i⊆U i := disjointed_le U
  have hdis : Pairwise (Disjoint on V) := disjoint_disjointed U
  have hVcover : ⋃ i, V i=S₀ := by rw [show V=disjointed U from rfl,iUnion_disjointed,hcover]
  have hA (i) : MeasurableSet (A i) ∧ (μ.restrict (V i)).map f=ν.restrict (A i) :=
    hlocal i (V i) (hV i) (hVU i)
  have hRange : f '' S₀ = ⋃ i, A i := by
    rw [← hVcover,Set.image_iUnion]
  have hVsub (i) : V i⊆S₀ := by rw [← hVcover]; exact subset_iUnion V i
  have hRangeM : MeasurableSet (f '' S₀) := hRange ▸ MeasurableSet.iUnion (fun i => (hA i).1)
  have hsheet (y : Y) : (∑' i, (A i).indicator (fun _ => (1:ℝ≥0∞)) y) =
      (f '' S₀).indicator (fun _=>(N:ℝ≥0∞)) y := by
    by_cases hy : y∈f '' S₀
    · obtain ⟨e⟩ := hN y hy
      let T : Set ℕ := {i | y∈A i}
      have hchoose (i : T) : ∃ x∈V i.val, f x=y := i.prop
      let g (i : T) : {x : X // x∈S₀ ∧ f x=y} := ⟨(hchoose i).choose,hVsub _ (hchoose i).choose_spec.1,(hchoose i).choose_spec.2⟩
      have hgi (i : T) : (g i).val∈V i.val := (hchoose i).choose_spec.1
      have hg : Function.Bijective g := by
        constructor
        · intro i j he
          apply Subtype.ext
          by_contra hn
          exact (Set.disjoint_left.mp (hdis hn)) (hgi i) (he ▸ hgi j)
        · intro x
          have hx : x.val∈⋃ i,V i := by rw [hVcover]; exact x.prop.1
          obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
          let j : T := ⟨i,⟨x.val,hi,x.prop.2⟩⟩
          refine ⟨j,Subtype.ext ((hinj i) (hVU i (hgi j)) (hVU i hi) ?_)⟩
          exact (g j).prop.2.trans x.prop.2.symm
      let eT := (Equiv.ofBijective g hg).trans e
      let : Fintype T := Fintype.ofEquiv (Fin N) eT.symm
      have hcard : Fintype.card T=N := (Fintype.card_congr eT).trans (Fintype.card_fin N)
      have he : (fun i => (A i).indicator (fun _=>(1:ℝ≥0∞)) y) =
          T.indicator (fun _ => (1:ℝ≥0∞)) := by
        funext i
        by_cases hi : i∈T
        · rw [Set.indicator_of_mem (show y∈A i from hi),Set.indicator_of_mem hi]
        · rw [Set.indicator_of_notMem (show y∉A i from hi),Set.indicator_of_notMem hi]
      rw [he,← tsum_subtype,tsum_fintype,Finset.sum_const,Finset.card_univ,hcard,
        nsmul_one,Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hzero (i : ℕ) : y∉A i := fun hi => hy (hRange ▸ Set.mem_iUnion.mpr ⟨i,hi⟩)
      simp [Set.indicator_of_notMem (hzero _)]
  have hμ : μ.restrict S₀=Measure.sum (fun i=>μ.restrict (V i)) := by
    rw [← Measure.restrict_iUnion hdis hV,hVcover]
  apply Measure.ext
  intro S hS
  have hsum : ∑' i, ν.restrict (A i) S =
      ∫⁻ y, ∑' i, (A i).indicator (fun _=>(1:ℝ≥0∞)) y * S.indicator (fun _=>1) y ∂ν := by
    have hmeas (i : ℕ) : AEMeasurable (fun y => (A i).indicator (fun _=>(1:ℝ≥0∞)) y *
        S.indicator (fun _=>1) y) ν :=
      ((measurable_const.indicator (hA i).1).mul (measurable_const.indicator hS)).aemeasurable
    rw [lintegral_tsum hmeas]
    congr 1
    funext i
    rw [Measure.restrict_apply hS,← lintegral_indicator_one (hS.inter (hA i).1)]
    apply lintegral_congr
    intro y
    by_cases h₁ : y∈A i <;> by_cases h₂ : y∈S <;> simp [h₁,h₂]
  calc
    _ = (μ.restrict S₀) (f ⁻¹' S) := Measure.map_apply hf hS
    _ = ∑' i, μ.restrict (V i) (f ⁻¹' S) := (congrArg (fun m : Measure X => m (f ⁻¹' S)) hμ).trans (Measure.sum_apply _ (hf hS))
    _ = ∑' i, ν.restrict (A i) S := by
      congr 1; funext i
      rw [← Measure.map_apply hf hS,(hA i).2]
    _ = _ := hsum
    _ = ∫⁻ y, (f '' S₀).indicator (fun _=>(N:ℝ≥0∞)) y * S.indicator (fun _=>1) y ∂ν := by
      apply lintegral_congr
      intro y
      rw [ENNReal.tsum_mul_right,hsheet]
    _ = _ := by
      rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hS,
        ← lintegral_indicator_const (hS.inter hRangeM) (N:ℝ≥0∞)]
      apply lintegral_congr
      intro y
      by_cases h₁ : y∈f '' S₀ <;> by_cases h₂ : y∈S <;> simp [h₁,h₂]

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
