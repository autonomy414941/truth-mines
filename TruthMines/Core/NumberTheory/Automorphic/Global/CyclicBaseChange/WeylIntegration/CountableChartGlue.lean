/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.FiniteSheetIntegration
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Data.Nat.Pairing

@[expose] public section
noncomputable section

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Classical

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X]
variable [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Refine countably many measurable pieces of local open measure charts
to a single countable measurable covering for the finite-sheet formula. -/
theorem finiteSheet_of_localCharts (μ : Measure X) (ν : Measure Y)
    (D : Set X) (P V : ℕ→Set X) (f : X→Y) (g : ℕ→X→Y) (z : Y)
    (hP : ∀ i, V i⊆P i) (hV : ∀ i, MeasurableSet (V i)) (hcover : ⋃ i,V i=D)
    (hf : ∀ i, EqOn f (g i) (V i)) (hz : ∀ x∉D, f x=z)
    (hchart : ∀ i x, x∈P i → ∃ U : Set X, IsOpen U ∧ x∈U ∧
      InjOn (g i) U ∧ ContinuousOn (g i) U ∧
      ∀ S : Set X, MeasurableSet S → S⊆U →
        MeasurableSet (g i '' S) ∧ (μ.restrict S).map (g i)=ν.restrict (g i '' S))
    (N : ℕ) (hN : ∀ y∈f '' D, Nonempty ({x : X // x∈D ∧ f x=y} ≃ Fin N)) :
    Measurable f ∧ (μ.restrict D).map f = (N:ℝ≥0∞) • ν.restrict (f '' D) := by
  have hc (i : ℕ) : ∃ U : ℕ→Set X, P i ⊆ ⋃ j,U j ∧
      ∀ j, IsOpen (U j) ∧ InjOn (g i) (U j) ∧ ContinuousOn (g i) (U j) ∧
        ∀ S : Set X, MeasurableSet S → S⊆U j →
          MeasurableSet (g i '' S) ∧ (μ.restrict S).map (g i)=ν.restrict (g i '' S) := by
    let T := {U : Set X // IsOpen U ∧ InjOn (g i) U ∧ ContinuousOn (g i) U ∧
      ∀ S : Set X, MeasurableSet S → S⊆U →
        MeasurableSet (g i '' S) ∧ (μ.restrict S).map (g i)=ν.restrict (g i '' S)}
    let : Nonempty T := ⟨⟨∅,isOpen_empty,injOn_empty _,continuousOn_empty _,by
      intro S _ h
      have hS : S=∅ := subset_empty_iff.mp h
      subst S; simp⟩⟩
    have hU : P i ⊆ ⋃ t : T,t.val := by
      intro x hx
      obtain ⟨U,ho,hm,hi,hcont,hl⟩ := hchart i x hx
      exact mem_iUnion.mpr ⟨⟨U,ho,hi,hcont,hl⟩,hm⟩
    obtain ⟨k,hk⟩ := (HereditarilyLindelofSpace.isLindelof (P i)).indexed_countable_subcover
      (fun t : T=>t.val) (fun t=>t.prop.1) hU
    exact ⟨fun j=>(k j).val,hk,fun j=>(k j).prop⟩
  choose U hU hchart' using hc
  let W (j : ℕ) := U (Nat.unpair j).1 (Nat.unpair j).2 ∩ V (Nat.unpair j).1
  have hW (j : ℕ) : MeasurableSet (W j) := ((hchart' _ _).1.measurableSet).inter (hV _)
  have hWD : ⋃ j,W j=D := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      rw [← hcover]
      exact mem_iUnion.mpr ⟨(Nat.unpair j).1,hj.2⟩
    · intro hx
      rw [← hcover] at hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hU i (hP i hi))
      apply mem_iUnion.mpr
      refine ⟨Nat.pair i j,?_⟩
      simpa only [W,Nat.unpair_pair,mem_inter_iff] using And.intro hj hi
  have hcont (j : ℕ) : ContinuousOn f (W j) :=
    ((hchart' _ _).2.2.1.mono inter_subset_left).congr (fun x hx => hf _ hx.2)
  have hmeas : Measurable f := by
    intro S hS
    let F (j : ℕ) := (W j).piecewise f (fun _=>z)
    have hF (j : ℕ) : Measurable (F j) :=
      (hcont j).measurable_piecewise continuous_const.continuousOn (hW j)
    have he : f ⁻¹' S = (⋃ j,W j ∩ F j ⁻¹' S) ∪ (Dᶜ ∩ (fun _=>z) ⁻¹' S) := by
      ext x
      by_cases hx : x∈D
      · rw [← hWD] at hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        constructor
        · intro h
          exact Or.inl (mem_iUnion.mpr ⟨j,hj,by simpa only [F,mem_preimage,piecewise_eq_of_mem _ _ _ hj] using h⟩)
        · rintro (h|h)
          · obtain ⟨k,hk₁,hk₂⟩ := mem_iUnion.mp h
            simpa only [F,mem_preimage,piecewise_eq_of_mem _ _ _ hk₁] using hk₂
          · exact False.elim (h.1 (hWD ▸ mem_iUnion.mpr ⟨j,hj⟩))
      · have hn (j : ℕ) : x∉W j := fun he => hx (hWD ▸ mem_iUnion.mpr ⟨j,he⟩)
        simp [hn,hx,hz x hx]
    rw [he]
    exact (MeasurableSet.iUnion fun j=>(hW j).inter (hF j hS)).union
      ((hWD ▸ MeasurableSet.iUnion hW).compl.inter (measurable_const hS))
  refine ⟨hmeas,finiteSheet_pushforward f μ ν hmeas D W hW hWD ?_ ?_ N hN⟩
  · intro j x hx y hy he
    apply (hchart' _ _).2.1 hx.1 hy.1
    exact (hf _ hx.2).symm.trans (he.trans (hf _ hy.2))
  · intro j S hS hsub
    let i := (Nat.unpair j).1
    have he : EqOn f (g i) S := fun x hx=>hf i (hsub hx).2
    have him : f '' S=g i '' S := he.image_eq
    have hmap : (μ.restrict S).map f=(μ.restrict S).map (g i) :=
      Measure.map_congr ((ae_restrict_mem hS).mono he)
    obtain ⟨hm,heq⟩ := (hchart' _ _).2.2.2 S hS (hsub.trans inter_subset_left)
    rw [him,hmap]
    exact ⟨hm,heq⟩

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
