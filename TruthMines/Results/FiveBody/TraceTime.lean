module

public import TruthMines.Results.FiveBody.TraceBootstrap
public import TruthMines.Results.FiveBody.Traversal

/-!
# First exterior encounter or return to the initial data
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace System

def clearance (X : System) (m : Masses) (D δ t : ℝ) :=
  min (‖X.out.q t‖ - δ)
    (min (min (‖X.left.q t - (X.binary m).q t‖ - D) (‖X.left.q t - X.third.q t‖ - D))
      (min (‖X.right.q t - (X.binary m).q t‖ - D) (‖X.right.q t - X.third.q t‖ - D)))

variable {X : System} {m : Masses} {D δ T t : ℝ}

lemma clearance_nonneg : 0 ≤ X.clearance m D δ t ↔ X.Apart m D δ t := by
  simp [clearance,Apart]

lemma continuous_clearance (hn : ∀ t ∈ Icc 0 T, X.Newton m t) :
    ContinuousOn (X.clearance m D δ) (Icc 0 T) := by
  have hc : ContinuousOn X.out.q (Icc 0 T) :=
    fun t h => (hn t h).exterior.continuous.continuousWithinAt
  have hb : ContinuousOn (X.binary m).q (Icc 0 T) :=
    fun t h => (hn t h).binary.continuous.continuousWithinAt
  have hu : ContinuousOn X.third.q (Icc 0 T) :=
    fun t h => (hn t h).q₃.continuous.continuousWithinAt
  have hl : ContinuousOn X.left.q (Icc 0 T) :=
    fun t h => (hn t h).q₄.continuous.continuousWithinAt
  have hr : ContinuousOn X.right.q (Icc 0 T) :=
    fun t h => (hn t h).q₅.continuous.continuousWithinAt
  exact (hc.norm.sub continuousOn_const).inf
    ((((hl.sub hb).norm.sub continuousOn_const).inf
       ((hl.sub hu).norm.sub continuousOn_const)).inf
      (((hr.sub hb).norm.sub continuousOn_const).inf
       ((hr.sub hu).norm.sub continuousOn_const)))

lemma trace_time (hT : 0 ≤ T) (hn : ∀ t ∈ Icc 0 T, X.Newton m t)
    (ha : X.Apart m D δ 0) :
    ∃ τ ∈ Icc 0 T, (∀ t ∈ Icc 0 τ, X.Apart m D δ t) ∧
      (τ = T ∨ ‖X.out.q τ‖ ≤ δ ∨ ∃ Z ∈ ({X.left,X.right} : Set Motion),
        ‖Z.q τ - (X.binary m).q τ‖ ≤ D ∨ ‖Z.q τ - X.third.q τ‖ ≤ D) := by
  by_cases h : ∀ t ∈ Icc 0 T, X.Apart m D δ t
  · exact ⟨T,right_mem_Icc.mpr hT,h,Or.inl rfl⟩
  push Not at h
  obtain ⟨t,ht,ht'⟩ := h
  rw [← clearance_nonneg] at ht'
  obtain ⟨τ,hτ,he,hb⟩ := first_descent ht.1
    ((continuous_clearance hn).mono (Icc_subset_Icc_right ht.2))
    (clearance_nonneg.mpr ha) (le_of_not_ge ht')
  refine ⟨τ,⟨hτ.1,hτ.2.trans ht.2⟩,fun s hs => clearance_nonneg.mp (hb s hs),Or.inr ?_⟩
  have hl := he.le
  simp only [clearance,min_le_iff,sub_nonpos] at hl
  rcases hl with hq|hl|hr
  · exact Or.inl hq
  · exact Or.inr ⟨X.left,by simp,hl⟩
  · exact Or.inr ⟨X.right,by simp,hr⟩

end System
end TruthMines.FiveBody
