module

public import TruthMines.Results.FiveBody.Change

/-!
# Continuation in either direction on an interval

A successful closed bootstrap on the segment from a fixed observation
time through any test time must improve strictly at that test time.
The result holds for relatively open and half-open visits too.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

private lemma advance {α : Type*} [TopologicalSpace α] [ConditionallyCompleteLinearOrder α]
    [OrderTopology α] [DenselyOrdered α] {a b : α} {g : α → ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (ha : g a ≤ 0)
    (hstep : ∀ t ∈ Icc a b, (∀ u ∈ Icc a t, g u ≤ 0) → g t < 0) :
    g b < 0 := by
  let s := {t | g t ≤ 0}
  have hc : IsClosed (s ∩ Icc a b) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le hg continuousOn_const
  apply hstep b (right_mem_Icc.mpr hab)
  suffices Icc a b ⊆ s from fun _ h => this h
  apply hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ha
  intro t ht h
  have ht' := Ico_subset_Icc_self ht
  have hn := Tendsto.eventually_lt_const (hstep t ht' (fun _ hu => h hu)) (hg t ht')
  exact (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ht))
    (hn.mono fun _ he => he.le)

lemma propagate {s : Set ℝ} (hs : s.OrdConnected) {t₀ : ℝ} (h₀ : t₀ ∈ s)
    {g : ℝ → ℝ} (hg : ContinuousOn g s) (hstart : g t₀ ≤ 0)
    (hstep : ∀ t ∈ s, (∀ u ∈ uIcc t₀ t, g u ≤ 0) → g t < 0) :
    ∀ t ∈ s, g t < 0 := by
  intro t ht
  rcases le_total t₀ t with h|h
  · have hsub := hs.out h₀ ht
    apply advance h (hg.mono hsub) hstart
    intro u hu hb
    exact hstep u (hsub hu) (by rwa [uIcc_of_le hu.1])
  · have hsub := hs.out ht h₀
    apply advance (α := ℝᵒᵈ) (a := OrderDual.toDual t₀) (b := OrderDual.toDual t)
      (g := fun u => g (OrderDual.ofDual u)) h _ hstart
    · intro u hu hb
      have hu' : OrderDual.ofDual u ∈ Icc t t₀ := ⟨hu.2,hu.1⟩
      apply hstep _ (hsub hu')
      rw [uIcc_of_ge hu'.2]
      exact fun z hz => hb (OrderDual.toDual z) ⟨hz.2,hz.1⟩
    · rw [Icc_toDual]
      exact hg.mono hsub

end TruthMines.FiveBody
