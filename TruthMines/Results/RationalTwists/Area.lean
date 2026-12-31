module

public import TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
public import Mathlib.Algebra.BigOperators.Field

/-!
# Limits after division by area

At each stage it suffices to approximate the count up to a prescribed
multiple of X², eventually in X. No compatibility of the approximating
constants across stages is needed.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace RationalTwists

def HasDensity (N : ℝ → ℝ) :=
  ∃ c : ℝ, Tendsto (fun X => N X / X^2) atTop (𝓝 c)

variable {N M : ℝ → ℝ}

theorem HasDensity.approx (h : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ → ℝ, HasDensity M ∧
    ∀ᶠ X : ℝ in atTop, |N X-M X| ≤ ε*X^2) : HasDensity N := by
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨M,⟨c,hc⟩,hm⟩ := h (ε/5) (by positivity)
  refine ⟨Set.Icc (c-2*ε/5) (c+2*ε/5),?_,?_⟩
  · rw [Filter.mem_map]
    change ∀ᶠ X : ℝ in atTop, N X / X^2 ∈ Set.Icc (c-2*ε/5) (c+2*ε/5)
    filter_upwards [eventually_gt_atTop (0:ℝ),hm,Metric.tendsto_nhds.mp hc (ε/5)
      (by positivity)] with X hx h₁ h₂
    have hh : |N X / X^2-M X / X^2| ≤ ε/5 := by
      rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < X^2),div_le_iff₀ (by positivity)]
      exact h₁
    rw [Real.dist_eq,abs_lt] at h₂
    rw [abs_le] at hh
    exact ⟨by linarith, by linarith⟩
  intro x hx y hy
  rw [Real.dist_eq,abs_lt]
  rw [Set.mem_Icc] at hx hy
  constructor <;> linarith

lemma HasDensity.sum {α : Type} (s : Finset α) {P : α → ℝ → ℝ}
    (h : ∀ i ∈ s, HasDensity (P i)) : HasDensity (fun X => ∑ i ∈ s, P i X) := by
  unfold HasDensity at *
  choose! c hc using h
  refine ⟨∑ i ∈ s, c i,?_⟩
  simp_rw [Finset.sum_div]
  exact tendsto_finsetSum s hc

lemma HasDensity.congr (h : HasDensity M) (he : ∀ᶠ X in atTop, M X = N X) : HasDensity N := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc.congr' (he.mono (fun _ hx => congrArg (· / _) hx))⟩

lemma compare_count {α : Type} {s t : Finset α} {P : α → Prop} {A : ℝ}
    (h : Bound P A) (hs : ∀ i ∈ s, i ∉ t → P i) : (#s : ℝ) ≤ #t + A := by
  have hh := h (s \ t) (fun i hi => hs i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
  have hc : #s ≤ #t + #(s \ t) := by
    refine le_trans (card_le_card (t := t ∪ s \ t) ?_) (card_union_le ..)
    exact fun i hi => mem_union.mpr (or_iff_not_imp_left.mpr (fun he => mem_sdiff.mpr ⟨hi,he⟩))
  exact le_trans (by exact_mod_cast hc : (#s : ℝ) ≤ #t + #(s \ t)) (by linarith)

end RationalTwists
