module

public import TruthMines.Results.MetricVoting.ThreeTypes.Tests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four bias ranges for three ballots

The witness f may be any lower bound for all biases in the suffix.
D need only bound the largest drop on each ballot. This formulation
allows a direct restriction to undominated candidates.
-/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset
open scoped Classical

variable {C : Type} {P : I → C → ℕ} {a D : Vec} {x : C → ℝ} {f : I → C → ℝ}
  {L A B H : ℝ} {v w d : I}

structure Bias (P : I → C → ℕ) (x : C → ℝ) (D : Vec) (f : I → C → ℝ) : Prop where
  nn : ∀ i, 0 ≤ x i
  zero : ∃ i, x i = 0
  dn : ∀ v, 0 ≤ D v
  drop : ∀ v i j, P v i ≤ P v j → x i - x j ≤ D v
  suffix : ∀ v i j, P v i ≤ P v j → f v i ≤ x j

def Good [Fintype C] (P : I → C → ℕ) (a : Vec) (L : ℝ) (p : Lottery C) : Prop :=
  ∀ x D f, Bias P x D f →
    expect p (fun j => ∑ v, a v * f v j) ≤ L*(∑ v, a v * D v)

private theorem stages {u : ℝ} {p q r s : Prop} (ha : 0 ≤ A) (hab : A ≤ B) (hb : B ≤ H)
    (hu : u ≤ H) (h₀ : 0 < u → p) (h₁ : A < u → q)
    (h₂ : B < u → r) (h₃ : A+B < u → s) :
    u ≤ A * mark p + (B-A) * mark q + min A (H-B) * mark r +
      (H-B-min A (H-B)) * mark s := by
  let δ := min A (H-B)
  have dn : 0 ≤ δ := le_min ha (sub_nonneg.mpr hb)
  have dn' : 0 ≤ H-B-δ := sub_nonneg.mpr (min_le_right _ _)
  have nn₀ := mul_nonneg ha (mark_nonneg p)
  have nn₁ := mul_nonneg (sub_nonneg.mpr hab) (mark_nonneg q)
  have nn₂ := mul_nonneg dn (mark_nonneg r)
  have nn₃ := mul_nonneg dn' (mark_nonneg s)
  change u ≤ A*mark p + (B-A)*mark q + δ*mark r + (H-B-δ)*mark s
  rcases le_or_gt u 0 with h|h
  · linarith only [h,nn₀,nn₁,nn₂,nn₃]
  rw [show mark p = 1 by simp [mark,h₀ h]]
  rcases le_or_gt u A with h'|h'
  · linarith only [h',nn₁,nn₂,nn₃]
  rw [show mark q = 1 by simp [mark,h₁ h']]
  rcases le_or_gt u B with he|he
  · linarith only [he,nn₂,nn₃]
  rw [show mark r = 1 by simp [mark,h₂ he]]
  rcases le_or_gt u (A+B) with hf|hf
  · have hδ : u-B ≤ δ := le_min (by linarith only [hf]) (by linarith only [hu])
    linarith only [hδ,nn₃]
  rw [show mark s = 1 by simp [mark,h₃ hf]]
  linarith only [hu]

namespace Ballots

variable (E : Ballots C) {i : C}

/-- At any of the four cutoffs a high suffix must follow the corresponding set. -/
theorem pointwise (tr : Three v w d) (bias : Bias E.P x D f) (zero : x i = 0)
    (ha : 0 ≤ A) (hab : A ≤ B) (hb : B ≤ H) (hi : ∀ j, x j ≤ H)
    (hv : ∀ j k, E.P v j ≤ E.P v k → x j - x k ≤ A)
    (hw : ∀ j k, E.P w j ≤ E.P w k → x j - x k ≤ B) (r : I) (j : C) :
    f r j ≤ A * mark (E.P r i < E.P r j) + (B-A) * mark (E.P r (E.X v) < E.P r j) +
      min A (H-B) * mark (E.reaches r d i j) +
      (H-B-min A (H-B)) * mark (r ≠ d ∧ outPair (E.slot j) d) := by
  have sj := bias.suffix r j j le_rfl
  have before (k : C) (h : x k < f r j) : E.P r k < E.P r j :=
    lt_of_not_ge fun hn => h.not_ge (bias.suffix r j k hn)
  have x₁ : x (E.X v) ≤ A := by simpa [zero] using hv _ i (E.top v i)
  have x₂ : x (E.X w) ≤ B := by simpa [zero] using hw _ i (E.top w i)
  have low (t : I) (ht : t ≠ d) (k : C) (hk : E.P t k ≤ E.P t i) : x k ≤ B := by
    rcases tr.cases t with rfl|rfl|rfl
    · exact le_trans (by simpa [zero] using hv k i hk) hab
    · simpa [zero] using hw k i hk
    exact False.elim (ht rfl)
  have reach (h : B < f r j) : E.reaches r d i j := by
    have vi : E.P v i < E.P v j := lt_of_not_ge fun hn => h.not_ge
      (sj.trans (low v tr.ik j hn))
    have wi : E.P w i < E.P w j := lt_of_not_ge fun hn => h.not_ge
      (sj.trans (low w tr.jk j hn))
    refine ⟨?_,fun t ht k hk => before k ((low t ht k hk).trans_lt h)⟩
    intro he
    have di : E.P d i < E.P d j := he ▸ before i (zero.trans_lt ((ha.trans hab).trans_lt h))
    obtain ⟨t,ht⟩ := E.split j i (fun h => vi.ne (congrArg (E.P v) h.symm))
    rcases tr.cases t with rfl|rfl|rfl
    · exact vi.not_gt ht
    · exact wi.not_gt ht
    exact di.not_gt ht
  apply stages ha hab hb (sj.trans (hi j)) (fun h => before i (zero.trans_lt h))
    (fun h => before _ (x₁.trans_lt h)) reach
  intro h
  refine ⟨(reach (lt_of_le_of_lt (le_add_of_nonneg_left ha) h)).1,fun t ht =>
    ⟨ht,fun k hk => ?_⟩⟩
  simp only [slot,decide_eq_true_eq]
  by_contra! h'
  rcases tr.cases t with rfl|rfl|rfl
  · have e := hv j (E.X k) h'
    rcases tr.cases k with rfl|rfl|rfl
    · linarith only [sj,h,x₁,e,hab]
    · linarith only [sj,h,x₂,e]
    exact hk rfl
  · have e := hw j (E.X k) h'
    rcases tr.cases k with rfl|rfl|rfl
    · linarith only [sj,h,x₁,e]
    · have he := congrArg x (E.inj _ (le_antisymm h' (E.top _ _)))
      linarith only [sj,h,x₂,he,ha]
    exact hk rfl
  exact ht rfl

end Ballots

end TruthMines.MetricVoting.ThreeTypes
