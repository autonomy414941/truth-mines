module

public import TruthMines.Core.Automata.Compression
public import TruthMines.Core.Automata.MassBalance.Slow
import Mathlib.Tactic.Push

/-!
# Reset-threshold bound from excluding slow sets

Large sets are compressed at cost controlled by the absence of a
quadratic charge per lost state. Small sets use ordinary pair mergers.
The payment argument is independent of the mechanism excluding slow sets.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Core.Automata.MassBalance

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] {A : Automaton Q α}
    {k : ℕ}

/-- Pay for each loss in a large set out of the first term. Below
the density cutoff use the second term for ordinary pair mergers. -/
private lemma pay (hs : A.IsSynchronizing)
    (h : ∀ S : Finset Q, Fintype.card Q ≤ k*#S → ¬ Slow A k S) (S : Finset Q) :
    ∃ w, k*w.length ≤ (#S + min (k*#S) (Fintype.card Q))*Fintype.card Q^2 ∧
      #(A.image S w) ≤ 1 := by
  by_cases hm : 2 ≤ #S
  · have step : ∃ (u : List α) (c : ℕ), k*u.length ≤ c*Fintype.card Q^2 ∧
        #(A.image S u) < #S ∧
        c + (#(A.image S u) + min (k*#(A.image S u)) (Fintype.card Q)) ≤
          #S + min (k*#S) (Fintype.card Q) := by
      rcases le_total (Fintype.card Q) (k*#S) with hle|hle
      · have hh := h S hle
        unfold Slow at hh
        push Not at hh
        obtain ⟨u,hu⟩ := hh
        have hl : #(A.image S u) < #S := by
          by_contra! he
          rw [Nat.sub_eq_zero_of_le he,mul_zero] at hu
          omega
        exact ⟨u,#S - #(A.image S u),hu.le.trans (mul_comm ..).le,hl,by omega⟩
      obtain ⟨u,hu,hz⟩ := A.exists_compression_le_sq hs hm
      refine ⟨u,k,Nat.mul_le_mul_left _ hu,hz,?_⟩
      have hh := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hz)
      rw [Nat.mul_succ] at hh
      omega
    obtain ⟨u,c,hu,hz,hc⟩ := step
    obtain ⟨v,hv,hv'⟩ := pay hs h (A.image S u)
    refine ⟨u++v,?_,by rwa [Automaton.image_append]⟩
    rw [List.length_append,mul_add]
    refine (Nat.add_le_add hu hv).trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ hc
  exact ⟨[],by simp,by simpa using Nat.le_of_lt_succ (lt_of_not_ge hm)⟩
termination_by #S

lemma bound_of_no_slow (hs : A.IsSynchronizing)
    (h : ∀ S : Finset Q, Fintype.card Q ≤ k*#S → ¬ Slow A k S) :
    k*A.resetThreshold ≤ 2*Fintype.card Q^3 := by
  obtain ⟨w,hw,hz⟩ := pay hs h univ
  rw [card_univ] at hw
  refine (Nat.mul_le_mul_left k (A.resetThreshold_le_of_card_image_le_one hz)).trans
    (hw.trans ?_)
  refine (Nat.mul_le_mul_right _ (Nat.add_le_add_left (min_le_right ..) _)).trans ?_
  exact le_of_eq (by ring)

end TruthMines.Core.Automata.MassBalance
