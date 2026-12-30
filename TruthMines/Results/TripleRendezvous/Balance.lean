module

public import TruthMines.Core.Automata.ReachablePairs.NoTripleBound
public import TruthMines.Core.Automata.SubsetReset.HallPlateau
public import TruthMines.Core.Automata.ReachablePairs.Scales

/-!
# Balancing the two corank estimates

Write `d` for the maximum corank at a short time scale. Up to errors, the
two estimates give `4 T + 4 d² ≤ n²` and `2 T ≤ d²`. It is important that
they use the same time scale. We first choose a scale on which the corank
changes very little even after the time available is tripled.
-/

@[expose] public section

open TruthMines.Core.Automata TruthMines.Core.Automata.ReachablePairs
open Finset

open TruthMines.Core.Automata.SubsetReset TruthMines.Core.Automata.SubsetReset.Hall

namespace TruthMines.Results.TripleRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] {A : Automaton Q α}

private lemma balance (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    (hn : 3 ≤ Fintype.card Q) {T L P b h r : ℕ} (hT : NoTriple A T)
    (hL : 2*P + Fintype.card Q ≤ L)
    (hslow : A.maxCorankAtLength (2*L + Fintype.card Q + 2*P) ≤
      A.maxCorankAtLength L + r)
    (hb : 0 < b) (herr : 4*b^2*r ≤ Fintype.card Q) (hsmall : 10*r < h)
    (hsep : 4*Fintype.card Q^2 ≤ b*h^2)
    (hP : b^b * Fintype.card Q < P) :
    12*T ≤ Fintype.card Q^2 + 4*(12*r + 4*h + b^b*(6*r))*Fintype.card Q + 48*L := by
  let t := T - (2*L + Fintype.card Q + 3*P)
  by_cases ht : 2*L + Fintype.card Q + 3*P ≤ T
  · have hlo := low_corank_bound hsync hsc hn hT (by omega : 1 ≤ L)
      (by dsimp [t]; omega : 2*L + Fintype.card Q + 3*P + t ≤ T) hslow hb herr hsmall hsep hP
    have hhi := high_corank_bound hsync hn hT (by omega : L ≤ T)
    rw [mul_assoc 4 _ (Fintype.card Q)]
    dsimp [t] at hlo
    omega
  · omega

/-- For every positive integer `k` there is a uniform linear error constant.
This is the strongly connected case of the triple rendezvous bound, in the
contrapositive formulation. -/
theorem noTriple_bound (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α), A.IsSynchronizing → A.IsStronglyConnected →
      3 ≤ Fintype.card Q → ∀ T, NoTriple A T →
      12*k*T ≤ (k+1)*Fintype.card Q^2 + C*Fintype.card Q := by
  obtain ⟨D, hp⟩ := exists_uniform_scale_parameters k hk
  refine ⟨16*k + 48*k*D, ?_⟩
  intro Q α _ _ _ A hsync hsc hn T hT
  obtain ⟨b, h, M, P, hM, hb, herr, hsmall, hsep, hP, hscale, hcost⟩ :=
    hp (Fintype.card Q) (by omega)
  obtain ⟨L, hL, hu, hslow⟩ := slow_growth A P hM
  have h₁ := balance hsync hsc hn hT hL hslow hb herr hsmall hsep hP
  have h₂ := Nat.mul_le_mul_right (Fintype.card Q) hcost
  have h₃ := Nat.mul_le_mul_left (48*k) (hu.trans hscale)
  linarith [Nat.mul_le_mul_left k h₁]

end TruthMines.Results.TripleRendezvous
