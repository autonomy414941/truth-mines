import TruthMines.FourRendezvous.CoverContradiction
import TruthMines.FourRendezvous.TwoNinths

/-!
# A subquadratic upper bound for four-state rendezvous

Every synchronizing deterministic automaton on `n ≥ 4` states has
a word of length `O(n^(63/32))` sending four distinct inputs to the
same state. The alphabet is arbitrary. We give both the finite scale
bound and the uniform power inequality.
-/
open Finset TruthMines.CernyCubicResetBound
namespace TruthMines.FourRendezvous

/-- Finite form with an auxiliary integer scale. -/
theorem four_rendezvous_at_scale {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : Automaton Q α) (hs : A.IsSynchronizing) (hn : 4 ≤ Fintype.card Q)
    {N : ℕ} (hN : 2^60 ≤ N) (hm : Fintype.card Q ≤ N^32) :
    ∃ (w : List α) (y : Q), 4 ≤ #{x | A.eval x w = y} ∧ w.length ≤ 2048*N^63 := by
  have ht : ¬ NoFour A (2048*N^63) := by
    intro hf
    by_cases h : 4 ≤ Fintype.card A.SinkState
    · have hle : Fintype.card A.SinkState ≤ Fintype.card Q := Fintype.card_subtype_le _
      exact Cover.strong_impossible (A.sinkAutomaton_isSynchronizing hs)
        A.sinkAutomaton_isStronglyConnected ⟨hN,hle.trans hm,h⟩ hf.sink
    · have hlt := hf.small_sink hs hn (N := 3) (by omega)
      have := hm.trans (Nat.pow_le_pow_right (by omega) (by decide : 32 ≤ 63))
      omega
  unfold NoFour at ht
  push Not at ht
  obtain ⟨w,hw,y,hy⟩ := ht
  exact ⟨w,y,hy,hw⟩

private lemma choose_scale {n K : ℕ} (hn : 4 ≤ n) (hK : 2 ≤ K) :
    ∃ N, K ≤ N ∧ n ≤ N^32 ∧ N^32 ≤ K^32*n := by
  have hex : ∃ t, K ≤ t ∧ n ≤ t^32 := by
    refine ⟨K+n,by omega,?_⟩
    have := Nat.pow_le_pow_right (show 0 < K+n by omega) (by decide : 1 ≤ 32)
    rw [pow_one] at this
    omega
  let N := Nat.find hex
  obtain ⟨hl,hu⟩ : K ≤ N ∧ n ≤ N^32 := Nat.find_spec hex
  refine ⟨N,hl,hu,?_⟩
  by_cases he : K = N
  · rw [← he]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have ht : (N-1)^32 < n := by
    by_contra! h
    exact Nat.find_min hex (show N-1 < N by omega) ⟨by omega,h⟩
  have hN : N ≤ K*(N-1) :=
    le_trans (by omega : N ≤ 2*(N-1)) (Nat.mul_le_mul_right _ hK)
  refine (Nat.pow_le_pow_left hN 32).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ ht.le

/-- The four-state rendezvous time is `O(n^(63/32))` uniformly over
complete deterministic synchronizing automata. -/
theorem four_rendezvous_subquadratic :
    ∃ C : ℕ, ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsSynchronizing → 4 ≤ Fintype.card Q →
      ∃ (w : List α) (y : Q), 4 ≤ #{x | A.eval x w = y} ∧
        w.length^32 ≤ C * Fintype.card Q^63 := by
  let K := (2:ℕ)^60
  refine ⟨2048^32 * (K^32)^63,?_⟩
  intro Q α _ _ A hs hn
  obtain ⟨N,hN,hm,hsize⟩ := choose_scale hn (by decide : 2 ≤ K)
  obtain ⟨w,y,hy,hw⟩ := four_rendezvous_at_scale A hs hn hN hm
  refine ⟨w,y,hy,(Nat.pow_le_pow_left hw _).trans ?_⟩
  rw [mul_pow,← pow_mul,mul_comm 63 32,pow_mul,mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _)

end TruthMines.FourRendezvous
