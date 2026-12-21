import Mathlib.Algebra.Order.Archimedean.Real.Basic
import TruthMines.Core.Automata.Compression
import TruthMines.TripleRendezvous.Balance

/-!
# An asymptotic upper bound of n²/12 for triple rendezvous

In every synchronizing deterministic automaton on `n` states, some three distinct
states can be sent to a single state in at most `(1/12 + o(1)) n²` steps. The
error is uniform in the automaton and the alphabet. See `triple_rendezvous`.

We pass to the sink strongly connected component. If its size is one or two,
it suffices to bring three states into it, which costs only linear time.
-/

open TruthMines.Core.Automata
open Finset

namespace TruthMines.TripleRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α} {T : ℕ}

lemma NoTriple.sink (h : NoTriple A T) : NoTriple A.sinkAutomaton T := by
  intro w hw y
  refine le_trans ?_ (h w hw y.val)
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [← A.sinkAutomaton_eval_val, (mem_filter.mp hx).2]

lemma NoTriple.small_sink (h : NoTriple A T) (hsync : A.IsSynchronizing)
    (hn : 3 ≤ Fintype.card Q) (hsmall : Fintype.card A.SinkState ≤ 2) :
    T < 4 * Fintype.card Q := by
  obtain ⟨x, hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hsync
  have : Nonempty A.SinkState := ⟨⟨x,hx⟩⟩
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq (show 3 ≤ #(univ : Finset Q) by simpa)
  obtain ⟨u, hu, habs⟩ := A.exists_word_absorb_into_sinkFinset hsync S
  have hu' : u.length ≤ 3 * Fintype.card Q := hu.trans (Nat.mul_le_mul
    ((card_le_card sdiff_subset).trans hS.le) (Nat.sub_le _ _))
  have hs := A.sinkAutomaton_isSynchronizing hsync
  obtain ⟨v, hv, y, he⟩ := A.sinkAutomaton.exists_resetWord_of_isSynchronizing hs
  have hb := A.sinkAutomaton.six_mul_resetThreshold_le_cube_sub hs
  have hv' : v.length ≤ 1 := by
    have := Nat.pow_le_pow_left hsmall 3
    omega
  have hsub : S ⊆ univ.filter (fun q => A.eval q (u ++ v) = y.val) := by
    intro q hq
    have hq' := habs (A.mem_image.mpr ⟨q, hq, rfl⟩)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa [A.eval_append] using congrArg Subtype.val (he ⟨A.eval q u, hq'⟩)
  by_contra! hle
  have := (card_le_card hsub).trans (h (u ++ v) (by rw [List.length_append]; omega) _)
  omega

/-- A version valid for all state counts `n ≥ 3`, with a uniform linear error
constant depending only on the chosen precision. -/
theorem triple_rendezvous_finite (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsSynchronizing → 3 ≤ Fintype.card Q →
      ∃ (w : List α) (y : Q), 3 ≤ #{x | A.eval x w = y} ∧
        12*k*w.length ≤ (k+1)*Fintype.card Q^2 + C*Fintype.card Q := by
  obtain ⟨C, hC⟩ := noTriple_bound k hk
  refine ⟨C + 60*k, ?_⟩
  intro Q α _ _ A hsync hn
  let n := Fintype.card Q
  let B := (k+1)*n^2 + (C + 48*k)*n
  let T := B / (12*k) + 1
  have htrip : ¬ NoTriple A T := by
    intro h
    apply (Nat.lt_mul_div_succ B (by positivity : 0 < 12*k)).not_ge
    change 12*k*T ≤ B
    by_cases hsize : 3 ≤ Fintype.card A.SinkState
    · obtain ⟨x, hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hsync
      have : Nonempty A.SinkState := ⟨⟨x,hx⟩⟩
      have hu := hC A.sinkAutomaton (A.sinkAutomaton_isSynchronizing hsync)
        A.sinkAutomaton_isStronglyConnected hsize T h.sink
      have hle : Fintype.card A.SinkState ≤ n :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      exact hu.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2))
        (Nat.mul_le_mul (Nat.le_add_right _ _) hle))
    · have hlt : T < 4*n := h.small_sink hsync hn (by omega)
      have := Nat.mul_le_mul_left (12*k) hlt.le
      rw [show 12*k*(4*n) = 48*k*n by ring] at this
      exact this.trans ((Nat.mul_le_mul_right n (Nat.le_add_left _ C)).trans
        (Nat.le_add_left _ _))
  unfold NoTriple at htrip
  push Not at htrip
  obtain ⟨w, hw, y, hy⟩ := htrip
  refine ⟨w, y, hy, ?_⟩
  have hprod : 12*k*w.length ≤ 12*k*(B / (12*k) + 1) := Nat.mul_le_mul_left _ hw
  have hdiv := Nat.mul_div_le B (12*k)
  have he : 12*k ≤ 12*k*n := Nat.le_mul_of_pos_right _ (by dsimp [n]; omega)
  change 12*k*w.length ≤ (k+1)*n^2 + (C+60*k)*n
  rw [Nat.mul_add, Nat.mul_one] at hprod
  have htot : 12*k*w.length ≤ B + 12*k*n := by omega
  exact htot.trans (le_of_eq (by unfold B; ring))

/-- **Triple rendezvous bound.** For every positive `ε`, all sufficiently large
synchronizing automata admit a word of length at most `(1/12 + ε)n²` sending at
least three distinct states to one state. No connectivity or alphabet restriction
is required. -/
theorem triple_rendezvous (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsSynchronizing → N ≤ Fintype.card Q →
      ∃ (w : List α) (y : Q), 3 ≤ #{x | A.eval x w = y} ∧
        (w.length : ℝ) ≤ (1/12 + ε) * (Fintype.card Q : ℝ)^2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1/ε)
  have hk' : 0 < (k : ℝ) := lt_trans (by positivity) hk
  obtain ⟨C, hC⟩ := triple_rendezvous_finite k (Nat.cast_pos.mp hk')
  refine ⟨max 3 C, ?_⟩
  intro Q α _ _ A hsync hn
  obtain ⟨hn, hc⟩ := max_le_iff.mp hn
  obtain ⟨w, y, hy, hw⟩ := hC A hsync hn
  refine ⟨w, y, hy, ?_⟩
  have hu : 12*k*w.length ≤ (k+2)*Fintype.card Q^2 := by
    linarith [Nat.mul_le_mul_right (Fintype.card Q) hc]
  have hu' : 12*(k : ℝ)*w.length ≤ (k+2 : ℝ)*(Fintype.card Q : ℝ)^2 := by
    exact_mod_cast hu
  have hcoef : (k : ℝ) + 2 ≤ 12*k*(1/12 + ε) := by
    linarith [(div_lt_iff₀ hε).mp hk]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 12*(k : ℝ))
  rw [← mul_assoc]
  exact hu'.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))

end TruthMines.TripleRendezvous
