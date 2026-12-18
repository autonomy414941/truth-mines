import Mathlib.Algebra.Order.Archimedean.Real.Basic
import TruthMines.Core.Automata.Compression
import TruthMines.FourRendezvous.Uniform

/-!
# An asymptotic upper bound of 2n²/9 for four-state rendezvous

If the sink strongly connected component is large, use the result for
strongly connected automata there. If its size is bounded, absorb four
states into it and then reset it at bounded cost.
-/

open Finset TruthMines.Core.Automata

namespace TruthMines.FourRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α} {T : ℕ}

lemma NoFour.sink (h : NoFour A T) : NoFour A.sinkAutomaton T := by
  intro w hw y
  refine le_trans ?_ (h w hw y.val)
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [← A.sinkAutomaton_eval_val, (mem_filter.mp hx).2]

lemma NoFour.small_sink (h : NoFour A T) (hsync : A.IsSynchronizing)
    (hn : 4 ≤ Fintype.card Q) {N : ℕ} (hm : Fintype.card A.SinkState ≤ N) :
    T < (4+N^2)*Fintype.card Q := by
  obtain ⟨x, hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hsync
  have : Nonempty A.SinkState := ⟨⟨x,hx⟩⟩
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq (show 4 ≤ #(univ : Finset Q) by simpa)
  obtain ⟨u, hu, habs⟩ := A.exists_word_absorb_into_sinkFinset hsync S
  have hu' : u.length ≤ 4 * Fintype.card Q := hu.trans (Nat.mul_le_mul
    ((card_le_card sdiff_subset).trans hS.le) (Nat.sub_le _ _))
  have hs := A.sinkAutomaton_isSynchronizing hsync
  obtain ⟨v, hv, y, he⟩ := A.sinkAutomaton.exists_resetWord_of_isSynchronizing hs
  have hv' : v.length ≤ N^2*Fintype.card Q := by
    have hh := A.sinkAutomaton.six_mul_resetThreshold_le_cube_sub hs
    have hmn : Fintype.card A.SinkState ≤ Fintype.card Q := Fintype.card_subtype_le _
    have hc := Nat.mul_le_mul (Nat.pow_le_pow_left hm 2) hmn
    rw [← pow_succ, show 2 + 1 = 3 from rfl] at hc
    omega
  have hsub : S ⊆ univ.filter (fun q => A.eval q (u ++ v) = y.val) := by
    intro q hq
    have hq' := habs (A.mem_image.mpr ⟨q,hq,rfl⟩)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa [A.eval_append] using congrArg Subtype.val (he ⟨A.eval q u,hq'⟩)
  by_contra! hle
  rw [add_mul] at hle
  have := (card_le_card hsub).trans (h (u ++ v) (by rw [List.length_append]; omega) _)
  omega

/-- For every positive integer precision parameter the additional cost
is bounded by a constant times the state count. -/
theorem four_rendezvous_finite (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsSynchronizing → 4 ≤ Fintype.card Q →
      ∃ (w : List α) (y : Q), 4 ≤ #{x | A.eval x w = y} ∧
        18*k*w.length ≤ (4*k+5)*Fintype.card Q^2 + C*Fintype.card Q := by
  obtain ⟨N,C,_,hC⟩ := noFour_bound k hk
  let D := C + 18*k*(4+N^2)
  refine ⟨D+18*k,?_⟩
  intro Q α _ _ A hsync hn
  let n := Fintype.card Q
  let B := (4*k+5)*n^2 + D*n
  let T := B/(18*k) + 1
  have hfour : ¬ NoFour A T := by
    intro h
    apply (Nat.lt_mul_div_succ B (by positivity : 0 < 18*k)).not_ge
    change 18*k*T ≤ B
    by_cases hsize : N ≤ Fintype.card A.SinkState
    · obtain ⟨x, hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hsync
      have : Nonempty A.SinkState := ⟨⟨x,hx⟩⟩
      have hu := hC A.sinkAutomaton (A.sinkAutomaton_isSynchronizing hsync)
        A.sinkAutomaton_isStronglyConnected hsize T h.sink
      have hle : Fintype.card A.SinkState ≤ n := Fintype.card_subtype_le _
      exact hu.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2))
        (Nat.mul_le_mul (Nat.le_add_right _ _) hle))
    · have hlt : T < (4+N^2)*n := h.small_sink hsync hn (by omega)
      have := Nat.mul_le_mul_left (18*k) hlt.le
      unfold B D
      linarith only [this,Nat.zero_le (C*n),Nat.zero_le ((4*k+5)*n^2)]
  unfold NoFour at hfour
  push Not at hfour
  obtain ⟨w, hw, y, hy⟩ := hfour
  refine ⟨w,y,hy,?_⟩
  have hprod : 18*k*w.length ≤ 18*k*(B/(18*k)+1) := Nat.mul_le_mul_left _ hw
  have hdiv := Nat.mul_div_le B (18*k)
  have he : 18*k ≤ 18*k*n := Nat.le_mul_of_pos_right _ (by unfold n; omega)
  change 18*k*w.length ≤ (4*k+5)*n^2 + (D+18*k)*n
  rw [Nat.mul_add, Nat.mul_one] at hprod
  have htot : 18*k*w.length ≤ B + 18*k*n := by omega
  exact htot.trans (le_of_eq (by unfold B; ring))

/-- **Four-state rendezvous bound.** For every positive `ε`, all sufficiently
large synchronizing automata admit a word of length at most `(2/9 + ε)n²`
sending some four distinct states to the same state. There is no connectivity
or alphabet restriction. -/
theorem four_rendezvous (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsSynchronizing → N ≤ Fintype.card Q →
      ∃ (w : List α) (y : Q), 4 ≤ #{x | A.eval x w = y} ∧
        (w.length : ℝ) ≤ (2/9+ε)*(Fintype.card Q : ℝ)^2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1/ε)
  have hk' : 0 < (k : ℝ) := lt_trans (by positivity) hk
  obtain ⟨C, hC⟩ := four_rendezvous_finite k (Nat.cast_pos.mp hk')
  refine ⟨max 4 C, ?_⟩
  intro Q α _ _ A hsync hn
  obtain ⟨hn,hc⟩ := max_le_iff.mp hn
  obtain ⟨w,y,hy,hw⟩ := hC A hsync hn
  refine ⟨w,y,hy,?_⟩
  have hu : 18*k*w.length ≤ (4*k+6)*Fintype.card Q^2 := by
    linarith only [hw,Nat.mul_le_mul_right (Fintype.card Q) hc]
  have hu' : 18*(k : ℝ)*w.length ≤ (4*k+6 : ℝ)*(Fintype.card Q : ℝ)^2 := by
    exact_mod_cast hu
  have hcoef : 4*(k : ℝ)+6 ≤ 18*k*(2/9+ε) := by
    linarith only [(div_lt_iff₀ hε).mp hk]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 18*(k : ℝ))
  rw [← mul_assoc]
  exact hu'.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))

end TruthMines.FourRendezvous
