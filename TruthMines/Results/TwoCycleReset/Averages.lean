module

public import TruthMines.Results.TwoCycleReset.Flows
public import TruthMines.Results.TwoCycleReset.Variation

/-!
# An improving score and a drift inequality

The two selected words give an average score change of zero on every
test. If no short block improves the score, equality for one of the
two rotation averages implies equality for all short words. The
variation lemma then forces an extremal value of the score.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

open TruthMines.Core.Automata.LetterCycles

namespace TruthMines.Results.TwoCycleReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {c : α} {X Y F : Finset Q} {N M : ℕ} {u v : List α}

def value (X Y : Finset Q) (N M : ℕ) (F : Finset Q) :=
  score N M #(X ∩ F) #(Y ∩ F)

def change (A : Automaton Q α) (c : α) (X Y : Finset Q) (N M : ℕ)
    (F : Finset Q) (w : List α) : ℚ :=
  ((N : ℚ)*flow A c X Y w - M*flow A c Y X w) * (density Y F - density X F)

lemma Pair.sum_value (P : Pair A c X Y) (F : Finset Q) (N M : ℕ) (w : List α) :
    (∑ r ∈ grid X Y, (value X Y N M (A.preimage F (block Q c w r)) : ℚ)) =
      #(grid X Y) * (value X Y N M F + change A c X Y N M F w) := by
  simp only [value,score,Nat.cast_add,Nat.cast_mul,sum_add_distrib,← mul_sum]
  rw [P.first w F,P.second w F]
  unfold change
  ring

lemma Balance.cancel (B : Balance A c X Y N M u v) (F : Finset Q) :
    change A c X Y N M F u + change A c X Y N M F v = 0 := by
  unfold change
  rw [B.forward,B.backward]
  push_cast
  ring

lemma Balance.zero_all (B : Balance A c X Y N M u v) (h : change A c X Y N M F u = 0)
    (w : List α) (hw : w.length ≤ Fintype.card Q) : change A c X Y N M F w = 0 := by
  unfold change at *
  rcases mul_eq_zero.mp h with hg|hg
  · apply mul_eq_zero_of_left
    apply sub_eq_zero.mpr
    have hu : N * flow A c X Y u = M * flow A c Y X u := by
      exact_mod_cast sub_eq_zero.mp hg
    exact_mod_cast B.detect hu w hw
  exact mul_eq_zero_of_right _ hg

lemma Pair.improve (P : Pair A c X Y) (B : Balance A c X Y N M u v)
    (hs : A.IsSynchronizing) (hF : 0 < #(X ∩ F) + #(Y ∩ F)) (hx : #(X ∩ F) < #X) :
    ∃ z : List α, z.length ≤ 4 * Fintype.card Q ∧
      value X Y N M F < value X Y N M (A.preimage F z) := by
  by_contra! h
  have h₀ (w : List α) (hw : w.length ≤ Fintype.card Q) (r) (hr : r ∈ grid X Y) :
      (value X Y N M (A.preimage F (block Q c w r)) : ℚ) ≤ value X Y N M F := by
    exact_mod_cast h _ (block_len hw hr _)
  have hg : (0 : ℚ) < #(grid X Y) := by exact_mod_cast P.grid_pos
  have hn (w : List α) (hw : w.length ≤ Fintype.card Q) : change A c X Y N M F w ≤ 0 := by
    have hc := sum_le_sum (s := grid X Y) (h₀ w hw)
    rw [P.sum_value F N M w,sum_const,nsmul_eq_mul] at hc
    exact nonpos_of_add_le_right (le_of_mul_le_mul_left hc hg)
  have hu : change A c X Y N M F u = 0 := by
    linarith only [B.cancel F,hn u B.short,hn v B.short']
  have hp : 0 < value X Y N M F := by
    unfold value score
    have := Nat.le_mul_of_pos_left #(X ∩ F) B.npos
    have := Nat.le_mul_of_pos_left #(Y ∩ F) B.mpos
    omega
  have hq : value X Y N M F < score N M #X #Y := by
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx B.npos)
      (Nat.mul_le_mul_left _ (card_le_card inter_subset_left))
  apply variation_suffix (F := F) hs hp hq c
  intro w hw
  have hv := P.sum_value F N M w
  rw [B.zero_all hu w hw,add_zero] at hv
  have hr : (0,0) ∈ grid X Y :=
    mem_product.mpr ⟨mem_range.mpr (card_pos.mpr P.left.nonempty),
      mem_range.mpr (card_pos.mpr P.right.nonempty)⟩
  have he := (sum_eq_sum_iff_of_le (h₀ w hw)).mp
    (by simpa only [sum_const,nsmul_eq_mul] using hv) (0,0) hr
  exact_mod_cast he

lemma Pair.mean (P : Pair A c X Y) (B : Balance A c X Y N M u v) (F : Finset Q)
    (p q d : ℚ) (hc : ∀ z : List α, z.length ≤ 4 * Fintype.card Q →
      p * #(X ∩ A.preimage F z) + q * value X Y N M (A.preimage F z) ≤ d) :
    p * ((#(X ∩ F) : ℚ) + shift #X #Y M #(X ∩ F) #(Y ∩ F)) + q * value X Y N M F ≤ d := by
  have hg : (0 : ℚ) < #(grid X Y) := by exact_mod_cast P.grid_pos
  have h (w : List α) (hw : w.length ≤ Fintype.card Q) :
      p * ((#(X ∩ F) : ℚ) + flow A c X Y w * (density Y F - density X F)) +
      q * (value X Y N M F + change A c X Y N M F w) ≤ d := by
    have he := sum_le_sum (s := grid X Y) (fun r hr => hc (block Q c w r) (block_len hw hr c))
    rw [sum_add_distrib,← mul_sum,← mul_sum,P.first w F,P.sum_value F N M w,
      sum_const,nsmul_eq_mul] at he
    apply le_of_mul_le_mul_left _ hg
    linarith only [he]
  have hu := h u B.short
  have hv := h v B.short'
  have he := congrArg (fun z : ℕ => (z:ℚ)) B.forward
  simp only [Nat.cast_add] at he
  change p * ((#(X ∩ F) : ℚ) + M / 2 * (density Y F - density X F)) + _ ≤ d
  rw [he]
  linarith only [hu,hv,congrArg (fun z : ℚ => q*z) (B.cancel F)]

end TruthMines.Results.TwoCycleReset
