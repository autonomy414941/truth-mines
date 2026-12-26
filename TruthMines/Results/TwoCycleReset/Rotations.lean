module

public import TruthMines.Results.TwoCycleReset.Cycles
public import TruthMines.Results.TwoCycleReset.Profile
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Rotation averages for two cycles

First apply a word u and enough copies of the distinguished letter
to enter the cycles. Then rotate by the sum of two independent uniform
residues, one for each cycle length. This gives uniform marginals on
both cycles with no least common multiple in the length bound.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.TwoCycleReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {c : α} {X Y : Finset Q}

structure Pair (A : Automaton Q α) (c : α) (X Y : Finset Q) : Prop where
  left : Cycle A c X
  right : Cycle A c Y
  sep : Disjoint X Y
  enters : ∀ x, turn A c x (Fintype.card Q) ∈ X ∪ Y

lemma Pair.flip (P : Pair A c X Y) : Pair A c Y X :=
  ⟨P.right,P.left,P.sep.symm,fun x => by rw [union_comm]; exact P.enters x⟩

abbrev grid (X Y : Finset Q) := range #X ×ˢ range #Y

def block (Q : Type*) [Fintype Q] (c : α) (u : List α) (r : ℕ × ℕ) :=
  u ++ List.replicate (Fintype.card Q + (r.1+r.2)) c

def land (A : Automaton Q α) (c : α) (u : List α) (x : Q) :=
  turn A c (A.eval x u) (Fintype.card Q)

/-- Count inputs from X whose image is on Y after the initial part. -/
def flow (A : Automaton Q α) (c : α) (X Y : Finset Q) (u : List α) :=
  #(X.filter fun x => land A c u x ∈ Y)

def density (X F : Finset Q) : ℚ := (#(X ∩ F) : ℚ) / #X

omit [DecidableEq Q] in
lemma block_len {u : List α} (hu : u.length ≤ Fintype.card Q)
    {r : ℕ × ℕ} (hr : r ∈ grid X Y) (c : α) :
    (block Q c u r).length ≤ 4 * Fintype.card Q := by
  obtain ⟨hi,hj⟩ := mem_product.mp hr
  rw [mem_range] at hi hj
  have := card_le_univ X
  have := card_le_univ Y
  simp only [block,List.length_append,List.length_replicate]
  omega

omit [DecidableEq Q] in
lemma eval_block (A : Automaton Q α) (c : α) (u : List α) (x : Q) (i j : ℕ) :
    A.eval x (block Q c u (i,j)) = turn A c (land A c u x) (i+j) := by
  unfold land
  rw [← turn_add]
  simp only [turn,block,Automaton.eval_append]

omit [Fintype Q] in
lemma card_meet (X F : Finset Q) :
    (#(X ∩ F) : ℚ) = ∑ x ∈ X, if x ∈ F then (1:ℚ) else 0 := by
  rw [← sum_filter,filter_mem_eq_inter]
  simp

omit [Fintype Q] in
lemma Cycle.indicator (H : Cycle A c X) {x : Q} (hx : x ∈ X) (F : Finset Q) (j : ℕ) :
    (∑ i ∈ range #X, if turn A c x (i+j) ∈ F then (1:ℚ) else 0) =
      #X * density X F := by
  have hp := card_pos.mpr H.nonempty
  simp_rw [Nat.add_comm _ j,turn_add]
  rw [H.sum_turn (H.turn_mem hx j) (fun y => if y ∈ F then (1:ℚ) else 0),← card_meet]
  unfold density
  field_simp

lemma Pair.grid_pos (P : Pair A c X Y) : 0 < #(grid X Y) := by
  simp only [grid,card_product,card_range]
  exact Nat.mul_pos (card_pos.mpr P.left.nonempty) (card_pos.mpr P.right.nonempty)

lemma Pair.one_point (P : Pair A c X Y) (u : List α) (F : Finset Q) (x : Q) :
    (∑ r ∈ grid X Y, if A.eval x (block Q c u r) ∈ F then (1:ℚ) else 0) =
      #(grid X Y) * (if land A c u x ∈ Y then density Y F else density X F) := by
  simp only [grid,sum_product,eval_block,card_product,card_range]
  by_cases hy : land A c u x ∈ Y
  · rw [ite_eq_left hy]
    have he (i j : ℕ) : turn A c (land A c u x) (i+j) = turn A c (land A c u x) (j+i) :=
      congrArg _ (Nat.add_comm _ _)
    have he' (i) := P.right.indicator hy F i
    simp_rw [show ∀ i, (∑ j ∈ range #Y, if turn A c (land A c u x) (i+j) ∈ F then (1:ℚ) else 0) = #Y * density Y F from fun i => by simp_rw [he i]; exact he' i]
    simp [mul_assoc]
  have hx : land A c u x ∈ X := (mem_union.mp (P.enters (A.eval x u))).resolve_right hy
  rw [ite_eq_right hy,sum_comm]
  simp_rw [P.left.indicator hx F]
  simp [mul_assoc,mul_left_comm]

lemma Pair.first (P : Pair A c X Y) (u : List α) (F : Finset Q) :
    (∑ r ∈ grid X Y, (#(X ∩ A.preimage F (block Q c u r)) : ℚ)) =
      #(grid X Y) * ((#(X ∩ F) : ℚ) + flow A c X Y u * (density Y F - density X F)) := by
  simp_rw [card_meet,Automaton.mem_preimage]
  rw [sum_comm]
  simp_rw [P.one_point u F]
  rw [← mul_sum, ← card_meet]
  have h (x : Q) :
      (if land A c u x ∈ Y then density Y F else density X F) =
      density X F + (if land A c u x ∈ Y then density Y F - density X F else 0) := by
    split <;> ring
  have he : (#X : ℚ)*density X F = #(X ∩ F) := by
    have := card_pos.mpr P.left.nonempty
    unfold density
    field_simp
  simp_rw [h]
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,he,sum_const,nsmul_eq_mul]
  rfl

lemma Pair.second (P : Pair A c X Y) (u : List α) (F : Finset Q) :
    (∑ r ∈ grid X Y, (#(Y ∩ A.preimage F (block Q c u r)) : ℚ)) =
      #(grid X Y) * ((#(Y ∩ F) : ℚ) - flow A c Y X u * (density Y F - density X F)) := by
  have h := P.flip.first u F
  simp only [grid,sum_product,card_product,card_range] at h ⊢
  rw [sum_comm]
  have e (i j : ℕ) : block Q c u (i,j) = block Q c u (j,i) := by
    simp only [block,Nat.add_comm i j]
  have he : (∑ y ∈ range #Y, ∑ x ∈ range #X, (#(Y ∩ A.preimage F (block Q c u (x,y))) : ℚ)) =
      ∑ y ∈ range #Y, ∑ x ∈ range #X, (#(Y ∩ A.preimage F (block Q c u (y,x))) : ℚ) :=
    sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [e x y]
  rw [he,h]
  push_cast
  ring

end TruthMines.Results.TwoCycleReset
