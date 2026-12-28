module

public import TruthMines.Results.CodedConsensus.Distance
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-!
# Packing a large proposal alphabet into binary words

Weight a word by two to the number of matches with a fixed centre.
Summing gives three to the length. The resulting ball bound lets
us select the words greedily, with length linear in the required
distance plus the number of bits in a proposal.
-/

@[expose] public section

namespace TruthMines.Results.SwapUpper

open Finset Function
open CodedConsensus
  (Bits gap errors gap_self gap_comm gap_triangle gap_change gap_correct mem_errors)

variable {n q l : ℕ} {i j : Fin n} {v d : Fin q}

noncomputable section

abbrev Word (l : ℕ) := Bits (Fin l)

structure Book (n q l : ℕ) where
  word : Fin q → Word l
  far : ∀ i j, i ≠ j → 6*n < gap (word i) (word j)

def weight (u w : Word l) := 2 ^ (l - gap u w)

theorem weight_sum (w : Word l) : (∑ u, weight u w) = 3^l := by
  let f (i : Fin l) (b : Bool) : ℕ := if b = w i then 2 else 1
  have point (u : Word l) : weight u w = ∏ i, f i (u i) := by
    have := card_filter_add_card_filter_not (s := univ) (fun i => u i = w i)
    simp only [card_univ,Fintype.card_fin] at this
    unfold weight gap errors f Ne
    rw [prod_ite,prod_const,prod_const,one_pow,mul_one]
    congr 1
    omega
  have col (i : Fin l) : (∑ b, f i b) = 3 := by
    rw [Fintype.sum_bool]
    unfold f
    cases w i <;> decide
  simp only [point,← Fintype.prod_sum f,col,prod_const,card_univ,Fintype.card_fin]

variable {h : ℕ}

theorem room (e : l = 3*(h+6*n)) (hq : q < 2^h) :
    q * 3^l < 2^l * 2^(l-6*n) := by
  let m := h+6*n
  have a : 3^l ≤ 2^(5*m) := by
    rw [e,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3^3 ≤ 2^5) _
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hq (Nat.pow_pos (by decide) : 0 < 3^l))
  apply (Nat.mul_le_mul_left _ a).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold m; omega)

theorem outside (B : Book n q l) (e : l = 3*(h+6*n)) (hq : q < 2^h) :
    ∃ u : Word l, ∀ i, 6*n < gap u (B.word i) := by
  by_contra no
  have cover (u : Word l) : 2^(l-6*n) ≤ ∑ i, weight u (B.word i) := by
    have near : ∃ i, gap u (B.word i) ≤ 6*n := by
      by_contra bad
      exact no ⟨u,fun i => lt_of_not_ge (fun g => bad ⟨i,g⟩)⟩
    obtain ⟨i,hi⟩ := near
    exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hi l)).trans
      (single_le_sum (f := fun j => weight u (B.word j)) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have low := sum_le_sum (s := univ) fun u _ => cover u
  rw [sum_comm (f := fun u i => weight u (B.word i))] at low
  simp only [weight_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at low
  rw [show Fintype.card (Word l) = 2^l by simp [Word,Bits]] at low
  exact (room e hq).not_ge low

theorem packed (n q h : ℕ) (hq : q ≤ 2^h) : Nonempty (Book n q (3*(h+6*n))) := by
  induction q with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  | succ q ih =>
    obtain ⟨B⟩ := ih (by omega)
    obtain ⟨u,hu⟩ := outside B rfl (show q < 2^h by omega)
    refine ⟨Fin.cons u B.word,?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun ne => (ne rfl).elim
    · simpa using fun _ => hu _
    · intro ne
      rw [gap_comm]
      simpa using hu _
    intro ne
    simpa using B.far _ _ (fun e => ne (congrArg Fin.succ e))

end

end TruthMines.Results.SwapUpper
