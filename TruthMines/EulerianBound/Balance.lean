import TruthMines.CernyCubicResetBound.AutomataAndCorank
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pseudo-Eulerian automata

A positive choice of letter weights balances total incoming and
outgoing weight at each state. Thus when no word of length at most
L grows a set by inverse image, every such word preserves its size.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.EulerianBound

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {S : Finset Q} {L : ℕ}

lemma pull_append (A : Automaton Q α) (S : Finset Q) (v w : List α) :
    A.preimage S (v++w) = A.preimage (A.preimage S w) v := by
  ext
  simp only [Automaton.mem_preimage,Automaton.eval_append]

def Flat (A : Automaton Q α) (L : ℕ) (S : Finset Q) : Prop :=
  ∀ w : List α, w.length ≤ L → #(A.preimage S w) = #S

variable [Fintype α]

def Balanced (A : Automaton Q α) (p : α → ℝ) : Prop :=
  (∀ a, 0 < p a) ∧
  ∀ q : Q, (∑ a, p a * #(A.preimage {q} [a])) = ∑ a, p a

variable {p : α → ℝ}

omit [Fintype α] in
private lemma pull_count (A : Automaton Q α) (S : Finset Q) (a : α) :
    (#(A.preimage S [a]) : ℝ) = ∑ q ∈ S, (#(A.preimage {q} [a]):ℝ) := by
  simp only [Automaton.preimage,mem_singleton,← sum_boole]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro x _
  rw [sum_ite_eq]

lemma Balanced.average (h : Balanced A p) (S : Finset Q) :
    (∑ a, p a * #(A.preimage S [a])) = ∑ a, p a * #S := by
  calc
    _ = ∑ a, ∑ q ∈ S, p a * #(A.preimage {q} [a]) := by
      apply sum_congr rfl
      intro a _
      rw [pull_count A S a,mul_sum]
    _ = ∑ _q ∈ S, ∑ a, p a := by rw [sum_comm]; exact sum_congr rfl (fun q _ => h.2 q)
    _ = _ := by rw [← sum_mul,sum_const,nsmul_eq_mul,mul_comm]

lemma Balanced.equal (h : Balanced A p) (hh : ∀ a, #(A.preimage S [a]) ≤ #S) (b : α) :
    #(A.preimage S [b]) = #S := by
  refine (hh b).eq_or_lt.resolve_right ?_
  intro hb
  apply (h.average S).not_lt
  exact sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hh a)) (h.1 a).le)
    ⟨b,mem_univ _,mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hb) (h.1 b)⟩

lemma Balanced.flat (h : Balanced A p)
    (hh : ∀ w : List α, w.length ≤ L → #(A.preimage S w) ≤ #S) :
    Flat A L S := by
  intro w hw
  induction w with
  | nil => rw [show A.preimage S [] = S by ext; simp]
  | cons b w ih =>
    have he := ih (by simp at hw; omega)
    rw [show b::w = [b]++w from rfl,pull_append,← he]
    apply h.equal
    intro a
    rw [← pull_append,he]
    exact hh _ hw

end TruthMines.EulerianBound
