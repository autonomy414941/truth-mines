/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Spectral
import Mathlib.Tactic.FinCases

/-!
# Signed tables in the expansion of the Euler product

The first 27 letters are the tensor weights, the remaining 18 the
standard and exterior-square weights. The ordering below is imposed
after multiplying by all three Vandermonde determinants.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

@[expose] public section

abbrev Letter := Cell ⊕ ((B × B) ⊕ (B × B))
abbrev Table := Letter → ℕ
abbrev Weyl := B → Equiv.Perm B
abbrev Raw := Table × Weyl
abbrev Rows := B → B → ℕ

namespace Table

variable (t : Table)

def tri (c : Cell) := t (.inl c)
def single (i a : B) := t (.inr (.inl (i,a)))
def pair (i a : B) := t (.inr (.inr (i,a)))

def n := ∑ c, t.tri c
def k (i : B) := ∑ a, t.single i a
def l (i : B) := ∑ a, t.pair i a

def margin (i a : B) := ∑ c : Cell, if c i = a then t.tri c else 0
def wedge (i a : B) := ∑ b, if b = a then 0 else t.pair i b
def count (i a : B) := t.margin i a + t.single i a + t.wedge i a

lemma sum_margin (i : B) : ∑ a, t.margin i a = t.n := by
  unfold margin n
  rw [Finset.sum_comm]
  simp

lemma wedge_pair (i a : B) : t.wedge i a + t.pair i a = t.l i := by
  conv_lhs =>
    rhs
    rw [← Fintype.sum_ite_eq' a (t.pair i)]
  rw [wedge,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  split <;> simp

lemma sum_wedge (i : B) : ∑ a, t.wedge i a = 2 * t.l i := by
  rw [show (∑ a, t.wedge i a) = t.wedge i 0 + t.wedge i 1 + t.wedge i 2
    from Fin.sum_univ_three _]
  simp [wedge,l,B,Fin.sum_univ_three]
  omega

lemma sum_count (i : B) : ∑ a, t.count i a = t.n + t.k i + 2 * t.l i := by
  simp only [count,Finset.sum_add_distrib,sum_margin,sum_wedge,k]

end Table

def parity (σ : Weyl) : ℂ :=
  ∏ i, ((Equiv.Perm.sign (σ i) : ℤˣ) : ℤ)

namespace Raw

variable (r : Raw)

def wt (i a : B) := r.1.count i a + descentExponents (r.2 i a)
def ordered : Prop := ∀ i, StrictAnti (r.wt i)
def shape (i a : B) := r.wt i a - descentExponents a

lemma wt_sum (i : B) :
    ∑ a, r.wt i a = r.1.n + r.1.k i + 2 * r.1.l i + 3 := by
  unfold wt
  rw [Finset.sum_add_distrib,Table.sum_count,Equiv.sum_comp]
  rfl

lemma ordered_iff : r.ordered ↔ ∀ i, r.wt i 1 < r.wt i 0 ∧ r.wt i 2 < r.wt i 1 := by
  constructor
  · intro h i
    exact ⟨h i (by decide : (0 : B) < 1),h i (by decide : (1 : B) < 2)⟩
  · intro h i
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro j
    fin_cases j
    · exact (h i).1
    · exact (h i).2

lemma shape_spec (h : r.ordered) (i a : B) :
    r.shape i a + descentExponents a = r.wt i a := by
  apply Nat.sub_add_cancel
  obtain ⟨ha,hb⟩ := r.ordered_iff.mp h i
  fin_cases a
  · change 2 ≤ r.wt i 0
    omega
  · change 1 ≤ r.wt i 1
    omega
  · exact Nat.zero_le _

def partition (h : r.ordered) (i : B) : SchurPartition 3 := by
  refine ⟨r.shape i,Fin.antitone_iff_succ_le.mpr ?_⟩
  intro a
  obtain ⟨ha,hb⟩ := r.ordered_iff.mp h i
  fin_cases a
  · change r.wt i 1 - 1 ≤ r.wt i 0 - 2
    omega
  · change r.wt i 2 - 0 ≤ r.wt i 1 - 1
    omega

lemma partition_size (h : r.ordered) (i : B) :
    ∑ a, (r.partition h i).val a = r.1.n + r.1.k i + 2 * r.1.l i := by
  apply Nat.add_right_cancel (m := 3)
  rw [← wt_sum]
  change (∑ a, r.shape i a) + 3 = _
  have he : (∑ a : B, descentExponents a) = 3 := by decide
  conv_lhs => rhs; rw [← he]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => r.shape_spec h i a

end Raw

end

end TruthMines.Results.TripleProductBasic
