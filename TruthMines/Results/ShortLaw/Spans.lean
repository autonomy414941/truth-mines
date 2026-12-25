module

public import TruthMines.Results.ShortLaw.Paths
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Union

/-!
# Counting intervals of a walk
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

structure Span where
  lo : ℕ
  hi : ℕ
deriving DecidableEq

namespace Span

def pts (I : Span) := Icc I.lo I.hi
def len (I : Span) := I.hi - I.lo
def endset (I : Span) := ({I.lo,I.hi} : Finset ℕ)
def grow (I : Span) (r : ℕ) := Icc (I.lo-r) (I.hi+r)

variable {I J : Span} {i j r n : ℕ}

@[simp] theorem mem : i ∈ I.pts ↔ I.lo ≤ i ∧ i ≤ I.hi := mem_Icc

@[simp] theorem mem_grow : i ∈ I.grow r ↔ I.lo ≤ i+r ∧ i ≤ I.hi+r := by
  rw [grow, mem_Icc]; omega

theorem size (h : I.lo ≤ I.hi) : I.pts.card = I.len+1 := by
  rw [pts,Nat.card_Icc,len]; omega

theorem grow_card (h : I.lo ≤ I.hi) (r : ℕ) : (I.grow r).card ≤ I.pts.card + 2*r := by
  rw [grow,Nat.card_Icc,size h,len]; omega

theorem len_le : I.len ≤ I.pts.card := by rw [pts, Nat.card_Icc, len]; omega

theorem ends_card (I : Span) : I.endset.card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

theorem spread (hi : i ∈ I.pts) (hj : j ∈ I.pts) : i ≤ j + I.len := by
  simp at hi hj; unfold len; omega

def box (n : ℕ) := ((range (n+1)).product (range (n+1))).image fun p => Span.mk p.1 p.2

@[simp] theorem mem_box : I ∈ box n ↔ I.lo ≤ n ∧ I.hi ≤ n := by
  cases I
  simp [box, Nat.lt_succ_iff]
end Span

def bulk (A : Finset Span) := A.biUnion Span.pts

def Apart (A : Finset Span) : Prop := ∀ ⦃I⦄, I ∈ A → ∀ ⦃J⦄, J ∈ A →
  ∀ ⦃i⦄, i ∈ I.pts → i ∈ J.pts → I = J

theorem Apart.sum {A : Finset Span} (h : Apart A) :
    ∑ I ∈ A, I.pts.card = (bulk A).card := by
  symm
  apply card_biUnion
  exact fun _ hi _ hj hn => disjoint_left.mpr fun _ hx hy => hn (h hi hj hx hy)

theorem bulk_range {A : Finset Span} {n : ℕ} (h : ∀ I ∈ A, I.hi ≤ n) :
    bulk A ⊆ range (n+1) := by
  intro i hi
  obtain ⟨I,hI,hi⟩ := mem_biUnion.mp hi
  exact mem_range.mpr (Nat.lt_succ_of_le ((Span.mem.mp hi).2.trans (h I hI)))

theorem Apart.sum_le {A : Finset Span} (h : Apart A) {n : ℕ}
    (hn : ∀ I ∈ A, I.hi ≤ n) : ∑ I ∈ A, I.pts.card ≤ n+1 := by
  rw [h.sum]
  simpa using card_le_card (bulk_range hn)

theorem count_union {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → Finset β)
    {b : ℕ} (h : ∀ i ∈ A, (f i).card ≤ b) : (A.biUnion f).card ≤ A.card * b :=
  card_biUnion_le.trans ((sum_le_sum h).trans_eq (by simp))

theorem cnt {α : Type*} (A : Finset α) (f : α → ℕ) {b : ℕ}
    (h : ∀ i ∈ A, b ≤ f i) : b*A.card ≤ ∑ i ∈ A, f i := by
  simpa [mul_comm] using sum_le_sum h

theorem union_est {α : Type*} [DecidableEq α] {s t u : Finset α} (h : s ⊆ t ∪ u) :
    s.card ≤ t.card + u.card := (card_le_card h).trans (card_union_le _ _)

end TruthMines.Results.ShortLaw
