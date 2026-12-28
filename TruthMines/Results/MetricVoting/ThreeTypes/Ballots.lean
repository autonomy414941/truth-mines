module

public import TruthMines.Results.MetricVoting.ThreeTypes.Aggregate
import Mathlib.Data.Finset.Card

/-! # The ballot orders and the positions of all nonleaders -/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset
open scoped Classical

variable {C : Type}

section Compression

variable [Fintype C] {A : Type} [LinearOrder A] {r : C → A} {i j : C}

def compress (r : C → A) (i : C) : ℕ := (univ.filter fun k => r k < r i).card

theorem compress_lt : compress r i < compress r j ↔ r i < r j := by
  constructor
  · intro h
    by_contra! h'
    exact h.not_ge (card_le_card (monotone_filter_right _ fun _ _ he => he.trans_le h'))
  intro h
  refine card_lt_card ⟨?_,?_⟩
  · exact monotone_filter_right _ fun _ _ he => he.trans h
  intro sub
  exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,h⟩))).2

theorem compress_valid (hr : Function.Injective r) :
    Function.Injective (compress r) ∧ ∀ i, compress r i < Fintype.card C := by
  constructor
  · intro i j h
    apply hr
    rcases lt_trichotomy (r i) (r j) with lt|eq|lt
    · exact False.elim ((compress_lt.mpr lt).ne h)
    · exact eq
    · exact False.elim ((compress_lt.mpr lt).ne h.symm)
  intro i
  rw [← card_univ]
  refine card_lt_card ⟨filter_subset _ _,fun h => ?_⟩
  exact lt_irrefl _ (mem_filter.mp (h (mem_univ i))).2

end Compression

/-- After dropping unanimous losers. X v is the favorite on ballot v. -/
structure Ballots (C : Type) where
  P : I → C → ℕ
  inj : ∀ v, Function.Injective (P v)
  X : I → C
  top : ∀ v j, P v (X v) ≤ P v j
  distinct : Function.Injective X
  split : ∀ i j, i ≠ j → ∃ v, P v i < P v j

namespace Ballots

variable (B : Ballots C)

abbrev Tail := {j : C // ∀ i, B.X i ≠ j}

def order (v : I) := compress (B.P v ∘ B.X)

def slot (j : C) : Slot := fun v i => decide (B.P v (B.X i) < B.P v j)

def σ (j : B.Tail) : Slot := B.slot j

def tailOrder (v : I) (j : B.Tail) := B.P v j

theorem tail_inj (v : I) : Function.Injective (B.tailOrder v) :=
  (B.inj v).comp Subtype.val_injective

theorem valid : Valid B.order :=
  fun i => compress_valid ((B.inj i).comp B.distinct)

theorem first (i : I) : B.order i i = 0 := by
  have hn (j : I) : ¬ B.P i (B.X j) < B.P i (B.X i) := (B.top i _).not_gt
  simp [order,compress,hn]

theorem place_eq (i : I) : B.slot (B.X i) = place B.order i := by
  funext v j
  simp [slot,place,order,compress_lt]

theorem allowed (j : B.Tail) : Allowed B.order (B.σ j) := by
  refine ⟨fun v => ?_,fun v k i h hi => ?_,fun i => ?_⟩
  · simpa [σ,slot] using lt_of_le_of_ne (B.top v j) ((B.inj v).ne (j.property v))
  · have le : B.P v (B.X k) ≤ B.P v (B.X i) :=
      le_of_not_gt fun h' => h.not_gt (compress_lt.mpr h')
    simp only [σ,slot,decide_eq_true_eq] at hi ⊢
    exact le.trans_lt hi
  obtain ⟨v,hv⟩ := B.split j (B.X i) (j.property i).symm
  exact ⟨v,by simp [σ,slot,hv.not_gt]⟩

theorem before_leader (v i : I) (j : B.Tail) :
    B.P v j < B.P v (B.X i) ↔ B.σ j v i = false := by
  have := (B.inj v).ne (j.property i)
  simp [σ,slot]
  omega

theorem front_initial (w : I) : Prefix.Initial (B.tailOrder w) (fun j => front (B.σ j) w) := by
  intro i j h hi k hk
  exact (B.before_leader _ _ _).mp (lt_trans h ((B.before_leader _ _ _).mpr (hi k hk)))

theorem slot_initial (v d : I) : Prefix.Initial (B.tailOrder v) (fun j => B.σ j v d = false) := by
  intro i j h hi
  exact (B.before_leader _ _ _).mp (lt_trans h ((B.before_leader _ _ _).mpr hi))

/-- The anchor's prefixes on both ballots must precede the recipient on v. -/
def reaches (v d : I) (i j : C) : Prop :=
  v ≠ d ∧ ∀ r, r ≠ d → ∀ k, B.P r k ≤ B.P r i → B.P v k < B.P v j

theorem reached_past {v d : I} {i j : C} (h : B.reaches v d i j) :
    past (B.slot j) v d :=
  ⟨h.1,fun k hk => by simpa [slot] using h.2 k hk (B.X k) (B.top k i)⟩

theorem reached_after {v d r : I} {i j : C} (h : B.reaches v d i j) (hr : r ≠ d) :
    B.P r i < B.P r j :=
  lt_of_not_ge fun hj => lt_irrefl _ (h.2 r hr j hj)

theorem wait {v w d : I} (tr : Three v w d) :
    Prefix.Wait (B.tailOrder v) (B.tailOrder w) (B.tailOrder d)
      (fun i j => B.reaches v d i j) := by
  refine ⟨fun _ _ h => B.reached_after h tr.jk,?_,fun _ _ h _ he => h.2 w tr.jk _ he⟩
  intro i j h
  have hv := B.reached_after h tr.ik
  have hw := B.reached_after h tr.jk
  obtain ⟨r,hr⟩ := B.split j i (fun he => hv.ne (congrArg (B.P v) he.symm))
  rcases tr.cases r with rfl|rfl|rfl
  · exact False.elim (hv.not_gt hr)
  · exact False.elim (hw.not_gt hr)
  exact hr

end Ballots

end TruthMines.MetricVoting.ThreeTypes

end
