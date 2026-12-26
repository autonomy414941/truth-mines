module

public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lattice

/-!
# A uniform gap for antichains of count vectors

If the sum of the coordinates starts bounded and can grow by at
most a fixed factor, it cannot become arbitrarily large while the
vectors of different sizes remain incomparable. Use Dickson's lemma
to induct over downward closed sets and finiteness at each step
to get a uniform bound.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.OrbitReset

variable {r : ℕ}

abbrev Counts (r : ℕ) := Fin r → ℕ

def size (x : Counts r) := ∑ i, x i

private def shrinks (S T : Set (Counts r)) : Prop := S ⊂ T ∧ IsLowerSet S

private lemma shrinking_wf : WellFounded (@shrinks r) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨s,h⟩
  choose x hx ha using fun i => Set.exists_of_ssubset (h i).1
  obtain ⟨i,j,hij,he⟩ := wellQuasiOrdered_le x
  have hm : Antitone s := antitone_nat_of_succ_le fun i => (h i).1.1
  exact ha i ((h i).2 he (hm hij (hx j)))

private lemma bounded_counts (b : ℕ) : {x : Counts r | size x ≤ b}.Finite := by
  apply Set.Finite.subset (Set.Finite.pi (fun _ : Fin r => Set.finite_Iic b))
  intro x hx i _
  exact le_trans (single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)) hx

private lemma gap_in (d : ℕ) (S : Set (Counts r)) (hs : IsLowerSet S) (b : ℕ) :
    ∃ B, b ≤ B ∧ ∀ P : Set (Counts r),
      (∀ m, b ≤ m → m ≤ B → ∃ x ∈ S, x ∈ P ∧ m < size x ∧ size x ≤ d*m) →
      ∃ x ∈ P, ∃ y ∈ P, x ≤ y ∧ size x < size y := by
  induction S using shrinking_wf.induction generalizing b with
  | h S ih =>
    let T := {x ∈ S | size x ≤ d*b}
    have hf : T.Finite := (bounded_counts (d*b)).subset (fun _ h => h.2)
    let _ := hf.fintype
    let smaller (x : T) := {y ∈ S | ¬ x.val ≤ y}
    have hsmall (x : T) : IsLowerSet (smaller x) := by
      intro y z hzy hy
      exact ⟨hs hzy hy.1,fun h => hy.2 (h.trans hzy)⟩
    have hl (x : T) : shrinks (smaller x) S :=
      ⟨⟨fun _ h => h.1,fun h => (h x.property.1).2 le_rfl⟩,hsmall x⟩
    choose N hn he using (fun x : T => ih _ (hl x) (hsmall x) (d*b))
    obtain ⟨M,hM⟩ := Finite.bddAbove_range N
    refine ⟨max b M,le_max_left ..,?_⟩
    intro P hP
    obtain ⟨x,hx,hxp,hx',hxb⟩ := hP b le_rfl (le_max_left ..)
    let u : T := ⟨x,hx,hxb⟩
    by_contra hn'
    apply hn'
    apply he u P
    intro m hm hm'
    have hbm : b ≤ m := by omega
    obtain ⟨y,hy,hyp,hmy,hyb⟩ := hP m hbm (hm'.trans
      ((hM (Set.mem_range_self u)).trans (le_max_right ..)))
    exact ⟨y,⟨hy,fun h => hn' ⟨x,hxp,y,hyp,h,hxb.trans_lt (hm.trans_lt hmy)⟩⟩,hyp,hmy,hyb⟩

theorem profile_gap (r d b : ℕ) :
    ∃ B, b ≤ B ∧ ∀ P : Set (Counts r),
      (∀ m, b ≤ m → m ≤ B → ∃ x ∈ P, m < size x ∧ size x ≤ d*m) →
      ∃ x ∈ P, ∃ y ∈ P, x ≤ y ∧ size x < size y := by
  obtain ⟨B,hB,H⟩ := gap_in d (Set.univ : Set (Counts r)) (by intro _ _ _ _; trivial) b
  refine ⟨B,hB,fun P hP => H P ?_⟩
  intro m hm hm'
  obtain ⟨x,hx,he⟩ := hP m hm hm'
  exact ⟨x,Set.mem_univ _,hx,he⟩

end TruthMines.Results.OrbitReset
