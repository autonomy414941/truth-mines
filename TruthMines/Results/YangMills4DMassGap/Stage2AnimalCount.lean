/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

/-! # Fixed-size connected animal cover with a uniform degree bound

The growth enumeration need not be injective. For a fixed target size
it is enough to bound the cardinality of its actual image by a constant
times the number of vertices. No probabilistic independence is used.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.Stage2

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The finite one-step frontier, with already used vertices removed. -/
def growthFrontier (ng : V → Finset V) (s : Finset V) : Finset V :=
  (s.biUnion ng) \ s

/-- Actual finite sets obtained by adding one new boundary vertex. -/
def growOnce (ng : V → Finset V) (s : Finset V) : Finset (Finset V) :=
  (growthFrontier ng s).image (fun v => insert v s)

/-- Enumerate animals of size n+1 by actual connected vertex additions. -/
def grownAnimals (ng : V → Finset V) : ℕ → Finset (Finset V)
  | 0 => (univ : Finset V).image (fun v => {v})
  | n+1 => (grownAnimals ng n).biUnion (growOnce ng)

theorem grownAnimals_card (ng : V → Finset V) (n : ℕ) :
    ∀ s ∈ grownAnimals ng n, s.card=n+1 := by
  induction n with
  | zero =>
    intro s hs
    obtain ⟨v,_,rfl⟩ := mem_image.mp hs
    simp
  | succ n ih =>
    intro s hs
    obtain ⟨t,ht,hu⟩ := mem_biUnion.mp hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [card_insert_of_notMem (mem_sdiff.mp hv).2,ih t ht]

theorem grownAnimals_count (ng : V → Finset V) (D : ℕ)
    (hD : ∀ v, (ng v).card≤D) (n : ℕ) :
    (grownAnimals ng n).card ≤ Fintype.card V * (D^n*n.factorial) := by
  induction n with
  | zero =>
    simpa [grownAnimals] using (card_image_le (s:=(univ : Finset V)) (f:=fun v=>({v}:Finset V)))
  | succ n ih =>
    have hg (s : Finset V) (hs : s∈grownAnimals ng n) :
        (growOnce ng s).card ≤ (n+1)*D := by
      unfold growOnce growthFrontier
      exact card_image_le.trans ((card_le_card sdiff_subset).trans
        ((card_biUnion_le_card_mul s ng D (fun v _=>hD v)).trans_eq
          (by rw [grownAnimals_card ng n s hs])))
    calc
      _ ≤ (grownAnimals ng n).card*((n+1)*D) :=
        card_biUnion_le_card_mul _ _ _ hg
      _ ≤ (Fintype.card V * (D^n*n.factorial))*((n+1)*D) :=
        Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,Nat.factorial_succ]; ring

omit [Fintype V] in
/-- A walk that starts inside and ends outside a set crosses a genuine
edge leaving that set. -/
private theorem walk_crosses {G : SimpleGraph V} (s : Set V)
    {u v : V} (p : G.Walk u v) (hu : u∈s) (hv : v∉s) :
    ∃ a∈s, ∃ b∉s, G.Adj a b := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab p ih =>
    by_cases hb : b∈s
    · exact ih hb hv
    · exact ⟨a,hu,b,hb,hab⟩

/-- Connected actual graph sets of cardinality at least n+1 contain
a set in the fixed-size growth enumeration. -/
theorem connected_contains_grown (G : SimpleGraph V) (ng : V → Finset V)
    (hng : ∀ a b, G.Adj a b → b∈ng a)
    (C : Finset V) (hc : (G.induce (C : Set V)).Connected)
    (n : ℕ) (hn : n+1≤C.card) :
    ∃ s∈grownAnimals ng n, s⊆C := by
  induction n with
  | zero =>
    obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0<C.card)
    exact ⟨{v},mem_image.mpr ⟨v,mem_univ _,rfl⟩,singleton_subset_iff.mpr hv⟩
  | succ n ih =>
    obtain ⟨s,hs,hsub⟩ := ih (by omega)
    have hcard := grownAnimals_card ng n s hs
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0<s.card)
    have hnot : ¬ C⊆s := by intro h; have := card_le_card h; omega
    obtain ⟨v,hv,hvs⟩ := not_subset.mp hnot
    let a : C := ⟨u,hsub hu⟩
    let b : C := ⟨v,hv⟩
    obtain ⟨p⟩ := hc a b
    obtain ⟨a',ha',b',hb',hab⟩ :=
      walk_crosses (G:=G.induce (C : Set V)) {x : C | (x:V)∈s} p hu hvs
    have hng' : (b':V)∈ng a' := hng _ _ hab
    refine ⟨insert (b':V) s,mem_biUnion.mpr ⟨s,hs,mem_image.mpr ⟨(b':V),?_,rfl⟩⟩,
      insert_subset b'.property hsub⟩
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a',ha',hng'⟩,hb'⟩

end TruthMines.Results.YangMills4DMassGap.Stage2
