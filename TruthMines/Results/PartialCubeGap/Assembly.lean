module

public import TruthMines.Results.PartialCubeGap.Chains
public import TruthMines.Results.PartialCubeGap.Seed
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod

/-!
# Joining copies of the five-site graph

Each line has a block of five coordinates. A point prescribes a row
of the graph on each line, empty away from its incidences. Distinct
points use at most one common line.

Take the local graphs and the following rows for each point. On each
block the row lies on a chosen increasing path to the prescription.
After any unfinished block there is at most one nonempty block.
This permits shrinking to any chosen block.
-/

@[expose] public section

namespace TruthMines.Results.PartialCubeGap

open Finset

structure Plan (P I : Type) where
  target : P → I → Finset Bit
  good : ∀ p i, target p i ∈ seed
  sparse : ∀ p q i j, (target p i).Nonempty → (target q i).Nonempty →
    (target p j).Nonempty → (target q j).Nonempty → i ≠ j → p = q

namespace Plan

variable {P I : Type} (L : Plan P I)

noncomputable def chain (p : P) (i : I) :=
  Classical.choice (chain_exists steps_seed empty_seed _ (L.good p i))

variable [Fintype I] [DecidableEq I]

noncomputable def order (i : I) := Fintype.equivFin I i

structure Along (p : P) (s : Finset (I × Bit)) : Prop where
  path : ∀ i, part s i ∈ (L.chain p i).rows
  early : ∀ i j k, order i < order j → order j < order k →
    (part s j).Nonempty → (part s k).Nonempty → part s i = L.target p i

noncomputable def graph (L : Plan P I) : Finset (Finset (I × Bit)) := by
  classical
  exact univ.filter fun s => (∃ i : I, ∃ t ∈ seed, s = t.map (atLine i)) ∨
    ∃ p, L.Along p s

variable {L} {p q : P} {s t : Finset (I × Bit)} {i j : I}

theorem mem_graph : s ∈ L.graph ↔
    (∃ i : I, ∃ u ∈ seed, s = u.map (atLine i)) ∨ ∃ p, L.Along p s := by
  classical
  simp [graph]

theorem local_mem (L : Plan P I) (i : I) {u : Finset Bit} (h : u ∈ seed) :
    u.map (atLine i) ∈ L.graph := mem_graph.mpr (.inl ⟨i,u,h,rfl⟩)

theorem Along.mem (h : L.Along p s) : s ∈ L.graph := mem_graph.mpr (.inr ⟨p,h⟩)

theorem Along.bound (h : L.Along p s) (i : I) : part s i ⊆ L.target p i :=
  (L.chain p i).bound _ (h.path i)

theorem projected (h : s ∈ L.graph) (i : I) : part s i ∈ seed := by
  rcases mem_graph.mp h with ⟨j,u,hu,rfl⟩ | ⟨p,hp⟩
  · by_cases hi : i = j
    · rwa [hi, part_line]
    rw [part_line_of_ne _ hi]
    exact empty_seed
  exact (L.chain p i).sub (hp.path i)

theorem Along.same (hs : L.Along p s) (ht : L.Along q t)
    (hi : (part s i).Nonempty) (hi' : (part t i).Nonempty)
    (hj : (part s j).Nonempty) (hj' : (part t j).Nonempty) (hne : i ≠ j) :
    p = q :=
  L.sparse p q i j (hi.mono (hs.bound i)) (hi'.mono (ht.bound i))
    (hj.mono (hs.bound j)) (hj'.mono (ht.bound j)) hne

theorem two_blocks (h : s ∈ L.graph) (hi : (part s i).Nonempty)
    (hj : (part s j).Nonempty) (hne : i ≠ j) : ∃ p, L.Along p s := by
  rcases mem_graph.mp h with ⟨k,u,_,rfl⟩ | h
  · by_cases e : i = k
    · exact (hj.ne_empty (part_line_of_ne _ (e ▸ hne.symm))).elim
    exact (hi.ne_empty (part_line_of_ne _ e)).elim
  exact h

noncomputable def point (L : Plan P I) (p : P) : Finset (I × Bit) :=
  univ.filter fun x => x.2 ∈ L.target p x.1

@[simp] theorem part_point (L : Plan P I) (p : P) (i : I) :
    part (L.point p) i = L.target p i := by ext; simp [point]

theorem point_mem (L : Plan P I) (p : P) : L.point p ∈ L.graph := by
  apply Along.mem (p := p)
  exact ⟨fun i => by rw [part_point]; exact (L.chain p i).top, fun i _ _ _ _ _ _ =>
    part_point L p i⟩

end Plan

end TruthMines.Results.PartialCubeGap
