import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Directed Graphs, Directed Girth, and Subdigraph Operations

Core definitions and structural lemmas for finite simple loopless directed graphs used across the
Caccetta–Häggkvist general girth development:

* `Digraph V`: loopless simple directed graph on vertex type `V` (digons `u → v → u` are permitted
  and form directed cycles of length `2`).
* `Digraph.IsWalk`, `Digraph.IsCycle`, `Digraph.HasCycleAtMost`: directed walks, simple directed
  cycles, and upper bounds on directed girth.
* `Digraph.exists_isCycle_le_of_closedWalk`: every nonempty closed directed walk contains a simple
  directed cycle of no greater length.
* `Digraph.IsThreeFree` and `Digraph.isThreeFree_iff`: equivalence between absence of directed
  cycles of length at most `3` and absence of digons and directed triangles.
* `Digraph.IsAcyclic` and `Digraph.exists_outDegree_eq_zero_of_isAcyclic`: existence of a sink in
  every nonempty finite acyclic digraph.
-/

namespace TruthMines.CaccettaHaggkvistGirth

/-- A loopless simple directed graph on vertex type `V`. Counter-parallel arcs (digons) are
allowed and constitute directed cycles of length `2`. -/
structure Digraph (V : Type*) where
  Adj : V → V → Prop
  loopless : ∀ v, ¬ Adj v v

namespace Digraph

variable {V : Type*}

/-- `D.IsWalk u v l` asserts that `l` records the sequence of step targets of a directed walk from
`u` to `v` in `D`, so the number of arcs in the walk equals `l.length`. -/
def IsWalk (D : Digraph V) : V → V → List V → Prop
  | u, v, [] => u = v
  | u, v, w :: l => D.Adj u w ∧ D.IsWalk w v l

theorem IsWalk.append {D : Digraph V} {u v w : V} {l₁ l₂ : List V}
    (h₁ : D.IsWalk u v l₁) (h₂ : D.IsWalk v w l₂) : D.IsWalk u w (l₁ ++ l₂) := by
  induction l₁ generalizing u with
  | nil =>
    simp only [IsWalk] at h₁
    subst h₁
    simpa using h₂
  | cons x t ih =>
    exact ⟨h₁.1, ih h₁.2⟩

theorem IsWalk.split {D : Digraph V} {u w : V} {l₁ l₂ : List V}
    (h : D.IsWalk u w (l₁ ++ l₂)) : ∃ v, D.IsWalk u v l₁ ∧ D.IsWalk v w l₂ := by
  induction l₁ generalizing u with
  | nil => exact ⟨u, rfl, h⟩
  | cons x t ih =>
    obtain ⟨v, h₁, h₂⟩ := ih h.2
    exact ⟨v, ⟨h.1, h₁⟩, h₂⟩

theorem IsWalk.getLast_eq {D : Digraph V} {u v : V} {l : List V}
    (hne : l ≠ []) (h : D.IsWalk u v l) : l.getLast hne = v := by
  induction l generalizing u with
  | nil => exact absurd rfl hne
  | cons x t ih =>
    cases t with
    | nil =>
      simp only [IsWalk] at h
      simp [h.2]
    | cons y t' =>
      simp only [List.getLast_cons (List.cons_ne_nil y t')]
      exact ih (List.cons_ne_nil y t') h.2

theorem IsWalk.map {W : Type*} {D : Digraph V} {D' : Digraph W} (f : V → W)
    (hf : ∀ x y, D.Adj x y → D'.Adj (f x) (f y)) {u v : V} {l : List V}
    (h : D.IsWalk u v l) : D'.IsWalk (f u) (f v) (l.map f) := by
  induction l generalizing u with
  | nil =>
    simp only [IsWalk] at h
    subst h
    rfl
  | cons x t ih =>
    exact ⟨hf u x h.1, ih h.2⟩

/-- `D.IsCycle c` asserts that `c` is the vertex list of a simple directed cycle in `D`. -/
def IsCycle (D : Digraph V) (c : List V) : Prop :=
  match c with
  | [] => False
  | u :: t => (u :: t).Nodup ∧ D.IsWalk u u (t ++ [u])

theorem IsCycle.two_le_length {D : Digraph V} {c : List V} (hc : D.IsCycle c) :
    2 ≤ c.length := by
  cases c with
  | nil => exact False.elim hc
  | cons u t =>
    cases t with
    | nil =>
      exact False.elim (D.loopless u hc.2.1)
    | cons v t' =>
      simp

theorem IsCycle.map_injective {W : Type*} {D : Digraph V} {D' : Digraph W} (f : V → W)
    (hinj : Function.Injective f) (hf : ∀ x y, D.Adj x y → D'.Adj (f x) (f y))
    {c : List V} (hc : D.IsCycle c) : D'.IsCycle (c.map f) := by
  cases c with
  | nil => exact False.elim hc
  | cons u t =>
    refine ⟨hc.1.map hinj, ?_⟩
    have hmap := hc.2.map f hf
    simpa [List.map_append] using hmap

/-- Every nonempty closed directed walk in `D` contains a simple directed cycle of length at most
the length of the walk. -/
theorem exists_isCycle_le_of_closedWalk {D : Digraph V} :
    ∀ {n : ℕ} {u : V} {l : List V}, l.length = n → l ≠ [] → D.IsWalk u u l →
      ∃ c, D.IsCycle c ∧ c.length ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro u l hlen hne hwalk
  obtain ⟨t, rfl⟩ : ∃ t, t ++ [u] = l := by
    refine ⟨l.dropLast, ?_⟩
    have hlast := hwalk.getLast_eq hne
    simpa [hlast] using List.dropLast_append_getLast hne
  classical
  by_cases hnd : (u :: t).Nodup
  · refine ⟨u :: t, ⟨hnd, hwalk⟩, ?_⟩
    simpa [List.length_append] using hlen.le
  · simp only [List.nodup_cons] at hnd
    by_cases hut : u ∈ t
    · obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem hut
      have hsplit : (t₁ ++ u :: t₂) ++ [u] = (t₁ ++ [u]) ++ (t₂ ++ [u]) := by
        simp [List.append_assoc]
      rw [hsplit] at hwalk
      obtain ⟨v, hw₁, _⟩ := hwalk.split
      have hne₁ : t₁ ++ [u] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil u [])
      have hvu : v = u := by
        have := hw₁.getLast_eq hne₁
        simpa using this.symm
      rw [hvu] at hw₁
      have hlt : (t₁ ++ [u]).length < n := by
        rw [← hlen]
        simp [List.length_append]
      obtain ⟨c, hc, hclen⟩ := ih _ hlt rfl hne₁ hw₁
      exact ⟨c, hc, hclen.trans hlt.le⟩
    · have htnd : ¬ t.Nodup := fun h => hnd ⟨hut, h⟩
      have hex : ∃ (a : List V) (w : V) (b c : List V), t = a ++ w :: b ++ w :: c := by
        clear hnd hut hwalk hne hlen ih u
        induction t with
        | nil => exact absurd List.nodup_nil htnd
        | cons x xs ihx =>
          rw [List.nodup_cons] at htnd
          by_cases hxm : x ∈ xs
          · obtain ⟨b, c, rfl⟩ := List.append_of_mem hxm
            exact ⟨[], x, b, c, rfl⟩
          · have hxs : ¬ xs.Nodup := fun h => htnd ⟨hxm, h⟩
            obtain ⟨a, w, b, c, rfl⟩ := ihx hxs
            exact ⟨x :: a, w, b, c, by simp [List.cons_append, List.append_assoc]⟩
      obtain ⟨a, w, b, c, rfl⟩ := hex
      have hdecomp : (a ++ w :: b ++ w :: c) ++ [u] =
          (a ++ [w]) ++ ((b ++ [w]) ++ (c ++ [u])) := by
        simp [List.append_assoc]
      rw [hdecomp] at hwalk
      obtain ⟨v₁, hw₁, hrest⟩ := hwalk.split
      have hnew₁ : a ++ [w] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil w [])
      have hv₁ : v₁ = w := by
        have := hw₁.getLast_eq hnew₁
        simpa using this.symm
      rw [hv₁] at hrest
      obtain ⟨v₂, hw₂, _⟩ := hrest.split
      have hnew₂ : b ++ [w] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil w [])
      have hv₂ : v₂ = w := by
        have := hw₂.getLast_eq hnew₂
        simpa using this.symm
      rw [hv₂] at hw₂
      have hlt : (b ++ [w]).length < n := by
        rw [← hlen]
        simp [List.length_append]
        omega
      obtain ⟨cyc, hcyc, hcyclen⟩ := ih _ hlt rfl hnew₂ hw₂
      exact ⟨cyc, hcyc, hcyclen.trans hlt.le⟩

/-- `D.HasCycleAtMost L` asserts that `D` contains a simple directed cycle of length at most `L`. -/
def HasCycleAtMost (D : Digraph V) (L : ℕ) : Prop :=
  ∃ c, D.IsCycle c ∧ c.length ≤ L

theorem HasCycleAtMost.mono {D : Digraph V} {L₁ L₂ : ℕ}
    (h : D.HasCycleAtMost L₁) (hle : L₁ ≤ L₂) : D.HasCycleAtMost L₂ := by
  obtain ⟨c, hc, hlen⟩ := h
  exact ⟨c, hc, hlen.trans hle⟩

/-- `D` is `3`-free if it has no directed cycle of length at most `3` (equivalently, neither digons
nor directed triangles). -/
def IsThreeFree (D : Digraph V) : Prop :=
  ¬ D.HasCycleAtMost 3

theorem IsThreeFree.not_adj_symm {D : Digraph V} (h : D.IsThreeFree) {u v : V}
    (huv : D.Adj u v) : ¬ D.Adj v u := by
  intro hvu
  have hne : u ≠ v := fun heq => D.loopless u (heq ▸ huv)
  apply h
  refine ⟨[u, v], ?_, by simp⟩
  exact ⟨by simp [hne], huv, hvu, rfl⟩

theorem IsThreeFree.not_triangle {D : Digraph V} (h : D.IsThreeFree) {u v w : V}
    (huv : D.Adj u v) (hvw : D.Adj v w) : ¬ D.Adj w u := by
  intro hwu
  have hw : D.IsWalk u u [v, w, u] := ⟨huv, hvw, hwu, rfl⟩
  obtain ⟨c, hc, hlen⟩ := exists_isCycle_le_of_closedWalk (n := 3) rfl (by simp) hw
  exact h ⟨c, hc, hlen⟩

theorem isThreeFree_iff {D : Digraph V} :
    D.IsThreeFree ↔
      (∀ u v, D.Adj u v → ¬ D.Adj v u) ∧
      (∀ u v w, D.Adj u v → D.Adj v w → ¬ D.Adj w u) := by
  constructor
  · intro h
    exact ⟨fun u v huv => h.not_adj_symm huv, fun u v w huv hvw => h.not_triangle huv hvw⟩
  · rintro ⟨hdig, htri⟩ ⟨c, hc, hlen⟩
    cases c with
    | nil => exact hc
    | cons u t =>
      cases t with
      | nil => exact D.loopless u hc.2.1
      | cons v t' =>
        cases t' with
        | nil => exact hdig u v hc.2.1 hc.2.2.1
        | cons w t'' =>
          cases t'' with
          | nil => exact htri u v w hc.2.1 hc.2.2.1 hc.2.2.2.1
          | cons z rest =>
            simp at hlen

/-- `D` is acyclic if it contains no simple directed cycle. -/
def IsAcyclic (D : Digraph V) : Prop :=
  ∀ c, ¬ D.IsCycle c

/-- Induced subdigraph on a subtype `{v : V // P v}`. -/
def induce (D : Digraph V) (P : V → Prop) : Digraph {v : V // P v} where
  Adj u v := D.Adj u.1 v.1
  loopless v := D.loopless v.1

theorem IsThreeFree.induce {D : Digraph V} (h : D.IsThreeFree) (P : V → Prop) :
    (D.induce P).IsThreeFree := by
  rw [isThreeFree_iff]
  exact ⟨fun u v huv => h.not_adj_symm huv, fun u v w huv hvw => h.not_triangle huv hvw⟩

theorem hasCycleAtMost_of_induce {D : Digraph V} {P : V → Prop} {L : ℕ}
    (h : (D.induce P).HasCycleAtMost L) : D.HasCycleAtMost L := by
  obtain ⟨c, hc, hlen⟩ := h
  refine ⟨c.map Subtype.val,
    hc.map_injective Subtype.val Subtype.val_injective (fun _ _ hxy => hxy), ?_⟩
  simpa using hlen

/-- Subdigraph obtained by deleting a set `X` of ordered vertex pairs from the arcs of `D`. -/
def deleteEdges (D : Digraph V) (X : Set (V × V)) : Digraph V where
  Adj u v := D.Adj u v ∧ (u, v) ∉ X
  loopless v h := D.loopless v h.1

theorem IsAcyclic.induce {D : Digraph V} (h : D.IsAcyclic) (P : V → Prop) :
    (D.induce P).IsAcyclic := by
  intro c hc
  exact h (c.map Subtype.val)
    (hc.map_injective Subtype.val Subtype.val_injective (fun _ _ hxy => hxy))

section IterateWalk

private def iterWalkList (f : V → V) : ℕ → V → List V
  | 0, _ => []
  | k + 1, u => f u :: iterWalkList f k (f u)

private theorem iterWalkList_length (f : V → V) (k : ℕ) (u : V) :
    (iterWalkList f k u).length = k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => simp [iterWalkList, ih]

private theorem isWalk_iterWalkList {D : Digraph V} (f : V → V) (hf : ∀ u, D.Adj u (f u)) :
    ∀ (k : ℕ) (u : V), D.IsWalk u (f^[k] u) (iterWalkList f k u)
  | 0, _ => rfl
  | k + 1, u => by
    simp only [iterWalkList, IsWalk, Function.iterate_succ_apply]
    exact ⟨hf u, isWalk_iterWalkList f hf k (f u)⟩

section Finite

variable [Fintype V]

/-- Out-neighborhood of `u` in `D`. -/
def outNeighbors (D : Digraph V) [DecidableRel D.Adj] (u : V) : Finset V :=
  Finset.univ.filter (D.Adj u)

/-- In-neighborhood of `u` in `D`. -/
def inNeighbors (D : Digraph V) [DecidableRel D.Adj] (u : V) : Finset V :=
  Finset.univ.filter (fun v => D.Adj v u)

/-- Out-degree of `u` in `D`. -/
def outDegree (D : Digraph V) [DecidableRel D.Adj] (u : V) : ℕ :=
  (D.outNeighbors u).card

/-- In-degree of `u` in `D`. -/
def inDegree (D : Digraph V) [DecidableRel D.Adj] (u : V) : ℕ :=
  (D.inNeighbors u).card

@[simp]
theorem mem_outNeighbors {D : Digraph V} [DecidableRel D.Adj] {u v : V} :
    v ∈ D.outNeighbors u ↔ D.Adj u v := by
  simp [outNeighbors]

@[simp]
theorem mem_inNeighbors {D : Digraph V} [DecidableRel D.Adj] {u v : V} :
    v ∈ D.inNeighbors u ↔ D.Adj v u := by
  simp [inNeighbors]

theorem not_mem_outNeighbors_self (D : Digraph V) [DecidableRel D.Adj] (u : V) :
    u ∉ D.outNeighbors u := by
  simp [D.loopless u]

theorem outDegree_lt_card [Nonempty V] (D : Digraph V) [DecidableRel D.Adj] (u : V) :
    D.outDegree u < Fintype.card V := by
  unfold outDegree
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.subset_univ _, ?_⟩
  intro heq
  have : u ∈ D.outNeighbors u := by
    rw [heq]
    exact Finset.mem_univ u
  exact D.not_mem_outNeighbors_self u this

theorem sum_inDegree_eq_sum_outDegree (D : Digraph V) [DecidableRel D.Adj] :
    (∑ u : V, D.inDegree u) = ∑ u : V, D.outDegree u := by
  have h1 : (∑ u : V, D.inDegree u) =
      ∑ u : V, ∑ v : V, if D.Adj v u then 1 else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [inDegree, inNeighbors, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  have h2 : (∑ u : V, D.outDegree u) =
      ∑ v : V, ∑ u : V, if D.Adj v u then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [outDegree, outNeighbors, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  rw [h1, h2, Finset.sum_comm]

/-- `D.HasMinOutDegree r` asserts that every vertex has out-degree at least `r`. -/
def HasMinOutDegree (D : Digraph V) [DecidableRel D.Adj] (r : ℕ) : Prop :=
  ∀ u : V, r ≤ D.outDegree u

/-- `D.IsOutRegular d` asserts that every vertex has out-degree equal to `d`. -/
def IsOutRegular (D : Digraph V) [DecidableRel D.Adj] (d : ℕ) : Prop :=
  ∀ u : V, D.outDegree u = d

/-- Every nonempty finite digraph in which every vertex has positive out-degree contains a simple
directed cycle (of length at most `Fintype.card V`). -/
theorem exists_isCycle_of_forall_outDegree_pos [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (hpos : ∀ u : V, 0 < D.outDegree u) : ∃ c, D.IsCycle c ∧ c.length ≤ Fintype.card V := by
  have hnext : ∀ u : V, ∃ v : V, D.Adj u v := by
    intro u
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (hpos u)
    exact ⟨v, D.mem_outNeighbors.mp hv⟩
  choose f hf using hnext
  let u₀ : V := Classical.arbitrary V
  let g : Fin (Fintype.card V + 1) → V := fun i => f^[i.val] u₀
  have hcard : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
  obtain ⟨i, j, hij, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hgeq.symm (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))
  have hd_pos : 0 < j.val - i.val := Nat.sub_pos_of_lt hlt
  have hd_le : j.val - i.val ≤ Fintype.card V := by omega
  have heq_iter : f^[j.val - i.val] (f^[i.val] u₀) = f^[i.val] u₀ := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact hgeq.symm
  have hw := isWalk_iterWalkList f hf (j.val - i.val) (f^[i.val] u₀)
  rw [heq_iter] at hw
  have hne : iterWalkList f (j.val - i.val) (f^[i.val] u₀) ≠ [] := by
    intro hnil
    have := iterWalkList_length f (j.val - i.val) (f^[i.val] u₀)
    rw [hnil] at this
    simp at this
    omega
  obtain ⟨c, hc, hclen⟩ := exists_isCycle_le_of_closedWalk
    (iterWalkList_length f (j.val - i.val) (f^[i.val] u₀)) hne hw
  exact ⟨c, hc, hclen.trans hd_le⟩

/-- Every nonempty finite acyclic digraph contains a sink (`outDegree = 0`). -/
theorem exists_outDegree_eq_zero_of_isAcyclic [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (hacyc : D.IsAcyclic) : ∃ u : V, D.outDegree u = 0 := by
  by_contra hno
  have hpos : ∀ u : V, 0 < D.outDegree u := fun u =>
    Nat.pos_of_ne_zero fun hz => hno ⟨u, hz⟩
  obtain ⟨c, hc, _⟩ := exists_isCycle_of_forall_outDegree_pos D hpos
  exact hacyc c hc

end Finite

end IterateWalk

end Digraph

end TruthMines.CaccettaHaggkvistGirth
