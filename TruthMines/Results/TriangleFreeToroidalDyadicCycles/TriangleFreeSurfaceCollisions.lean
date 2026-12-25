module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfacePaths

/-!
# Local edge identifications in a pentagonal ring

The two hexagonal arcs in this scaffold are nonconsecutive around the pentagon.
Under proper face intersection their overlap is empty, one vertex, or an edge.
This file checks the 8-cycles forced by the relevant one-vertex overlaps and by
all possible shared edges, and transfers these local cycles to ambient graphs.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

/-- The Boolean adjacency after replacing each label by its class representative. -/
def collapsedEdge {n : ℕ} (edge : Fin n → Fin n → Bool)
    (representative : Fin n → Fin n) (u v : Fin n) : Bool :=
  (List.finRange n).any fun a =>
    (List.finRange n).any fun b =>
      decide (representative a = u) && decide (representative b = v) && edge a b

theorem collapsedEdge_sound {n : ℕ} {V : Type*} {G : SimpleGraph V}
    {edge : Fin n → Fin n → Bool} {representative : Fin n → Fin n}
    (f : Fin n → V) (hconst : ∀ a, f (representative a) = f a)
    (hEdge : ∀ a b, edge a b = true → G.Adj (f a) (f b))
    {u v : Fin n} (h : collapsedEdge edge representative u v = true) :
    G.Adj (f u) (f v) := by
  simp only [collapsedEdge, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a, _, b, _, ⟨ha, hb⟩, he⟩ := h
  have hreal : G.Adj (f (representative a)) (f (representative b)) := by
    simpa only [hconst] using hEdge a b he
  simpa only [ha, hb] using hreal

/-- The open part of an octagon is simple and its final vertex links back to its first. -/
abbrev CheckedOctagon {n : ℕ} (edge : Fin n → Fin n → Bool) (s t : Fin n)
    (vertices : List (Fin n)) : Prop :=
  CheckedPath edge s t vertices ∧ edge t s = true ∧ vertices.length = 8

private theorem path_start_not_mem_tail
    {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons h q =>
    have hn := hp.support_nodup
    change (_ :: q.support).Nodup at hn
    exact (List.nodup_cons.mp hn).1

theorem checkedOctagon_realizes {n : ℕ} {V : Type*} {G : SimpleGraph V}
    {edge : Fin n → Fin n → Bool} {s t : Fin n} {vertices : List (Fin n)}
    (f : Fin n → V) (hinj : ∀ a ∈ vertices, ∀ b ∈ vertices, f a = f b → a = b)
    (hEdge : ∀ a b, edge a b = true → G.Adj (f a) (f b))
    (hc : CheckedOctagon edge s t vertices) : HasCycleLength G 8 := by
  obtain ⟨p, hp, hpLen, _⟩ := checkedPath_realizes_on f hinj hEdge hc.1
  have hlink := hEdge t s hc.2.1
  let q := hlink.toWalk
  have hqLen : q.length = 1 := rfl
  have hpSeven : p.length = 7 := by have := hc.2.2; omega
  have hdisj : p.support.tail.Disjoint q.support.tail := by
    rw [List.disjoint_left]
    intro a ha hqa
    have hqa' : a ∈ [f s] := hqa
    have hh := List.mem_singleton.mp hqa'
    exact path_start_not_mem_tail p hp (hh ▸ ha)
  refine ⟨f s, p.append q, hp.isCycle_append hlink.isPath_toWalk hdisj (Or.inl (by omega)), ?_⟩
  rw [SimpleGraph.Walk.length_append, hpSeven, hqLen]

/-- The chart consists of a pentagon at vertices 0 to 4, spokes to 5 to 9,
and two length-three exterior arcs, from 5 to 6 and from 7 to 8. -/
def twoHexArcForward (a b : Fin 14) : Bool :=
  decide (a.val < 5 ∧ b.val = (a.val + 1) % 5) ||
  decide (a.val < 5 ∧ b.val = a.val + 5) ||
  decide ((a.val = 5 ∧ b.val = 10) ∨ (a.val = 10 ∧ b.val = 11) ∨
    (a.val = 11 ∧ b.val = 6) ∨ (a.val = 7 ∧ b.val = 12) ∨
    (a.val = 12 ∧ b.val = 13) ∨ (a.val = 13 ∧ b.val = 8))

def twoHexArcEdge (a b : Fin 14) : Bool := twoHexArcForward a b || twoHexArcForward b a

def firstHexArc : Fin 4 → Fin 14 := ![5, 10, 11, 6]
def secondHexArc : Fin 4 → Fin 14 := ![7, 12, 13, 8]

/-- The two index parameters specify a single overlap at positions `i` and `j+1`. -/
def singleContactRep (i j : Fin 3) (a : Fin 14) : Fin 14 :=
  if a = secondHexArc ⟨j.val + 1, by have := j.isLt; omega⟩ then
    firstHexArc ⟨i.val, by have := i.isLt; omega⟩
  else a

/-- Two consecutive vertices are identified along an edge in either orientation. -/
def edgeContactRep (reversed : Bool) (i j : Fin 2) (a : Fin 14) : Fin 14 :=
  if a = secondHexArc ⟨j.val + 1 + (if reversed then 1 else 0),
      by have := j.isLt; cases reversed <;> simp <;> omega⟩ then
    firstHexArc ⟨i.val, by have := i.isLt; omega⟩
  else if a = secondHexArc ⟨j.val + 1 + (if reversed then 0 else 1),
      by have := j.isLt; cases reversed <;> simp <;> omega⟩ then
    firstHexArc ⟨i.val + 1, by have := i.isLt; omega⟩
  else a

def oneContactOctagon : Fin 3 → Fin 3 → List (Fin 14) :=
  ![![[], [1, 2, 3, 8, 5, 10, 11, 6], [0, 1, 6, 11, 10, 5, 3, 4]],
    ![[0, 1, 2, 3, 8, 13, 10, 5], [0, 1, 6, 11, 10, 8, 3, 4], [0, 1, 2, 7, 12, 13, 10, 5]],
    ![[0, 1, 6, 11, 7, 2, 3, 4], [0, 1, 2, 3, 8, 11, 10, 5], []]]

def edgeContactOctagon : Bool → Fin 2 → Fin 2 → List (Fin 14)
  | false => ![![[0, 1, 6, 11, 10, 8, 3, 4], [1, 2, 7, 12, 5, 10, 11, 6]],
    ![[0, 1, 2, 3, 8, 11, 10, 5], [0, 4, 3, 2, 7, 12, 10, 5]]]
  | true => ![![[1, 2, 3, 8, 5, 10, 11, 6], [0, 1, 6, 11, 10, 5, 3, 4]],
    ![[0, 1, 6, 11, 7, 2, 3, 4], [0, 1, 2, 7, 12, 11, 10, 5]]]

abbrev CheckedCollapsedOctagon {n : ℕ} [NeZero n] (edge : Fin n → Fin n → Bool)
    (representative : Fin n → Fin n) (vertices : List (Fin n)) : Prop :=
  CheckedOctagon (collapsedEdge edge representative) (vertices.headD 0)
    (vertices.getLastD 0) vertices ∧ (∀ v ∈ vertices, representative v = v)

theorem single_contact_octagon_checked (i j : Fin 3)
    (h : 2 ≤ i.val + (j.val + 1) ∧ i.val + (j.val + 1) ≤ 4) :
    CheckedCollapsedOctagon twoHexArcEdge (singleContactRep i j) (oneContactOctagon i j) := by
  fin_cases i <;> fin_cases j
  all_goals first | decide | norm_num at h

theorem edge_contact_octagon_checked (reversed : Bool) (i j : Fin 2) :
    CheckedCollapsedOctagon twoHexArcEdge (edgeContactRep reversed i j)
      (edgeContactOctagon reversed i j) := by
  cases reversed <;> fin_cases i <;> fin_cases j <;> decide

theorem checked_collapsed_octagon_realizes {n : ℕ} [NeZero n] {V : Type*}
    {G : SimpleGraph V} {edge : Fin n → Fin n → Bool} {representative : Fin n → Fin n}
    {vertices : List (Fin n)} (f : Fin n → V)
    (hconst : ∀ a, f (representative a) = f a)
    (hsep : ∀ a b, f a = f b → representative a = representative b)
    (hEdge : ∀ a b, edge a b = true → G.Adj (f a) (f b))
    (row : CheckedCollapsedOctagon edge representative vertices) : HasCycleLength G 8 := by
  apply checkedOctagon_realizes f ?_ (fun a b h => collapsedEdge_sound f hconst hEdge h) row.1
  intro a ha b hb hab
  rw [← row.2 a ha, ← row.2 b hb]
  exact hsep a b hab

/-- An ambient realization of the chart with a forbidden single contact has an
8-cycle. Equality of images is required only to give equality of representatives. -/
theorem single_hex_contact_forces_C8 {V : Type*} {G : SimpleGraph V}
    (f : Fin 14 → V) (i j : Fin 3)
    (h : 2 ≤ i.val + (j.val + 1) ∧ i.val + (j.val + 1) ≤ 4)
    (hconst : ∀ a, f (singleContactRep i j a) = f a)
    (hsep : ∀ a b, f a = f b → singleContactRep i j a = singleContactRep i j b)
    (hEdge : ∀ a b, twoHexArcEdge a b = true → G.Adj (f a) (f b)) :
    HasCycleLength G 8 :=
  checked_collapsed_octagon_realizes f hconst hsep hEdge (single_contact_octagon_checked i j h)

theorem hex_contact_edge_forces_C8 {V : Type*} {G : SimpleGraph V}
    (f : Fin 14 → V) (reversed : Bool) (i j : Fin 2)
    (hconst : ∀ a, f (edgeContactRep reversed i j a) = f a)
    (hsep : ∀ a b, f a = f b → edgeContactRep reversed i j a = edgeContactRep reversed i j b)
    (hEdge : ∀ a b, twoHexArcEdge a b = true → G.Adj (f a) (f b)) :
    HasCycleLength G 8 :=
  checked_collapsed_octagon_realizes f hconst hsep hEdge
    (edge_contact_octagon_checked reversed i j)

end TruthMines.Results.TriangleFreeToroidalDyadicCycles
