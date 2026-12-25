module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurface

/-!
# Path witnesses for the triangle-free surface proof

Every row lists an actual simple path in a fixed labeled scaffold. These rows address
contacts from the outside of a pentagonal ring and contacts at the rim of a degree-four
vertex. The results here verify the paths, not that an arbitrary surface graph contains
the indicated scaffold with the required disjointness.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

/-- A checkable path certificate using adjacency between consecutive indices. -/
abbrev CheckedPath {n : ℕ} (edge : Fin n → Fin n → Bool) (s t : Fin n)
    (path : List (Fin n)) : Prop :=
  path.head? = some s ∧ path.getLast? = some t ∧ path.Nodup ∧
    (∀ i : Fin (path.length - 1),
      edge (path.get ⟨i.val, by have := i.isLt; omega⟩)
        (path.get ⟨i.val + 1, by have := i.isLt; omega⟩) = true)

/-- The numerical witness combines with an externally disjoint path of length `outside`. -/
abbrev ClosesDyadic {n : ℕ} (edge : Fin n → Fin n → Bool) (s t : Fin n) (outside : ℕ)
    (path : List (Fin n)) : Prop :=
  CheckedPath edge s t path ∧
    (path.length - 1 + outside = 8 ∨ path.length - 1 + outside = 16)

def pentagonRingForward (closed : Bool) (u v : Fin 20) : Bool :=
  decide (u.val < 5 ∧ v.val < 5 ∧ (u.val + 1) % 5 = v.val) ||
  decide (u.val < 5 ∧ v.val = 5 + 3 * u.val) ||
  decide (5 ≤ u.val ∧ 5 ≤ v.val ∧ (closed = true ∨ 8 ≤ u.val) ∧
    v.val = 5 + (u.val - 4) % 15)

/-- The inner vertices are 0 through 4. The outer rim runs from 5 through 19.
If the first exterior arc is omitted then the edges 5–6, 6–7, and 7–8 are absent. -/
def pentagonRingEdge (closed : Bool) (u v : Fin 20) : Bool :=
  pentagonRingForward closed u v || pentagonRingForward closed v u

def fiveHexContactPath : Fin 8 → Fin 3 → List (Fin 20) :=
  ![![[19, 5, 0, 1, 2, 11, 10, 9], [19, 5, 0, 4, 17, 16, 15, 14, 13, 12, 11, 2, 1, 8, 9], [19, 5, 0, 1, 8, 9]],
    ![[19, 5, 0, 4, 3, 2, 11, 10], [19, 5, 0, 1, 2, 11, 10], [19, 5, 0, 4, 3, 14, 13, 12, 11, 2, 1, 8, 9, 10]],
    ![[19, 5, 0, 1, 8, 9, 10, 11], [19, 5, 0, 4, 3, 2, 11], [19, 5, 0, 1, 2, 11]],
    ![[19, 5, 0, 4, 3, 2, 11, 12], [19, 5, 0, 1, 2, 11, 12], [19, 5, 6, 7, 8, 1, 0, 4, 17, 16, 15, 14, 13, 12]],
    ![[19, 5, 0, 1, 2, 3, 14, 13], [19, 5, 0, 4, 3, 14, 13], [19, 5, 6, 7, 8, 1, 2, 3, 4, 17, 16, 15, 14, 13]],
    ![[19, 5, 0, 4, 17, 16, 15, 14], [19, 5, 0, 1, 2, 3, 14], [19, 5, 0, 4, 3, 14]],
    ![[19, 5, 0, 1, 2, 3, 14, 15], [19, 5, 0, 4, 3, 14, 15], [19, 5, 0, 1, 2, 11, 12, 13, 14, 3, 4, 17, 16, 15]],
    ![[19, 5, 0, 4, 3, 14, 15, 16], [19, 5, 0, 1, 8, 9, 10, 11, 12, 13, 14, 3, 4, 17, 16], [19, 5, 0, 4, 17, 16]]]

def fourHexContactPath : Fin 5 → Fin 3 → List (Fin 20) :=
  ![![[5, 0, 1, 2, 3, 4, 17, 16], [5, 0, 4, 3, 14, 15, 16], [5, 0, 1, 8, 9, 10, 11, 12, 13, 14, 3, 4, 17, 16]],
    ![[5, 19, 18, 17, 4, 3, 14, 15], [5, 0, 1, 2, 3, 14, 15], [5, 0, 4, 3, 14, 15]],
    ![[5, 0, 1, 2, 11, 12, 13, 14], [5, 0, 4, 17, 16, 15, 14], [5, 0, 1, 2, 3, 14]],
    ![[5, 0, 4, 3, 2, 11, 12, 13], [5, 0, 1, 2, 3, 14, 13], [5, 0, 4, 3, 14, 13]],
    ![[5, 0, 1, 2, 3, 14, 13, 12], [5, 0, 4, 3, 2, 11, 12], [5, 0, 1, 2, 11, 12]]]

/-- Contacts with positions 4 through 11 on the all-hexagonal outer rim forbid
each external segment of length 1, 2, or 3. -/
theorem five_hex_contact_paths (i : Fin 8) (j : Fin 3) :
    ClosesDyadic (pentagonRingEdge true) 19 ⟨9 + i.val, by have := i.isLt; omega⟩
      (j.val + 1) (fiveHexContactPath i j) := by
  fin_cases i <;> fin_cases j <;> decide

/-- When the first exterior arc is absent, the contact sites are numbered
backwards from vertex 5, beginning at outer-rim position 11. -/
theorem four_hex_contact_paths (i : Fin 5) (j : Fin 3) :
    ClosesDyadic (pentagonRingEdge false) 5 ⟨16 - i.val, by omega⟩
      (j.val + 1) (fourHexContactPath i j) := by
  fin_cases i <;> fin_cases j <;> decide

def semiNeighborPaths : Fin 4 → List (Fin 20) := ![[19, 5, 0, 4, 3, 14, 13, 12, 11, 2, 1, 8, 7, 6], [19, 18, 17, 4, 0, 1, 2, 11, 10, 9, 8, 7, 6], [19, 5, 0, 4, 3, 2, 11, 10, 9, 8, 7, 6], [19, 5, 0, 4, 3, 2, 1, 8, 7, 6]]

def semiNeighborArcLengths : Fin 4 → ℕ := ![3, 4, 5, 7]

/-- If the exterior arc of the semi-neighbor never touches the rim internally,
the four candidate face lengths yield a cycle of length 16. -/
theorem all_hex_semineighbor_paths (i : Fin 4) :
    CheckedPath (pentagonRingEdge true) 19 6 (semiNeighborPaths i) ∧
      (semiNeighborPaths i).length - 1 + semiNeighborArcLengths i = 16 := by
  fin_cases i <;> decide

def soleLongNeighborPaths : Fin 2 → List (Fin 20) :=
  ![[5, 0, 4, 17, 16, 15, 14, 3, 2, 11, 10, 9, 8], [5, 0, 4, 3, 14, 13, 12, 11, 2, 1, 8]]

/-- The remaining 7- and 9-face cases use exterior arcs of length 4 and 6. -/
theorem four_hex_neighbor_paths (i : Fin 2) :
    CheckedPath (pentagonRingEdge false) 5 8 (soleLongNeighborPaths i) ∧
      (soleLongNeighborPaths i).length - 1 + (4 + 2 * i.val) = 16 := by
  fin_cases i <;> decide

def hubRimForward (u v : Fin 15) : Bool :=
  decide (u.val < 14 ∧ v.val = (u.val + 1) % 14) ||
  decide (u.val = 14 ∧ (v.val = 0 ∨ v.val = 3 ∨ v.val = 7 ∨ v.val = 10))

/-- The boundary of four faces has fourteen vertices, and vertex 14 is their hub. -/
def hubRimEdge (u v : Fin 15) : Bool := hubRimForward u v || hubRimForward v u

def hubFromA : Fin 6 → Fin 2 → List (Fin 15) :=
  ![![[1, 2, 3, 14, 7, 6, 5, 4], [1, 0, 14, 7, 6, 5, 4]],
    ![[], [1, 2, 3, 14, 7, 6, 5]],
    ![[1, 0, 14, 10, 9, 8, 7, 6], [1, 0, 14, 3, 4, 5, 6]],
    ![[1, 0, 13, 12, 11, 10, 14, 7], [1, 0, 14, 10, 9, 8, 7]],
    ![[1, 0, 13, 12, 11, 10, 9, 8], [1, 2, 3, 14, 10, 9, 8]],
    ![[], [1, 0, 13, 12, 11, 10, 9]]]

def hubFromJ : Fin 6 → Fin 2 → List (Fin 15) :=
  ![![[], [13, 0, 14, 7, 6, 5, 4]],
    ![[13, 12, 11, 10, 14, 3, 4, 5], [13, 0, 1, 2, 3, 4, 5]],
    ![[13, 0, 1, 2, 3, 4, 5, 6], [13, 0, 14, 3, 4, 5, 6]],
    ![[13, 0, 14, 3, 4, 5, 6, 7], [13, 0, 1, 2, 3, 14, 7]],
    ![[13, 0, 1, 2, 3, 14, 7, 8], [13, 12, 11, 10, 14, 7, 8]],
    ![[13, 0, 1, 2, 3, 14, 10, 9], [13, 12, 11, 10, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]]

/-- Near one corner of the rim only its sites 5 and 9 can accept a length-one
contact. No site can accept a length-two contact. -/
theorem hub_rim_paths_from_a (i : Fin 6) (j : Fin 2)
    (allowed : ¬ (j.val = 0 ∧ (i.val = 1 ∨ i.val = 5))) :
    ClosesDyadic hubRimEdge 1 ⟨4 + i.val, by have := i.isLt; omega⟩
      (j.val + 1) (hubFromA i j) := by
  fin_cases i <;> fin_cases j
  all_goals first | decide | exact False.elim (allowed (by decide))

/-- On the other side, only site 4 can accept a length-one contact. -/
theorem hub_rim_paths_from_j (i : Fin 6) (j : Fin 2)
    (allowed : ¬ (j.val = 0 ∧ i.val = 0)) :
    ClosesDyadic hubRimEdge 13 ⟨4 + i.val, by have := i.isLt; omega⟩
      (j.val + 1) (hubFromJ i j) := by
  fin_cases i <;> fin_cases j
  all_goals first | decide | exact False.elim (allowed (by decide))

theorem hub_rim_length_three_contacts :
    ClosesDyadic hubRimEdge 13 5 3 [13, 0, 14, 3, 4, 5] ∧
    ClosesDyadic hubRimEdge 13 9 3 [13, 0, 14, 7, 8, 9] := by
  decide

/-- An injective realization of a certificate in a graph gives a genuine simple walk
with the listed support and the expected length. -/
theorem checkedPath_realizes_on {n : ℕ} {V : Type*} {G : SimpleGraph V}
    {edge : Fin n → Fin n → Bool} {s t : Fin n} {path : List (Fin n)}
    (f : Fin n → V) (hinj : ∀ a ∈ path, ∀ b ∈ path, f a = f b → a = b)
    (hEdge : ∀ u v, edge u v = true → G.Adj (f u) (f v))
    (hc : CheckedPath edge s t path) :
    ∃ w : G.Walk (f s) (f t), w.IsPath ∧ w.length = path.length - 1 ∧
      w.support = path.map f := by
  obtain ⟨hs, ht, hnodup, hlinks⟩ := hc
  have hne : path.map f ≠ [] := by
    intro he
    have hhead := congrArg List.head? he
    simp [List.head?_map, hs] at hhead
  have hhead : (path.map f).head hne = f s := by
    have h : (path.map f).head? = some (f s) := by simp [List.head?_map, hs]
    rw [List.head?_eq_some_head hne] at h
    exact Option.some.inj h
  have hlast : (path.map f).getLast hne = f t := by
    have h : (path.map f).getLast? = some (f t) := by simp [List.getLast?_map, ht]
    rw [List.getLast?_eq_some_getLast hne] at h
    exact Option.some.inj h
  have hchain : (path.map f).IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i + 1 < path.length := by simpa using hi
    have hk : i < path.length - 1 := by omega
    simpa only [List.getElem_map, List.get_eq_getElem] using hEdge _ _ (hlinks ⟨i, hk⟩)
  rw [← hhead, ← hlast]
  refine ⟨SimpleGraph.Walk.ofSupport _ hne hchain, ?_, by simp, by simp⟩
  apply SimpleGraph.Walk.IsPath.mk'
  simpa only [SimpleGraph.Walk.support_ofSupport] using hnodup.map_on hinj

/-- An embedding of a scaffold realizes all of its checked paths. -/
theorem checkedPath_realizes {n : ℕ} {V : Type*} {G : SimpleGraph V}
    {edge : Fin n → Fin n → Bool} {s t : Fin n} {path : List (Fin n)}
    (f : Fin n → V) (hinj : Function.Injective f)
    (hEdge : ∀ u v, edge u v = true → G.Adj (f u) (f v))
    (hc : CheckedPath edge s t path) :
    ∃ w : G.Walk (f s) (f t), w.IsPath ∧ w.length = path.length - 1 ∧
      w.support = path.map f :=
  checkedPath_realizes_on f (fun _ _ _ _ h => hinj h) hEdge hc

/-- Gluing a realized witness to an externally disjoint path produces a true cycle.
The disjointness of the two tails allows the shared pair of endpoints. -/
theorem checkedPath_closes_external {n : ℕ} {V : Type*} {G : SimpleGraph V}
    {edge : Fin n → Fin n → Bool} {s t : Fin n} {path : List (Fin n)}
    (f : Fin n → V) (hinj : Function.Injective f)
    (hEdge : ∀ u v, edge u v = true → G.Adj (f u) (f v))
    (outside : G.Walk (f t) (f s)) (hout : outside.IsPath)
    (hdisj : (path.map f).tail.Disjoint outside.support.tail)
    (hc : ClosesDyadic edge s t outside.length path) : HasShortDyadicCycle G := by
  obtain ⟨inside, hpath, hlen, hsupport⟩ := checkedPath_realizes f hinj hEdge hc.1
  have hlength : inside.length + outside.length = 8 ∨
      inside.length + outside.length = 16 := by simpa only [hlen] using hc.2
  have hlong : 1 < inside.length ∨ 1 < outside.length := by omega
  have hcycle := hpath.isCycle_append hout (by simpa only [hsupport] using hdisj) hlong
  rcases hlength with h | h
  · exact Or.inr (Or.inl ⟨f s, inside.append outside, hcycle, by simpa using h⟩)
  · exact Or.inr (Or.inr ⟨f s, inside.append outside, hcycle, by simpa using h⟩)

private theorem checked_start_not_mem_tail
    {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons h q =>
    have hn := hp.support_nodup
    change (_ :: q.support).Nodup at hn
    exact (List.nodup_cons.mp hn).1

/-- A checked simple path together with a closing dart produces the listed cycle
in an ambient realization. Injectivity is required only on the chosen vertices. -/
theorem checkedPath_close_edge {n : ℕ} {V : Type*} {G : SimpleGraph V}
    {edge : Fin n → Fin n → Bool} {s t : Fin n} {vertices : List (Fin n)}
    (f : Fin n → V) (hinj : ∀ a ∈ vertices, ∀ b ∈ vertices, f a = f b → a = b)
    (hEdge : ∀ a b, edge a b = true → G.Adj (f a) (f b))
    (hp : CheckedPath edge s t vertices) (hlink : edge t s = true)
    (hlen : 3 ≤ vertices.length) : HasCycleLength G vertices.length := by
  obtain ⟨p, hp, hpLen, _⟩ := checkedPath_realizes_on f hinj hEdge hp
  have hadj := hEdge t s hlink
  let q := hadj.toWalk
  have hqLen : q.length = 1 := rfl
  have hpLong : 1 < p.length := by omega
  have hdisj : p.support.tail.Disjoint q.support.tail := by
    rw [List.disjoint_left]
    intro a ha hqa
    have hqa' : a ∈ [f s] := hqa
    have hh := List.mem_singleton.mp hqa'
    exact checked_start_not_mem_tail p hp (hh ▸ ha)
  refine ⟨f s, p.append q, hp.isCycle_append hadj.isPath_toWalk hdisj (Or.inl hpLong), ?_⟩
  rw [SimpleGraph.Walk.length_append, hpLen, hqLen]
  omega

end TruthMines.Results.TriangleFreeToroidalDyadicCycles
