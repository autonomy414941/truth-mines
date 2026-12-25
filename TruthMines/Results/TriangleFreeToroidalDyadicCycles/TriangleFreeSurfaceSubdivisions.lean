module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurface

/-!
# Subdividing a cyclic boundary by exterior arcs

Replace each oriented boundary edge by a path between the same endpoints.
Pairwise disjoint tails suffice to show the replacement is a cycle. A
pentagon detour in place of an edge contributes three extra steps.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

def expandWalk {V : Type*} {G : SimpleGraph V}
    (rep : (d : G.Dart) → G.Walk d.fst d.snd) {u v : V} : G.Walk u v → G.Walk u v
  | .nil => .nil
  | .cons h q => (rep ⟨(_, _), h⟩).append (expandWalk rep q)

theorem expandWalk_length {V : Type*} {G : SimpleGraph V}
    (rep : (d : G.Dart) → G.Walk d.fst d.snd) {u v : V} (p : G.Walk u v) :
    (expandWalk rep p).length = (p.darts.map fun d => (rep d).length).sum := by
  induction p with
  | nil => rfl
  | cons h q ih => simp [expandWalk, SimpleGraph.Walk.length_append, SimpleGraph.Walk.darts, ih]

theorem expandWalk_tail_support {V : Type*} {G : SimpleGraph V}
    (rep : (d : G.Dart) → G.Walk d.fst d.snd) {u v : V} (p : G.Walk u v) :
    (expandWalk rep p).support.tail = p.darts.flatMap fun d => (rep d).support.tail := by
  induction p with
  | nil => rfl
  | cons h q ih =>
      simp [expandWalk, SimpleGraph.Walk.tail_support_append, SimpleGraph.Walk.darts, ih]

theorem cycle_of_supportTail_nodup {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hs : p.support.tail.Nodup) (hLen : 3 ≤ p.length) : p.IsCycle := by
  refine SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.2 ⟨?_, hLen⟩
  apply SimpleGraph.Walk.IsPath.mk'
  cases p with
  | nil => simp
  | cons h q =>
    simpa only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.tail_cons, SimpleGraph.Walk.support_copy,
      SimpleGraph.Walk.support_cons, List.tail_cons] using hs

theorem expanded_cycle {V : Type*} {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (rep : (d : G.Dart) → G.Walk d.fst d.snd)
    (ha : ∀ d ∈ p.darts, (rep d).support.tail.Nodup)
    (hd : p.darts.Pairwise (fun a b => (rep a).support.tail.Disjoint (rep b).support.tail))
    (hl : 3 ≤ (p.darts.map fun d => (rep d).length).sum) :
    HasCycleLength G (p.darts.map fun d => (rep d).length).sum := by
  have hLen := expandWalk_length rep p
  have hUniq : (expandWalk rep p).support.tail.Nodup := by
    rw [expandWalk_tail_support, List.nodup_flatMap]
    exact ⟨ha, hd⟩
  exact ⟨u, expandWalk rep p, cycle_of_supportTail_nodup _ hUniq (hLen.symm ▸ hl), hLen⟩

private theorem sum_chosen_edge_lengths {D : Type*} (l : List D) (pick : D → Bool) (w : D → ℕ)
    (h : ∀ d ∈ l, w d = if pick d then 4 else 1) :
    (l.map w).sum = l.length + 3 * l.countP pick := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have hd := h d (List.mem_cons_self ..)
    have hs := ih (fun e he => h e (List.mem_cons_of_mem d he))
    simp only [List.map_cons, List.sum_cons, hd, hs, List.length_cons, List.countP_cons]
    split <;> omega

private theorem darts_length {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.darts.length = p.length := by
  induction p with
  | nil => rfl
  | cons h q ih => simp [SimpleGraph.Walk.darts, SimpleGraph.Walk.length_cons, ih]

theorem pentagon_detours_cycle {V : Type*} {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (rep : (d : G.Dart) → G.Walk d.fst d.snd) (pick : G.Dart → Bool)
    (ha : ∀ d ∈ p.darts, (rep d).support.tail.Nodup)
    (hd : p.darts.Pairwise (fun a b => (rep a).support.tail.Disjoint (rep b).support.tail))
    (hLengths : ∀ d ∈ p.darts, (rep d).length = if pick d then 4 else 1)
    (hl : 3 ≤ p.length + 3 * p.darts.countP pick) :
    HasCycleLength G (p.length + 3 * p.darts.countP pick) := by
  have he := sum_chosen_edge_lengths p.darts pick (fun d => (rep d).length) hLengths
  rw [darts_length] at he
  rw [← he]
  exact expanded_cycle p rep ha hd (he.symm ▸ hl)

end TruthMines.Results.TriangleFreeToroidalDyadicCycles
