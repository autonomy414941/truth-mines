import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Foundations of Two-Color Ramsey Theory, Strict Even-Parity Recurrence, and Exact Small Values

This module establishes the pure-kernel graph-theoretic foundations for **Diagonal Ramsey Number
$R(5, 5)$** (`TruthMines.DiagonalRamseyFiveFive`):

1. **Finite Simple Graphs (`SymGraph n`), Induced Subgraphs, and Pure-Kernel Clique Verification**:
   - `SymGraph n`: symmetric irreflexive Boolean adjacency on `Fin n` with involutive complement
     `SymGraph.compl`.
   - `hasCliqueInCand_eq_true_iff` & `hasCliqueBool_eq_true_iff`: sound and complete candidate-list
     pruning verifier for `HasClique G k` and `HasIndep G k`, enabling sub-second `decide +kernel`
     Ramsey lower-bound certifications up to $N = 43$.
2. **Handshaking Lemma, Greenwood–Gleason Recurrence, and Strict Even-Parity Refinement**:
   - `sum_degrees_eq_two_mul_upperEdges`: exact Handshaking Lemma
     $\sum_{v} \deg(v) = 2 |\{\,(u, v) \mid u < v \land u \sim v\,\}|$.
   - `ramseyHolds_of_add`: classical neighborhood pigeonhole bound
     $R(s + 1, t + 1) \le R(s, t + 1) + R(s + 1, t)$.
   - `ramseyHolds_of_even_parity`: Greenwood–Gleason strict even-parity bound (1955): whenever
     $a$ and $b$ are positive even upper bounds for $R(s, t + 1)$ and $R(s + 1, t)$,
     $R(s + 1, t + 1) \le a + b - 1$.
3. **Unconditional Exact Classical Ramsey Numbers Leading Into $R(5, 5)$**:
   - `ramseyNumber_three_three` ($R(3, 3) = 6$),
   - `ramseyNumber_three_four` & `ramseyNumber_four_three` ($R(3, 4) = R(4, 3) = 9$, via strict even
     parity from $R(2, 4) = 4$ and $R(3, 3) = 6$ plus $C_8(1, 4)$),
   - `ramseyNumber_four_four` ($R(4, 4) = 18$, via Paley $P(17) = C_{17}(1, 2, 4, 8)$),
   - `ramseyNumber_three_five` & `ramseyNumber_five_three` ($R(3, 5) = R(5, 3) = 14$, via cubic
     residues $C_{13}(1, 5)$),
   - `twentyFive_le_ramseyNumber_four_five` ($R(4, 5) \ge 25$, via $C_{24}(1, 2, 4, 8, 9)$) and
     conditional reduction `ramseyNumber 4 5 ≤ 25 → ramseyNumber 5 5 ≤ 50`.
-/

set_option autoImplicit false

namespace TruthMines.DiagonalRamseyFiveFive

/-! ## Section A: Symmetric Simple Graphs, Cliques, Independent Sets, and Induced Embeddings -/

/-- A finite simple undirected graph on `Fin n` with computable Boolean adjacency. -/
structure SymGraph (n : ℕ) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false

/-- Complement simple graph on `Fin n`, flipping all off-diagonal edges. -/
def SymGraph.compl {n : ℕ} (G : SymGraph n) : SymGraph n where
  adj u v := if u = v then false else !G.adj u v
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have hvu : v ≠ u := Ne.symm h
      simp [h, hvu, G.symm u v]
  loopless u := by simp

/-- Pullback (induced subgraph) of `G : SymGraph n` along an injection `f : Fin m ↪ Fin n`. -/
def SymGraph.induce {m n : ℕ} (G : SymGraph n) (f : Fin m ↪ Fin n) : SymGraph m where
  adj u v := G.adj (f u) (f v)
  symm u v := G.symm (f u) (f v)
  loopless u := G.loopless (f u)

theorem induce_compl_eq {m n : ℕ} (G : SymGraph n) (f : Fin m ↪ Fin n) :
    (G.induce f).compl = G.compl.induce f := by
  cases G with
  | mk adj symm loopless =>
      dsimp [SymGraph.induce, SymGraph.compl]
      congr 1
      funext u v
      by_cases h : u = v
      · subst h; simp
      · have hNe : f u ≠ f v := fun hEq => h (f.injective hEq)
        simp [h, hNe]

/-- `G` contains a clique of cardinality `s`. -/
def HasClique {n : ℕ} (G : SymGraph n) (s : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card = s ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = true

/-- `G` contains an independent set of cardinality `t` (a `t`-clique in `G.compl`). -/
def HasIndep {n : ℕ} (G : SymGraph n) (t : ℕ) : Prop :=
  HasClique G.compl t

theorem hasIndep_iff {n : ℕ} (G : SymGraph n) (t : ℕ) :
    HasIndep G t ↔
      ∃ S : Finset (Fin n), S.card = t ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = false := by
  unfold HasIndep HasClique
  constructor
  · rintro ⟨S, hCard, hAdj⟩
    refine ⟨S, hCard, fun u hu v hv hNe => ?_⟩
    have h := hAdj u hu v hv hNe
    simp [SymGraph.compl, hNe] at h
    exact h
  · rintro ⟨S, hCard, hNoAdj⟩
    refine ⟨S, hCard, fun u hu v hv hNe => ?_⟩
    simp [SymGraph.compl, hNe, hNoAdj u hu v hv hNe]

theorem hasClique_compl_compl {n : ℕ} (G : SymGraph n) (s : ℕ) :
    HasClique G.compl.compl s ↔ HasClique G s := by
  rw [← HasIndep, hasIndep_iff]
  unfold HasClique
  constructor
  · rintro ⟨S, hCard, h⟩
    refine ⟨S, hCard, fun u hu v hv hNe => ?_⟩
    have hF := h u hu v hv hNe
    simp [SymGraph.compl, hNe] at hF
    exact hF
  · rintro ⟨S, hCard, h⟩
    refine ⟨S, hCard, fun u hu v hv hNe => ?_⟩
    simp [SymGraph.compl, hNe, h u hu v hv hNe]

/-- `G` is `(s, t)`-Ramsey-free if it has neither an `s`-clique nor a `t`-independent set. -/
def IsRamseyFree {n : ℕ} (G : SymGraph n) (s t : ℕ) : Prop :=
  ¬ HasClique G s ∧ ¬ HasIndep G t

/-- `RamseyHolds s t n` asserts that every `n`-vertex simple graph contains an `s`-clique or a
`t`-independent set. -/
def RamseyHolds (s t n : ℕ) : Prop :=
  ∀ G : SymGraph n, HasClique G s ∨ HasIndep G t

theorem hasClique_of_induce {m n : ℕ} {G : SymGraph n} (f : Fin m ↪ Fin n) {s : ℕ}
    (h : HasClique (G.induce f) s) : HasClique G s := by
  obtain ⟨S, hCard, hCliq⟩ := h
  refine ⟨S.map f, by simp [hCard], fun u hu v hv hNe => ?_⟩
  rw [Finset.mem_map] at hu hv
  obtain ⟨u₀, hu₀, rfl⟩ := hu
  obtain ⟨v₀, hv₀, rfl⟩ := hv
  have hNe₀ : u₀ ≠ v₀ := fun hEq => hNe (congrArg f hEq)
  exact hCliq u₀ hu₀ v₀ hv₀ hNe₀

theorem hasIndep_of_induce {m n : ℕ} {G : SymGraph n} (f : Fin m ↪ Fin n) {t : ℕ}
    (h : HasIndep (G.induce f) t) : HasIndep G t := by
  unfold HasIndep at h ⊢
  rw [induce_compl_eq] at h
  exact hasClique_of_induce f h

/-- Monotonicity of `RamseyHolds` in the vertex count `m ≤ n`. -/
theorem ramseyHolds_mono {s t m n : ℕ} (hmn : m ≤ n) (h : RamseyHolds s t m) :
    RamseyHolds s t n := by
  intro G
  let emb : Fin m ↪ Fin n := ⟨Fin.castLE hmn, fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab
    simpa using this)⟩
  rcases h (G.induce emb) with hCl | hIn
  · exact Or.inl (hasClique_of_induce emb hCl)
  · exact Or.inr (hasIndep_of_induce emb hIn)

/-- Symmetry `RamseyHolds s t n ↔ RamseyHolds t s n` via graph complementation. -/
theorem ramseyHolds_comm (s t n : ℕ) :
    RamseyHolds s t n ↔ RamseyHolds t s n := by
  constructor <;> intro h G
  · rcases h G.compl with hCl | hIn
    · exact Or.inr hCl
    · unfold HasIndep at hIn
      exact Or.inl ((hasClique_compl_compl G t).mp hIn)
  · rcases h G.compl with hCl | hIn
    · exact Or.inr hCl
    · unfold HasIndep at hIn
      exact Or.inl ((hasClique_compl_compl G s).mp hIn)

/-! ## Section B: Neighborhoods, Handshaking Lemma, and Greenwood–Gleason Parity Recurrence -/

/-- Open neighborhood `{w | G.adj v w = true}` of `v` in `G`. -/
def SymGraph.neighbors {n : ℕ} (G : SymGraph n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => G.adj v w = true)

/-- Open non-neighborhood `{w | w ≠ v ∧ G.adj v w = false}` of `v` in `G`. -/
def SymGraph.nonNeighbors {n : ℕ} (G : SymGraph n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => w ≠ v ∧ G.adj v w = false)

/-- Partition of a `Finset`'s cardinality by a decidable predicate. -/
theorem finset_card_filter_add_not {α : Type} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hDisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    exact hx2.2 hx1.2
  have hUnion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hpx : p x <;> simp [hpx]
  rw [← Finset.card_union_of_disjoint hDisj, hUnion]

/-- Vertex partition identity `|N(v)| + |N̄(v)| + 1 = n`. -/
theorem neighbors_card_add_nonNeighbors_card_add_one {n : ℕ} (G : SymGraph n) (v : Fin n) :
    (G.neighbors v).card + (G.nonNeighbors v).card + 1 = n := by
  let rest : Finset (Fin n) := Finset.univ.filter (fun w => w ≠ v)
  have hEqNeigh : G.neighbors v = rest.filter (fun w => G.adj v w = true) := by
    ext w
    simp only [SymGraph.neighbors, rest, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hAdj
      refine ⟨?_, hAdj⟩
      intro hEq
      subst hEq
      rw [G.loopless w] at hAdj
      contradiction
    · exact And.right
  have hEqNon : G.nonNeighbors v = rest.filter (fun w => ¬ (G.adj v w = true)) := by
    ext w
    simp [SymGraph.nonNeighbors, rest]
  have hSplitRest : (G.neighbors v).card + (G.nonNeighbors v).card = rest.card := by
    rw [hEqNeigh, hEqNon]
    exact finset_card_filter_add_not rest (fun w => G.adj v w = true)
  have hRestCard : rest.card + 1 = n := by
    have hSplitUniv :=
      finset_card_filter_add_not (Finset.univ : Finset (Fin n)) (fun w : Fin n => w = v)
    have hSingle : (Finset.univ.filter (fun w : Fin n => w = v)) = {v} := by
      ext w; simp
    rw [hSingle, Finset.card_singleton, Finset.card_fin] at hSplitUniv
    dsimp [rest]
    omega
  omega

/-- Injection `Fin m ↪ Fin n` landing inside a `Finset` `U` whenever `m ≤ U.card`. -/
noncomputable def finEmbOfLeCard {n m : ℕ} (U : Finset (Fin n)) (hm : m ≤ U.card) :
    Fin m ↪ Fin n where
  toFun i :=
    ((Fintype.equivFin ↥U).symm (Fin.cast (Fintype.card_coe U).symm (Fin.castLE hm i))).1
  inj' a b hab := by
    have hSub :
        (Fintype.equivFin ↥U).symm (Fin.cast (Fintype.card_coe U).symm (Fin.castLE hm a)) =
        (Fintype.equivFin ↥U).symm (Fin.cast (Fintype.card_coe U).symm (Fin.castLE hm b)) :=
      Subtype.ext hab
    have hCast := (Fintype.equivFin ↥U).symm.injective hSub
    exact Fin.ext (by simpa using congrArg Fin.val hCast)

theorem finEmbOfLeCard_mem {n m : ℕ} (U : Finset (Fin n)) (hm : m ≤ U.card) (i : Fin m) :
    finEmbOfLeCard U hm i ∈ U :=
  ((Fintype.equivFin ↥U).symm (Fin.cast (Fintype.card_coe U).symm (Fin.castLE hm i))).2

/-- Lifting an `s`-clique from `G.neighbors v` and adjoining `v` yields an `(s + 1)`-clique in `G`. -/
theorem hasClique_succ_of_neighbors {n m s : ℕ} {G : SymGraph n} {v : Fin n}
    (hm : m ≤ (G.neighbors v).card)
    (hCl : HasClique (G.induce (finEmbOfLeCard (G.neighbors v) hm)) s) :
    HasClique G (s + 1) := by
  let emb := finEmbOfLeCard (G.neighbors v) hm
  obtain ⟨S, hCard, hAdj⟩ := hCl
  have hvNotMem : v ∉ S.map emb := by
    rw [Finset.mem_map]
    rintro ⟨i, _, hEq⟩
    have hInN : emb i ∈ G.neighbors v := finEmbOfLeCard_mem (G.neighbors v) hm i
    rw [hEq, SymGraph.neighbors, Finset.mem_filter] at hInN
    have hLoop := G.loopless v
    rw [hInN.2] at hLoop
    contradiction
  refine ⟨insert v (S.map emb), ?_, fun x hx y hy hNe => ?_⟩
  · rw [Finset.card_insert_of_notMem hvNotMem, Finset.card_map, hCard]
  · simp only [Finset.mem_insert, Finset.mem_map] at hx hy
    rcases hx with hxv | ⟨ix, hix, rfl⟩ <;> rcases hy with hyv | ⟨iy, hiy, rfl⟩
    · exact absurd (hxv.trans hyv.symm) hNe
    · subst hxv
      have hInN : emb iy ∈ G.neighbors x := finEmbOfLeCard_mem (G.neighbors x) hm iy
      simp only [SymGraph.neighbors, Finset.mem_filter] at hInN
      exact hInN.2
    · subst hyv
      have hInN : emb ix ∈ G.neighbors y := finEmbOfLeCard_mem (G.neighbors y) hm ix
      simp only [SymGraph.neighbors, Finset.mem_filter] at hInN
      rw [G.symm]
      exact hInN.2
    · have hNeIdx : ix ≠ iy := fun hEq => hNe (congrArg emb hEq)
      exact hAdj ix hix iy hiy hNeIdx

/-- Lifting a `t`-independent set from `G.nonNeighbors v` and adjoining `v` yields a
`(t + 1)`-independent set in `G`. -/
theorem hasIndep_succ_of_nonNeighbors {n m t : ℕ} {G : SymGraph n} {v : Fin n}
    (hm : m ≤ (G.nonNeighbors v).card)
    (hIn : HasIndep (G.induce (finEmbOfLeCard (G.nonNeighbors v) hm)) t) :
    HasIndep G (t + 1) := by
  let emb := finEmbOfLeCard (G.nonNeighbors v) hm
  rw [hasIndep_iff] at hIn ⊢
  obtain ⟨S, hCard, hNoAdj⟩ := hIn
  have hvNotMem : v ∉ S.map emb := by
    rw [Finset.mem_map]
    rintro ⟨i, _, hEq⟩
    have hInNN : emb i ∈ G.nonNeighbors v := finEmbOfLeCard_mem (G.nonNeighbors v) hm i
    rw [hEq, SymGraph.nonNeighbors, Finset.mem_filter] at hInNN
    exact hInNN.2.1 rfl
  refine ⟨insert v (S.map emb), ?_, fun x hx y hy hNe => ?_⟩
  · rw [Finset.card_insert_of_notMem hvNotMem, Finset.card_map, hCard]
  · simp only [Finset.mem_insert, Finset.mem_map] at hx hy
    rcases hx with hxv | ⟨ix, hix, rfl⟩ <;> rcases hy with hyv | ⟨iy, hiy, rfl⟩
    · exact absurd (hxv.trans hyv.symm) hNe
    · subst hxv
      have hInNN : emb iy ∈ G.nonNeighbors x := finEmbOfLeCard_mem (G.nonNeighbors x) hm iy
      simp only [SymGraph.nonNeighbors, Finset.mem_filter] at hInNN
      exact hInNN.2.2
    · subst hyv
      have hInNN : emb ix ∈ G.nonNeighbors y := finEmbOfLeCard_mem (G.nonNeighbors y) hm ix
      simp only [SymGraph.nonNeighbors, Finset.mem_filter] at hInNN
      rw [G.symm]
      exact hInNN.2.2
    · have hNeIdx : ix ≠ iy := fun hEq => hNe (congrArg emb hEq)
      exact hNoAdj ix hix iy hiy hNeIdx

/-- Cardinality of `s.filter p` written as a `0/1` indicator sum over `s`. -/
theorem finset_card_filter_eq_sum {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Number of undirected edges `{(u, v) | u < v ∧ G.adj u v = true}` of `G`. -/
def SymGraph.edgeCount {n : ℕ} (G : SymGraph n) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.adj p.1 p.2 = true)).card

/-- **Handshaking Lemma**: `∑_{v} |N(v)| = 2 * |E(G)|`. -/
theorem sum_neighbors_card_eq_two_mul_edgeCount {n : ℕ} (G : SymGraph n) :
    ∑ v : Fin n, (G.neighbors v).card = 2 * G.edgeCount := by
  have hUnivProd :
      (Finset.univ : Finset (Fin n × Fin n)) =
        (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) := by
    ext ⟨u, v⟩; simp
  have hStep1 :
      ∑ v : Fin n, (G.neighbors v).card =
        ∑ p : Fin n × Fin n, (if G.adj p.1 p.2 = true then 1 else 0) := by
    rw [hUnivProd, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact finset_card_filter_eq_sum Finset.univ (fun w => G.adj v w = true)
  rw [hStep1]
  have hSplitPair :
      ∀ p : Fin n × Fin n,
        (if G.adj p.1 p.2 = true then (1 : ℕ) else 0) =
          (if p.1 < p.2 ∧ G.adj p.1 p.2 = true then 1 else 0) +
          (if p.2 < p.1 ∧ G.adj p.1 p.2 = true then 1 else 0) := by
    rintro ⟨u, v⟩
    by_cases hAdj : G.adj u v = true
    · have hNe : u ≠ v := by
        intro hEq; subst hEq
        rw [G.loopless u] at hAdj; contradiction
      rcases lt_or_gt_of_ne hNe with hLt | hGt
      · have hNotGt : ¬ v < u := Nat.not_lt.mpr (le_of_lt hLt)
        simp [hAdj, hLt, hNotGt]
      · have hNotLt : ¬ u < v := Nat.not_lt.mpr (le_of_lt hGt)
        simp [hAdj, hGt, hNotLt]
    · simp [hAdj]
  simp_rw [hSplitPair, Finset.sum_add_distrib]
  have hSwap :
      (∑ x : Fin n × Fin n, if x.2 < x.1 ∧ G.adj x.1 x.2 = true then 1 else 0) =
        ∑ x : Fin n × Fin n, if x.1 < x.2 ∧ G.adj x.1 x.2 = true then 1 else 0 := by
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [G.symm p.2 p.1]
  rw [hSwap, ← Nat.two_mul]
  congr 1
  exact (finset_card_filter_eq_sum Finset.univ
    (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.adj p.1 p.2 = true)).symm

/-- **Greenwood–Gleason Neighborhood Recurrence**:
`RamseyHolds s (t + 1) a → RamseyHolds (s + 1) t b → 1 ≤ a → 1 ≤ b → RamseyHolds (s + 1) (t + 1) (a + b)`. -/
theorem ramseyHolds_of_add {s t a b : ℕ}
    (haPos : 1 ≤ a) (hbPos : 1 ≤ b)
    (hA : RamseyHolds s (t + 1) a) (hB : RamseyHolds (s + 1) t b) :
    RamseyHolds (s + 1) (t + 1) (a + b) := by
  intro G
  let v0 : Fin (a + b) := ⟨0, by omega⟩
  have hPart := neighbors_card_add_nonNeighbors_card_add_one G v0
  by_cases hGeA : a ≤ (G.neighbors v0).card
  · rcases hA (G.induce (finEmbOfLeCard (G.neighbors v0) hGeA)) with hCl | hIn
    · exact Or.inl (hasClique_succ_of_neighbors hGeA hCl)
    · exact Or.inr (hasIndep_of_induce _ hIn)
  · have hGeB : b ≤ (G.nonNeighbors v0).card := by omega
    rcases hB (G.induce (finEmbOfLeCard (G.nonNeighbors v0) hGeB)) with hCl | hIn
    · exact Or.inl (hasClique_of_induce _ hCl)
    · exact Or.inr (hasIndep_succ_of_nonNeighbors hGeB hIn)

/-- **Greenwood–Gleason Strict Even-Parity Bound (1955)**:
when `a` and `b` are positive even integers (`a % 2 = 0`, `b % 2 = 0`) with
`RamseyHolds s (t + 1) a` and `RamseyHolds (s + 1) t b`, we have the strict gain
`RamseyHolds (s + 1) (t + 1) (a + b - 1)`. -/
theorem ramseyHolds_of_even_parity {s t a b : ℕ}
    (haPos : 2 ≤ a) (hbPos : 2 ≤ b)
    (haEven : a % 2 = 0) (hbEven : b % 2 = 0)
    (hA : RamseyHolds s (t + 1) a) (hB : RamseyHolds (s + 1) t b) :
    RamseyHolds (s + 1) (t + 1) (a + b - 1) := by
  intro G
  by_contra hNot
  rcases not_or.mp hNot with ⟨hNoCl, hNoIn⟩
  have hDegEq : ∀ v : Fin (a + b - 1), (G.neighbors v).card = a - 1 := by
    intro v
    have hPart := neighbors_card_add_nonNeighbors_card_add_one G v
    have hLtA : (G.neighbors v).card < a := by
      by_contra hNotLt
      have hGeA : a ≤ (G.neighbors v).card := by omega
      rcases hA (G.induce (finEmbOfLeCard (G.neighbors v) hGeA)) with hCl | hIn
      · exact hNoCl (hasClique_succ_of_neighbors hGeA hCl)
      · exact hNoIn (hasIndep_of_induce _ hIn)
    have hLtB : (G.nonNeighbors v).card < b := by
      by_contra hNotLt
      have hGeB : b ≤ (G.nonNeighbors v).card := by omega
      rcases hB (G.induce (finEmbOfLeCard (G.nonNeighbors v) hGeB)) with hCl | hIn
      · exact hNoCl (hasClique_of_induce _ hCl)
      · exact hNoIn (hasIndep_succ_of_nonNeighbors hGeB hIn)
    omega
  have hHand := sum_neighbors_card_eq_two_mul_edgeCount G
  have hSumConst :
      ∑ v : Fin (a + b - 1), (G.neighbors v).card = (a + b - 1) * (a - 1) := by
    simp [hDegEq]
  rw [hSumConst] at hHand
  have hMod : ((a + b - 1) * (a - 1)) % 2 = (2 * G.edgeCount) % 2 :=
    congrArg (· % 2) hHand
  rw [Nat.mul_mod, Nat.mul_mod_right] at hMod
  have hOdd1 : (a + b - 1) % 2 = 1 := by omega
  have hOdd2 : (a - 1) % 2 = 1 := by omega
  rw [hOdd1, hOdd2] at hMod
  omega

/-! ### Base Cases, Existence of `ramseyNumber s t`, and Exact Characterizations -/

theorem ramseyHolds_zero_left (t : ℕ) : RamseyHolds 0 t 0 := by
  intro G
  left
  exact ⟨∅, rfl, fun _ h => by simp at h⟩

theorem ramseyHolds_zero_right (s : ℕ) : RamseyHolds s 0 0 := by
  intro G
  right
  rw [hasIndep_iff]
  exact ⟨∅, rfl, fun _ h => by simp at h⟩

theorem ramseyHolds_one_left (t : ℕ) : RamseyHolds 1 t 1 := by
  intro G
  left
  exact ⟨{⟨0, by decide⟩}, rfl, fun u hu v hv hNe => by
    simp only [Finset.mem_singleton] at hu hv
    exact absurd (hu.trans hv.symm) hNe⟩

theorem ramseyHolds_one_right (s : ℕ) : RamseyHolds s 1 1 := by
  rw [ramseyHolds_comm]
  exact ramseyHolds_one_left s

theorem ramseyHolds_two_left (t : ℕ) : RamseyHolds 2 t t := by
  by_cases ht : t = 0
  · subst ht; exact ramseyHolds_zero_right 2
  · intro G
    by_cases hEdge : ∃ u v : Fin t, u ≠ v ∧ G.adj u v = true
    · obtain ⟨u, v, hNe, hAdj⟩ := hEdge
      left
      refine ⟨{u, v}, Finset.card_pair hNe, fun x hx y hy hxy => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hAdj
      · rw [G.symm]; exact hAdj
      · exact absurd rfl hxy
    · right
      rw [hasIndep_iff]
      refine ⟨Finset.univ, Finset.card_fin t, fun u _ v _ hNe => ?_⟩
      cases hB : G.adj u v
      · rfl
      · exfalso; exact hEdge ⟨u, v, hNe, hB⟩

theorem ramseyHolds_two_right (s : ℕ) : RamseyHolds s 2 s := by
  rw [ramseyHolds_comm]
  exact ramseyHolds_two_left s

theorem exists_ramseyHolds : ∀ (s t : ℕ), ∃ n : ℕ, 1 ≤ (if s = 0 ∨ t = 0 then 1 else n) ∧ RamseyHolds s t n
  | 0, t => ⟨0, by simp, ramseyHolds_zero_left t⟩
  | s + 1, 0 => ⟨0, by simp, ramseyHolds_zero_right (s + 1)⟩
  | s + 1, t + 1 => by
      by_cases hsZ : s = 0
      · subst hsZ
        exact ⟨1, by simp, ramseyHolds_one_left (t + 1)⟩
      · by_cases htZ : t = 0
        · subst htZ
          exact ⟨1, by simp, ramseyHolds_one_right (s + 1)⟩
        · obtain ⟨a, haPos, hA⟩ := exists_ramseyHolds s (t + 1)
          obtain ⟨b, hbPos, hB⟩ := exists_ramseyHolds (s + 1) t
          have haOne : 1 ≤ a := by simpa [hsZ] using haPos
          have hbOne : 1 ≤ b := by simpa [htZ] using hbPos
          exact ⟨a + b, by simp; omega, ramseyHolds_of_add haOne hbOne hA hB⟩

/-- **The Two-Color Ramsey Number $R(s, t)$**: the smallest `n : ℕ` for which `RamseyHolds s t n`. -/
noncomputable def ramseyNumber (s t : ℕ) : ℕ := by
  classical
  exact Nat.find ⟨(exists_ramseyHolds s t).choose, (exists_ramseyHolds s t).choose_spec.2⟩

theorem ramseyNumber_spec (s t : ℕ) : RamseyHolds s t (ramseyNumber s t) := by
  classical
  unfold ramseyNumber
  exact Nat.find_spec ⟨(exists_ramseyHolds s t).choose, (exists_ramseyHolds s t).choose_spec.2⟩

theorem ramseyNumber_le_iff (s t n : ℕ) :
    ramseyNumber s t ≤ n ↔ RamseyHolds s t n := by
  classical
  constructor
  · intro hLe
    exact ramseyHolds_mono hLe (ramseyNumber_spec s t)
  · intro hHolds
    unfold ramseyNumber
    exact Nat.find_min' _ hHolds

theorem gt_of_isRamseyFree {n s t : ℕ} {G : SymGraph n} (hFree : IsRamseyFree G s t) :
    n + 1 ≤ ramseyNumber s t := by
  by_contra hNot
  have hLe : ramseyNumber s t ≤ n := by omega
  have hHolds := (ramseyNumber_le_iff s t n).mp hLe
  rcases hHolds G with hCl | hIn
  · exact hFree.1 hCl
  · exact hFree.2 hIn

theorem ramseyNumber_comm (s t : ℕ) : ramseyNumber s t = ramseyNumber t s := by
  apply le_antisymm
  · rw [ramseyNumber_le_iff, ramseyHolds_comm]
    exact ramseyNumber_spec t s
  · rw [ramseyNumber_le_iff, ramseyHolds_comm]
    exact ramseyNumber_spec s t

theorem ramseyNumber_two_left {t : ℕ} (ht : 1 ≤ t) : ramseyNumber 2 t = t := by
  apply le_antisymm
  · rw [ramseyNumber_le_iff]
    exact ramseyHolds_two_left t
  · -- Empty graph on `t - 1` vertices has no 2-clique (`adj = false`) and no `t`-independent set (`card ≤ t - 1`)!
    let emptyG : SymGraph (t - 1) :=
      { adj := fun _ _ => false, symm := fun _ _ => rfl, loopless := fun _ => rfl }
    have hFree : IsRamseyFree emptyG 2 t := by
      refine ⟨?_, ?_⟩
      · rintro ⟨S, hCard, hAdj⟩
        have hGt1 : 1 < S.card := by omega
        obtain ⟨u, hu, v, hv, hNe⟩ := Finset.one_lt_card.mp hGt1
        have hF := hAdj u hu v hv hNe
        simp [emptyG] at hF
      · rw [hasIndep_iff]
        rintro ⟨S, hCard, _⟩
        have hLe := S.card_le_univ
        rw [Fintype.card_fin] at hLe
        omega
    have hGe := gt_of_isRamseyFree hFree
    omega

/-! ## Section C: Fast Pure-Kernel Clique Verifier, Circulant Witnesses, and Exact Small Values -/

/-- Structural search over non-empty suffixes `v :: rest` of a list. -/
def anySuffix {α : Type} (p : α → List α → Bool) : List α → Bool
  | [] => false
  | v :: rest => p v rest || anySuffix p rest

theorem anySuffix_eq_true_iff {α : Type} (p : α → List α → Bool) :
    ∀ (l : List α),
      anySuffix p l = true ↔
        ∃ (pre : List α) (v : α) (rest : List α),
          l = pre ++ v :: rest ∧ p v rest = true
  | [] => by
      simp only [anySuffix, Bool.false_eq_true, false_iff]
      rintro ⟨pre, v, rest, hEq, _⟩
      cases pre <;> simp at hEq
  | x :: xs => by
      dsimp [anySuffix]
      rw [Bool.or_eq_true, anySuffix_eq_true_iff p xs]
      constructor
      · intro hOr
        rcases hOr with hHead | ⟨pre, v, rest, hEq, hPv⟩
        · exact ⟨[], x, xs, rfl, hHead⟩
        · exact ⟨x :: pre, v, rest, by simp [hEq], hPv⟩
      · rintro ⟨pre, v, rest, hEq, hPv⟩
        cases pre with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at hEq
            rcases hEq with ⟨rfl, rfl⟩
            exact Or.inl hPv
        | cons y ys =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            rcases hEq with ⟨_, hTail⟩
            exact Or.inr ⟨ys, v, rest, hTail, hPv⟩

/-- In a `Nodup` list `cand`, every finite non-empty subset `S ⊆ cand` has a first element in
`cand`, splitting `cand = pre ++ v :: rest` with `v ∈ S` and `S.erase v ⊆ rest`. -/
theorem exists_first_in_nodup_list {α : Type} [DecidableEq α] :
    ∀ (cand : List α), cand.Nodup →
      ∀ {S : Finset α}, S.Nonempty → (∀ u ∈ S, u ∈ cand) →
        ∃ (pre : List α) (v : α) (rest : List α),
          cand = pre ++ v :: rest ∧ v ∈ S ∧ ∀ u ∈ S.erase v, u ∈ rest
  | [], _, _, ⟨w, hw⟩, hSub => by simpa using hSub w hw
  | x :: xs, hNodup, S, hNe, hSub => by
      rw [List.nodup_cons] at hNodup
      by_cases hxS : x ∈ S
      · refine ⟨[], x, xs, rfl, hxS, fun u hu => ?_⟩
        have hNeX : u ≠ x := Finset.ne_of_mem_erase hu
        have hIn := hSub u (Finset.mem_of_mem_erase hu)
        simp [hNeX] at hIn
        exact hIn
      · have hSubXs : ∀ u ∈ S, u ∈ xs := by
          intro u hu
          have hNeX : u ≠ x := fun hEq => hxS (hEq ▸ hu)
          have hIn := hSub u hu
          simp [hNeX] at hIn
          exact hIn
        obtain ⟨pre, v, rest, hEq, hvS, hRest⟩ :=
          exists_first_in_nodup_list xs hNodup.2 hNe hSubXs
        exact ⟨x :: pre, v, rest, by simp [hEq], hvS, hRest⟩

/-- Fast structurally-recursive candidate-pruned Boolean clique search on `cand : List (Fin n)`. -/
def hasCliqueInCand {n : ℕ} (adj : Fin n → Fin n → Bool) : ℕ → List (Fin n) → Bool
  | 0, _ => true
  | k + 1, cand =>
      anySuffix (fun v rest =>
        Nat.ble k rest.length &&
          hasCliqueInCand adj k (rest.filter (fun w => adj v w))) cand

theorem hasCliqueInCand_eq_true_iff {n : ℕ} (G : SymGraph n) :
    ∀ (k : ℕ) (cand : List (Fin n)), cand.Nodup →
      (hasCliqueInCand G.adj k cand = true ↔
        ∃ S : Finset (Fin n),
          (∀ u ∈ S, u ∈ cand) ∧
            S.card = k ∧
            ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = true)
  | 0, cand, _ => by
      simp only [hasCliqueInCand, true_iff]
      exact ⟨∅, fun _ h => by simp at h, rfl, fun _ h => by simp at h⟩
  | k + 1, cand, hNodup => by
      dsimp [hasCliqueInCand]
      rw [anySuffix_eq_true_iff]
      constructor
      · rintro ⟨pre, v, rest, hCandEq, hPv⟩
        simp only [Bool.and_eq_true, Nat.ble_eq] at hPv
        have hSubNodup : (v :: rest).Nodup := by
          rw [hCandEq] at hNodup
          exact (List.nodup_append.mp hNodup).2.1
        rw [List.nodup_cons] at hSubNodup
        have hFiltNodup : (rest.filter (fun w => G.adj v w)).Nodup :=
          hSubNodup.2.filter _
        obtain ⟨S', hSub', hCard', hCliq'⟩ :=
          (hasCliqueInCand_eq_true_iff G k _ hFiltNodup).mp hPv.2
        have hvNotS' : v ∉ S' := fun hvIn =>
          hSubNodup.1 ((List.mem_filter.mp (hSub' v hvIn)).1)
        refine ⟨insert v S', ?_, ?_, fun x hx y hy hNe => ?_⟩
        · intro u hu
          rw [hCandEq, List.mem_append, List.mem_cons]
          rw [Finset.mem_insert] at hu
          rcases hu with rfl | hu'
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (List.mem_filter.mp (hSub' u hu')).1)
        · rw [Finset.card_insert_of_notMem hvNotS', hCard']
        · simp only [Finset.mem_insert] at hx hy
          rcases hx with hxv | hx' <;> rcases hy with hyv | hy'
          · exact absurd (hxv.trans hyv.symm) hNe
          · subst hxv
            exact (List.mem_filter.mp (hSub' y hy')).2
          · subst hyv
            rw [G.symm]
            exact (List.mem_filter.mp (hSub' x hx')).2
          · exact hCliq' x hx' y hy' hNe
      · rintro ⟨S, hSub, hCard, hCliq⟩
        have hNeS : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨pre, v, rest, hCandEq, hvS, hEraseSub⟩ :=
          exists_first_in_nodup_list cand hNodup hNeS hSub
        have hSubNodup : (v :: rest).Nodup := by
          rw [hCandEq] at hNodup
          exact (List.nodup_append.mp hNodup).2.1
        rw [List.nodup_cons] at hSubNodup
        have hFiltNodup : (rest.filter (fun w => G.adj v w)).Nodup :=
          hSubNodup.2.filter _
        let S' := S.erase v
        have hCard' : S'.card = k := by
          dsimp [S']
          rw [Finset.card_erase_of_mem hvS, hCard]
          omega
        have hSubFin : S' ⊆ rest.toFinset := by
          intro u hu
          rw [List.mem_toFinset]
          exact hEraseSub u hu
        have hLenGe : k ≤ rest.length := by
          have hCardLe := Finset.card_le_card hSubFin
          rw [hCard', List.toFinset_card_of_nodup hSubNodup.2] at hCardLe
          exact hCardLe
        refine ⟨pre, v, rest, hCandEq, ?_⟩
        simp only [Bool.and_eq_true, Nat.ble_eq]
        refine ⟨hLenGe, (hasCliqueInCand_eq_true_iff G k _ hFiltNodup).mpr ?_⟩
        refine ⟨S', fun u hu => ?_, hCard', fun x hx y hy hNe =>
          hCliq x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hNe⟩
        rw [List.mem_filter]
        have hNeV : u ≠ v := Finset.ne_of_mem_erase hu
        exact ⟨hEraseSub u hu, hCliq v hvS u (Finset.mem_of_mem_erase hu) hNeV.symm⟩

/-- Pure-kernel Boolean decision procedure for `HasClique G k`. -/
def hasCliqueBool {n : ℕ} (G : SymGraph n) (k : ℕ) : Bool :=
  hasCliqueInCand G.adj k (List.finRange n)

theorem hasCliqueBool_eq_true_iff {n : ℕ} (G : SymGraph n) (k : ℕ) :
    hasCliqueBool G k = true ↔ HasClique G k := by
  unfold hasCliqueBool HasClique
  rw [hasCliqueInCand_eq_true_iff G k (List.finRange n) (List.nodup_finRange n)]
  constructor
  · rintro ⟨S, _, hCard, hCliq⟩
    exact ⟨S, hCard, hCliq⟩
  · rintro ⟨S, hCard, hCliq⟩
    exact ⟨S, fun u _ => List.mem_finRange u, hCard, hCliq⟩

/-- Pure-kernel Boolean decision procedure for `IsRamseyFree G s t`. -/
def isRamseyFreeBool {n : ℕ} (G : SymGraph n) (s t : ℕ) : Bool :=
  !hasCliqueBool G s && !hasCliqueBool G.compl t

theorem isRamseyFreeBool_sound {n s t : ℕ} {G : SymGraph n}
    (h : isRamseyFreeBool G s t = true) : IsRamseyFree G s t := by
  unfold isRamseyFreeBool at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun hCl => ?_, fun hIn => ?_⟩
  · have hT := (hasCliqueBool_eq_true_iff G s).mpr hCl
    rw [h.1] at hT; contradiction
  · unfold HasIndep at hIn
    have hT := (hasCliqueBool_eq_true_iff G.compl t).mpr hIn
    rw [h.2] at hT; contradiction

/-- Cyclic chord distance `min (|u - v|, n - |u - v|)` on `Fin n`. -/
def chordDist {n : ℕ} (u v : Fin n) : ℕ :=
  let diff := if u.1 ≤ v.1 then v.1 - u.1 else u.1 - v.1
  min diff (n - diff)

theorem chordDist_comm {n : ℕ} (u v : Fin n) : chordDist u v = chordDist v u := by
  unfold chordDist
  by_cases hEq : u.1 = v.1
  · simp [hEq]
  · by_cases hLe : u.1 ≤ v.1
    · have hNotLe : ¬ v.1 ≤ u.1 := by omega
      simp [hLe, hNotLe]
    · have hLe' : v.1 ≤ u.1 := by omega
      simp [hLe, hLe']

/-- Circulant simple graph `C_n(chords)` on `Fin n` with connection list `chords`. -/
def circulantGraph (n : ℕ) (chords : List ℕ) : SymGraph n where
  adj u v := !(u == v) && chords.contains (chordDist u v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have hvu : (v == u) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      have huv : (u == v) = false := beq_eq_false_iff_ne.mpr h
      rw [huv, hvu, chordDist_comm]
  loopless u := by simp

/-! ### Exact Classical Small Ramsey Numbers: $R(3,3)=6$, $R(3,4)=9$, $R(4,4)=18$, $R(3,5)=14$, and $R(4,5)\ge 25$ -/

/-- **$R(3, 3) = 6$**: lower bound from $C_5(\{1\})$, upper bound from $R(2, 3) + R(3, 2) = 3 + 3$. -/
theorem ramseyNumber_three_three : ramseyNumber 3 3 = 6 := by
  apply le_antisymm
  · rw [ramseyNumber_le_iff]
    exact ramseyHolds_of_add (a := 3) (b := 3) (by decide) (by decide)
      (ramseyHolds_two_left 3) (ramseyHolds_two_right 3)
  · have hB : isRamseyFreeBool (circulantGraph 5 [1]) 3 3 = true := by decide +kernel
    exact gt_of_isRamseyFree (isRamseyFreeBool_sound hB)

/-- **$R(3, 4) = 9$**: lower bound from $C_8(\{1, 4\})$, upper bound from the Greenwood–Gleason
strict even-parity bound ($R(2, 4) = 4$ even, $R(3, 3) = 6$ even $\implies 4 + 6 - 1 = 9$). -/
theorem ramseyNumber_three_four : ramseyNumber 3 4 = 9 := by
  apply le_antisymm
  · rw [ramseyNumber_le_iff]
    have hR33 : RamseyHolds 3 3 6 := by
      rw [← ramseyNumber_le_iff, ramseyNumber_three_three]
    exact ramseyHolds_of_even_parity (a := 4) (b := 6)
      (by decide) (by decide) rfl rfl (ramseyHolds_two_left 4) hR33
  · have hB : isRamseyFreeBool (circulantGraph 8 [1, 4]) 3 4 = true := by decide +kernel
    exact gt_of_isRamseyFree (isRamseyFreeBool_sound hB)

theorem ramseyNumber_four_three : ramseyNumber 4 3 = 9 := by
  rw [ramseyNumber_comm, ramseyNumber_three_four]

/-- **$R(4, 4) = 18$**: lower bound from the Paley graph $P(17) = C_{17}(\{1, 2, 4, 8\})$, upper
bound from $R(3, 4) + R(4, 3) = 9 + 9 = 18$ (Greenwood & Gleason 1955). -/
theorem ramseyNumber_four_four : ramseyNumber 4 4 = 18 := by
  apply le_antisymm
  · rw [ramseyNumber_le_iff]
    have hR34 : RamseyHolds 3 4 9 := by
      rw [← ramseyNumber_le_iff, ramseyNumber_three_four]
    have hR43 : RamseyHolds 4 3 9 := by
      rw [← ramseyNumber_le_iff, ramseyNumber_four_three]
    exact ramseyHolds_of_add (a := 9) (b := 9) (by decide) (by decide) hR34 hR43
  · have hB : isRamseyFreeBool (circulantGraph 17 [1, 2, 4, 8]) 4 4 = true := by decide +kernel
    exact gt_of_isRamseyFree (isRamseyFreeBool_sound hB)

/-- **$R(3, 5) = 14$**: lower bound from the cubic-residue circulant $C_{13}(\{1, 5\})$, upper bound
from $R(2, 5) + R(3, 4) = 5 + 9 = 14$ (Greenwood & Gleason 1955). -/
theorem ramseyNumber_three_five : ramseyNumber 3 5 = 14 := by
  apply le_antisymm
  · rw [ramseyNumber_le_iff]
    have hR34 : RamseyHolds 3 4 9 := by
      rw [← ramseyNumber_le_iff, ramseyNumber_three_four]
    exact ramseyHolds_of_add (a := 5) (b := 9) (by decide) (by decide)
      (ramseyHolds_two_left 5) hR34
  · have hB : isRamseyFreeBool (circulantGraph 13 [1, 5]) 3 5 = true := by decide +kernel
    exact gt_of_isRamseyFree (isRamseyFreeBool_sound hB)

theorem ramseyNumber_five_three : ramseyNumber 5 3 = 14 := by
  rw [ramseyNumber_comm, ramseyNumber_three_five]

/-- **Unconditional Lower Bound $R(4, 5) \ge 25$** via $C_{24}(\{1, 2, 4, 8, 9\})$, and conditional
deduction $R(4, 5) \le 25 \implies R(5, 5) \le 50$ (plus unconditional classical upper bound
$R(4, 5) \le 31$ and $R(5, 5) \le 62$ from $R(4, 4) = 18$ and $R(3, 5) = 14$). -/
theorem twentyFive_le_ramseyNumber_four_five_and_classical_bounds :
    25 ≤ ramseyNumber 4 5 ∧
      ramseyNumber 4 5 ≤ 31 ∧
      ramseyNumber 5 5 ≤ 62 ∧
      (ramseyNumber 4 5 ≤ 25 → ramseyNumber 5 5 ≤ 50) := by
  have hLo : 25 ≤ ramseyNumber 4 5 := by
    have hB : isRamseyFreeBool (circulantGraph 24 [1, 2, 4, 8, 9]) 4 5 = true := by decide +kernel
    exact gt_of_isRamseyFree (isRamseyFreeBool_sound hB)
  have hR35 : RamseyHolds 3 5 14 := by
    rw [← ramseyNumber_le_iff, ramseyNumber_three_five]
  have hR44 : RamseyHolds 4 4 18 := by
    rw [← ramseyNumber_le_iff, ramseyNumber_four_four]
  have hHi45 : ramseyNumber 4 5 ≤ 31 := by
    rw [ramseyNumber_le_iff]
    exact ramseyHolds_of_even_parity (a := 14) (b := 18)
      (by decide) (by decide) rfl rfl hR35 hR44
  have hHi55 : ramseyNumber 5 5 ≤ 62 := by
    rw [ramseyNumber_le_iff]
    have h45 : RamseyHolds 4 5 31 := (ramseyNumber_le_iff 4 5 31).mp hHi45
    have h54 : RamseyHolds 5 4 31 := (ramseyHolds_comm 4 5 31).mp h45
    exact ramseyHolds_of_add (a := 31) (b := 31) (by decide) (by decide) h45 h54
  refine ⟨hLo, hHi45, hHi55, fun hLe25 => ?_⟩
  rw [ramseyNumber_le_iff]
  have h45 : RamseyHolds 4 5 25 := (ramseyNumber_le_iff 4 5 25).mp hLe25
  have h54 : RamseyHolds 5 4 25 := (ramseyHolds_comm 4 5 25).mp h45
  exact ramseyHolds_of_add (a := 25) (b := 25) (by decide) (by decide) h45 h54

end TruthMines.DiagonalRamseyFiveFive
