import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum

/-!
# Token Graphs of Stars and Bipartite Inclusion Isomorphism

For a simple graph `G` on vertex type `V` and `k : ℕ`, the `k`-token graph
`tokenGraph G k` (Fabila-Monroy et al., 2012) has vertex set
`{A : Finset V // A.card = k}`, with two `k`-subsets `A` and `B` adjacent
whenever a single token slides along an edge of `G`, i.e.,
`symmDiff A.1 B.1 = {u, v}` for some `u ∈ A.1 \ B.1` and `v ∈ B.1 \ A.1`
with `G.Adj u v`.

Let `starGraph n` denote the star `S_n = K_{1, n}` on `Option (Fin n)` with
center `none` and `n` leaves `some i` (`i : Fin n`). Following Section 3
(Theorem 3.1) of Acosta Troncoso, Hernández-Cruz, and Trujillo-Negrete
(*Token graphs of stars*, `arXiv:2611.11191v1`), this module establishes:

* basic properties of dominating sets and the domination number
  `dominationNumber G`, including invariance under graph isomorphism;
* the symmetric-difference characterization `tokenGraph_adj_iff_symmDiff` of
  adjacency in `tokenGraph G k`;
* the graph isomorphism `tokenGraphStarIso` between `tokenGraph (starGraph n) k`
  and the bipartite inclusion graph `bipartiteInclusionGraph n k` between
  `(k - 1)`-subsets and `k`-subsets of `Fin n` for every `k ≥ 1`, and the
  resulting equality of domination numbers `dominationNumber_tokenGraph_star_eq`.
-/

set_option autoImplicit false

namespace TruthMines.StarTokenGraphDomination

section Domination

variable {W W' : Type*}

/-- A finite subset `D` of vertices dominates `G` if every vertex of `G` either
lies in `D` or is adjacent to a vertex in `D`. -/
def IsDominatingSet (G : SimpleGraph W) (D : Finset W) : Prop :=
  ∀ v : W, v ∈ D ∨ ∃ u ∈ D, G.Adj v u

instance instDecidablePredIsDominatingSet [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    DecidablePred (IsDominatingSet G) := by
  intro D
  unfold IsDominatingSet
  infer_instance

lemma isDominatingSet_univ [Fintype W] (G : SimpleGraph W) :
    IsDominatingSet G Finset.univ :=
  fun _ => Or.inl (Finset.mem_univ _)

/-- The set of cardinalities of dominating sets of a finite simple graph `G`. -/
def dominatingCardFinset [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] : Finset ℕ :=
  ((Finset.univ : Finset W).powerset.filter (IsDominatingSet G)).image Finset.card

lemma dominatingCardFinset_nonempty [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    (dominatingCardFinset G).Nonempty := by
  refine ⟨(Finset.univ : Finset W).card, Finset.mem_image.mpr ?_⟩
  refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨?_, isDominatingSet_univ G⟩, rfl⟩
  exact Finset.mem_powerset.mpr (Finset.Subset.refl _)

/-- The domination number `γ(G)` of a finite simple graph `G`: the minimum
cardinality of a dominating set of `G`. -/
def dominationNumber [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] : ℕ :=
  (dominatingCardFinset G).min' (dominatingCardFinset_nonempty G)

lemma dominationNumber_le_of_isDominatingSet [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {D : Finset W}
    (hD : IsDominatingSet G D) :
    dominationNumber G ≤ D.card := by
  apply Finset.min'_le
  refine Finset.mem_image.mpr ⟨D, Finset.mem_filter.mpr ⟨?_, hD⟩, rfl⟩
  exact Finset.mem_powerset.mpr (Finset.subset_univ D)

lemma exists_isDominatingSet_card_eq_dominationNumber [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    ∃ D : Finset W, IsDominatingSet G D ∧ D.card = dominationNumber G := by
  have hmem : dominationNumber G ∈ dominatingCardFinset G :=
    Finset.min'_mem (dominatingCardFinset G) (dominatingCardFinset_nonempty G)
  rcases Finset.mem_image.mp hmem with ⟨D, hD, hcard⟩
  exact ⟨D, (Finset.mem_filter.mp hD).2, hcard⟩

lemma le_dominationNumber_iff [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {m : ℕ} :
    m ≤ dominationNumber G ↔ ∀ D : Finset W, IsDominatingSet G D → m ≤ D.card := by
  constructor
  · intro hm D hD
    exact le_trans hm (dominationNumber_le_of_isDominatingSet G hD)
  · intro h
    rcases exists_isDominatingSet_card_eq_dominationNumber G with ⟨D, hD, hcard⟩
    rw [← hcard]
    exact h D hD

lemma IsDominatingSet.map_iso {G : SimpleGraph W} {G' : SimpleGraph W'}
    (e : G ≃g G') {D : Finset W} (hD : IsDominatingSet G D) :
    IsDominatingSet G' (D.map e.toEquiv.toEmbedding) := by
  intro v'
  rcases hD (e.symm v') with hmem | ⟨u, hu, hadj⟩
  · left
    have hmem' : e (e.symm v') ∈ D.map e.toEquiv.toEmbedding :=
      Finset.mem_map_of_mem e.toEquiv.toEmbedding hmem
    simpa using hmem'
  · right
    refine ⟨e u, Finset.mem_map_of_mem e.toEquiv.toEmbedding hu, ?_⟩
    have hadj' : G'.Adj (e (e.symm v')) (e u) := (e.map_rel_iff).mpr hadj
    simpa using hadj'

lemma dominationNumber_eq_of_iso [Fintype W] [DecidableEq W]
    [Fintype W'] [DecidableEq W']
    {G : SimpleGraph W} {G' : SimpleGraph W'}
    [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (e : G ≃g G') :
    dominationNumber G = dominationNumber G' := by
  apply le_antisymm
  · rw [le_dominationNumber_iff]
    intro D' hD'
    have hmap : IsDominatingSet G (D'.map e.symm.toEquiv.toEmbedding) :=
      hD'.map_iso e.symm
    simpa using dominationNumber_le_of_isDominatingSet G hmap
  · rw [le_dominationNumber_iff]
    intro D hD
    have hmap : IsDominatingSet G' (D.map e.toEquiv.toEmbedding) :=
      hD.map_iso e
    simpa using dominationNumber_le_of_isDominatingSet G' hmap

end Domination

section TokenGraph

variable {V : Type*} [DecidableEq V]

/-- The `k`-token graph `F_k(G)` of a simple graph `G`: vertices are `k`-element
subsets of `V`, and `A`, `B` are adjacent iff `symmDiff A.1 B.1 = {u, v}` for
some `u ∈ A.1 \ B.1` and `v ∈ B.1 \ A.1` with `G.Adj u v`. -/
def tokenGraph (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph {A : Finset V // A.card = k} where
  Adj A B :=
    ∃ u ∈ A.1 \ B.1, ∃ v ∈ B.1 \ A.1,
      symmDiff A.1 B.1 = ({u, v} : Finset V) ∧ G.Adj u v
  symm := ⟨by
    rintro A B ⟨u, hu, v, hv, hsd, hadj⟩
    refine ⟨v, hv, u, hu, ?_, hadj.symm⟩
    rw [symmDiff_comm, hsd, Finset.pair_comm]⟩
  loopless := ⟨by
    rintro A ⟨u, hu, -⟩
    simp at hu⟩

instance instDecidableRelTokenGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : DecidableRel (tokenGraph G k).Adj := by
  intro A B
  change Decidable (∃ u ∈ A.1 \ B.1, ∃ v ∈ B.1 \ A.1,
    symmDiff A.1 B.1 = ({u, v} : Finset V) ∧ G.Adj u v)
  infer_instance

/-- Equivalence between `tokenGraph` adjacency and the symmetric-difference
definition `A △ B = {u, v}` with `uv ∈ E(G)` (`arXiv:2611.11191v1`, §1). -/
theorem tokenGraph_adj_iff_symmDiff (G : SimpleGraph V) (k : ℕ)
    (A B : {S : Finset V // S.card = k}) :
    (tokenGraph G k).Adj A B ↔
      ∃ u v : V, G.Adj u v ∧ symmDiff A.1 B.1 = ({u, v} : Finset V) := by
  constructor
  · rintro ⟨u, -, v, -, hsd, hadj⟩
    exact ⟨u, v, hadj, hsd⟩
  · rintro ⟨u, v, hadj, hsd⟩
    have huv : u ≠ v := G.ne_of_adj hadj
    have hu_sd : u ∈ symmDiff A.1 B.1 := by simp [hsd]
    have hv_sd : v ∈ symmDiff A.1 B.1 := by simp [hsd]
    rw [Finset.mem_symmDiff] at hu_sd hv_sd
    rcases hu_sd with huA | huB
    · rcases hv_sd with hvA | hvB
      · exfalso
        have hsub : ({u, v} : Finset V) ⊆ A.1 \ B.1 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_sdiff.mpr huA
          · exact Finset.mem_sdiff.mpr hvA
        have hEq : A.1 \ B.1 = ({u, v} : Finset V) := by
          apply Finset.Subset.antisymm _ hsub
          calc A.1 \ B.1 ⊆ symmDiff A.1 B.1 := le_sup_left
            _ = {u, v} := hsd
        have hdisj : Disjoint (A.1 \ B.1) (B.1 \ A.1) := disjoint_sdiff_sdiff
        have hBA_empty : B.1 \ A.1 = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          have hxsd : x ∈ symmDiff A.1 B.1 :=
            Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hx))
          rw [hsd, ← hEq] at hxsd
          exact Finset.disjoint_left.mp hdisj hxsd hx
        have hBsubA : B.1 ⊆ A.1 := Finset.sdiff_eq_empty_iff_subset.mp hBA_empty
        have hABEq : B.1 = A.1 := Finset.eq_of_subset_of_card_le hBsubA (by rw [A.2, B.2])
        rw [hABEq] at huA
        exact huA.2 huA.1
      · exact ⟨u, Finset.mem_sdiff.mpr huA, v, Finset.mem_sdiff.mpr hvB, hsd, hadj⟩
    · rcases hv_sd with hvA | hvB
      · refine ⟨v, Finset.mem_sdiff.mpr hvA, u, Finset.mem_sdiff.mpr huB, ?_, hadj.symm⟩
        rw [hsd, Finset.pair_comm]
      · exfalso
        have hsub : ({u, v} : Finset V) ⊆ B.1 \ A.1 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_sdiff.mpr huB
          · exact Finset.mem_sdiff.mpr hvB
        have hEq : B.1 \ A.1 = ({u, v} : Finset V) := by
          apply Finset.Subset.antisymm _ hsub
          calc B.1 \ A.1 ⊆ symmDiff A.1 B.1 := le_sup_right
            _ = {u, v} := hsd
        have hdisj : Disjoint (A.1 \ B.1) (B.1 \ A.1) := disjoint_sdiff_sdiff
        have hAB_empty : A.1 \ B.1 = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          have hxsd : x ∈ symmDiff A.1 B.1 :=
            Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx))
          rw [hsd, ← hEq] at hxsd
          exact Finset.disjoint_right.mp hdisj hxsd hx
        have hAsubB : A.1 ⊆ B.1 := Finset.sdiff_eq_empty_iff_subset.mp hAB_empty
        have hABEq : A.1 = B.1 := Finset.eq_of_subset_of_card_le hAsubB (by rw [A.2, B.2])
        rw [hABEq] at huB
        exact huB.2 huB.1

end TokenGraph

section StarGraph

/-- The star graph `S_n = K_{1, n}` on `n + 1` vertices `Option (Fin n)`, with
center vertex `none` and `n` leaf vertices `some i` (`i : Fin n`). -/
def starGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj x y := x.isNone ≠ y.isNone
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance instDecidableRelStarGraphAdj (n : ℕ) :
    DecidableRel (starGraph n).Adj := by
  intro x y
  change Decidable (x.isNone ≠ y.isNone)
  infer_instance

lemma starGraph_adj_iff (n : ℕ) (x y : Option (Fin n)) :
    (starGraph n).Adj x y ↔
      ∃ i : Fin n, (x = none ∧ y = some i) ∨ (x = some i ∧ y = none) := by
  cases x with
  | none =>
    cases y with
    | none => simp [starGraph]
    | some j => simp [starGraph]
  | some i =>
    cases y with
    | none => simp [starGraph]
    | some j => simp [starGraph]

/-- The bipartite inclusion graph `B(n; k - 1, k)` between `(k - 1)`-subsets and
`k`-subsets of `Fin n`, with `X` and `A` adjacent iff `X ⊆ A`. -/
def bipartiteInclusionGraph (n k : ℕ) :
    SimpleGraph ({X : Finset (Fin n) // X.card = k - 1} ⊕
      {A : Finset (Fin n) // A.card = k}) where
  Adj p q :=
    match p, q with
    | Sum.inl X, Sum.inr A => X.1 ⊆ A.1
    | Sum.inr A, Sum.inl X => X.1 ⊆ A.1
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro p q
    cases p <;> cases q <;> simp⟩
  loopless := ⟨by
    intro p
    cases p <;> simp⟩

instance instDecidableRelBipartiteInclusionGraphAdj (n k : ℕ) :
    DecidableRel (bipartiteInclusionGraph n k).Adj := by
  intro p q
  cases p <;> cases q <;> dsimp [bipartiteInclusionGraph] <;> infer_instance

private def optionLeaves {n : ℕ} (S : Finset (Option (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => some i ∈ S)

private def liftLeaves {n : ℕ} (X : Finset (Fin n)) : Finset (Option (Fin n)) :=
  X.map ⟨some, Option.some_injective (Fin n)⟩

@[simp]
private lemma mem_optionLeaves {n : ℕ} {S : Finset (Option (Fin n))} {i : Fin n} :
    i ∈ optionLeaves S ↔ some i ∈ S := by
  simp [optionLeaves]

@[simp]
private lemma mem_liftLeaves {n : ℕ} {X : Finset (Fin n)} {z : Option (Fin n)} :
    z ∈ liftLeaves X ↔ ∃ i ∈ X, some i = z := by
  simp [liftLeaves]

@[simp]
private lemma none_notMem_liftLeaves {n : ℕ} (X : Finset (Fin n)) :
    none ∉ liftLeaves X := by
  simp [liftLeaves]

@[simp]
private lemma card_liftLeaves {n : ℕ} (X : Finset (Fin n)) :
    (liftLeaves X).card = X.card := by
  simp [liftLeaves]

@[simp]
private lemma optionLeaves_liftLeaves {n : ℕ} (X : Finset (Fin n)) :
    optionLeaves (liftLeaves X) = X := by
  ext i
  simp [optionLeaves, liftLeaves]

@[simp]
private lemma optionLeaves_insert_none {n : ℕ} (X : Finset (Fin n)) :
    optionLeaves (insert none (liftLeaves X)) = X := by
  ext i
  simp [optionLeaves, liftLeaves]

private lemma liftLeaves_optionLeaves_of_none_notMem {n : ℕ}
    {S : Finset (Option (Fin n))} (h : none ∉ S) :
    liftLeaves (optionLeaves S) = S := by
  ext z
  cases z with
  | none => simp [h]
  | some i => simp

private lemma insert_none_liftLeaves_optionLeaves_of_none_mem {n : ℕ}
    {S : Finset (Option (Fin n))} (h : none ∈ S) :
    insert none (liftLeaves (optionLeaves S)) = S := by
  ext z
  cases z with
  | none => simp [h]
  | some i => simp

private lemma card_optionLeaves_of_none_notMem {n : ℕ}
    {S : Finset (Option (Fin n))} (h : none ∉ S) :
    (optionLeaves S).card = S.card := by
  calc (optionLeaves S).card
      = (liftLeaves (optionLeaves S)).card := (card_liftLeaves _).symm
    _ = S.card := by rw [liftLeaves_optionLeaves_of_none_notMem h]

private lemma card_optionLeaves_of_none_mem {n : ℕ}
    {S : Finset (Option (Fin n))} (h : none ∈ S) :
    (optionLeaves S).card = S.card - 1 := by
  have hEq := insert_none_liftLeaves_optionLeaves_of_none_mem h
  have hcard : (insert none (liftLeaves (optionLeaves S))).card = S.card :=
    congrArg Finset.card hEq
  rw [Finset.card_insert_of_notMem (none_notMem_liftLeaves _), card_liftLeaves] at hcard
  omega

/-- Bijection from `(k - 1)`-subsets and `k`-subsets of `Fin n` to `k`-subsets of
`Option (Fin n)`, inserting the center `none` on the left summand. -/
def bipartiteToStarTokenEquiv (n k : ℕ) (hk : 1 ≤ k) :
    ({X : Finset (Fin n) // X.card = k - 1} ⊕
      {A : Finset (Fin n) // A.card = k}) ≃
    {S : Finset (Option (Fin n)) // S.card = k} where
  toFun
    | Sum.inl X =>
        ⟨insert none (liftLeaves X.1), by
          rw [Finset.card_insert_of_notMem (none_notMem_liftLeaves _), card_liftLeaves, X.2]
          omega⟩
    | Sum.inr A =>
        ⟨liftLeaves A.1, by rw [card_liftLeaves, A.2]⟩
  invFun S :=
    if h : none ∈ S.1 then
      Sum.inl ⟨optionLeaves S.1, by rw [card_optionLeaves_of_none_mem h, S.2]⟩
    else
      Sum.inr ⟨optionLeaves S.1, by rw [card_optionLeaves_of_none_notMem h, S.2]⟩
  left_inv := by
    rintro (X | A)
    · simp only [Finset.mem_insert_self, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      exact optionLeaves_insert_none X.1
    · have hnone : none ∉ liftLeaves A.1 := none_notMem_liftLeaves A.1
      simp only [hnone, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      exact optionLeaves_liftLeaves A.1
  right_inv S := by
    by_cases h : none ∈ S.1
    · simp only [h, ↓reduceDIte]
      apply Subtype.ext
      exact insert_none_liftLeaves_optionLeaves_of_none_mem h
    · simp only [h, ↓reduceDIte]
      apply Subtype.ext
      exact liftLeaves_optionLeaves_of_none_notMem h

private lemma starToken_adj_insert_none_liftLeaves {n k : ℕ} (hk : 1 ≤ k)
    (X : {X : Finset (Fin n) // X.card = k - 1})
    (A : {A : Finset (Fin n) // A.card = k}) :
    (tokenGraph (starGraph n) k).Adj
      (bipartiteToStarTokenEquiv n k hk (Sum.inl X))
      (bipartiteToStarTokenEquiv n k hk (Sum.inr A)) ↔
      X.1 ⊆ A.1 := by
  let S : Finset (Option (Fin n)) := insert none (liftLeaves X.1)
  let T : Finset (Option (Fin n)) := liftLeaves A.1
  change (∃ u ∈ S \ T, ∃ v ∈ T \ S,
      symmDiff S T = ({u, v} : Finset (Option (Fin n))) ∧ (starGraph n).Adj u v) ↔
    X.1 ⊆ A.1
  constructor
  · rintro ⟨u, hu, v, hv, hsd, hadj⟩
    have hvT : v ∈ T := (Finset.mem_sdiff.mp hv).1
    rcases mem_liftLeaves.mp hvT with ⟨i, hiA, rfl⟩
    have hu_none : u = none := by
      cases u with
      | none => rfl
      | some j => exact False.elim (hadj rfl)
    subst hu_none
    intro j hjX
    by_contra hjA
    have hjsd : (some j : Option (Fin n)) ∈ symmDiff S T := by
      apply Finset.mem_symmDiff.mpr
      left
      exact ⟨Finset.mem_insert_of_mem (mem_liftLeaves.mpr ⟨j, hjX, rfl⟩), by
        simp [T, hjA]⟩
    rw [hsd] at hjsd
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
      Option.some.injEq] at hjsd
    subst hjsd
    have hv_notS : (some j : Option (Fin n)) ∉ S := (Finset.mem_sdiff.mp hv).2
    exact hv_notS (Finset.mem_insert_of_mem (mem_liftLeaves.mpr ⟨j, hjX, rfl⟩))
  · intro hsub
    have hcard_sdiff : (A.1 \ X.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, A.2, X.2]
      omega
    rcases Finset.card_eq_one.mp hcard_sdiff with ⟨i, hiEq⟩
    have hiMem : i ∈ A.1 \ X.1 := by rw [hiEq]; exact Finset.mem_singleton_self i
    have hiA : i ∈ A.1 := (Finset.mem_sdiff.mp hiMem).1
    have hiNotX : i ∉ X.1 := (Finset.mem_sdiff.mp hiMem).2
    have hadj_star : (starGraph n).Adj none (some i) := by
      simp [starGraph]
    refine ⟨none, ?_, some i, ?_, ?_, hadj_star⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, none_notMem_liftLeaves _⟩
    · refine Finset.mem_sdiff.mpr ⟨mem_liftLeaves.mpr ⟨i, hiA, rfl⟩, ?_⟩
      simp [S, hiNotX]
    · ext z
      rw [Finset.mem_symmDiff]
      cases z with
      | none =>
        simp [S, T]
      | some j =>
        simp only [S, T, Finset.mem_insert, reduceCtorEq, false_or, mem_liftLeaves,
          Option.some.injEq, exists_eq_right, Finset.mem_singleton]
        constructor
        · rintro (⟨hjX, hjNotA⟩ | ⟨hjA, hjNotX⟩)
          · exact False.elim (hjNotA (hsub hjX))
          · have hjsdiff : j ∈ A.1 \ X.1 := Finset.mem_sdiff.mpr ⟨hjA, hjNotX⟩
            rw [hiEq, Finset.mem_singleton] at hjsdiff
            exact hjsdiff
        · rintro rfl
          exact Or.inr ⟨hiA, hiNotX⟩

/-- Graph isomorphism `F_k(S_n) ≃g B(n; k - 1, k)` (`arXiv:2611.11191v1`,
Theorem 3.1). -/
def tokenGraphStarIso (n k : ℕ) (hk : 1 ≤ k) :
    tokenGraph (starGraph n) k ≃g bipartiteInclusionGraph n k :=
  SimpleGraph.Iso.symm
    { toEquiv := bipartiteToStarTokenEquiv n k hk
      map_rel_iff' := by
        intro p q
        cases p with
        | inl X =>
          cases q with
          | inl Y =>
            simp only [bipartiteInclusionGraph, iff_false]
            rintro ⟨u, hu, v, hv, -, hadj⟩
            have hu_ne : u ≠ none := by
              intro h
              subst h
              exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_self _ _)
            have hv_ne : v ≠ none := by
              intro h
              subst h
              exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_self _ _)
            cases u with
            | none => exact hu_ne rfl
            | some i =>
              cases v with
              | none => exact hv_ne rfl
              | some j => exact hadj rfl
          | inr A =>
            exact starToken_adj_insert_none_liftLeaves hk X A
        | inr A =>
          cases q with
          | inl X =>
            rw [SimpleGraph.adj_comm]
            simpa [bipartiteInclusionGraph] using
              starToken_adj_insert_none_liftLeaves hk X A
          | inr B =>
            simp only [bipartiteInclusionGraph, iff_false]
            rintro ⟨u, hu, v, hv, -, hadj⟩
            have huT : u ∈ liftLeaves A.1 := (Finset.mem_sdiff.mp hu).1
            have hvT : v ∈ liftLeaves B.1 := (Finset.mem_sdiff.mp hv).1
            rcases mem_liftLeaves.mp huT with ⟨i, -, rfl⟩
            rcases mem_liftLeaves.mp hvT with ⟨j, -, rfl⟩
            exact hadj rfl }

theorem dominationNumber_tokenGraph_star_eq (n k : ℕ) (hk : 1 ≤ k) :
    dominationNumber (tokenGraph (starGraph n) k) =
      dominationNumber (bipartiteInclusionGraph n k) :=
  dominationNumber_eq_of_iso (tokenGraphStarIso n k hk)

end StarGraph

section HypergraphReduction

/-- Hypergraph complement reduction (`arXiv:2611.11191v1`, Proposition 4.1):
if `H` is a `K_k^{(k-1)}`-free family of `(k - 1)`-subsets of `Fin n` and `Dk`
is a family of `k`-subsets of `Fin n` covering every edge of `H`, then putting
`(\binom{[n]}{k-1} \setminus H) ⊔ Dk` yields a dominating set of
`bipartiteInclusionGraph n k` of cardinality `Nat.choose n (k - 1) - H.card + Dk.card`. -/
theorem dominationNumber_bipartiteInclusion_add_le_of_cliqueFree_cover
    {n k : ℕ}
    (H Dk : Finset (Finset (Fin n)))
    (hH_card : ∀ e ∈ H, e.card = k - 1)
    (hDk_card : ∀ A ∈ Dk, A.card = k)
    (hH_free : ∀ U : Finset (Fin n), U.card = k → ∃ v ∈ U, U.erase v ∉ H)
    (hcover : ∀ e ∈ H, ∃ A ∈ Dk, e ⊆ A) :
    dominationNumber (bipartiteInclusionGraph n k) + H.card ≤
      Nat.choose n (k - 1) + Dk.card := by
  have hH_sub : H ⊆ (Finset.univ : Finset (Fin n)).powersetCard (k - 1) := by
    intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hH_card e he⟩
  have hDk_sub : Dk ⊆ (Finset.univ : Finset (Fin n)).powersetCard k := by
    intro A hA
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hDk_card A hA⟩
  let D_km1 : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard (k - 1)) \ H
  let D_left : Finset {X : Finset (Fin n) // X.card = k - 1} :=
    Finset.univ.filter (fun X => X.1 ∈ D_km1)
  let D_right : Finset {A : Finset (Fin n) // A.card = k} :=
    Finset.univ.filter (fun A => A.1 ∈ Dk)
  let D : Finset ({X : Finset (Fin n) // X.card = k - 1} ⊕
      {A : Finset (Fin n) // A.card = k}) :=
    D_left.map Function.Embedding.inl ∪ D_right.map Function.Embedding.inr
  have hD_left_map : D_left.map (Function.Embedding.subtype _) = D_km1 := by
    ext X
    constructor
    · intro hX
      rcases Finset.mem_map.mp hX with ⟨Y, hY, rfl⟩
      exact (Finset.mem_filter.mp hY).2
    · intro hX
      have hXcard : X.card = k - 1 :=
        (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hX).1).2
      exact Finset.mem_map.mpr
        ⟨⟨X, hXcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩, rfl⟩
  have hD_right_map : D_right.map (Function.Embedding.subtype _) = Dk := by
    ext A
    constructor
    · intro hA
      rcases Finset.mem_map.mp hA with ⟨B, hB, rfl⟩
      exact (Finset.mem_filter.mp hB).2
    · intro hA
      exact Finset.mem_map.mpr
        ⟨⟨A, hDk_card A hA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, rfl⟩
  have hD_disj : Disjoint (D_left.map Function.Embedding.inl)
      (D_right.map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_map.mp hw1 with ⟨X, -, rfl⟩
    rcases Finset.mem_map.mp hw2 with ⟨A, -, hEq⟩
    simp at hEq
  have hD_dom : IsDominatingSet (bipartiteInclusionGraph n k) D := by
    intro q
    cases q with
    | inl X =>
      by_cases hXin : X.1 ∈ D_km1
      · left
        exact Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hXin⟩, rfl⟩)
      · right
        have hXpow : X.1 ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1) :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X.1, X.2⟩
        have hXH : X.1 ∈ H := by
          by_contra hnotH
          exact hXin (Finset.mem_sdiff.mpr ⟨hXpow, hnotH⟩)
        rcases hcover X.1 hXH with ⟨A, hADk, hXA⟩
        let A_sub : {A : Finset (Fin n) // A.card = k} := ⟨A, hDk_card A hADk⟩
        exact ⟨Sum.inr A_sub, Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨A_sub, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hADk⟩, rfl⟩),
          hXA⟩
    | inr A =>
      by_cases hAin : A.1 ∈ Dk
      · left
        exact Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hAin⟩, rfl⟩)
      · right
        rcases hH_free A.1 A.2 with ⟨v, hvA, hnotH⟩
        have her_card : (A.1.erase v).card = k - 1 := by
          rw [Finset.card_erase_of_mem hvA, A.2]
        have her_pow : A.1.erase v ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1) :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, her_card⟩
        have her_D : A.1.erase v ∈ D_km1 := Finset.mem_sdiff.mpr ⟨her_pow, hnotH⟩
        let X_sub : {X : Finset (Fin n) // X.card = k - 1} := ⟨A.1.erase v, her_card⟩
        exact ⟨Sum.inl X_sub, Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨X_sub, Finset.mem_filter.mpr ⟨Finset.mem_univ _, her_D⟩, rfl⟩),
          Finset.erase_subset v A.1⟩
  have hle_dom := dominationNumber_le_of_isDominatingSet (bipartiteInclusionGraph n k) hD_dom
  have hD_card_add : D.card + H.card = Nat.choose n (k - 1) + Dk.card := by
    have h1 : D.card = D_km1.card + Dk.card := by
      calc D.card
          = (D_left.map Function.Embedding.inl).card +
              (D_right.map Function.Embedding.inr).card :=
            Finset.card_union_of_disjoint hD_disj
        _ = D_left.card + D_right.card := by rw [Finset.card_map, Finset.card_map]
        _ = D_km1.card + Dk.card := by
            rw [← hD_left_map, ← hD_right_map, Finset.card_map, Finset.card_map]
    have h2 : D_km1.card + H.card = Nat.choose n (k - 1) := by
      dsimp [D_km1]
      rw [Finset.card_sdiff_add_card_eq_card hH_sub,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    omega
  omega

/-- Embedding form of Proposition 4.1: any `K_k^{(k-1)}`-free `(k - 1)`-uniform
hypergraph `H` and covering `k`-family `Dk` on a finite type `α` equipped with an
embedding `ι : α ↪ Fin n` transfers directly to an upper bound on
`dominationNumber (tokenGraph (starGraph n) k)`. -/
theorem dominationNumber_tokenGraph_star_add_le_of_embedded_cover
    {α : Type*} [Fintype α] [DecidableEq α]
    {n k : ℕ} (hk : 2 ≤ k) (ι : α ↪ Fin n)
    (H Dk : Finset (Finset α))
    (hH_card : ∀ e ∈ H, e.card = k - 1)
    (hDk_card : ∀ A ∈ Dk, A.card = k)
    (hH_free : ∀ U : Finset α, U.card = k → ∃ v ∈ U, U.erase v ∉ H)
    (hcover : ∀ e ∈ H, ∃ A ∈ Dk, e ⊆ A) :
    dominationNumber (tokenGraph (starGraph n) k) + H.card ≤
      Nat.choose n (k - 1) + Dk.card := by
  let mapSet : Finset α ↪ Finset (Fin n) :=
    ⟨fun s => s.map ι, fun s₁ s₂ h => by
      dsimp at h
      ext x
      have hmem : ι x ∈ s₁.map ι ↔ ι x ∈ s₂.map ι := by rw [h]
      simpa using hmem⟩
  let H' : Finset (Finset (Fin n)) := H.map mapSet
  let Dk' : Finset (Finset (Fin n)) := Dk.map mapSet
  have hH'_card : ∀ e' ∈ H', e'.card = k - 1 := by
    intro e' he'
    rcases Finset.mem_map.mp he' with ⟨e, heH, rfl⟩
    change (e.map ι).card = k - 1
    rw [Finset.card_map]
    exact hH_card e heH
  have hDk'_card : ∀ A' ∈ Dk', A'.card = k := by
    intro A' hA'
    rcases Finset.mem_map.mp hA' with ⟨A, hADk, rfl⟩
    change (A.map ι).card = k
    rw [Finset.card_map]
    exact hDk_card A hADk
  have hcover' : ∀ e' ∈ H', ∃ A' ∈ Dk', e' ⊆ A' := by
    intro e' he'
    rcases Finset.mem_map.mp he' with ⟨e, heH, rfl⟩
    rcases hcover e heH with ⟨A, hADk, heA⟩
    refine ⟨mapSet A, Finset.mem_map_of_mem mapSet hADk, ?_⟩
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨x, hxe, rfl⟩
    exact Finset.mem_map_of_mem ι (heA hxe)
  have hH'_free : ∀ U' : Finset (Fin n), U'.card = k → ∃ z ∈ U', U'.erase z ∉ H' := by
    intro U' hU'
    let im : Finset (Fin n) := Finset.univ.map ι
    by_cases hsub : U' ⊆ im
    · let U : Finset α := Finset.univ.filter (fun x => ι x ∈ U')
      have hU_map : U.map ι = U' := by
        ext z
        simp only [U, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hz
          rcases Finset.mem_map.mp (hsub hz) with ⟨x, -, rfl⟩
          exact ⟨x, hz, rfl⟩
      have hU_card : U.card = k := by
        rw [← Finset.card_map ι, hU_map, hU']
      rcases hH_free U hU_card with ⟨v, hvU, hnotH⟩
      refine ⟨ι v, ?_, ?_⟩
      · rw [← hU_map]; exact Finset.mem_map_of_mem ι hvU
      · intro hmem'
        rcases Finset.mem_map.mp hmem' with ⟨e, heH, heEq⟩
        have herEq : (U.erase v).map ι = U'.erase (ι v) := by
          rw [← hU_map]
          ext z
          simp only [Finset.mem_map, Finset.mem_erase]
          constructor
          · rintro ⟨x, ⟨hxv, hxU⟩, rfl⟩
            exact ⟨fun hEq => hxv (ι.injective hEq), x, hxU, rfl⟩
          · rintro ⟨hzv, x, hxU, rfl⟩
            exact ⟨x, ⟨fun hEq => hzv (congrArg ι hEq), hxU⟩, rfl⟩
        have he_eq_er : e = U.erase v := mapSet.injective (heEq.trans herEq.symm)
        exact hnotH (he_eq_er ▸ heH)
    · have hnot_empty : (U' \ im).Nonempty := Finset.sdiff_nonempty.mpr hsub
      rcases hnot_empty with ⟨z₀, hz₀⟩
      have hz₀U : z₀ ∈ U' := (Finset.mem_sdiff.mp hz₀).1
      have hz₀NotIm : z₀ ∉ im := (Finset.mem_sdiff.mp hz₀).2
      have hcard_er : 0 < (U'.erase z₀).card := by
        rw [Finset.card_erase_of_mem hz₀U, hU']
        omega
      rcases Finset.card_pos.mp hcard_er with ⟨w, hw⟩
      have hw_ne : w ≠ z₀ := (Finset.mem_erase.mp hw).1
      have hwU : w ∈ U' := (Finset.mem_erase.mp hw).2
      refine ⟨w, hwU, ?_⟩
      intro hmem'
      rcases Finset.mem_map.mp hmem' with ⟨e, -, heEq⟩
      have hz₀_in_er : z₀ ∈ U'.erase w := Finset.mem_erase.mpr ⟨hw_ne.symm, hz₀U⟩
      rw [← heEq] at hz₀_in_er
      rcases Finset.mem_map.mp hz₀_in_er with ⟨x, -, hxEq⟩
      exact hz₀NotIm (hxEq ▸ Finset.mem_map_of_mem ι (Finset.mem_univ x))
  rw [dominationNumber_tokenGraph_star_eq n k (by omega)]
  have hmain := dominationNumber_bipartiteInclusion_add_le_of_cliqueFree_cover
    H' Dk' hH'_card hDk'_card hH'_free hcover'
  simpa [H', Dk', Finset.card_map] using hmain

/-- Standard row-major embedding `Fin m × Fin q ↪ Fin n` whenever `m * q ≤ n`. -/
def gridToFinEmbedding {m q n : ℕ} (hmq : m * q ≤ n) :
    Fin m × Fin q ↪ Fin n where
  toFun p := ⟨p.1.1 * q + p.2.1, by
    have h1 : (p.1.1 + 1) * q ≤ m * q := Nat.mul_le_mul_right q p.1.2
    have h2 : p.1.1 * q + p.2.1 < (p.1.1 + 1) * q := by
      have := p.2.2
      rw [Nat.add_one_mul]
      omega
    omega⟩
  inj' := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ hEq
    simp only [Fin.ext_iff] at hEq
    have hq_pos : 0 < q := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 x₁)
    have hi : i₁.1 = i₂.1 := by
      have hd1 : (i₁.1 * q + x₁.1) / q = i₁.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt x₁.2, add_zero]
      have hd2 : (i₂.1 * q + x₂.1) / q = i₂.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt x₂.2, add_zero]
      rw [← hd1, ← hd2, hEq]
    have hx : x₁.1 = x₂.1 := by rw [hi] at hEq; omega
    exact Prod.ext (Fin.ext hi) (Fin.ext hx)

/-- Symmetric-difference move characterization of adjacency in `tokenGraph (starGraph n) k`
in pure Mathlib `Finset` terms for any `k : ℕ`. -/
theorem starToken_adj_iff_symmDiff {n k : ℕ}
    (T S : {A : Finset (Option (Fin n)) // A.card = k}) :
    (tokenGraph (starGraph n) k).Adj T S ↔
      (symmDiff T.1 S.1).card = 2 ∧ (none : Option (Fin n)) ∈ symmDiff T.1 S.1 := by
  rw [tokenGraph_adj_iff_symmDiff]
  constructor
  · rintro ⟨u, v, hadj, hsd⟩
    have huv : u ≠ v := (starGraph n).ne_of_adj hadj
    rw [hsd, Finset.card_pair huv]
    rcases (starGraph_adj_iff n u v).mp hadj with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, by simp⟩
    · exact ⟨rfl, by simp⟩
  · rintro ⟨hcard2, hnone⟩
    rcases Finset.card_eq_two.mp hcard2 with ⟨u, v, huv, hpair⟩
    rw [hpair] at hnone
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnone
    have hadj : (starGraph n).Adj u v := by
      rcases hnone with rfl | rfl
      · cases v with
        | none => exact False.elim (huv rfl)
        | some i => simp [starGraph]
      · cases u with
        | none => exact False.elim (huv rfl)
        | some i => simp [starGraph]
    exact ⟨u, v, hadj, hpair⟩

/-- Translates any upper bound `dominationNumber (tokenGraph (starGraph n) k) ≤ B`
into the pure Mathlib `Finset` existence of a `k`-uniform family `𝒟` of
cardinality `≤ B` dominating all `k`-subsets of `Option (Fin n)`. -/
theorem exists_star_token_dominating_finset_le {n k B : ℕ}
    (hB : dominationNumber (tokenGraph (starGraph n) k) ≤ B) :
    ∃ 𝒟 : Finset (Finset (Option (Fin n))),
      (∀ S ∈ 𝒟, S.card = k) ∧
      (∀ T : Finset (Option (Fin n)), T.card = k →
        T ∈ 𝒟 ∨ ∃ S ∈ 𝒟, (symmDiff T S).card = 2 ∧ (none : Option (Fin n)) ∈ symmDiff T S) ∧
      𝒟.card ≤ B := by
  rcases exists_isDominatingSet_card_eq_dominationNumber (tokenGraph (starGraph n) k) with
    ⟨D, hD, hDcard⟩
  let 𝒟 : Finset (Finset (Option (Fin n))) := D.map (Function.Embedding.subtype _)
  refine ⟨𝒟, ?_, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_map.mp hS with ⟨A, -, rfl⟩
    exact A.2
  · intro T hT
    rcases hD ⟨T, hT⟩ with hmem | ⟨A, hAD, hadj⟩
    · exact Or.inl (Finset.mem_map.mpr ⟨⟨T, hT⟩, hmem, rfl⟩)
    · right
      exact ⟨A.1, Finset.mem_map.mpr ⟨A, hAD, rfl⟩,
        (starToken_adj_iff_symmDiff ⟨T, hT⟩ A).mp hadj⟩
  · rw [Finset.card_map, hDcard]
    exact hB

end HypergraphReduction

end TruthMines.StarTokenGraphDomination
