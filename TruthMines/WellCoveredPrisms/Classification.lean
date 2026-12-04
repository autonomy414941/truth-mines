import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import TruthMines.WellCoveredCartesianSquares.Classification

/-!
# Well-covered prisms of triangle-free graphs

A graph is well-covered when all its maximal independent sets have the same size. The prism of a
graph `G` is the Cartesian product `G □ K₂`. A vertex `x` of `G` is isolatable when some
independent set `J` of `G` satisfies `V(G) \ N[J] = {x}`. For a triangle-free graph `G` on a finite
vertex type, this file proves:

* `not_adj_of_isIsolatable_of_isWellCovered_prism` (Theorem A): if the prism of `G` is
  well-covered, then every isolatable vertex of `G` has no neighbour;
* `not_isIsolatable_of_isWellCovered_prism` (Corollary B): if moreover `G` is connected and has
  at least two vertices, then `G` has no isolatable vertex. This is Conjecture 4.1 of Hartnell,
  Rall, and Wash, "On well-covered Cartesian products", Graphs and Combinatorics 34 (2018),
  without its hypothesis that `G` contains a cycle of order 4;
* `isWellCovered_prism_of_isolatable_imp_isolated` (Proposition 12): the converse, which is
  Theorems 2.3 and 3.9 of that paper with isolated vertices allowed;
* `isWellCovered_prism_iff` (Theorem C): the prism of `G` is well-covered if and only if every
  isolatable vertex of `G` has no neighbour.

The proof is the one in `experiments/well-covered-prisms/README.md`, and the names of the
statements and the lemma numbers below are the ones used there.
-/

namespace TruthMines.WellCoveredPrisms

open TruthMines.WellCoveredCartesianSquares

variable {V : Type*}

/-- The prism of `G`: the Cartesian product of `G` with the complete graph on two vertices. -/
abbrev prism (G : SimpleGraph V) : SimpleGraph (V × Bool) :=
  G □ (⊤ : SimpleGraph Bool)

theorem prism_adj {G : SimpleGraph V} {a b : V} {i j : Bool} :
    (prism G).Adj (a, i) (b, j) ↔ G.Adj a b ∧ i = j ∨ i ≠ j ∧ a = b := by
  rw [SimpleGraph.boxProd_adj, SimpleGraph.top_adj]

/-- `x` is an isolatable vertex of `G`: some independent set `J` has `V \ N[J] = {x}`. -/
def IsIsolatable (G : SimpleGraph V) (x : V) : Prop :=
  ∃ J : Set V, G.IsIndepSet J ∧ {v | v ∉ J ∧ ∀ u ∈ J, ¬G.Adj v u} = {x}

/-- `J` is an isolating set of `x`: `J` is independent, and the vertices in `J` or with a neighbour
in `J` are exactly the vertices other than `x`. -/
def Isolates (G : SimpleGraph V) (x : V) (J : Set V) : Prop :=
  (∀ a ∈ J, ∀ b ∈ J, ¬G.Adj a b) ∧ ∀ v, (v ∈ J ∨ ∃ u ∈ J, G.Adj v u) ↔ v ≠ x

theorem isIsolatable_iff {G : SimpleGraph V} {x : V} :
    IsIsolatable G x ↔ ∃ J, Isolates G x J := by
  constructor
  · rintro ⟨J, hJ, hx⟩
    refine ⟨J, fun a ha b hb hab => hJ ha hb (G.ne_of_adj hab) hab, fun v => ?_⟩
    have hv : (v ∉ J ∧ ∀ u ∈ J, ¬G.Adj v u) ↔ v = x := by
      have := Set.ext_iff.mp hx v
      simpa using this
    constructor
    · rintro (h | ⟨u, hu, hvu⟩) hvx
      · exact (hv.mpr hvx).1 h
      · exact (hv.mpr hvx).2 u hu hvu
    · intro hvx
      by_contra hno
      exact hvx (hv.mp ⟨fun h => hno (Or.inl h), fun u hu hvu => hno (Or.inr ⟨u, hu, hvu⟩)⟩)
  · rintro ⟨J, hJ, hx⟩
    refine ⟨J, fun a ha b hb _ hab => hJ a ha b hb hab, ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hvx
      rcases (hx v).mpr hvx with h | ⟨u, hu, hvu⟩
      · exact h1 h
      · exact h2 u hu hvu
    · rintro rfl
      exact ⟨fun h => (hx v).mp (Or.inl h) rfl, fun u hu hvu => (hx v).mp (Or.inr ⟨u, hu, hvu⟩) rfl⟩

section Certificates

/-- Lemma 1 for a set of vertices: `S ∪ {p}` is independent, `q₁` and `q₂` are distinct
nonadjacent neighbours of `p`, and every other neighbour of `q₁` or `q₂` has a neighbour in
`S`. -/
theorem not_isWellCovered_of_leaves {W : Type*} [Fintype W] {H : SimpleGraph W} (S : Set W)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ¬H.Adj a b) {p q₁ q₂ : W} (hpS : ∀ s ∈ S, ¬H.Adj p s)
    (hq : q₁ ≠ q₂) (hqq : ¬H.Adj q₁ q₂) (hpq₁ : H.Adj p q₁) (hpq₂ : H.Adj p q₂)
    (hcov₁ : ∀ n, H.Adj q₁ n → n = p ∨ ∃ b ∈ S, H.Adj n b)
    (hcov₂ : ∀ n, H.Adj q₂ n → n = p ∨ ∃ b ∈ S, H.Adj n b) : ¬IsWellCovered H := by
  classical
  intro hwc
  have hmem : ∀ a, a ∈ insert p (Finset.univ.filter (· ∈ S)) ↔ a = p ∨ a ∈ S := by
    intro a
    simp
  refine not_wellCoveredIn_of_swap (U := Finset.univ)
    (B := insert p (Finset.univ.filter (· ∈ S))) (Finset.subset_univ _) ?_
    (Finset.mem_insert_self _ _) (Finset.mem_univ _) (Finset.mem_univ _) hq hqq hpq₁ hpq₂ ?_ ?_
    (wellCoveredIn_univ_iff.mpr hwc)
  · intro a ha b hb hab
    rcases (hmem a).mp ha with ha | ha <;> rcases (hmem b).mp hb with hb | hb
    · rw [ha, hb] at hab
      exact H.irrefl hab
    · rw [ha] at hab
      exact hpS b hb hab
    · rw [hb] at hab
      exact hpS a ha hab.symm
    · exact hS a ha b hb hab
  · intro n _ hn
    rcases hcov₁ n hn with h | ⟨b, hb, hnb⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, (hmem b).mpr (Or.inr hb), hnb⟩
  · intro n _ hn
    rcases hcov₂ n hn with h | ⟨b, hb, hnb⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, (hmem b).mpr (Or.inr hb), hnb⟩

variable {G : SimpleGraph V}

/-- The copies in layer 1 of the vertices of `A` and the copies in layer 2 of the vertices of
`B`. Layer 1 is `false` and layer 2 is `true`. -/
def layers (A B : Set V) : Set (V × Bool) :=
  {q | q.2 = false ∧ q.1 ∈ A ∨ q.2 = true ∧ q.1 ∈ B}

theorem layers_indep {A B : Set V} (hA : ∀ a ∈ A, ∀ b ∈ A, ¬G.Adj a b)
    (hB : ∀ a ∈ B, ∀ b ∈ B, ¬G.Adj a b) (hAB : ∀ a ∈ A, a ∉ B) :
    ∀ a ∈ layers A B, ∀ b ∈ layers A B, ¬(prism G).Adj a b := by
  rintro ⟨a, i⟩ ha ⟨b, j⟩ hb hab
  rw [prism_adj] at hab
  rcases ha with ⟨hi, ha⟩ | ⟨hi, ha⟩ <;> rcases hb with ⟨hj, hb⟩ | ⟨hj, hb⟩ <;>
    simp only at hi hj ha hb <;> subst hi <;> subst hj
  · rcases hab with ⟨h, -⟩ | ⟨h, -⟩
    · exact hA a ha b hb h
    · exact h rfl
  · rcases hab with ⟨-, h⟩ | ⟨-, h⟩
    · exact Bool.false_ne_true h
    · rw [h] at ha
      exact hAB b ha hb
  · rcases hab with ⟨-, h⟩ | ⟨-, h⟩
    · exact Bool.false_ne_true h.symm
    · rw [h] at ha
      exact hAB b hb ha
  · rcases hab with ⟨h, -⟩ | ⟨h, -⟩
    · exact hB a ha b hb h
    · exact h rfl

variable [Fintype V]

/-- A certificate whose support `p` and leaves `l₁`, `l₂` lie in layer 1. The certificate set is
`layers A B`. -/
theorem not_isWellCovered_of_horizontal (A B : Set V) (hA : ∀ a ∈ A, ∀ b ∈ A, ¬G.Adj a b)
    (hB : ∀ a ∈ B, ∀ b ∈ B, ¬G.Adj a b) (hAB : ∀ a ∈ A, a ∉ B) {p l₁ l₂ : V}
    (hpA : ∀ a ∈ A, ¬G.Adj p a) (hpB : p ∉ B) (hl : l₁ ≠ l₂) (hll : ¬G.Adj l₁ l₂)
    (hpl₁ : G.Adj p l₁) (hpl₂ : G.Adj p l₂) (hB₁ : ∃ b ∈ B, G.Adj l₁ b)
    (hB₂ : ∃ b ∈ B, G.Adj l₂ b)
    (hcov₁ : ∀ u, G.Adj l₁ u → u = p ∨ u ∈ B ∨ ∃ a ∈ A, G.Adj u a)
    (hcov₂ : ∀ u, G.Adj l₂ u → u = p ∨ u ∈ B ∨ ∃ a ∈ A, G.Adj u a) :
    ¬IsWellCovered (prism G) := by
  have cover : ∀ l : V, (∃ b ∈ B, G.Adj l b) →
      (∀ u, G.Adj l u → u = p ∨ u ∈ B ∨ ∃ a ∈ A, G.Adj u a) →
      ∀ n, (prism G).Adj (l, false) n → n = (p, false) ∨ ∃ b ∈ layers A B, (prism G).Adj n b := by
    rintro l ⟨b, hb, hlb⟩ hcov ⟨u, i⟩ hn
    rw [prism_adj] at hn
    rcases hn with ⟨hlu, hi⟩ | ⟨hi, hlu⟩
    · subst hi
      rcases hcov u hlu with h | h | ⟨a, ha, hua⟩
      · exact Or.inl (by rw [h])
      · exact Or.inr ⟨(u, true), Or.inr ⟨rfl, h⟩, prism_adj.mpr (Or.inr ⟨Bool.false_ne_true, rfl⟩)⟩
      · exact Or.inr ⟨(a, false), Or.inl ⟨rfl, ha⟩, prism_adj.mpr (Or.inl ⟨hua, rfl⟩)⟩
    · have hi' : i = true := by
        cases i
        · exact absurd rfl hi
        · rfl
      subst hi' hlu
      exact Or.inr ⟨(b, true), Or.inr ⟨rfl, hb⟩, prism_adj.mpr (Or.inl ⟨hlb, rfl⟩)⟩
  refine not_isWellCovered_of_leaves (H := prism G) (layers A B) (layers_indep hA hB hAB)
    (p := (p, false)) (q₁ := (l₁, false)) (q₂ := (l₂, false)) ?_ ?_ ?_ ?_ ?_
    (cover l₁ hB₁ hcov₁) (cover l₂ hB₂ hcov₂)
  · rintro ⟨a, i⟩ ha hadj
    rw [prism_adj] at hadj
    rcases ha with ⟨hi, ha⟩ | ⟨hi, ha⟩ <;> simp only at hi ha <;> subst hi
    · rcases hadj with ⟨h, -⟩ | ⟨h, -⟩
      · exact hpA a ha h
      · exact h rfl
    · rcases hadj with ⟨-, h⟩ | ⟨-, h⟩
      · exact Bool.false_ne_true h
      · rw [← h] at ha
        exact hpB ha
  · intro h
    exact hl (Prod.mk.inj h).1
  · intro h
    rw [prism_adj] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact hll h
    · exact h rfl
  · exact prism_adj.mpr (Or.inl ⟨hpl₁, rfl⟩)
  · exact prism_adj.mpr (Or.inl ⟨hpl₂, rfl⟩)

/-- A certificate whose support is the copy of `x` in layer 1 and whose leaves are the copy of
`y` in layer 1 and the copy of `x` in layer 2. The certificate set is `layers A B`. -/
theorem not_isWellCovered_of_vertical (A B : Set V) (hA : ∀ a ∈ A, ∀ b ∈ A, ¬G.Adj a b)
    (hB : ∀ a ∈ B, ∀ b ∈ B, ¬G.Adj a b) (hAB : ∀ a ∈ A, a ∉ B) {x y : V}
    (hxA : ∀ a ∈ A, ¬G.Adj x a) (hxB : x ∉ B) (hxy : G.Adj x y) (hyB : ∃ b ∈ B, G.Adj y b)
    (hcovy : ∀ u, G.Adj y u → u = x ∨ u ∈ B ∨ ∃ a ∈ A, G.Adj u a)
    (hcovx : ∀ u, G.Adj x u → u ∈ A ∨ ∃ b ∈ B, G.Adj u b) : ¬IsWellCovered (prism G) := by
  refine not_isWellCovered_of_leaves (H := prism G) (layers A B) (layers_indep hA hB hAB)
    (p := (x, false)) (q₁ := (y, false)) (q₂ := (x, true)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, i⟩ ha hadj
    rw [prism_adj] at hadj
    rcases ha with ⟨hi, ha⟩ | ⟨hi, ha⟩ <;> simp only at hi ha <;> subst hi
    · rcases hadj with ⟨h, -⟩ | ⟨h, -⟩
      · exact hxA a ha h
      · exact h rfl
    · rcases hadj with ⟨-, h⟩ | ⟨-, h⟩
      · exact Bool.false_ne_true h
      · rw [← h] at ha
        exact hxB ha
  · intro h
    exact Bool.false_ne_true (Prod.mk.inj h).2
  · intro h
    rw [prism_adj] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact Bool.false_ne_true h
    · rw [h] at hxy
      exact G.irrefl hxy
  · exact prism_adj.mpr (Or.inl ⟨hxy, rfl⟩)
  · exact prism_adj.mpr (Or.inr ⟨Bool.false_ne_true, rfl⟩)
  · rintro ⟨u, i⟩ hn
    rw [prism_adj] at hn
    obtain ⟨b, hb, hyb⟩ := hyB
    rcases hn with ⟨hyu, hi⟩ | ⟨hi, hyu⟩
    · subst hi
      rcases hcovy u hyu with h | h | ⟨a, ha, hua⟩
      · exact Or.inl (by rw [h])
      · exact Or.inr ⟨(u, true), Or.inr ⟨rfl, h⟩, prism_adj.mpr (Or.inr ⟨Bool.false_ne_true, rfl⟩)⟩
      · exact Or.inr ⟨(a, false), Or.inl ⟨rfl, ha⟩, prism_adj.mpr (Or.inl ⟨hua, rfl⟩)⟩
    · have hi' : i = true := by
        cases i
        · exact absurd rfl hi
        · rfl
      subst hi' hyu
      exact Or.inr ⟨(b, true), Or.inr ⟨rfl, hb⟩, prism_adj.mpr (Or.inl ⟨hyb, rfl⟩)⟩
  · rintro ⟨u, i⟩ hn
    rw [prism_adj] at hn
    rcases hn with ⟨hxu, hi⟩ | ⟨hi, hxu⟩
    · subst hi
      rcases hcovx u hxu with h | ⟨b, hb, hub⟩
      · exact Or.inr ⟨(u, false), Or.inl ⟨rfl, h⟩, prism_adj.mpr (Or.inr ⟨Bool.false_ne_true.symm, rfl⟩)⟩
      · exact Or.inr ⟨(b, true), Or.inr ⟨rfl, hb⟩, prism_adj.mpr (Or.inl ⟨hub, rfl⟩)⟩
    · have hi' : i = false := by
        cases i
        · rfl
        · exact absurd rfl hi
      subst hi' hxu
      exact Or.inl rfl

/-- An independent set inside `U` extends to an independent set inside `U` that dominates the
rest of `U`. -/
theorem exists_maximal_indep (G : SimpleGraph V) {U M : Set V} (hMU : M ⊆ U)
    (hM : ∀ a ∈ M, ∀ b ∈ M, ¬G.Adj a b) :
    ∃ C : Set V, M ⊆ C ∧ C ⊆ U ∧ (∀ a ∈ C, ∀ b ∈ C, ¬G.Adj a b) ∧
      ∀ a ∈ U, a ∉ C → ∃ b ∈ C, G.Adj a b := by
  classical
  obtain ⟨s, hs, hsU, hind, hmax⟩ := exists_maxIndepIn G (U := Finset.univ.filter (· ∈ U))
    (s₀ := Finset.univ.filter (· ∈ M))
    (fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact hMU ha)
    (fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hM a ha b hb)
  refine ⟨(s : Set V), fun a ha => ?_, fun a ha => ?_, fun a ha b hb => hind a ha b hb,
    fun a ha has => ?_⟩
  · exact hs (by simpa using ha)
  · have := hsU ha
    simpa using this
  · exact hmax a (by simpa using ha) has

end Certificates

section OnlyIf

variable [Fintype V] {G : SimpleGraph V}

/-- The vertices of `J` with a neighbour in `N(x)`. -/
def near (G : SimpleGraph V) (x : V) (J : Set V) : Set V :=
  {t | t ∈ J ∧ ∃ y, G.Adj x y ∧ G.Adj y t}

/-- The vertices of `J` with no neighbour in `N(x)`. -/
def far (G : SimpleGraph V) (x : V) (J : Set V) : Set V :=
  {t | t ∈ J ∧ ∀ y, G.Adj x y → ¬G.Adj y t}

/-- The vertices outside `N[x]` and outside the near part of `J`. -/
def beyond (G : SimpleGraph V) (x : V) (J : Set V) : Set V :=
  {u | u ≠ x ∧ ¬G.Adj x u ∧ u ∉ near G x J}

/-- The neighbours of `z` in `J`. -/
def hits (G : SimpleGraph V) (J : Set V) (z : V) : Set V :=
  {t | t ∈ J ∧ G.Adj z t}

/-- `v` lies outside `N[x]` and outside `N[Q]`. -/
def Remote (G : SimpleGraph V) (x : V) (Q : Set V) (v : V) : Prop :=
  v ≠ x ∧ ¬G.Adj x v ∧ v ∉ Q ∧ ∀ q ∈ Q, ¬G.Adj v q

/-- The set `Q ∪ (N(x) \ {y})`, the layer 1 part of the certificates of Lemmas 8 and 11. -/
def sideSet (G : SimpleGraph V) (x : V) (Q : Set V) (y : V) : Set V :=
  {a | a ∈ Q ∨ G.Adj x a ∧ a ≠ y}

/-- The isolating set `J*` of Lemma 9. -/
def swap (G : SimpleGraph V) (x : V) (Q J : Set V) : Set V :=
  {v | v ∈ Q ∨ Remote G x Q v ∧ (v ∉ J ∨ ∀ b, Remote G x Q b → b ∉ J → ¬G.Adj v b)}

omit [Fintype V] in
theorem Isolates.not_mem {x : V} {J : Set V} (hJ : Isolates G x J) : x ∉ J :=
  fun h => (hJ.2 x).mp (Or.inl h) rfl

omit [Fintype V] in
theorem Isolates.not_adj {x u : V} {J : Set V} (hJ : Isolates G x J) (hu : u ∈ J) : ¬G.Adj x u :=
  fun h => (hJ.2 x).mp (Or.inr ⟨u, hu, h⟩) rfl

omit [Fintype V] in
theorem Isolates.ne {x u : V} {J : Set V} (hJ : Isolates G x J) (hu : u ∈ J) : u ≠ x := by
  intro h
  rw [h] at hu
  exact hJ.not_mem hu

omit [Fintype V] in
theorem Isolates.dom {x v : V} {J : Set V} (hJ : Isolates G x J) (hv : v ≠ x) :
    v ∈ J ∨ ∃ u ∈ J, G.Adj v u :=
  (hJ.2 v).mpr hv

omit [Fintype V] in
/-- Every neighbour of `x` has a neighbour in the near part of an isolating set. -/
theorem Isolates.exists_near {x y : V} {J : Set V} (hJ : Isolates G x J) (hy : G.Adj x y) :
    ∃ t ∈ near G x J, G.Adj y t := by
  rcases hJ.dom (G.ne_of_adj hy).symm with h | ⟨t, ht, hyt⟩
  · exact absurd hy (hJ.not_adj h)
  · exact ⟨t, ⟨ht, y, hy, hyt⟩, hyt⟩

omit [Fintype V] in
theorem mem_near_of_not_mem_far {x t : V} {J : Set V} (ht : t ∈ J) (h : t ∉ far G x J) :
    t ∈ near G x J := by
  by_contra hn
  exact h ⟨ht, fun y hy hyt => hn ⟨ht, y, hy, hyt⟩⟩

omit [Fintype V] in
theorem far_subset_beyond {x : V} {J : Set V} (hJ : Isolates G x J) :
    far G x J ⊆ beyond G x J := by
  rintro q ⟨hq, hfar⟩
  refine ⟨hJ.ne hq, hJ.not_adj hq, ?_⟩
  rintro ⟨-, z, hz, hzq⟩
  exact hfar z hz hzq

omit [Fintype V] in
theorem remote_of_mem_near {x t : V} {Q J : Set V} (hJ : Isolates G x J) (hJQ : far G x J = Q)
    (ht : t ∈ near G x J) : Remote G x Q t := by
  obtain ⟨htJ, y, hy, hyt⟩ := ht
  refine ⟨hJ.ne htJ, hJ.not_adj htJ, fun h => ?_, fun q hq h => ?_⟩
  · rw [← hJQ] at h
    exact h.2 y hy hyt
  · rw [← hJQ] at hq
    exact hJ.1 t htJ q hq.1 h

/-- Lemma 2 (vertical certificate). A maximal independent set `C` of the graph induced on
`beyond G x J` dominates `N(x)`. -/
theorem exists_adj_of_maximal (hwc : IsWellCovered (prism G))
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x y : V} {J C : Set V}
    (hJ : Isolates G x J) (hCU : C ⊆ beyond G x J) (hC : ∀ a ∈ C, ∀ b ∈ C, ¬G.Adj a b)
    (hmax : ∀ u ∈ beyond G x J, u ∉ C → ∃ c ∈ C, G.Adj u c) (hy : G.Adj x y) :
    ∃ c ∈ C, G.Adj y c := by
  by_contra hno
  refine not_isWellCovered_of_vertical (G := G) C (near G x J) hC
    (fun a ha b hb => hJ.1 a ha.1 b hb.1) (fun a ha => (hCU ha).2.2) (x := x) (y := y)
    (fun a ha => (hCU ha).2.1) (fun h => hJ.not_mem h.1) hy (hJ.exists_near hy) ?_ ?_ hwc
  · intro u hyu
    by_cases hux : u = x
    · exact Or.inl hux
    · have hxu : ¬G.Adj x u := fun h => hG hy hyu h
      by_cases huJ : u ∈ J
      · exact Or.inr (Or.inl ⟨huJ, y, hy, hyu⟩)
      · have hub : u ∈ beyond G x J := ⟨hux, hxu, fun h => huJ h.1⟩
        by_cases huC : u ∈ C
        · exact absurd ⟨u, huC, hyu⟩ hno
        · obtain ⟨c, hc, huc⟩ := hmax u hub huC
          exact Or.inr (Or.inr ⟨c, hc, huc⟩)
  · intro u hxu
    obtain ⟨t, ht, hut⟩ := hJ.exists_near hxu
    exact Or.inr ⟨t, ht, hut⟩

/-- Lemma 3 (twins certificate). Two neighbours of `x` have different neighbours in `J`. -/
theorem not_forall_adj_iff (hwc : IsWellCovered (prism G))
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x y z : V} {J : Set V}
    (hJ : Isolates G x J) (hy : G.Adj x y) (hz : G.Adj x z) (hyz : y ≠ z) :
    ¬∀ t ∈ J, (G.Adj y t ↔ G.Adj z t) := by
  intro h
  refine not_isWellCovered_of_horizontal (G := G) {t | t ∈ J ∧ ¬G.Adj y t}
    {t | t ∈ J ∧ G.Adj y t} (fun a ha b hb => hJ.1 a ha.1 b hb.1)
    (fun a ha b hb => hJ.1 a ha.1 b hb.1) (fun a ha hb => ha.2 hb.2) (p := x) (l₁ := y) (l₂ := z)
    (fun a ha => hJ.not_adj ha.1) (fun hx => hJ.not_mem hx.1) hyz
    (fun hyz' => hG hy.symm hz hyz') hy hz ?_ ?_ ?_ ?_ hwc
  · obtain ⟨t, ht, hyt⟩ := hJ.exists_near hy
    exact ⟨t, ⟨ht.1, hyt⟩, hyt⟩
  · obtain ⟨t, ht, hzt⟩ := hJ.exists_near hz
    exact ⟨t, ⟨ht.1, (h t ht.1).mpr hzt⟩, hzt⟩
  · intro u hyu
    by_cases hux : u = x
    · exact Or.inl hux
    · rcases hJ.dom hux with huJ | ⟨t, ht, hut⟩
      · exact Or.inr (Or.inl ⟨huJ, hyu⟩)
      · exact Or.inr (Or.inr ⟨t, ⟨ht, fun hyt => hG hyu hut hyt⟩, hut⟩)
  · intro u hzu
    by_cases hux : u = x
    · exact Or.inl hux
    · rcases hJ.dom hux with huJ | ⟨t, ht, hut⟩
      · exact Or.inr (Or.inl ⟨huJ, (h u huJ).mpr hzu⟩)
      · exact Or.inr (Or.inr ⟨t, ⟨ht, fun hyt => hG hzu hut ((h t ht).mp hyt)⟩, hut⟩)

/-- Lemma 4 (shared certificate). If no other neighbour `z` of `x` has all its neighbours in `J`
among those of `y`, then a neighbour of `y` in `J` has no other neighbour in `N(x)`. -/
theorem eq_of_adj_of_minimal (hwc : IsWellCovered (prism G))
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x y y₂ a : V} {J : Set V}
    (hJ : Isolates G x J) (hy : G.Adj x y) (hy₂ : G.Adj x y₂)
    (hmin : ∀ z, G.Adj x z → z ≠ y → ∃ t ∈ J, G.Adj z t ∧ ¬G.Adj y t) (ha : a ∈ J)
    (hya : G.Adj y a) (hy₂a : G.Adj y₂ a) : y₂ = y := by
  by_contra hne
  refine not_isWellCovered_of_horizontal (G := G) {t | t ∈ J ∧ ¬G.Adj y t}
    {u | G.Adj a u ∧ (u = y₂ ∨ ¬G.Adj x u ∧ ∀ t ∈ J, G.Adj u t → G.Adj y t)}
    (fun s hs t ht => hJ.1 s hs.1 t ht.1) (fun s hs t ht hst => hG hs.1.symm ht.1 hst)
    (fun s hs hs' => hJ.1 a ha s hs.1 hs'.1) (p := y) (l₁ := x) (l₂ := a) (fun s hs => hs.2) ?_
    (fun hxa => hJ.not_mem (by rw [hxa]; exact ha)) (hJ.not_adj ha) hy.symm hya
    ⟨y₂, ⟨hy₂a.symm, Or.inl rfl⟩, hy₂⟩ ⟨y₂, ⟨hy₂a.symm, Or.inl rfl⟩, hy₂a.symm⟩ ?_ ?_ hwc
  · rintro ⟨-, h | ⟨h, -⟩⟩
    · exact hne h.symm
    · exact h hy
  · intro u hxu
    by_cases huy : u = y
    · exact Or.inl huy
    · obtain ⟨t, ht, hut, hyt⟩ := hmin u hxu huy
      exact Or.inr (Or.inr ⟨t, ⟨ht, hyt⟩, hut⟩)
  · intro u hau
    by_cases huy : u = y
    · exact Or.inl huy
    · by_cases hxu : G.Adj x u
      · obtain ⟨t, ht, hut, hyt⟩ := hmin u hxu huy
        exact Or.inr (Or.inr ⟨t, ⟨ht, hyt⟩, hut⟩)
      · by_cases hall : ∀ t ∈ J, G.Adj u t → G.Adj y t
        · exact Or.inr (Or.inl ⟨hau, Or.inr ⟨hxu, hall⟩⟩)
        · push Not at hall
          obtain ⟨t, ht, hut, hyt⟩ := hall
          exact Or.inr (Or.inr ⟨t, ⟨ht, hyt⟩, hut⟩)

/-- Corollary 5. A vertex of an isolating set has at most one neighbour in `N(x)`. -/
theorem eq_of_adj_of_mem (hwc : IsWellCovered (prism G))
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x y y₂ a : V} {J : Set V}
    (hJ : Isolates G x J) (ha : a ∈ J) (hy : G.Adj x y) (hy₂ : G.Adj x y₂) (hya : G.Adj y a)
    (hy₂a : G.Adj y₂ a) : y₂ = y := by
  have wf : WellFounded (fun z z' : V => hits G J z ⊂ hits G J z') := by
    have : IsTrans V (fun z z' : V => hits G J z ⊂ hits G J z') :=
      ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
    have : Std.Irrefl (fun z z' : V => hits G J z ⊂ hits G J z') :=
      ⟨fun _ h => ssubset_irrefl _ h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨m, ⟨hm, hmy⟩, hmin⟩ :=
    wf.has_min {z | G.Adj x z ∧ hits G J z ⊆ hits G J y} ⟨y, hy, subset_rfl⟩
  have hm4 : ∀ z, G.Adj x z → z ≠ m → ∃ t ∈ J, G.Adj z t ∧ ¬G.Adj m t := by
    intro z hz hzm
    by_contra hno
    push Not at hno
    have hsub : hits G J z ⊆ hits G J m := fun t ht => ⟨ht.1, hno t ht.1 ht.2⟩
    have hsub' : hits G J m ⊆ hits G J z := by
      by_contra h
      exact hmin z ⟨hz, hsub.trans hmy⟩ ⟨hsub, h⟩
    exact not_forall_adj_iff hwc hG hJ hz hm hzm
      (fun t ht => ⟨fun h => (hsub ⟨ht, h⟩).2, fun h => (hsub' ⟨ht, h⟩).2⟩)
  have hmy' : y = m := by
    obtain ⟨t, ht, hmt⟩ := hJ.exists_near hm
    exact eq_of_adj_of_minimal hwc hG hJ hm hy hm4 ht.1 hmt (hmy ⟨ht.1, hmt⟩).2
  rw [hmy'] at hy hya ⊢
  exact eq_of_adj_of_minimal hwc hG hJ hy hy₂ hm4 ha hya hy₂a

/-- Some isolating set has an inclusion-maximal far part. -/
theorem exists_isolates_maximal_far {x : V} {J : Set V} (hJ : Isolates G x J) :
    ∃ J₀, Isolates G x J₀ ∧
      ∀ J', Isolates G x J' → far G x J₀ ⊆ far G x J' → far G x J' ⊆ far G x J₀ := by
  have wf : WellFounded (fun J' J'' : Set V => far G x J'' ⊂ far G x J') := by
    have : IsTrans (Set V) (fun J' J'' : Set V => far G x J'' ⊂ far G x J') :=
      ⟨fun _ _ _ h1 h2 => h2.trans h1⟩
    have : Std.Irrefl (fun J' J'' : Set V => far G x J'' ⊂ far G x J') :=
      ⟨fun _ h => ssubset_irrefl _ h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨J₀, hJ₀, hmin⟩ := wf.has_min {J' | Isolates G x J'} ⟨J, hJ⟩
  refine ⟨J₀, hJ₀, fun J' hJ' hsub => ?_⟩
  by_contra h
  exact hmin J' hJ' ⟨hsub, h⟩

/-- An independent set outside `N[x]` that dominates `N(x)` lies in an isolating set of `x`. -/
theorem exists_isolates_of_dominating {x : V} {C : Set V} (hC : ∀ a ∈ C, ∀ b ∈ C, ¬G.Adj a b)
    (hCx : ∀ c ∈ C, c ≠ x ∧ ¬G.Adj x c) (hdom : ∀ y, G.Adj x y → ∃ c ∈ C, G.Adj y c) :
    ∃ J, Isolates G x J ∧ C ⊆ J := by
  obtain ⟨J, hCJ, hJU, hJ, hmax⟩ :=
    exists_maximal_indep G (U := {u | u ≠ x ∧ ¬G.Adj x u}) (M := C) (fun c hc => hCx c hc) hC
  refine ⟨J, ⟨hJ, fun v => ⟨?_, fun hvx => ?_⟩⟩, hCJ⟩
  · rintro (h | ⟨u, hu, hvu⟩) hvx
    · exact (hJU h).1 hvx
    · rw [hvx] at hvu
      exact (hJU hu).2 hvu
  · by_cases hxv : G.Adj x v
    · obtain ⟨c, hc, hvc⟩ := hdom v hxv
      exact Or.inr ⟨c, hCJ hc, hvc⟩
    · by_cases hvJ : v ∈ J
      · exact Or.inl hvJ
      · exact Or.inr (hmax v ⟨hvx, hxv⟩ hvJ)

/-- Lemma 2 for a maximal independent set that contains a given set `M`. -/
theorem exists_indep_dominating (hwc : IsWellCovered (prism G))
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x : V} {Q J M : Set V}
    (hJ : Isolates G x J) (hJQ : far G x J = Q) (hQM : Q ⊆ M) (hMU : M ⊆ beyond G x J)
    (hM : ∀ a ∈ M, ∀ b ∈ M, ¬G.Adj a b) :
    ∃ C : Set V, M ⊆ C ∧ C ⊆ beyond G x J ∧ (∀ a ∈ C, ∀ b ∈ C, ¬G.Adj a b) ∧
      ∀ y, G.Adj x y → ∃ c ∈ C, G.Adj y c ∧ Remote G x Q c ∧ c ∉ J := by
  obtain ⟨C, hMC, hCU, hC, hmax⟩ := exists_maximal_indep G hMU hM
  refine ⟨C, hMC, hCU, hC, fun y hy => ?_⟩
  obtain ⟨c, hc, hyc⟩ := exists_adj_of_maximal hwc hG hJ hCU hC hmax hy
  have hcU := hCU hc
  have hcJ : c ∉ J := fun h => hcU.2.2 ⟨h, y, hy, hyc⟩
  refine ⟨c, hc, hyc, ⟨hcU.1, hcU.2.1, fun hcQ => ?_, fun q hq hcq => hC c hc q (hMC (hQM hq)) hcq⟩,
    hcJ⟩
  rw [← hJQ] at hcQ
  exact hcJ hcQ.1

/-- Lemma 2 for a maximal independent set that contains `Q` and a vertex `v` outside `J`. -/
theorem exists_indep_dominating_insert (hwc : IsWellCovered (prism G))
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x v : V} {Q J : Set V}
    (hJ : Isolates G x J) (hJQ : far G x J = Q) (hv : Remote G x Q v) (hvJ : v ∉ J) :
    ∃ C : Set V, v ∈ C ∧ Q ⊆ C ∧ C ⊆ beyond G x J ∧ (∀ a ∈ C, ∀ b ∈ C, ¬G.Adj a b) ∧
      ∀ y, G.Adj x y → ∃ c ∈ C, G.Adj y c ∧ Remote G x Q c ∧ c ∉ J := by
  have hQf : ∀ q ∈ Q, q ∈ far G x J := fun q hq => by rw [hJQ]; exact hq
  have hMU : ({u | u = v ∨ u ∈ Q} : Set V) ⊆ beyond G x J := by
    rintro u (hu | hu)
    · rw [hu]
      exact ⟨hv.1, hv.2.1, fun h => hvJ h.1⟩
    · exact far_subset_beyond hJ (hQf u hu)
  have hM : ∀ a ∈ ({u | u = v ∨ u ∈ Q} : Set V), ∀ b ∈ ({u | u = v ∨ u ∈ Q} : Set V),
      ¬G.Adj a b := by
    rintro a (ha | ha) b (hb | hb) hab
    · rw [ha, hb] at hab
      exact G.irrefl hab
    · rw [ha] at hab
      exact hv.2.2.2 b hb hab
    · rw [hb] at hab
      exact hv.2.2.2 a ha hab.symm
    · exact hJ.1 a (hQf a ha).1 b (hQf b hb).1 hab
  obtain ⟨C, hMC, hCU, hC, hdom⟩ :=
    exists_indep_dominating hwc hG hJ hJQ (fun q hq => Or.inr hq) hMU hM
  exact ⟨C, hMC (Or.inl rfl), fun q hq => hMC (Or.inr hq), hCU, hC, hdom⟩

/-- Lemma 6, first part. Every vertex outside `N[x]` and `N[Q]` lies in an isolating set with far
part `Q`. -/
theorem exists_isolates_mem (hwc : IsWellCovered (prism G))
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x v : V} {Q J₀ : Set V}
    (hJ₀ : Isolates G x J₀) (hJ₀Q : far G x J₀ = Q)
    (hQ : ∀ J, Isolates G x J → Q ⊆ far G x J → far G x J ⊆ Q) (hv : Remote G x Q v) :
    ∃ J, Isolates G x J ∧ far G x J = Q ∧ v ∈ J := by
  by_cases hvJ : v ∈ J₀
  · exact ⟨J₀, hJ₀, hJ₀Q, hvJ⟩
  · obtain ⟨C, hvC, hQC, hCU, hC, hdom⟩ := exists_indep_dominating_insert hwc hG hJ₀ hJ₀Q hv hvJ
    obtain ⟨J, hJ, hCJ⟩ := exists_isolates_of_dominating hC
      (fun c hc => ⟨(hCU hc).1, (hCU hc).2.1⟩)
      (fun y hy => by
        obtain ⟨c, hc, hyc, -⟩ := hdom y hy
        exact ⟨c, hc, hyc⟩)
    have hQfar : Q ⊆ far G x J := by
      intro q hq
      have hq' : q ∈ far G x J₀ := by rw [hJ₀Q]; exact hq
      exact ⟨hCJ (hQC hq), hq'.2⟩
    exact ⟨J, hJ, Set.Subset.antisymm (hQ J hJ hQfar) hQfar, hCJ hvC⟩

/-- Lemma 6, second part. Every vertex outside `N[x]` and `N[Q]` has exactly one neighbour in
`N(x)`. -/
theorem exists_unique_adj_of_remote (hwc : IsWellCovered (prism G))
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x v : V} {Q J₀ : Set V}
    (hJ₀ : Isolates G x J₀) (hJ₀Q : far G x J₀ = Q)
    (hQ : ∀ J, Isolates G x J → Q ⊆ far G x J → far G x J ⊆ Q) (hv : Remote G x Q v) :
    ∃ y, G.Adj x y ∧ G.Adj y v ∧ ∀ z, G.Adj x z → G.Adj z v → z = y := by
  obtain ⟨J, hJ, hJQ, hvJ⟩ := exists_isolates_mem hwc hG hJ₀ hJ₀Q hQ hv
  have hvf : v ∉ far G x J := by
    rw [hJQ]
    exact hv.2.2.1
  obtain ⟨-, y, hy, hyv⟩ := mem_near_of_not_mem_far hvJ hvf
  exact ⟨y, hy, hyv, fun z hz hzv => eq_of_adj_of_mem hwc hG hJ hvJ hy hz hyv hzv⟩

omit [Fintype V] in
theorem sideSet_indep (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x y : V}
    {Q J : Set V} (hJ : Isolates G x J) (hJQ : far G x J = Q) :
    ∀ a ∈ sideSet G x Q y, ∀ b ∈ sideSet G x Q y, ¬G.Adj a b := by
  have hQf : ∀ q ∈ Q, q ∈ far G x J := fun q hq => by rw [hJQ]; exact hq
  rintro a (ha | ⟨ha, -⟩) b (hb | ⟨hb, -⟩) hab
  · exact hJ.1 a (hQf a ha).1 b (hQf b hb).1 hab
  · exact (hQf a ha).2 b hb hab.symm
  · exact (hQf b hb).2 a ha hab
  · exact hG ha.symm hb hab

omit [Fintype V] in
theorem not_adj_sideSet (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x y : V}
    {Q J : Set V} (hJQ : far G x J = Q) (hy : G.Adj x y) :
    ∀ a ∈ sideSet G x Q y, ¬G.Adj y a := by
  rintro a (ha | ⟨ha, -⟩) hya
  · rw [← hJQ] at ha
    exact ha.2 y hy hya
  · exact hG hy.symm ha hya

/-- Every neighbour, other than `y`, of a vertex `o` in `N(y)` outside `N[x]` and `N[Q]` has a
neighbour in `Q ∪ (N(x) \ {y})`. -/
theorem cover_of_remote (hwc : IsWellCovered (prism G))
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x y o : V} {Q J₀ : Set V}
    (hJ₀ : Isolates G x J₀) (hJ₀Q : far G x J₀ = Q)
    (hQ : ∀ J, Isolates G x J → Q ⊆ far G x J → far G x J ⊆ Q) (hy : G.Adj x y)
    (hyo : G.Adj y o) (ho : Remote G x Q o) :
    ∀ u, G.Adj o u → u = y ∨ ∃ a ∈ sideSet G x Q y, G.Adj u a := by
  intro u hou
  by_cases hux : u = x
  · rw [hux] at hou
    exact absurd hou.symm ho.2.1
  by_cases hxu : G.Adj x u
  · obtain ⟨y', -, -, huniq⟩ := exists_unique_adj_of_remote hwc hG hJ₀ hJ₀Q hQ ho
    exact Or.inl ((huniq u hxu hou.symm).trans (huniq y hy hyo).symm)
  by_cases huQ : u ∈ Q
  · exact absurd hou (ho.2.2.2 u huQ)
  by_cases huq : ∃ q ∈ Q, G.Adj u q
  · obtain ⟨q, hq, huq⟩ := huq
    exact Or.inr ⟨q, Or.inl hq, huq⟩
  · have hur : Remote G x Q u := ⟨hux, hxu, huQ, fun q hq h => huq ⟨q, hq, h⟩⟩
    obtain ⟨z, hz, hzu, -⟩ := exists_unique_adj_of_remote hwc hG hJ₀ hJ₀Q hQ hur
    refine Or.inr ⟨z, Or.inr ⟨hz, fun hzy => ?_⟩, hzu.symm⟩
    rw [hzy] at hzu
    exact hG hyo hou hzu

/-- Lemma 7. Every neighbour of `x` has a neighbour outside `N[x]`, `N[Q]` and `J`. -/
theorem exists_remote_not_mem (hwc : IsWellCovered (prism G))
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x y : V} {Q J : Set V}
    (hJ : Isolates G x J) (hJQ : far G x J = Q) (hy : G.Adj x y) :
    ∃ c, G.Adj y c ∧ Remote G x Q c ∧ c ∉ J := by
  have hQf : ∀ q ∈ Q, q ∈ far G x J := fun q hq => by rw [hJQ]; exact hq
  obtain ⟨C, -, -, -, hdom⟩ := exists_indep_dominating hwc hG hJ hJQ (M := Q) subset_rfl
    (fun q hq => far_subset_beyond hJ (hQf q hq))
    (fun a ha b hb => hJ.1 a (hQf a ha).1 b (hQf b hb).1)
  obtain ⟨c, -, h⟩ := hdom y hy
  exact ⟨c, h⟩

/-- Lemma 8 (star certificate). A neighbour of `x` has at most one neighbour outside `N[x]`,
`N[Q]` and `J`. -/
theorem eq_of_remote_not_mem (hwc : IsWellCovered (prism G))
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x y o₁ o₂ : V} {Q J₀ J : Set V}
    (hJ₀ : Isolates G x J₀) (hJ₀Q : far G x J₀ = Q)
    (hQ : ∀ J, Isolates G x J → Q ⊆ far G x J → far G x J ⊆ Q) (hJ : Isolates G x J)
    (hJQ : far G x J = Q) (hy : G.Adj x y) (h₁ : G.Adj y o₁) (h₂ : G.Adj y o₂)
    (hr₁ : Remote G x Q o₁) (hr₂ : Remote G x Q o₂) (hn₁ : o₁ ∉ J) (hn₂ : o₂ ∉ J) : o₁ = o₂ := by
  by_contra hne
  have hnear : ∀ o, Remote G x Q o → o ∉ J → ∃ b ∈ near G x J, G.Adj o b := by
    intro o hr hn
    rcases hJ.dom hr.1 with h | ⟨t, ht, hot⟩
    · exact absurd h hn
    · refine ⟨t, mem_near_of_not_mem_far ht (fun hf => ?_), hot⟩
      rw [hJQ] at hf
      exact hr.2.2.2 t hf hot
  have hcov : ∀ o, G.Adj y o → Remote G x Q o →
      ∀ u, G.Adj o u → u = y ∨ u ∈ near G x J ∨ ∃ a ∈ sideSet G x Q y, G.Adj u a := by
    intro o hyo hr u hou
    rcases cover_of_remote hwc hG hJ₀ hJ₀Q hQ hy hyo hr u hou with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  refine not_isWellCovered_of_horizontal (G := G) (sideSet G x Q y) (near G x J)
    (sideSet_indep hG hJ hJQ) (fun a ha b hb => hJ.1 a ha.1 b hb.1) ?_ (p := y) (l₁ := o₁)
    (l₂ := o₂) (not_adj_sideSet hG hJQ hy) (fun h => hJ.not_adj h.1 hy) hne
    (fun h => hG h₁.symm h₂ h) h₁ h₂ (hnear o₁ hr₁ hn₁) (hnear o₂ hr₂ hn₂) (hcov o₁ h₁ hr₁)
    (hcov o₂ h₂ hr₂) hwc
  rintro a (ha | ⟨ha, -⟩) hnear'
  · rw [← hJQ] at ha
    obtain ⟨-, z, hz, hza⟩ := hnear'
    exact ha.2 z hz hza
  · exact hJ.not_adj hnear'.1 ha

/-- Lemma 9, first part. The vertices outside `N[x]`, `N[Q]` and `J` are pairwise nonadjacent. -/
theorem not_adj_of_remote_not_mem (hwc : IsWellCovered (prism G))
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x b b' : V} {Q J₀ J : Set V}
    (hJ₀ : Isolates G x J₀) (hJ₀Q : far G x J₀ = Q)
    (hQ : ∀ J, Isolates G x J → Q ⊆ far G x J → far G x J ⊆ Q) (hJ : Isolates G x J)
    (hJQ : far G x J = Q) (hb : Remote G x Q b) (hb' : Remote G x Q b') (hbJ : b ∉ J)
    (hb'J : b' ∉ J) : ¬G.Adj b b' := by
  intro hbb
  obtain ⟨z, hz, hzb', -⟩ := exists_unique_adj_of_remote hwc hG hJ₀ hJ₀Q hQ hb'
  obtain ⟨C, hbC, -, -, hC, hdom⟩ := exists_indep_dominating_insert hwc hG hJ hJQ hb hbJ
  obtain ⟨c, hc, hzc, hcr, hcJ⟩ := hdom z hz
  have hcb' : c = b' :=
    eq_of_remote_not_mem hwc hG hJ₀ hJ₀Q hQ hJ hJQ hz hzc hzb' hcr hb' hcJ hb'J
  rw [hcb'] at hc
  exact hC b hbC b' hc hbb

/-- Lemma 9, second part. The set `J*` is an isolating set with far part `Q`. -/
theorem isolates_swap (hwc : IsWellCovered (prism G))
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x : V} {Q J₀ J : Set V}
    (hJ₀ : Isolates G x J₀) (hJ₀Q : far G x J₀ = Q)
    (hQ : ∀ J, Isolates G x J → Q ⊆ far G x J → far G x J ⊆ Q) (hJ : Isolates G x J)
    (hJQ : far G x J = Q) : Isolates G x (swap G x Q J) ∧ far G x (swap G x Q J) = Q := by
  have hQf : ∀ q ∈ Q, q ∈ far G x J := fun q hq => by rw [hJQ]; exact hq
  have hiso : Isolates G x (swap G x Q J) := by
    refine ⟨?_, fun w => ⟨?_, fun hwx => ?_⟩⟩
    · rintro a (ha | ⟨har, ha⟩) b (hb | ⟨hbr, hb⟩) hab
      · exact hJ.1 a (hQf a ha).1 b (hQf b hb).1 hab
      · exact hbr.2.2.2 a ha hab.symm
      · exact har.2.2.2 b hb hab
      · by_cases haJ : a ∈ J
        · by_cases hbJ : b ∈ J
          · exact hJ.1 a haJ b hbJ hab
          · rcases ha with ha | ha
            · exact ha haJ
            · exact ha b hbr hbJ hab
        · rcases hb with hb | hb
          · exact not_adj_of_remote_not_mem hwc hG hJ₀ hJ₀Q hQ hJ hJQ har hbr haJ hb hab
          · exact hb a har haJ hab.symm
    · rintro (h | ⟨u, hu, hwu⟩) hwx
      · rcases h with h | ⟨hr, -⟩
        · exact hJ.ne (hQf w h).1 hwx
        · exact hr.1 hwx
      · rw [hwx] at hwu
        rcases hu with h | ⟨hr, -⟩
        · exact hJ.not_adj (hQf u h).1 hwu
        · exact hr.2.1 hwu
    · by_cases hxw : G.Adj x w
      · obtain ⟨c, hwc', hcr, hcJ⟩ := exists_remote_not_mem hwc hG hJ hJQ hxw
        exact Or.inr ⟨c, Or.inr ⟨hcr, Or.inl hcJ⟩, hwc'⟩
      · by_cases hwQ : w ∈ Q
        · exact Or.inl (Or.inl hwQ)
        · by_cases hq : ∃ q ∈ Q, G.Adj w q
          · obtain ⟨q, hq, hwq⟩ := hq
            exact Or.inr ⟨q, Or.inl hq, hwq⟩
          · have hwr : Remote G x Q w := ⟨hwx, hxw, hwQ, fun q hq' h => hq ⟨q, hq', h⟩⟩
            by_cases hall : w ∉ J ∨ ∀ b, Remote G x Q b → b ∉ J → ¬G.Adj w b
            · exact Or.inl (Or.inr ⟨hwr, hall⟩)
            · push Not at hall
              obtain ⟨-, b, hbr, hbJ, hwb⟩ := hall
              exact Or.inr ⟨b, Or.inr ⟨hbr, Or.inl hbJ⟩, hwb⟩
  have hQfar : Q ⊆ far G x (swap G x Q J) := fun q hq => ⟨Or.inl hq, (hQf q hq).2⟩
  exact ⟨hiso, Set.Subset.antisymm (hQ _ hiso hQfar) hQfar⟩

/-- Lemma 10. Every neighbour of `x` has a neighbour `t` in `J` that has a neighbour outside
`N[x]`, `N[Q]` and `J`. -/
theorem exists_mem_adj_remote (hwc : IsWellCovered (prism G))
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x y : V} {Q J₀ J : Set V}
    (hJ₀ : Isolates G x J₀) (hJ₀Q : far G x J₀ = Q)
    (hQ : ∀ J, Isolates G x J → Q ⊆ far G x J → far G x J ⊆ Q) (hJ : Isolates G x J)
    (hJQ : far G x J = Q) (hy : G.Adj x y) :
    ∃ t, G.Adj y t ∧ t ∈ J ∧ ∃ b, Remote G x Q b ∧ b ∉ J ∧ G.Adj t b := by
  obtain ⟨hS, hSQ⟩ := isolates_swap hwc hG hJ₀ hJ₀Q hQ hJ hJQ
  obtain ⟨c, hyc, hcr, hcS⟩ := exists_remote_not_mem hwc hG hS hSQ hy
  have h : ¬(c ∉ J ∨ ∀ b, Remote G x Q b → b ∉ J → ¬G.Adj c b) :=
    fun h => hcS (Or.inr ⟨hcr, h⟩)
  push Not at h
  obtain ⟨hcJ, b, hbr, hbJ, hcb⟩ := h
  exact ⟨c, hyc, hcJ, b, hbr, hbJ, hcb⟩

/-- Lemma 11 (path certificate) and the end of the proof: an isolating set with inclusion-maximal
far part cannot exist when `x` has a neighbour. -/
theorem false_of_isolates_of_adj (hwc : IsWellCovered (prism G))
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x y₀ : V} {Q J : Set V}
    (hJ : Isolates G x J) (hJQ : far G x J = Q)
    (hQ : ∀ J, Isolates G x J → Q ⊆ far G x J → far G x J ⊆ Q) (hy₀ : G.Adj x y₀) : False := by
  -- `r z y` says that some neighbour of `y` in `J` is adjacent to the vertex `b` of `z`.
  let r : V → V → Prop := fun z y => G.Adj x y ∧ G.Adj x z ∧
    ∃ t b, t ∈ J ∧ G.Adj y t ∧ Remote G x Q b ∧ b ∉ J ∧ G.Adj z b ∧ G.Adj t b
  have hirr : ∀ y, ¬r y y := by
    rintro y ⟨-, -, t, b, -, hyt, -, -, hyb, htb⟩
    exact hG hyt htb hyb
  have hser : ∀ y, G.Adj x y → ∃ z, r z y := by
    intro y hy
    obtain ⟨t, hyt, htJ, b, hbr, hbJ, htb⟩ := exists_mem_adj_remote hwc hG hJ hJQ hQ hJ hJQ hy
    obtain ⟨z, hz, hzb, -⟩ := exists_unique_adj_of_remote hwc hG hJ hJQ hQ hbr
    exact ⟨z, hy, hz, t, b, htJ, hyt, hbr, hbJ, hzb, htb⟩
  have htrans : ∀ z y w, r z y → r y w → r z w := by
    rintro z y w ⟨hy, hz, ty, bz, hty, hyty, hbz, hbzJ, hzbz, htybz⟩
      ⟨hw, -, tw, bY, htw, hwtw, hbY, hbYJ, hybY, htwbY⟩
    by_contra hno
    have hnadj : ¬G.Adj tw bz := fun h => hno ⟨hw, hz, tw, bz, htw, hwtw, hbz, hbzJ, hzbz, h⟩
    have htyr : Remote G x Q ty := remote_of_mem_near hJ hJQ ⟨hty, y, hy, hyty⟩
    have hcov : ∀ o, G.Adj y o → Remote G x Q o → ∀ u, G.Adj o u →
        u = y ∨ u ∈ ({u | u = bz ∨ u = tw} : Set V) ∨ ∃ a ∈ sideSet G x Q y, G.Adj u a := by
      intro o hyo hr u hou
      rcases cover_of_remote hwc hG hJ hJQ hQ hy hyo hr u hou with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    refine not_isWellCovered_of_horizontal (G := G) (sideSet G x Q y) {u | u = bz ∨ u = tw}
      (sideSet_indep hG hJ hJQ) ?_ ?_ (p := y) (l₁ := ty) (l₂ := bY)
      (not_adj_sideSet hG hJQ hy) ?_ (fun h => hbYJ (by rw [← h]; exact hty))
      (fun h => hG hyty.symm hybY h) hyty hybY ⟨bz, Or.inl rfl, htybz⟩
      ⟨tw, Or.inr rfl, htwbY.symm⟩ (hcov ty hyty htyr) (hcov bY hybY hbY) hwc
    · rintro a (ha | ha) b (hb | hb) hab
      · rw [ha, hb] at hab
        exact G.irrefl hab
      · rw [ha, hb] at hab
        exact hnadj hab.symm
      · rw [ha, hb] at hab
        exact hnadj hab
      · rw [ha, hb] at hab
        exact G.irrefl hab
    · rintro a (ha | ⟨ha, -⟩) (hb | hb)
      · rw [hb] at ha
        exact hbz.2.2.1 ha
      · rw [hb, ← hJQ] at ha
        exact ha.2 w hw hwtw
      · rw [hb] at ha
        exact hbz.2.1 ha
      · rw [hb] at ha
        exact hJ.not_adj htw ha
    · rintro (h | h)
      · rw [h] at hy
        exact hbz.2.1 hy
      · rw [h] at hy
        exact hJ.not_adj htw hy
  have wf : WellFounded r := by
    have : IsTrans V r := ⟨htrans⟩
    have : Std.Irrefl r := ⟨hirr⟩
    exact Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨m, hm, hmin⟩ := wf.has_min {y | G.Adj x y} ⟨y₀, hy₀⟩
  obtain ⟨z, hz⟩ := hser m hm
  exact hmin z hz.2.1 hz

/-- Theorem A for an isolating set. -/
theorem not_adj_of_isolates (hwc : IsWellCovered (prism G))
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c) {x : V} {J : Set V}
    (hJ : Isolates G x J) (y : V) : ¬G.Adj x y := by
  intro hy
  obtain ⟨J₀, hJ₀, hmax⟩ := exists_isolates_maximal_far hJ
  exact false_of_isolates_of_adj hwc hG hJ₀ rfl hmax hy

/-- **Theorem A.** If the prism of a triangle-free graph `G` is well-covered, then an isolatable
vertex of `G` has no neighbour. -/
theorem not_adj_of_isIsolatable_of_isWellCovered_prism {G : SimpleGraph V} (hG : G.CliqueFree 3)
    (hwc : IsWellCovered (G □ (⊤ : SimpleGraph Bool))) {x : V} (hx : IsIsolatable G x) (y : V) :
    ¬G.Adj x y := by
  classical
  obtain ⟨J, hJ⟩ := isIsolatable_iff.mp hx
  exact not_adj_of_isolates hwc
    (fun a b c hab hbc hac => hG {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩))
    hJ y

/-- **Corollary B.** If `G` is a connected triangle-free graph with at least two vertices and the
prism of `G` is well-covered, then `G` has no isolatable vertex. This is Conjecture 4.1 of
Hartnell, Rall, and Wash (2018), without the hypothesis that `G` contains a cycle of order 4. -/
theorem not_isIsolatable_of_isWellCovered_prism [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G.CliqueFree 3)
    (hwc : IsWellCovered (G □ (⊤ : SimpleGraph Bool))) (x : V) : ¬IsIsolatable G x := by
  intro hx
  obtain ⟨y, hy⟩ := hconn.preconnected.exists_adj_of_nontrivial x
  exact not_adj_of_isIsolatable_of_isWellCovered_prism hG hwc hx y hy

end OnlyIf

section If

variable [Fintype V] {G : SimpleGraph V}

/-- `L` is an independent set of maximum size. -/
def IsMaximumIndep (G : SimpleGraph V) (L : Finset V) : Prop :=
  (∀ a ∈ L, ∀ b ∈ L, ¬G.Adj a b) ∧
    ∀ M : Finset V, (∀ a ∈ M, ∀ b ∈ M, ¬G.Adj a b) → M.card ≤ L.card

theorem exists_isMaximumIndep (G : SimpleGraph V) : ∃ L, IsMaximumIndep G L := by
  classical
  obtain ⟨L, hL, hmax⟩ :=
    (Finset.univ.filter fun t : Finset V => ∀ c ∈ t, ∀ d ∈ t, ¬G.Adj c d).exists_max_image
      Finset.card ⟨∅, by simp⟩
  exact ⟨L, (Finset.mem_filter.mp hL).2,
    fun M hM => hmax M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)⟩

omit [Fintype V] in
theorem indep_insert {L : Finset V} [DecidableEq V] (hL : ∀ a ∈ L, ∀ b ∈ L, ¬G.Adj a b) {x : V}
    (hx : ∀ t ∈ L, ¬G.Adj x t) : ∀ a ∈ insert x L, ∀ b ∈ insert x L, ¬G.Adj a b := by
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with ha | ha <;> rcases Finset.mem_insert.mp hb with hb | hb
  · rw [ha, hb] at hab
    exact G.irrefl hab
  · rw [ha] at hab
    exact hx b hb hab
  · rw [hb] at hab
    exact hx a ha hab.symm
  · exact hL a ha b hb hab

omit [Fintype V] in
/-- The exchange step in the proof of Theorem 2.3 of Hartnell, Rall, and Wash: a vertex `u` of a
maximum independent set `L` with a neighbour `v` can be replaced by a neighbour `x` of `u` that is
not adjacent to `v`. -/
theorem exists_exchange [DecidableEq V] (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c)
    (h : ∀ x J, Isolates G x J → ∀ y, ¬G.Adj x y) {L : Finset V} (hL : IsMaximumIndep G L)
    {u v : V} (hu : u ∈ L) (huv : G.Adj u v) :
    ∃ x, x ∉ L ∧ ¬G.Adj v x ∧ IsMaximumIndep G (insert x (L.erase u)) := by
  have hex : ∃ w, w ≠ u ∧ w ∉ L.erase u ∧ ∀ t ∈ L.erase u, ¬G.Adj w t := by
    by_contra hno
    push Not at hno
    refine h u (↑(L.erase u)) ⟨fun a ha b hb => hL.1 a (Finset.mem_of_mem_erase ha) b
      (Finset.mem_of_mem_erase hb), fun w => ⟨?_, fun hw => ?_⟩⟩ v huv
    · rintro (hw | ⟨t, ht, hwt⟩) hwu
      · rw [hwu] at hw
        exact Finset.notMem_erase u L hw
      · rw [hwu] at hwt
        exact hL.1 u hu t (Finset.mem_of_mem_erase ht) hwt
    · by_cases hwJ : w ∈ L.erase u
      · exact Or.inl hwJ
      · exact Or.inr (hno w hw hwJ)
  obtain ⟨x, hxu, hxJ, hxno⟩ := hex
  have hxL : x ∉ L := fun hx => hxJ (Finset.mem_erase.mpr ⟨hxu, hx⟩)
  have hM : ∀ a ∈ insert x (L.erase u), ∀ b ∈ insert x (L.erase u), ¬G.Adj a b :=
    indep_insert (fun a ha b hb => hL.1 a (Finset.mem_of_mem_erase ha) b
      (Finset.mem_of_mem_erase hb)) hxno
  have hcard : (insert x (L.erase u)).card = L.card := by
    rw [Finset.card_insert_of_notMem hxJ, Finset.card_erase_of_mem hu]
    have := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  have hxadj : G.Adj x u := by
    by_contra hxu'
    have key : ∀ t ∈ L, ¬G.Adj x t := by
      intro t ht hxt
      by_cases htu : t = u
      · rw [htu] at hxt
        exact hxu' hxt
      · exact hxno t (Finset.mem_erase.mpr ⟨htu, ht⟩) hxt
    have := hL.2 _ (indep_insert hL.1 key)
    rw [Finset.card_insert_of_notMem hxL] at this
    omega
  refine ⟨x, hxL, fun hvx => hG hxadj huv hvx.symm, hM, fun M hMi => ?_⟩
  rw [hcard]
  exact hL.2 M hMi

omit [Fintype V] in
open Classical in
/-- Repeated exchange: a vertex `v` of the independent set `K` outside a maximum independent set
`L` leads to a maximum independent set that misses fewer vertices of `K`. -/
theorem exists_smaller_sdiff (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c)
    (h : ∀ x J, Isolates G x J → ∀ y, ¬G.Adj x y) {K : Finset V}
    (hK : ∀ a ∈ K, ∀ b ∈ K, ¬G.Adj a b) {v : V} (hv : v ∈ K) :
    ∀ (m : ℕ) (L : Finset V), IsMaximumIndep G L → v ∉ L → (L.filter (G.Adj v)).card = m →
      ∃ M, IsMaximumIndep G M ∧ (K \ M).card < (K \ L).card := by
  intro m
  induction m with
  | zero =>
    intro L hL hvL hcard
    exfalso
    have hno : ∀ t ∈ L, ¬G.Adj v t := by
      intro t ht hvt
      have hmem : t ∈ L.filter (G.Adj v) := Finset.mem_filter.mpr ⟨ht, hvt⟩
      rw [Finset.card_eq_zero.mp hcard] at hmem
      exact Finset.notMem_empty t hmem
    have := hL.2 _ (indep_insert hL.1 hno)
    rw [Finset.card_insert_of_notMem hvL] at this
    omega
  | succ m ih =>
    intro L hL hvL hcard
    obtain ⟨u, hu⟩ : (L.filter (G.Adj v)).Nonempty := by
      apply Finset.card_pos.mp
      omega
    obtain ⟨huL, hvu⟩ := Finset.mem_filter.mp hu
    obtain ⟨x, hxL, hvx, hM⟩ := exists_exchange hG h hL huL hvu.symm
    have huK : u ∉ K := fun huK => hK v hv u huK hvu
    by_cases hxK : x ∈ K
    · refine ⟨_, hM, Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩⟩
      · obtain ⟨haK, haM⟩ := Finset.mem_sdiff.mp ha
        refine Finset.mem_sdiff.mpr ⟨haK, fun haL => haM ?_⟩
        refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun hau => ?_, haL⟩)
        rw [hau] at haK
        exact huK haK
      · have hx := hsub (Finset.mem_sdiff.mpr ⟨hxK, hxL⟩)
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_self _ _)
    · have hvM : v ∉ insert x (L.erase u) := by
        intro hvM
        rcases Finset.mem_insert.mp hvM with hvx' | hvM
        · rw [hvx'] at hv
          exact hxK hv
        · exact hvL (Finset.mem_of_mem_erase hvM)
      have hfilter : (insert x (L.erase u)).filter (G.Adj v) = (L.filter (G.Adj v)).erase u := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨ha | ⟨hau, haL⟩, hva⟩
          · rw [ha] at hva
            exact absurd hva hvx
          · exact ⟨hau, haL, hva⟩
        · rintro ⟨hau, haL, hva⟩
          exact ⟨Or.inr ⟨hau, haL⟩, hva⟩
      have hcard' : ((insert x (L.erase u)).filter (G.Adj v)).card = m := by
        rw [hfilter, Finset.card_erase_of_mem hu, hcard]
        rfl
      obtain ⟨M', hM', hlt⟩ := ih _ hM hvM hcard'
      have hsd : K \ insert x (L.erase u) = K \ L := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨haK, hna⟩
          refine ⟨haK, fun haL => hna (Or.inr ⟨fun hau => ?_, haL⟩)⟩
          rw [hau] at haK
          exact huK haK
        · rintro ⟨haK, haL⟩
          refine ⟨haK, ?_⟩
          rintro (hax | ⟨-, haL'⟩)
          · rw [hax] at haK
            exact hxK haK
          · exact haL haL'
      rw [hsd] at hlt
      exact ⟨M', hM', hlt⟩

/-- A maximal independent set lies in an independent set of maximum size. -/
theorem exists_isMaximumIndep_superset (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c)
    (h : ∀ x J, Isolates G x J → ∀ y, ¬G.Adj x y) {K : Finset V}
    (hK : ∀ a ∈ K, ∀ b ∈ K, ¬G.Adj a b) : ∃ L, IsMaximumIndep G L ∧ K ⊆ L := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_isMaximumIndep G
  have key : ∀ (n : ℕ) (L : Finset V), IsMaximumIndep G L → (K \ L).card = n →
      ∃ L', IsMaximumIndep G L' ∧ K ⊆ L' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro L hL hn
      by_cases hsub : K ⊆ L
      · exact ⟨L, hL, hsub⟩
      · obtain ⟨v, hvK, hvL⟩ := Finset.not_subset.mp hsub
        obtain ⟨M, hM, hlt⟩ := exists_smaller_sdiff hG h hK hvK _ L hL hvL rfl
        exact ih _ (by omega) M hM rfl
  exact key _ L₀ hL₀ rfl

/-- Theorem 2.3 of Hartnell, Rall, and Wash, allowing isolated vertices: all maximal independent
sets of `G` have the same size. -/
theorem card_eq_of_maxIndepIn (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c)
    (h : ∀ x J, Isolates G x J → ∀ y, ¬G.Adj x y) {K K' : Finset V}
    (hK : MaxIndepIn G Finset.univ K) (hK' : MaxIndepIn G Finset.univ K') : K.card = K'.card := by
  have key : ∀ K : Finset V, MaxIndepIn G Finset.univ K → IsMaximumIndep G K := by
    intro K hK
    obtain ⟨L, hL, hKL⟩ := exists_isMaximumIndep_superset hG h hK.2.1
    have hLK : L ⊆ K := by
      intro a haL
      by_contra haK
      obtain ⟨b, hb, hab⟩ := hK.2.2 a (Finset.mem_univ a) haK
      exact hL.1 a haL b (hKL hb) hab
    rw [Finset.Subset.antisymm hKL hLK]
    exact hL
  exact le_antisymm ((key K' hK').2 K hK.2.1) ((key K hK).2 K' hK'.2.1)

omit [Fintype V] in
/-- In a maximal independent set `I` of the prism, a vertex `v` with a neighbour whose copy in
layer `i` is outside `I` has a neighbour whose copy in layer `i` is in `I`. -/
theorem exists_adj_layer (h : ∀ x J, Isolates G x J → ∀ y, ¬G.Adj x y) {I : Finset (V × Bool)}
    (hind : ∀ a ∈ I, ∀ b ∈ I, ¬(prism G).Adj a b)
    (hmax : ∀ a, a ∉ I → ∃ b ∈ I, (prism G).Adj a b) (i : Bool) {v u : V} (hvu : G.Adj v u)
    (hv : (v, i) ∉ I) : ∃ b, (b, i) ∈ I ∧ G.Adj v b := by
  by_contra hno
  push Not at hno
  have hother : ∀ w, (w, i) ∉ I → (∀ a, (a, i) ∈ I → ¬G.Adj w a) → (w, !i) ∈ I := by
    intro w hw hwa
    obtain ⟨⟨b, j⟩, hq, hadj⟩ := hmax (w, i) hw
    rw [prism_adj] at hadj
    rcases hadj with ⟨hwb, hij⟩ | ⟨hij, hwb⟩
    · rw [← hij] at hq
      exact absurd hwb (hwa b hq)
    · have hj : j = !i := by
        cases i <;> cases j <;> simp_all
      rw [hj, ← hwb] at hq
      exact hq
  refine h v {w | (w, i) ∈ I ∨ ((w, i) ∉ I ∧ (∀ a, (a, i) ∈ I → ¬G.Adj w a) ∧ w ≠ v)}
    ⟨?_, fun w => ⟨?_, fun hwv => ?_⟩⟩ u hvu
  · rintro a (ha | ⟨ha, haa, -⟩) b (hb | ⟨hb, hbb, -⟩) hab
    · exact hind (a, i) ha (b, i) hb (prism_adj.mpr (Or.inl ⟨hab, rfl⟩))
    · exact hbb a ha hab.symm
    · exact haa b hb hab
    · exact hind (a, !i) (hother a ha haa) (b, !i) (hother b hb hbb)
        (prism_adj.mpr (Or.inl ⟨hab, rfl⟩))
  · rintro (hw | ⟨t, ht, hwt⟩) hwv
    · rcases hw with hw | ⟨-, -, hw⟩
      · rw [hwv] at hw
        exact hv hw
      · exact hw hwv
    · rw [hwv] at hwt
      rcases ht with ht | ⟨ht, htt, -⟩
      · exact hno t ht hwt
      · exact hind (v, !i) (hother v hv hno) (t, !i) (hother t ht htt)
          (prism_adj.mpr (Or.inl ⟨hwt, rfl⟩))
  · by_cases hw : (w, i) ∈ I
    · exact Or.inl (Or.inl hw)
    · by_cases hwa : ∀ a, (a, i) ∈ I → ¬G.Adj w a
      · exact Or.inl (Or.inr ⟨hw, hwa, hwv⟩)
      · push Not at hwa
        obtain ⟨a, ha, hwa⟩ := hwa
        exact Or.inr ⟨a, Or.inl ha, hwa⟩

open Classical in
/-- The vertices whose copy in layer `i` is in a maximal independent set `I` of the prism,
together with the vertices without neighbours, form a maximal independent set of `G`. -/
theorem maxIndepIn_layer (h : ∀ x J, Isolates G x J → ∀ y, ¬G.Adj x y) {I : Finset (V × Bool)}
    (hI : MaxIndepIn (prism G) Finset.univ I) (i : Bool) :
    MaxIndepIn G Finset.univ
      ((Finset.univ.filter fun v => (v, i) ∈ I) ∪ Finset.univ.filter fun v => ∀ u, ¬G.Adj v u) := by
  refine ⟨Finset.subset_univ _, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact hI.2.1 (a, i) ha (b, i) hb (prism_adj.mpr (Or.inl ⟨hab, rfl⟩))
      · exact hb a hab.symm
    · exact ha b hab
  · intro a _ ha
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at ha
    obtain ⟨ha, haZ⟩ := ha
    push Not at haZ
    obtain ⟨u, hau⟩ := haZ
    obtain ⟨b, hb, hab⟩ :=
      exists_adj_layer h hI.2.1 (fun q hq => hI.2.2 q (Finset.mem_univ q) hq) i hau ha
    exact ⟨b, by simp [hb], hab⟩

open Classical in
/-- The size of a maximal independent set `I` of the prism, plus the number of vertices of `G`
without neighbours, is the sum of the sizes of two maximal independent sets of `G`. -/
theorem card_add_card_isolated (h : ∀ x J, Isolates G x J → ∀ y, ¬G.Adj x y)
    {I : Finset (V × Bool)} (hI : MaxIndepIn (prism G) Finset.univ I) :
    ∃ A B : Finset V, MaxIndepIn G Finset.univ A ∧ MaxIndepIn G Finset.univ B ∧
      I.card + (Finset.univ.filter fun v : V => ∀ u, ¬G.Adj v u).card = A.card + B.card := by
  refine ⟨_, _, maxIndepIn_layer h hI false, maxIndepIn_layer h hI true, ?_⟩
  have hsplit : I = (Finset.univ.filter fun v => (v, false) ∈ I).image (fun v => (v, false)) ∪
      (Finset.univ.filter fun v => (v, true) ∈ I).image (fun v => (v, true)) := by
    ext ⟨v, i⟩
    cases i <;> simp
  have hdisj : Disjoint ((Finset.univ.filter fun v => (v, false) ∈ I).image (fun v => (v, false)))
      ((Finset.univ.filter fun v => (v, true) ∈ I).image (fun v => (v, true))) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hq
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hq'
    rw [← ha] at hb
    exact Bool.false_ne_true (Prod.mk.inj hb).2.symm
  have hcard := congrArg Finset.card hsplit
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1),
    Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1)] at hcard
  have hpart : ((Finset.univ.filter fun v => (v, false) ∈ I) ∩
        Finset.univ.filter fun v : V => ∀ u, ¬G.Adj v u).card +
      ((Finset.univ.filter fun v => (v, true) ∈ I) ∩
        Finset.univ.filter fun v : V => ∀ u, ¬G.Adj v u).card =
      (Finset.univ.filter fun v : V => ∀ u, ¬G.Adj v u).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨-, hz⟩ | ⟨-, hz⟩) <;> exact hz
      · intro hz
        by_cases hz0 : (z, false) ∈ I
        · exact Or.inl ⟨hz0, hz⟩
        · obtain ⟨⟨b, j⟩, hq, hadj⟩ := hI.2.2 (z, false) (Finset.mem_univ _) hz0
          rw [prism_adj] at hadj
          rcases hadj with ⟨hzb, -⟩ | ⟨hj, hzb⟩
          · exact absurd hzb (hz b)
          · have hj' : j = true := by
              cases j
              · exact absurd rfl hj
              · rfl
            rw [hj', ← hzb] at hq
            exact Or.inr ⟨hq, hz⟩
    · rw [Finset.disjoint_left]
      intro z hz hz'
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
      exact hI.2.1 (z, false) hz.1 (z, true) hz'.1
        (prism_adj.mpr (Or.inr ⟨Bool.false_ne_true, rfl⟩))
  have h0 := Finset.card_union_add_card_inter (Finset.univ.filter fun v => (v, false) ∈ I)
    (Finset.univ.filter fun v : V => ∀ u, ¬G.Adj v u)
  have h1 := Finset.card_union_add_card_inter (Finset.univ.filter fun v => (v, true) ∈ I)
    (Finset.univ.filter fun v : V => ∀ u, ¬G.Adj v u)
  omega

/-- The converse of Theorem A: Theorems 2.3 and 3.9 of Hartnell, Rall, and Wash, with isolated
vertices allowed. -/
theorem isWellCovered_prism_of_forall_isolates
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → ¬G.Adj a c)
    (h : ∀ x J, Isolates G x J → ∀ y, ¬G.Adj x y) : IsWellCovered (prism G) := by
  intro s t hs ht
  obtain ⟨A, B, hA, hB, hst⟩ := card_add_card_isolated h (maxIndepIn_univ_iff.mpr hs)
  obtain ⟨A', B', hA', hB', hst'⟩ := card_add_card_isolated h (maxIndepIn_univ_iff.mpr ht)
  have h1 := card_eq_of_maxIndepIn hG h hA hA'
  have h2 := card_eq_of_maxIndepIn hG h hB hB'
  omega

/-- **Proposition 12.** If every isolatable vertex of a triangle-free graph `G` has no neighbour,
then the prism of `G` is well-covered. -/
theorem isWellCovered_prism_of_isolatable_imp_isolated {G : SimpleGraph V} (hG : G.CliqueFree 3)
    (h : ∀ x, IsIsolatable G x → ∀ y, ¬G.Adj x y) :
    IsWellCovered (G □ (⊤ : SimpleGraph Bool)) := by
  classical
  exact isWellCovered_prism_of_forall_isolates
    (fun a b c hab hbc hac => hG {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩))
    (fun x J hJ => h x (isIsolatable_iff.mpr ⟨J, hJ⟩))

/-- **Theorem C.** The prism of a triangle-free graph `G` is well-covered if and only if every
isolatable vertex of `G` has no neighbour. -/
theorem isWellCovered_prism_iff {G : SimpleGraph V} (hG : G.CliqueFree 3) :
    IsWellCovered (G □ (⊤ : SimpleGraph Bool)) ↔ ∀ x, IsIsolatable G x → ∀ y, ¬G.Adj x y :=
  ⟨fun hwc _ hx y => not_adj_of_isIsolatable_of_isWellCovered_prism hG hwc hx y,
    isWellCovered_prism_of_isolatable_imp_isolated hG⟩

/-- **Theorem C, second part.** The prism of a connected triangle-free graph `G` with at least two vertices
is well-covered if and only if `G` has no isolatable vertex. -/
theorem isWellCovered_prism_iff_of_connected [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G.CliqueFree 3) :
    IsWellCovered (G □ (⊤ : SimpleGraph Bool)) ↔ ∀ x, ¬IsIsolatable G x :=
  ⟨fun hwc x => not_isIsolatable_of_isWellCovered_prism hconn hG hwc x,
    fun h => isWellCovered_prism_of_isolatable_imp_isolated hG fun x hx => absurd hx (h x)⟩

end If

end TruthMines.WellCoveredPrisms
