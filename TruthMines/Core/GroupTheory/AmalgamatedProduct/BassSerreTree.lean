/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.GroupTheory.PushoutI
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Serre's Fixed-Point Theorem on Trees, the Bass–Serre Tree, and the Finite Subgroup Theorem

This module builds directly on Mathlib's `Monoid.PushoutI` and `SimpleGraph.IsTree` to establish
the foundational Bass–Serre theory of amalgamated free products (Serre, *Trees*, Ch. I §§4.1–4.5):

## Main Definitions and Results

* `exists_fixed_vertex_of_finite_action_on_tree` (**Serre's Fixed-Point Theorem**, Serre, *Trees*,
  Ch. I §4.3): every finite group acting on a `SimpleGraph.IsTree` by graph automorphisms
  without edge inversions fixes a vertex.
* `BassSerreVertex`, `bassSerreGraph` (**Bass–Serre Tree of `Monoid.PushoutI φ`**, Serre, *Trees*,
  Ch. I §4.1 Thm. 7 & §4.5 Thm. 9): the bipartite coset graph on
  `(PushoutI φ ⧸ (base φ).range) ⊕ (Σ i : ι, PushoutI φ ⧸ (PushoutI.of i).range)` with edges
  connecting `Sum.inl (x · H)` to `Sum.inr ⟨i, x · G i⟩`.
* `bassSerreGraph_isTree`: `(bassSerreGraph φ).IsTree`, proved via generation of `PushoutI φ` by
  the factors (connectedness) and Mathlib's `PushoutI.Reduced.eq_empty_of_mem_range` (acyclicity).
* Left `PushoutI φ`-action on `BassSerreVertex φ` by graph automorphisms without edge inversions,
  together with exact vertex stabilizer characterizations.
* `exists_conj_le_of_range_of_finite` (**Serre's Finite Subgroup Theorem**, Serre, *Trees*,
  Ch. I §4.3): every finite subgroup `K ≤ Monoid.PushoutI φ` (with `[Nonempty ι]`) is
  conjugate into some factor `(PushoutI.of i).range`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.GroupTheory.AmalgamatedProduct

/-! ### Serre's Fixed-Point Theorem for Finite Groups Acting on Trees -/

section FixedPointOnTree

open SimpleGraph

variable {V : Type*} {T : SimpleGraph V}

/-- The unique simple path between two vertices in a tree `T`. -/
noncomputable def treePath (hT : T.IsTree) (u v : V) : T.Walk u v :=
  Classical.choose (hT.existsUnique_path u v)

lemma treePath_isPath (hT : T.IsTree) (u v : V) : (treePath hT u v).IsPath :=
  (Classical.choose_spec (hT.existsUnique_path u v)).1

lemma treePath_unique (hT : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    p = treePath hT u v :=
  (Classical.choose_spec (hT.existsUnique_path u v)).2 p hp

/-- Every internal vertex of a simple path has at least two distinct neighbors on the path. -/
private lemma exists_two_adj_of_internal_isPath {x y z : V} {p : T.Walk x y}
    (hp : p.IsPath) (hz : z ∈ p.support) (hzx : z ≠ x) (hzy : z ≠ y) :
    ∃ u v : V, u ∈ p.support ∧ v ∈ p.support ∧ u ≠ v ∧ T.Adj z u ∧ T.Adj z v := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact absurd hz hzx
  | @cons x w y h q ih =>
    have hq : q.IsPath := hp.of_cons
    have hx_not : x ∉ q.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · exact absurd rfl hzx
    · by_cases hzw : z = w
      · subst hzw
        cases q with
        | nil => exact absurd rfl hzy
        | @cons _ w₂ _ h₂ q₂ =>
          refine ⟨x, w₂, ?_, ?_, ?_, h.symm, h₂⟩
          · simp
          · simp [Walk.start_mem_support]
          · intro hxw₂
            apply hx_not
            rw [hxw₂]
            simp [Walk.start_mem_support]
      · rcases ih hq hzq hzw hzy with ⟨u, v, hu, hv, huv, hzu, hzv⟩
        exact ⟨u, v, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv, huv, hzu, hzv⟩

/-- Geodesic convexity of a finite vertex set `S` in a tree `T`: for all `x, y ∈ S`, every vertex
on the unique path `treePath hT x y` lies in `S`. -/
private def IsTreeConvex (hT : T.IsTree) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ (treePath hT x y).support, z ∈ S

private lemma induced_isTree_of_convex (hT : T.IsTree) {S : Finset V}
    (hne : S.Nonempty) (hconv : IsTreeConvex hT S) :
    (T.induce (S : Set V)).IsTree := by
  refine ⟨?_, hT.isAcyclic.induce (S : Set V)⟩
  have : Nonempty (S : Set V) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  refine Connected.mk fun x y => ?_
  exact ⟨(treePath hT x.1 y.1).induce (S : Set V) (hconv x.1 x.2 y.1 y.2)⟩

private lemma degree_induce_eq_card_filter [DecidableEq V] [DecidableRel T.Adj]
    (S : Finset V) (x : (S : Set V)) :
    (T.induce (S : Set V)).degree x = (S.filter (T.Adj x.1)).card := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  refine Finset.card_bij (fun (y : (S : Set V)) _ => y.1) ?_ ?_ ?_
  · intro y hy
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj] at hy
    exact Finset.mem_filter.mpr ⟨y.2, hy⟩
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyS, hadj⟩
    refine ⟨⟨y, hyS⟩, ?_, rfl⟩
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj]
    exact hadj

/-- **Serre's Fixed-Point Theorem for Finite Groups Acting on Trees**
(Serre, *Trees*, Ch. I §4.3): if a finite group `K` acts on the vertices of a tree
`T : SimpleGraph V` by graph automorphisms without edge inversions, then `K` fixes some vertex. -/
theorem exists_fixed_vertex_of_finite_action_on_tree
    {T : SimpleGraph V} (hT : T.IsTree)
    {K : Type*} [Group K] [Finite K] [MulAction K V]
    (hAdj : ∀ (k : K) ⦃u v : V⦄, T.Adj u v → T.Adj (k • u) (k • v))
    (hNoInv : ∀ (k : K) ⦃u v : V⦄, T.Adj u v → ¬ (k • u = v ∧ k • v = u)) :
    ∃ v : V, ∀ k : K, k • v = v := by
  classical
  have : Fintype K := Fintype.ofFinite K
  let actHom (k : K) : T →g T := ⟨(k • ·), fun h => hAdj k h⟩
  have hact_inj : ∀ k : K, Function.Injective (actHom k) := fun k u v h => by
    have := congrArg (k⁻¹ • ·) h
    simpa [actHom] using this
  have hpath_smul : ∀ (k : K) (u v : V),
      (treePath hT (k • u) (k • v)).support = (treePath hT u v).support.map (k • ·) := by
    intro k u v
    have hp : ((treePath hT u v).map (actHom k)).IsPath :=
      (treePath_isPath hT u v).map (hact_inj k)
    have heq := treePath_unique hT hp
    change (treePath hT ((actHom k) u) ((actHom k) v)).support = _
    rw [← heq, Walk.support_map]
    rfl
  -- Step 1: Build a finite nonempty K-invariant geodesically convex Finset `S₀` from an orbit.
  have : Nonempty V := hT.1.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let S₀ : Finset V :=
    (Finset.univ ×ˢ Finset.univ : Finset (K × K)).biUnion
      fun p => (treePath hT (p.1 • v₀) (p.2 • v₀)).support.toFinset
  have hS₀_ne : S₀.Nonempty := by
    refine ⟨v₀, Finset.mem_biUnion.mpr ⟨(1, 1), Finset.mem_univ _, ?_⟩⟩
    rw [List.mem_toFinset, one_smul]
    exact Walk.start_mem_support _
  have hS₀_inv : ∀ (k : K) {x : V}, x ∈ S₀ → k • x ∈ S₀ := by
    intro k x hx
    rcases Finset.mem_biUnion.mp hx with ⟨⟨k₁, k₂⟩, _, hmem⟩
    rw [List.mem_toFinset] at hmem
    refine Finset.mem_biUnion.mpr ⟨(k * k₁, k * k₂), Finset.mem_univ _, ?_⟩
    rw [List.mem_toFinset, mul_smul, mul_smul, hpath_smul]
    exact List.mem_map_of_mem hmem
  have hS₀_conv : IsTreeConvex hT S₀ := by
    intro x hx y hy z hz
    rcases Finset.mem_biUnion.mp hx with ⟨⟨k₁, k₂⟩, _, hxmem⟩
    rcases Finset.mem_biUnion.mp hy with ⟨⟨k₃, k₄⟩, _, hymem⟩
    rw [List.mem_toFinset] at hxmem hymem
    let p₁ := (treePath hT (k₁ • v₀) (k₂ • v₀)).dropUntil x hxmem
    let p₂ := treePath hT (k₂ • v₀) (k₃ • v₀)
    let p₃ := (treePath hT (k₃ • v₀) (k₄ • v₀)).takeUntil y hymem
    let w : T.Walk x y := (p₁.append p₂).append p₃
    have hwbypass : w.bypass = treePath hT x y := treePath_unique hT w.bypass_isPath
    have hzw : z ∈ w.support := w.support_bypass_subset_support (hwbypass ▸ hz)
    have hsupp : ∀ u ∈ w.support, u ∈ S₀ := by
      intro u hu
      have hu' : u ∈ (p₁.append p₂).support ∨ u ∈ p₃.support :=
        (Walk.mem_support_append_iff _ _).mp hu
      rcases hu' with hu12 | hu3
      · rcases (Walk.mem_support_append_iff _ _).mp hu12 with hu1 | hu2
        · refine Finset.mem_biUnion.mpr ⟨(k₁, k₂), Finset.mem_univ _, ?_⟩
          exact List.mem_toFinset.mpr
            ((treePath hT (k₁ • v₀) (k₂ • v₀)).support_dropUntil_subset_support hxmem hu1)
        · refine Finset.mem_biUnion.mpr ⟨(k₂, k₃), Finset.mem_univ _, ?_⟩
          exact List.mem_toFinset.mpr hu2
      · refine Finset.mem_biUnion.mpr ⟨(k₃, k₄), Finset.mem_univ _, ?_⟩
        exact List.mem_toFinset.mpr
          ((treePath hT (k₃ • v₀) (k₄ • v₀)).support_takeUntil_subset_support hymem hu3)
    exact hsupp z hzw
  -- Step 2: Induct on `S.card` by pruning leaves simultaneously until `S.card ≤ 2`.
  suffices ∀ n (S : Finset V), S.card = n → S.Nonempty →
      (∀ (k : K) {x : V}, x ∈ S → k • x ∈ S) → IsTreeConvex hT S →
      ∃ v ∈ S, ∀ k : K, k • v = v by
    rcases this S₀.card S₀ rfl hS₀_ne hS₀_inv hS₀_conv with ⟨v, _, hv⟩
    exact ⟨v, hv⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard hne hinv hconv
    by_cases h1 : n = 1
    · rcases Finset.card_eq_one.mp (hcard.trans h1) with ⟨v, rfl⟩
      refine ⟨v, Finset.mem_singleton_self v, fun k => ?_⟩
      exact Finset.mem_singleton.mp (hinv k (Finset.mem_singleton_self v))
    · by_cases h2 : n = 2
      · rcases Finset.card_eq_two.mp (hcard.trans h2) with ⟨u, v, huv, rfl⟩
        have hadj_uv : T.Adj u v := by
          cases hp : treePath hT u v with
          | nil => exact absurd rfl huv
          | @cons _ w _ hadj_uw q =>
            have hw_mem : w ∈ ({u, v} : Finset V) := by
              apply hconv u (by simp) v (by simp) w
              rw [hp, Walk.support_cons]
              exact List.mem_cons_of_mem _ (Walk.start_mem_support q)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
            rcases hw_mem with rfl | rfl
            · exact absurd rfl (T.ne_of_adj hadj_uw)
            · exact hadj_uw
        refine ⟨u, by simp, fun k => ?_⟩
        have hku : k • u ∈ ({u, v} : Finset V) := hinv k (by simp)
        have hkv : k • v ∈ ({u, v} : Finset V) := hinv k (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hku hkv
        rcases hku with hku | hku
        · exact hku
        · exfalso
          rcases hkv with hkv | hkv
          · exact hNoInv k hadj_uv ⟨hku, hkv⟩
          · exact huv (hact_inj k (hku.trans hkv.symm))
      · have hn3 : 3 ≤ n := by
          have hpos : 0 < S.card := Finset.card_pos.mpr hne
          omega
        let L : Finset V := S.filter fun x => (S.filter (T.Adj x)).card = 1
        let S' : Finset V := S \ L
        have hTS : (T.induce (S : Set V)).IsTree := induced_isTree_of_convex hT hne hconv
        have hcard_coe : Fintype.card (S : Set V) = n := by
          simp only [Finset.coe_sort_coe, Fintype.card_coe, hcard]
        have : Nontrivial (S : Set V) := by
          rw [← Fintype.one_lt_card_iff_nontrivial, hcard_coe]
          omega
        -- `L` is nonempty: every nontrivial finite tree has a degree-1 vertex.
        have hL_ne : L.Nonempty := by
          rcases hTS.exists_vert_degree_one_of_nontrivial with ⟨x, hxdeg⟩
          refine ⟨x.1, Finset.mem_filter.mpr ⟨x.2, ?_⟩⟩
          rwa [← degree_induce_eq_card_filter S x]
        have hS'_card_lt : S'.card < n := by
          have hsub : L ⊆ S := Finset.filter_subset _ _
          have hL_pos : 0 < L.card := Finset.card_pos.mpr hL_ne
          rw [Finset.card_sdiff_of_subset hsub, hcard]
          omega
        -- `S'` is nonempty: by the handshaking lemma `∑ deg = 2*(n-1) > n` for `n ≥ 3`.
        have hS'_ne : S'.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          have hall_deg : ∀ x : (S : Set V), (T.induce (S : Set V)).degree x = 1 := by
            intro x
            rw [degree_induce_eq_card_filter S x]
            exact (Finset.mem_filter.mp (hempty x.2)).2
          have hsum := (T.induce (S : Set V)).sum_degrees_eq_twice_card_edges
          have hedges := hTS.card_edgeFinset
          simp only [hall_deg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
            hcard_coe] at hsum hedges
          omega
        -- `S'` is `K`-invariant.
        have hdeg_smul : ∀ (k : K) (x : V),
            (S.filter (T.Adj (k • x))).card = (S.filter (T.Adj x)).card := by
          intro k x
          refine Finset.card_bij (fun y _ => k⁻¹ • y) ?_ ?_ ?_
          · intro y hy
            rcases Finset.mem_filter.mp hy with ⟨hyS, hadj⟩
            refine Finset.mem_filter.mpr ⟨hinv k⁻¹ hyS, ?_⟩
            simpa using hAdj k⁻¹ hadj
          · intro y₁ _ y₂ _ h
            exact hact_inj k⁻¹ h
          · intro y hy
            rcases Finset.mem_filter.mp hy with ⟨hyS, hadj⟩
            exact ⟨k • y, Finset.mem_filter.mpr ⟨hinv k hyS, hAdj k hadj⟩, by simp⟩
        have hS'_inv : ∀ (k : K) {x : V}, x ∈ S' → k • x ∈ S' := by
          intro k x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxL⟩
          refine Finset.mem_sdiff.mpr ⟨hinv k hxS, fun hmem => hxL ?_⟩
          refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
          rw [← hdeg_smul k x]
          exact (Finset.mem_filter.mp hmem).2
        -- `S'` is geodesically convex: internal vertices of a simple path have degree ≥ 2 in `S`.
        have hS'_conv : IsTreeConvex hT S' := by
          intro x hx y hy z hz
          by_cases hzx : z = x
          · exact hzx ▸ hx
          · by_cases hzy : z = y
            · exact hzy ▸ hy
            · have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
              have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
              have hzS : z ∈ S := hconv x hxS y hyS z hz
              refine Finset.mem_sdiff.mpr ⟨hzS, fun hzL => ?_⟩
              rcases exists_two_adj_of_internal_isPath (treePath_isPath hT x y) hz hzx hzy with
                ⟨u, v, hu, hv, huv, hzu, hzv⟩
              have hsub : ({u, v} : Finset V) ⊆ S.filter (T.Adj z) := by
                intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with hwu | hwv
                · rw [hwu]; exact Finset.mem_filter.mpr ⟨hconv x hxS y hyS u hu, hzu⟩
                · rw [hwv]; exact Finset.mem_filter.mpr ⟨hconv x hxS y hyS v hv, hzv⟩
              have hcard2 : 2 ≤ (S.filter (T.Adj z)).card := by
                calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
                  _ ≤ (S.filter (T.Adj z)).card := Finset.card_le_card hsub
              have hcard1 : (S.filter (T.Adj z)).card = 1 := (Finset.mem_filter.mp hzL).2
              omega
        rcases ih S'.card hS'_card_lt S' rfl hS'_ne hS'_inv hS'_conv with ⟨v, hvS', hvfix⟩
        exact ⟨v, (Finset.mem_sdiff.mp hvS').1, hvfix⟩

end FixedPointOnTree

/-! ### The Bass–Serre Tree of `Monoid.PushoutI φ` -/

section BassSerreTree

open Monoid Monoid.CoprodI Monoid.PushoutI SimpleGraph

variable {ι : Type*} {G : ι → Type*} {H : Type*}
  [∀ i, Group (G i)] [Group H] {φ : ∀ i, H →* G i}

/-- The amalgamated subgroup `(base φ).range` is contained in each factor `(PushoutI.of i).range`. -/
lemma range_base_le_range_of (i : ι) :
    (base φ).range ≤ (PushoutI.of (φ := φ) i).range := by
  rintro _ ⟨h, rfl⟩
  exact ⟨φ i h, of_apply_eq_base φ i h⟩

/-- The canonical quotient projection `PushoutI φ ⧸ (base φ).range → PushoutI φ ⧸ (of i).range`. -/
def bassSerreProj (i : ι) (c : PushoutI φ ⧸ (base φ).range) :
    PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range :=
  Subgroup.quotientMapOfLE (range_base_le_range_of (φ := φ) i) c

@[simp]
lemma bassSerreProj_mk (i : ι) (x : PushoutI φ) :
    bassSerreProj (φ := φ) i (QuotientGroup.mk x : PushoutI φ ⧸ (base φ).range) =
      (QuotientGroup.mk x : PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range) :=
  Subgroup.quotientMapOfLE_apply_mk (range_base_le_range_of (φ := φ) i) x

lemma bassSerreProj_smul (i : ι) (g : PushoutI φ) (c : PushoutI φ ⧸ (base φ).range) :
    bassSerreProj (φ := φ) i (g • c) = g • bassSerreProj (φ := φ) i c := by
  refine QuotientGroup.induction_on c fun x => ?_
  rfl

/-- Bipartite vertex type of the Bass–Serre tree of `Monoid.PushoutI φ`:
left cosets of the amalgamated subgroup `(base φ).range` on the left, and disjoint union of left
cosets of each factor `(PushoutI.of i).range` on the right. -/
abbrev BassSerreVertex (φ : ∀ i, H →* G i) : Type _ :=
  (PushoutI φ ⧸ (base φ).range) ⊕ (Σ i : ι, PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range)

/-- Adjacency relation of the Bass–Serre tree of `Monoid.PushoutI φ`. -/
def bassSerreAdj (u v : BassSerreVertex φ) : Prop :=
  match u, v with
  | Sum.inl c, Sum.inr ⟨i, d⟩ => bassSerreProj (φ := φ) i c = d
  | Sum.inr ⟨i, d⟩, Sum.inl c => bassSerreProj (φ := φ) i c = d
  | _, _ => False

/-- The Bass–Serre graph of `Monoid.PushoutI φ` (Serre, *Trees*, Ch. I §4.1 Thm. 7 & §4.5 Thm. 9):
the bipartite tree associated to the star of groups with central group `H` (for two factors, the
barycentric subdivision of Serre's segment-quotient tree). -/
def bassSerreGraph (φ : ∀ i, H →* G i) : SimpleGraph (BassSerreVertex φ) where
  Adj := bassSerreAdj
  symm := ⟨by rintro (c | ⟨i, d⟩) (c' | ⟨j, d'⟩) h <;> exact h⟩
  loopless := ⟨by rintro (c | ⟨i, d⟩) h <;> exact h⟩

lemma bassSerreGraph_adj_inl_inr (c : PushoutI φ ⧸ (base φ).range) (i : ι)
    (d : PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range) :
    (bassSerreGraph φ).Adj (Sum.inl c) (Sum.inr ⟨i, d⟩) ↔ bassSerreProj (φ := φ) i c = d :=
  Iff.rfl

lemma bassSerreGraph_adj_inl_inr_mk (x y : PushoutI φ) (i : ι) :
    (bassSerreGraph φ).Adj
        (Sum.inl (QuotientGroup.mk x : PushoutI φ ⧸ (base φ).range))
        (Sum.inr ⟨i, (QuotientGroup.mk y : PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range)⟩) ↔
      x⁻¹ * y ∈ (PushoutI.of (φ := φ) i).range :=
  QuotientGroup.eq

lemma bassSerreGraph_adj_inl_inr_iff_exists (c : PushoutI φ ⧸ (base φ).range) (i : ι)
    (d : PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range) :
    (bassSerreGraph φ).Adj (Sum.inl c) (Sum.inr ⟨i, d⟩) ↔
      ∃ x : PushoutI φ,
        (QuotientGroup.mk x : PushoutI φ ⧸ (base φ).range) = c ∧
        (QuotientGroup.mk x : PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range) = d := by
  refine QuotientGroup.induction_on c fun a => ?_
  refine QuotientGroup.induction_on d fun b => ?_
  constructor
  · intro h
    exact ⟨a, rfl, h⟩
  · rintro ⟨x, hxa, hxb⟩
    rw [← hxa, ← hxb]
    rfl

/-- The left `PushoutI φ`-action preserves adjacency in `bassSerreGraph φ`. -/
lemma bassSerre_smul_adj (g : PushoutI φ) ⦃u v : BassSerreVertex φ⦄
    (h : (bassSerreGraph φ).Adj u v) :
    (bassSerreGraph φ).Adj (g • u) (g • v) := by
  cases u with
  | inl c =>
    cases v with
    | inl c' => exact h
    | inr p =>
      rcases p with ⟨i, d⟩
      change bassSerreProj (φ := φ) i (g • c) = g • d
      rw [bassSerreProj_smul, h]
  | inr p =>
    cases v with
    | inl c =>
      rcases p with ⟨i, d⟩
      change bassSerreProj (φ := φ) i (g • c) = g • d
      rw [bassSerreProj_smul, h]
    | inr q => exact h

/-- The left `PushoutI φ`-action on `bassSerreGraph φ` has no edge inversions (since it preserves
the bipartition `Sum.inl` / `Sum.inr`). -/
lemma bassSerre_no_edge_inversion (g : PushoutI φ) ⦃u v : BassSerreVertex φ⦄
    (h : (bassSerreGraph φ).Adj u v) :
    ¬ (g • u = v ∧ g • v = u) := by
  rintro ⟨h1, _⟩
  cases u with
  | inl c =>
    cases v with
    | inl c' => exact h
    | inr p => simp at h1
  | inr p =>
    cases v with
    | inl c => simp at h1
    | inr q => exact h

/-- Exact stabilizer characterization for amalgam-coset vertices `Sum.inl (x · H)`. -/
lemma mem_stabilizer_inl_iff (g x : PushoutI φ) :
    g • (Sum.inl (QuotientGroup.mk x : PushoutI φ ⧸ (base φ).range) : BassSerreVertex φ) =
        Sum.inl (QuotientGroup.mk x : PushoutI φ ⧸ (base φ).range) ↔
      x⁻¹ * g * x ∈ (base φ).range := by
  simp only [Sum.smul_inl, Sum.inl.injEq]
  change (QuotientGroup.mk (g * x) : PushoutI φ ⧸ (base φ).range) =
      (QuotientGroup.mk x : PushoutI φ ⧸ (base φ).range) ↔ _
  rw [QuotientGroup.eq, mul_inv_rev, ← Subgroup.inv_mem_iff]
  simp [mul_assoc]

/-- Exact stabilizer characterization for factor-coset vertices `Sum.inr ⟨i, x · G i⟩`. -/
lemma mem_stabilizer_inr_iff (g x : PushoutI φ) (i : ι) :
    g • (Sum.inr ⟨i, (QuotientGroup.mk x : PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range)⟩ :
        BassSerreVertex φ) =
        Sum.inr ⟨i, (QuotientGroup.mk x : PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range)⟩ ↔
      x⁻¹ * g * x ∈ (PushoutI.of (φ := φ) i).range := by
  simp only [Sum.smul_inr, Sigma.smul_mk, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
  change (QuotientGroup.mk (g * x) : PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range) =
      (QuotientGroup.mk x : PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range) ↔ _
  rw [QuotientGroup.eq, mul_inv_rev, ← Subgroup.inv_mem_iff]
  simp [mul_assoc]

/-- Graph automorphism of `bassSerreGraph φ` given by left multiplication by `g : PushoutI φ`. -/
private def bassSerreHom (g : PushoutI φ) : bassSerreGraph φ →g bassSerreGraph φ :=
  ⟨(g • ·), fun h => bassSerre_smul_adj g h⟩

/-- `bassSerreGraph φ` is connected (using `PushoutI.induction_on`). -/
theorem bassSerreGraph_connected : (bassSerreGraph φ).Connected := by
  let v₀ : BassSerreVertex φ :=
    Sum.inl (QuotientGroup.mk (1 : PushoutI φ) : PushoutI φ ⧸ (base φ).range)
  have : Nonempty (BassSerreVertex φ) := ⟨v₀⟩
  have hreach_inl : ∀ x : PushoutI φ,
      (bassSerreGraph φ).Reachable v₀
        (Sum.inl (QuotientGroup.mk x : PushoutI φ ⧸ (base φ).range)) := by
    intro x
    induction x using PushoutI.induction_on with
    | of i g =>
      let w : BassSerreVertex φ :=
        Sum.inr ⟨i, (QuotientGroup.mk (1 : PushoutI φ) :
          PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range)⟩
      have h1 : (bassSerreGraph φ).Adj v₀ w := rfl
      have h2 : (bassSerreGraph φ).Adj w
          (Sum.inl (QuotientGroup.mk (PushoutI.of i g) : PushoutI φ ⧸ (base φ).range)) := by
        change bassSerreProj (φ := φ) i
            (QuotientGroup.mk (PushoutI.of i g) : PushoutI φ ⧸ (base φ).range) =
          (QuotientGroup.mk (1 : PushoutI φ) : PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range)
        rw [bassSerreProj_mk, QuotientGroup.eq]
        simp
      exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil)⟩
    | base h =>
      have heq : (QuotientGroup.mk (base φ h) : PushoutI φ ⧸ (base φ).range) =
          (QuotientGroup.mk (1 : PushoutI φ) : PushoutI φ ⧸ (base φ).range) := by
        rw [QuotientGroup.eq]
        simp
      rw [heq]
    | mul x y ihx ihy =>
      rcases ihy with ⟨py⟩
      have hxy : (bassSerreGraph φ).Reachable
          (Sum.inl (QuotientGroup.mk x : PushoutI φ ⧸ (base φ).range))
          (Sum.inl (QuotientGroup.mk (x * y) : PushoutI φ ⧸ (base φ).range)) := by
        have h1 : bassSerreHom x v₀ =
            Sum.inl (QuotientGroup.mk x : PushoutI φ ⧸ (base φ).range) := by
          change Sum.inl (QuotientGroup.mk (x * 1) : PushoutI φ ⧸ (base φ).range) = _
          rw [mul_one]
        have h2 : bassSerreHom x
              (Sum.inl (QuotientGroup.mk y : PushoutI φ ⧸ (base φ).range)) =
            Sum.inl (QuotientGroup.mk (x * y) : PushoutI φ ⧸ (base φ).range) := rfl
        rw [← h1, ← h2]
        exact ⟨py.map (bassSerreHom x)⟩
      exact ihx.trans hxy
  have hreach_all : ∀ v : BassSerreVertex φ, (bassSerreGraph φ).Reachable v₀ v := by
    rintro (c | ⟨i, d⟩)
    · refine QuotientGroup.induction_on c fun x => hreach_inl x
    · refine QuotientGroup.induction_on d fun x => ?_
      have hadj : (bassSerreGraph φ).Adj
          (Sum.inl (QuotientGroup.mk x : PushoutI φ ⧸ (base φ).range))
          (Sum.inr ⟨i, (QuotientGroup.mk x : PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range)⟩) := rfl
      exact (hreach_inl x).trans ⟨Walk.cons hadj Walk.nil⟩
  exact Connected.mk fun u v => (hreach_all u).symm.trans (hreach_all v)

/-- Extraction of a reduced word in `CoprodI.Word G` from any trail in `bassSerreGraph φ`
between two `Sum.inl` vertices. -/
private lemma exists_reduced_word_of_trail_inl :
    ∀ {n : ℕ} {c₁ c₂ : PushoutI φ ⧸ (base φ).range}
      (w : (bassSerreGraph φ).Walk (Sum.inl c₁) (Sum.inl c₂)),
      w.length = n → w.IsTrail →
      ∀ (x : PushoutI φ), (QuotientGroup.mk x : PushoutI φ ⧸ (base φ).range) = c₁ →
      ∃ wd : Word G, Reduced φ wd ∧
        wd.toList.length = n / 2 ∧
        (QuotientGroup.mk (x * ofCoprodI (φ := φ) wd.prod) : PushoutI φ ⧸ (base φ).range) = c₂ ∧
        (∀ (i : ι) (d : PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range)
           (h₁ : (bassSerreGraph φ).Adj (Sum.inl c₁) (Sum.inr ⟨i, d⟩))
           (w₁ : (bassSerreGraph φ).Walk (Sum.inr ⟨i, d⟩) (Sum.inl c₂)),
           w = Walk.cons h₁ w₁ → wd.fstIdx = some i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c₁ c₂ w hlen htrail x hx
    cases w with
    | nil =>
      refine ⟨Word.empty, by simp [Reduced], ?_, ?_, ?_⟩
      · simp at hlen; subst hlen; rfl
      · simpa using hx
      · intro i d h₁ w₁ heq
        cases heq
    | @cons _ v _ h₁ w₁ =>
      cases v with
      | inl c => exact False.elim h₁
      | inr p =>
        rcases p with ⟨i, d⟩
        cases w₁ with
        | @cons _ v₂ _ h₂ w₂ =>
          cases v₂ with
          | inr q => exact False.elim h₂
          | inl c_mid =>
            subst hx
            rcases QuotientGroup.mk_surjective c_mid with ⟨x₁, hx₁⟩
            subst hx₁
            have hne_coset :
                (QuotientGroup.mk x : PushoutI φ ⧸ (base φ).range) ≠
                (QuotientGroup.mk x₁ : PushoutI φ ⧸ (base φ).range) := by
              intro heq
              have hnd := htrail.edges_nodup
              simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
              apply hnd.1
              left
              rw [heq, Sym2.eq_swap]
            have hmem_of : x⁻¹ * x₁ ∈ (PushoutI.of (φ := φ) i).range := by
              have hproj :
                  (QuotientGroup.mk x : PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range) =
                  (QuotientGroup.mk x₁ : PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range) :=
                Eq.trans h₁ (Eq.symm h₂)
              exact QuotientGroup.eq.mp hproj
            rcases hmem_of with ⟨g, hg⟩
            have hg_not_base : g ∉ (φ i).range := by
              rintro ⟨h, rfl⟩
              apply hne_coset
              rw [QuotientGroup.eq, ← hg, of_apply_eq_base]
              exact ⟨h, rfl⟩
            have hg_ne_one : g ≠ 1 := fun h1 => hg_not_base (h1 ▸ (φ i).range.one_mem)
            have hx₁_eq : x * PushoutI.of i g = x₁ := by
              rw [hg, mul_inv_cancel_left]
            have hlen₂ : w₂.length < n := by
              simp only [Walk.length_cons] at hlen
              omega
            have htrail₂ : w₂.IsTrail := htrail.of_cons.of_cons
            rcases ih w₂.length hlen₂ w₂ rfl htrail₂ x₁ rfl with
              ⟨wd₂, hwd₂_red, hwd₂_len, hwd₂_coset, hwd₂_fst⟩
            have hfst_ne : wd₂.fstIdx ≠ some i := by
              cases hw₂ : w₂ with
              | nil =>
                rw [hw₂, Walk.length_nil] at hwd₂_len
                have hnil : wd₂.toList = [] := List.eq_nil_of_length_eq_zero hwd₂_len
                simp [Word.fstIdx, hnil]
              | @cons _ v₃ _ h₃ w₃ =>
                cases v₃ with
                | inl _ => exact False.elim h₃
                | inr q =>
                  rcases q with ⟨j, d₂⟩
                  have hfst_j : wd₂.fstIdx = some j := hwd₂_fst j d₂ h₃ w₃ hw₂
                  rw [hfst_j]
                  intro hij
                  have hji : j = i := Option.some.inj hij
                  subst hji
                  have hd_eq : d₂ = d := Eq.trans (Eq.symm h₃) h₂
                  subst hd_eq
                  have hnd := htrail.of_cons.edges_nodup
                  rw [hw₂] at hnd
                  simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
                  apply hnd.1
                  left
                  exact Sym2.eq_swap
            refine ⟨Word.cons g wd₂ hfst_ne hg_ne_one, ?_, ?_, ?_, ?_⟩
            · intro a ha
              simp only [Word.cons, List.mem_cons] at ha
              rcases ha with rfl | ha
              · exact hg_not_base
              · exact hwd₂_red a ha
            · simp only [Word.cons, List.length_cons, hwd₂_len]
              simp only [Walk.length_cons] at hlen
              omega
            · rw [Word.prod_cons, map_mul, ofCoprodI_of, ← mul_assoc, hx₁_eq]
              exact hwd₂_coset
            · intro i' d' h₁' w₁' heq
              have hv_eq : (Sum.inr ⟨i, d⟩ : BassSerreVertex φ) = Sum.inr ⟨i', d'⟩ := by
                cases heq; rfl
              have hi_eq : i = i' := by
                injection hv_eq with hsig
                exact congrArg Sigma.fst hsig
              subst hi_eq
              simp [Word.fstIdx_cons]

/-- No nonempty closed trail in `bassSerreGraph φ` starts at a `Sum.inl` vertex. -/
private lemma not_isTrail_closed_inl (hφ : ∀ i, Function.Injective (φ i))
    {c : PushoutI φ ⧸ (base φ).range}
    (w : (bassSerreGraph φ).Walk (Sum.inl c) (Sum.inl c))
    (htrail : w.IsTrail) (hne : ¬ w.Nil) : False := by
  rcases QuotientGroup.mk_surjective c with ⟨x, rfl⟩
  rcases exists_reduced_word_of_trail_inl w rfl htrail x rfl with ⟨wd, hred, hlen, hcoset, _⟩
  have hmem : ofCoprodI (φ := φ) wd.prod ∈ (base φ).range := by
    have := QuotientGroup.eq.mp hcoset
    simpa [mul_inv_rev, Subgroup.inv_mem_iff] using this
  have hempty : wd = Word.empty := hred.eq_empty_of_mem_range hφ hmem
  have hlen0 : wd.toList.length = 0 := by simp [hempty, Word.empty]
  have hw2 : 2 ≤ w.length := by
    cases w with
    | nil => exact absurd Walk.Nil.nil hne
    | @cons _ v _ h₁ w₁ =>
      cases v with
      | inl _ => exact False.elim h₁
      | inr p =>
        cases w₁ with
        | cons _ _ => simp [Walk.length_cons]
  omega

/-- `bassSerreGraph φ` is acyclic (proved via Mathlib's `PushoutI.Reduced.eq_empty_of_mem_range`). -/
theorem bassSerreGraph_isAcyclic (hφ : ∀ i, Function.Injective (φ i)) :
    (bassSerreGraph φ).IsAcyclic := by
  intro v c hc
  cases v with
  | inl x =>
    exact not_isTrail_closed_inl hφ c hc.isTrail hc.not_nil
  | inr p =>
    cases c with
    | nil => exact hc.not_nil Walk.Nil.nil
    | @cons _ u _ h₁ w₁ =>
      cases u with
      | inr _ => exact False.elim h₁
      | inl a =>
        let c' : (bassSerreGraph φ).Walk (Sum.inl a) (Sum.inl a) := w₁.concat h₁
        have hc'_trail : c'.IsTrail := by
          rw [Walk.isTrail_def, Walk.edges_concat, List.concat_eq_append, List.nodup_append]
          have hnd := hc.isTrail.edges_nodup
          rw [Walk.edges_cons, List.nodup_cons] at hnd
          refine ⟨hnd.2, List.nodup_singleton _, fun e he e' he' => ?_⟩
          rw [List.mem_singleton.mp he']
          rintro rfl
          exact hnd.1 he
        have hc'_ne : ¬ c'.Nil := by
          intro hnil
          have := Walk.length_eq_zero_iff.mpr hnil
          simp [c'] at this
        exact not_isTrail_closed_inl hφ c' hc'_trail hc'_ne

/-- **Bass–Serre Tree Theorem** (Serre, *Trees*, Ch. I §4.1 Thm. 7 & §4.5 Thm. 9):
for any family of injective group homomorphisms `φ : ∀ i, H →* G i`, the Bass–Serre graph
`bassSerreGraph φ` is a tree (`SimpleGraph.IsTree`). -/
theorem bassSerreGraph_isTree (hφ : ∀ i, Function.Injective (φ i)) :
    (bassSerreGraph φ).IsTree :=
  ⟨bassSerreGraph_connected, bassSerreGraph_isAcyclic hφ⟩

/-! ### Serre's Finite Subgroup Theorem -/

/-- **Serre's Finite Subgroup Theorem** (Serre, *Trees*, Ch. I §4.3):
every finite subgroup `K` of a nonempty amalgamated free product `Monoid.PushoutI φ` is conjugate
into one of the factors `(PushoutI.of i).range`. -/
theorem exists_conj_le_of_range_of_finite (hφ : ∀ i, Function.Injective (φ i)) [Nonempty ι]
    (K : Subgroup (PushoutI φ)) [Finite K] :
    ∃ (i : ι) (x : PushoutI φ), ∀ k ∈ K, x⁻¹ * k * x ∈ (PushoutI.of (φ := φ) i).range := by
  have hAdjK : ∀ (k : K) ⦃u v : BassSerreVertex φ⦄,
      (bassSerreGraph φ).Adj u v → (bassSerreGraph φ).Adj (k • u) (k • v) :=
    fun k _ _ h => bassSerre_smul_adj (k : PushoutI φ) h
  have hNoInvK : ∀ (k : K) ⦃u v : BassSerreVertex φ⦄,
      (bassSerreGraph φ).Adj u v → ¬ (k • u = v ∧ k • v = u) :=
    fun k _ _ h => bassSerre_no_edge_inversion (k : PushoutI φ) h
  rcases exists_fixed_vertex_of_finite_action_on_tree (bassSerreGraph_isTree hφ) hAdjK hNoInvK with
    ⟨v, hv⟩
  cases v with
  | inl c =>
    rcases ‹Nonempty ι› with ⟨i⟩
    rcases QuotientGroup.mk_surjective c with ⟨x, rfl⟩
    refine ⟨i, x, fun k hk => ?_⟩
    have hfix : (k : PushoutI φ) •
        (Sum.inl (QuotientGroup.mk x : PushoutI φ ⧸ (base φ).range) : BassSerreVertex φ) =
        Sum.inl (QuotientGroup.mk x : PushoutI φ ⧸ (base φ).range) := hv ⟨k, hk⟩
    exact range_base_le_range_of i ((mem_stabilizer_inl_iff k x).mp hfix)
  | inr p =>
    rcases p with ⟨i, d⟩
    rcases QuotientGroup.mk_surjective d with ⟨x, rfl⟩
    refine ⟨i, x, fun k hk => ?_⟩
    have hfix : (k : PushoutI φ) •
        (Sum.inr ⟨i, (QuotientGroup.mk x : PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range)⟩ :
          BassSerreVertex φ) =
        Sum.inr ⟨i, (QuotientGroup.mk x : PushoutI φ ⧸ (PushoutI.of (φ := φ) i).range)⟩ :=
      hv ⟨k, hk⟩
    exact (mem_stabilizer_inr_iff k x i).mp hfix

/-- Subgroup-level formulation of Serre's Finite Subgroup Theorem: for every finite subgroup
`K ≤ Monoid.PushoutI φ` (with `[Nonempty ι]`), there exist `i : ι` and `x : PushoutI φ` such that
`K.map (MulAut.conj x⁻¹).toMonoidHom ≤ (PushoutI.of i).range`. -/
theorem exists_map_conj_le_of_range_of_finite (hφ : ∀ i, Function.Injective (φ i)) [Nonempty ι]
    (K : Subgroup (PushoutI φ)) [Finite K] :
    ∃ (i : ι) (x : PushoutI φ),
      K.map (MulAut.conj x⁻¹).toMonoidHom ≤ (PushoutI.of (φ := φ) i).range := by
  rcases exists_conj_le_of_range_of_finite hφ K with ⟨i, x, hx⟩
  refine ⟨i, x, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  simpa [MulAut.conj_apply] using hx k hk

end BassSerreTree

end TruthMines.Core.GroupTheory.AmalgamatedProduct
