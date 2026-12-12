import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Cubic Vertex-Link Trichotomy for Normalized Contractible 2-Polyhedra

In Ivan Dynnikov's reduction of Zeeman's Collapsibility Conjecture from arbitrary compact
contractible `2`-polyhedra to standard `2`-polyhedra (*On Zeeman's collapsibility conjecture for
non-standard polyhedra*, `arXiv:2608.23331`, August 2026, Lemma 3.1, Conditions `(K1)`–`(K7)`),
pruning free edges and normalizing singular edges to valence `3` ensures that every singular vertex
link `L(v)` is a finite `3`-regular (`cubic`) simple graph.

This module formalizes in pure-kernel Lean 4 the classical Dirac–Lovász cubic-graph trichotomy
(L. Lovász, *On graphs not containing independent circuits*, *Mat. Lapok* **16** (1965), 289–299,
applied to normalized vertex links in Dynnikov's Lemma 3.1) governing all nonempty finite
`3`-regular simple graphs `G`:

1. **`G ≃g graphK4`** (tetrahedral link `K_4`, the standard Ikeda–Yamashita–Matveev fake-surface
   quadruple-point link of Dynnikov's Condition `(K1)`),
2. **`G ≃g graphK33`** (bipartite utility-graph link `K_{3,3}`, the unique non-planar cycle-poor
   cubic vertex link eliminated by Dynnikov's local move `(K6)`), or
3. **`HasTwoDisjointCycles G`** (`G` contains two vertex-disjoint simple cycles, Dynnikov's
   Condition `(K5)`, enabling collar-splitting reduction of non-standard singular vertices).

Furthermore, these three classes are pairwise mutually exclusive (`cubicLinkGraph_exclusive` and
`cubicLinkGraph_trichotomy`).
-/

set_option autoImplicit false

namespace TruthMines.ZeemanCollapsibilityConjecture

open scoped BigOperators

/-! ## Simple Cycles and Disjoint Cycle Pairs -/

/-- A simple cycle of length `len ≥ 3` in a simple graph `G`, presented as an injective cyclic
enumeration `verts : Fin len → V` of its vertices. -/
structure SimpleCycle {V : Type*} (G : SimpleGraph V) where
  len : ℕ
  three_le : 3 ≤ len
  verts : Fin len → V
  injective : Function.Injective verts
  adj_step : ∀ i : Fin len,
    G.Adj (verts i) (verts ⟨(i.1 + 1) % len, Nat.mod_lt _ (by have := three_le; omega)⟩)

namespace SimpleCycle

/-- The vertex support of a simple cycle as a `Finset V`. -/
def support {V : Type*} [DecidableEq V] {G : SimpleGraph V} (C : SimpleCycle G) : Finset V :=
  Finset.univ.image C.verts

lemma mem_support_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C : SimpleCycle G) (v : V) :
    v ∈ C.support ↔ ∃ i : Fin C.len, C.verts i = v := by
  simp [support]

lemma verts_mem_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C : SimpleCycle G) (i : Fin C.len) :
    C.verts i ∈ C.support :=
  Finset.mem_image_of_mem C.verts (Finset.mem_univ i)

lemma card_support {V : Type*} [DecidableEq V] {G : SimpleGraph V} (C : SimpleCycle G) :
    C.support.card = C.len := by
  unfold support
  rw [Finset.card_image_of_injective _ C.injective, Finset.card_univ, Fintype.card_fin]

lemma three_le_card_support {V : Type*} [DecidableEq V] {G : SimpleGraph V} (C : SimpleCycle G) :
    3 ≤ C.support.card := by
  rw [C.card_support]
  exact C.three_le

/-- Transport a simple cycle across a graph isomorphism `G ≃g H`. -/
def mapIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (C : SimpleCycle G) : SimpleCycle H where
  len := C.len
  three_le := C.three_le
  verts := fun i => e (C.verts i)
  injective := e.injective.comp C.injective
  adj_step := fun i => (e.map_rel_iff).mpr (C.adj_step i)

lemma support_mapIso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (C : SimpleCycle G) :
    (C.mapIso e).support = C.support.image e := by
  ext w
  simp only [support, mapIso, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨C.verts i, ⟨i, hi, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, rfl⟩

end SimpleCycle

/-- `HasTwoDisjointCycles G` holds when `G` contains two vertex-disjoint simple cycles. -/
def HasTwoDisjointCycles {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ C₁ C₂ : SimpleCycle G, Disjoint C₁.support C₂.support

lemma HasTwoDisjointCycles.mapIso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : HasTwoDisjointCycles G) : HasTwoDisjointCycles H := by
  rcases h with ⟨C₁, C₂, hdisj⟩
  refine ⟨C₁.mapIso e, C₂.mapIso e, ?_⟩
  rw [SimpleCycle.support_mapIso, SimpleCycle.support_mapIso, Finset.disjoint_left]
  intro y hy1 hy2
  rcases Finset.mem_image.mp hy1 with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_image.mp hy2 with ⟨x₂, hx₂, hEq⟩
  cases e.injective hEq
  exact Finset.disjoint_left.mp hdisj hx₁ hx₂

/-! ## Canonical Cubic Link Graphs `K_4` and `K_{3,3}` and Mutual Exclusivity -/

/-- A finite simple graph `G` is `3`-regular (`cubic`) if every vertex has degree `3`. -/
def IsCubicGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∀ v : V, (G.neighborFinset v).card = 3

/-- The complete tetrahedral graph `K_4` on `Fin 4` (standard fake-surface vertex link). -/
abbrev graphK4 : SimpleGraph (Fin 4) := ⊤

/-- The complete bipartite utility graph `K_{3,3}` on `Bool × Fin 3`. -/
def graphK33 : SimpleGraph (Bool × Fin 3) :=
  SimpleGraph.fromRel (fun p q => p.1 ≠ q.1)

@[simp]
lemma graphK33_adj (p q : Bool × Fin 3) :
    graphK33.Adj p q ↔ p.1 ≠ q.1 := by
  simp only [graphK33, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨fun hpq => h (congrArg Prod.fst hpq), Or.inl h⟩

instance : DecidableRel graphK33.Adj :=
  fun p q => decidable_of_iff (p.1 ≠ q.1) (graphK33_adj p q).symm

theorem isCubicGraph_graphK4 : IsCubicGraph graphK4 := by
  unfold IsCubicGraph
  decide

theorem isCubicGraph_graphK33 : IsCubicGraph graphK33 := by
  unfold IsCubicGraph
  decide

/-- `K_4` has only `4` vertices and therefore cannot contain two disjoint simple cycles. -/
theorem not_hasTwoDisjointCycles_graphK4 : ¬ HasTwoDisjointCycles graphK4 := by
  rintro ⟨C₁, C₂, hdisj⟩
  have h1 : 3 ≤ C₁.support.card := C₁.three_le_card_support
  have h2 : 3 ≤ C₂.support.card := C₂.three_le_card_support
  have hunion : (C₁.support ∪ C₂.support).card ≤ Fintype.card (Fin 4) :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hunion
  omega

private lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  revert h
  cases a <;> cases b <;> decide

/-- Every simple cycle in the bipartite utility graph `K_{3,3}` has even length (`≥ 4`). -/
lemma four_le_len_of_simpleCycle_graphK33 (C : SimpleCycle graphK33) :
    4 ≤ C.len := by
  have h3 : 3 ≤ C.len := C.three_le
  have hparity : ∀ (k : ℕ) (hk : k < C.len),
      (C.verts ⟨k, hk⟩).1 =
        if k % 2 = 0 then (C.verts ⟨0, by omega⟩).1 else !(C.verts ⟨0, by omega⟩).1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp
    | succ k ih =>
      intro hk1
      have hk : k < C.len := by omega
      have hadj : (C.verts ⟨k, hk⟩).1 ≠ (C.verts ⟨k + 1, hk1⟩).1 := by
        have hstep := (graphK33_adj _ _).mp (C.adj_step ⟨k, hk⟩)
        have hmod : (k + 1) % C.len = k + 1 := Nat.mod_eq_of_lt hk1
        simpa [hmod] using hstep
      have hflip : (C.verts ⟨k + 1, hk1⟩).1 = !(C.verts ⟨k, hk⟩).1 :=
        bool_eq_not_of_ne hadj
      rw [hflip, ih hk]
      by_cases hev : k % 2 = 0
      · have hodd : (k + 1) % 2 ≠ 0 := by omega
        simp [hev, hodd]
      · have hev1 : (k + 1) % 2 = 0 := by omega
        simp [hev, hev1]
  have hlast_lt : C.len - 1 < C.len := by omega
  have hclose : (C.verts ⟨C.len - 1, hlast_lt⟩).1 ≠ (C.verts ⟨0, by omega⟩).1 := by
    have hstep := (graphK33_adj _ _).mp (C.adj_step ⟨C.len - 1, hlast_lt⟩)
    have hmod : (C.len - 1 + 1) % C.len = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simpa [hmod] using hstep
  rw [hparity (C.len - 1) hlast_lt] at hclose
  by_cases hev : (C.len - 1) % 2 = 0
  · simp [hev] at hclose
  · omega

/-- `K_{3,3}` has `6` vertices while every cycle in `K_{3,3}` has length `≥ 4`, so `K_{3,3}`
cannot contain two vertex-disjoint simple cycles. -/
theorem not_hasTwoDisjointCycles_graphK33 : ¬ HasTwoDisjointCycles graphK33 := by
  rintro ⟨C₁, C₂, hdisj⟩
  have h1 : 4 ≤ C₁.support.card := by
    rw [C₁.card_support]; exact four_le_len_of_simpleCycle_graphK33 C₁
  have h2 : 4 ≤ C₂.support.card := by
    rw [C₂.card_support]; exact four_le_len_of_simpleCycle_graphK33 C₂
  have hunion : (C₁.support ∪ C₂.support).card ≤ Fintype.card (Bool × Fin 3) :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  have hcard : Fintype.card (Bool × Fin 3) = 6 := by decide
  omega

/-- `K_4` and `K_{3,3}` are non-isomorphic (`4 ≠ 6` vertices). -/
theorem isEmpty_iso_graphK4_graphK33 : IsEmpty (graphK4 ≃g graphK33) := by
  refine ⟨fun e => ?_⟩
  have hcard := Fintype.card_congr e.toEquiv
  have h4 : Fintype.card (Fin 4) = 4 := by decide
  have h6 : Fintype.card (Bool × Fin 3) = 6 := by decide
  omega

/-! ## Cycle Existence, Acyclic Peeling, and Bipartite Cut Counting -/

/-- Any nonempty finite vertex set `S` with minimum induced degree `≥ 2` contains a simple cycle
supported inside `S`. -/
lemma exists_simpleCycle_in_finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : S.Nonempty)
    (hdeg : ∀ u ∈ S, 2 ≤ (G.neighborFinset u ∩ S).card) :
    ∃ C : SimpleCycle G, C.support ⊆ S := by
  have close_path : ∀ (k : ℕ) (f : Fin (k + 1) → V),
      Function.Injective f →
      (∀ i : Fin (k + 1), f i ∈ S) →
      (∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)) →
      (∀ w ∈ G.neighborFinset (f ⟨k, Nat.lt_succ_self k⟩) ∩ S, ∃ i : Fin (k + 1), f i = w) →
      ∃ C : SimpleCycle G, C.support ⊆ S := by
    intro k f hinj hfS hfadj hall
    let lastIdx : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let v : V := f lastIdx
    have hvS : v ∈ S := hfS lastIdx
    have h2 : 1 < (G.neighborFinset v ∩ S).card := by
      have := hdeg v hvS; omega
    rcases Finset.one_lt_card.mp h2 with ⟨w₁, hw₁, w₂, hw₂, hw_ne⟩
    rcases hall w₁ hw₁ with ⟨i₁, hi₁⟩
    rcases hall w₂ hw₂ with ⟨i₂, hi₂⟩
    have hadj₁ : G.Adj v (f i₁) := by
      rw [hi₁]; exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw₁).1
    have hadj₂ : G.Adj v (f i₂) := by
      rw [hi₂]; exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw₂).1
    have hi₁_lt : i₁.1 < k := by
      have hne : i₁ ≠ lastIdx := fun h => G.ne_of_adj hadj₁ (by dsimp [v]; rw [h])
      have : i₁.1 ≠ k := fun h => hne (Fin.ext h)
      omega
    have hi₂_lt : i₂.1 < k := by
      have hne : i₂ ≠ lastIdx := fun h => G.ne_of_adj hadj₂ (by dsimp [v]; rw [h])
      have : i₂.1 ≠ k := fun h => hne (Fin.ext h)
      omega
    have hi_ne : i₁.1 ≠ i₂.1 := fun h => hw_ne (by rw [← hi₁, ← hi₂, Fin.ext h])
    have hex : ∃ i₀ : Fin (k + 1), G.Adj v (f i₀) ∧ i₀.1 + 2 ≤ k := by
      by_cases h1 : i₁.1 + 2 ≤ k
      · exact ⟨i₁, hadj₁, h1⟩
      · exact ⟨i₂, hadj₂, by omega⟩
    rcases hex with ⟨i₀, hadj₀, hi₀⟩
    let m : ℕ := k - i₀.1 + 1
    have hm3 : 3 ≤ m := by dsimp [m]; omega
    let C : SimpleCycle G := {
      len := m
      three_le := hm3
      verts := fun t => f ⟨i₀.1 + t.1, by have := t.2; dsimp [m] at this; omega⟩
      injective := by
        intro t₁ t₂ hEq
        have hidx := Fin.mk.inj (hinj hEq)
        exact Fin.ext (by omega)
      adj_step := by
        intro t
        have ht : t.1 < m := t.2
        by_cases hlast : t.1 + 1 < m
        · have hmod : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt hlast
          have hlt_k : i₀.1 + t.1 < k := by dsimp [m] at hlast; omega
          have hstep := hfadj ⟨i₀.1 + t.1, hlt_k⟩
          have hleft : (⟨i₀.1 + t.1, by omega⟩ : Fin (k + 1)) =
              (⟨i₀.1 + t.1, hlt_k⟩ : Fin k).castSucc := rfl
          have hright :
              (⟨i₀.1 + (t.1 + 1) % m, by omega⟩ : Fin (k + 1)) =
                (⟨i₀.1 + t.1, hlt_k⟩ : Fin k).succ := by
            apply Fin.ext
            change i₀.1 + (t.1 + 1) % m = i₀.1 + t.1 + 1
            rw [hmod]
            omega
          rw [hleft, hright]
          exact hstep
        · have hmod : (t.1 + 1) % m = 0 := by
            have heq : t.1 + 1 = m := by omega
            rw [heq, Nat.mod_self]
          have htop : i₀.1 + t.1 = k := by dsimp [m] at ht hlast; omega
          have hleft : (⟨i₀.1 + t.1, by omega⟩ : Fin (k + 1)) = lastIdx := Fin.ext htop
          have hright :
              (⟨i₀.1 + (t.1 + 1) % m, by omega⟩ : Fin (k + 1)) = i₀ := by
            apply Fin.ext
            change i₀.1 + (t.1 + 1) % m = i₀.1
            rw [hmod, add_zero]
          rw [hleft, hright]
          exact hadj₀
    }
    refine ⟨C, ?_⟩
    intro x hx
    rcases (C.mem_support_iff x).mp hx with ⟨t, rfl⟩
    exact hfS _
  suffices ∀ (rem k : ℕ) (f : Fin (k + 1) → V),
      S.card - (k + 1) ≤ rem →
      Function.Injective f →
      (∀ i : Fin (k + 1), f i ∈ S) →
      (∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)) →
      ∃ C : SimpleCycle G, C.support ⊆ S by
    rcases hS with ⟨v₀, hv₀⟩
    exact this (S.card - 1) 0 (fun _ => v₀) (le_refl _)
      (fun i j _ => Fin.ext (by have := i.2; have := j.2; omega))
      (fun _ => hv₀)
      (fun i => Fin.elim0 i)
  intro rem
  induction rem with
  | zero =>
    intro k f hrem hinj hfS hfadj
    apply close_path k f hinj hfS hfadj
    intro w hw
    have hcard_f : (Finset.univ.image f).card = k + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsub_f : Finset.univ.image f ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hfS i
    have hEqS : Finset.univ.image f = S := by
      apply Finset.eq_of_subset_of_card_le hsub_f
      have hle := Finset.card_le_card hsub_f
      omega
    have hw_im : w ∈ Finset.univ.image f := by
      rw [hEqS]; exact (Finset.mem_inter.mp hw).2
    rcases Finset.mem_image.mp hw_im with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  | succ rem ih =>
    intro k f hrem hinj hfS hfadj
    let lastIdx : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let v : V := f lastIdx
    by_cases hex_ext : ∃ w ∈ G.neighborFinset v ∩ S, ∀ i : Fin (k + 1), f i ≠ w
    · rcases hex_ext with ⟨w, hw, hw_fresh⟩
      have hadj_vw : G.Adj v w := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
      have hwS : w ∈ S := (Finset.mem_inter.mp hw).2
      let f' : Fin (k + 2) → V := fun j =>
        if hj : j.1 < k + 1 then f ⟨j.1, hj⟩ else w
      have hinj' : Function.Injective f' := by
        intro j₁ j₂ hEq
        dsimp [f'] at hEq
        by_cases h1 : j₁.1 < k + 1 <;> by_cases h2 : j₂.1 < k + 1
        · simp only [h1, h2, ↓reduceDIte] at hEq
          exact Fin.ext (Fin.mk.inj (hinj hEq))
        · simp only [h1, h2, ↓reduceDIte] at hEq
          exact (hw_fresh ⟨j₁.1, h1⟩ hEq).elim
        · simp only [h1, h2, ↓reduceDIte] at hEq
          exact (hw_fresh ⟨j₂.1, h2⟩ hEq.symm).elim
        · exact Fin.ext (by omega)
      have hfS' : ∀ j : Fin (k + 2), f' j ∈ S := by
        intro j
        dsimp [f']
        split_ifs with hj
        · exact hfS ⟨j.1, hj⟩
        · exact hwS
      have hfadj' : ∀ j : Fin (k + 1), G.Adj (f' j.castSucc) (f' j.succ) := by
        intro j
        have h1 : j.1 < k + 1 := j.2
        change G.Adj
          (if h : j.1 < k + 1 then f ⟨j.1, h⟩ else w)
          (if h : j.1 + 1 < k + 1 then f ⟨j.1 + 1, h⟩ else w)
        by_cases hj : j.1 < k
        · have h2 : j.1 + 1 < k + 1 := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact hfadj ⟨j.1, hj⟩
        · have hjk : j.1 = k := by omega
          have h2 : ¬ (j.1 + 1 < k + 1) := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hlast : (⟨j.1, h1⟩ : Fin (k + 1)) = lastIdx := Fin.ext hjk
          rw [hlast]
          exact hadj_vw
      have hcard_le : k + 2 ≤ S.card := by
        have hsub : Finset.univ.image f' ⊆ S := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
          exact hfS' j
        have := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin] at this
        exact this
      exact ih (k + 1) f' (by omega) hinj' hfS' hfadj'
    · push Not at hex_ext
      exact close_path k f hinj hfS hfadj hex_ext

/-- Any nonempty cycle-free vertex subset `F` contains a vertex of induced degree `≤ 1`. -/
lemma acyclic_exists_deg_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V) (hF : F.Nonempty)
    (hacyc : ∀ C : SimpleCycle G, ¬ (C.support ⊆ F)) :
    ∃ w ∈ F, (G.neighborFinset w ∩ F).card ≤ 1 := by
  by_contra hno
  push Not at hno
  have hdeg : ∀ u ∈ F, 2 ≤ (G.neighborFinset u ∩ F).card := fun u hu => by
    have := hno u hu; omega
  rcases exists_simpleCycle_in_finset G F hF hdeg with ⟨C, hC⟩
  exact hacyc C hC

/-- Acyclic peeling bound: any nonempty cycle-free subset `F` has internal degree sum at most
`2 * F.card - 2`. -/
lemma acyclic_sum_deg_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V) (hF : F.Nonempty)
    (hacyc : ∀ C : SimpleCycle G, ¬ (C.support ⊆ F)) :
    ∑ u ∈ F, (G.neighborFinset u ∩ F).card ≤ 2 * F.card - 2 := by
  suffices ∀ (n : ℕ) (S : Finset V), S.card = n → S.Nonempty →
      (∀ C : SimpleCycle G, ¬ (C.support ⊆ S)) →
      ∑ u ∈ S, (G.neighborFinset u ∩ S).card ≤ 2 * S.card - 2 from
    this F.card F rfl hF hacyc
  intro n
  induction n with
  | zero =>
    intro S hcard hne _
    exact absurd hcard (Finset.Nonempty.card_ne_zero hne)
  | succ m ih =>
    intro S hcard hne hacycS
    cases m with
    | zero =>
      rcases Finset.card_eq_one.mp hcard with ⟨w, rfl⟩
      have hdisj : G.neighborFinset w ∩ {w} = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxN, hxw⟩
        rw [Finset.mem_singleton] at hxw
        exact G.ne_of_adj ((G.mem_neighborFinset w x).mp hxN) hxw.symm
      simp [hdisj]
    | succ k =>
      rcases acyclic_exists_deg_le_one G S hne hacycS with ⟨w, hw, hdw⟩
      let S' : Finset V := S.erase w
      have hcard' : S'.card = k + 1 := by
        dsimp [S']
        rw [Finset.card_erase_of_mem hw, hcard]
        rfl
      have hne' : S'.Nonempty := Finset.card_pos.mp (by omega)
      have hacyc' : ∀ C : SimpleCycle G, ¬ (C.support ⊆ S') :=
        fun C hsub => hacycS C (hsub.trans (Finset.erase_subset w S))
      have hih := ih S' hcard' hne' hacyc'
      have hsplit :
          ∑ u ∈ S, (G.neighborFinset u ∩ S).card =
            (G.neighborFinset w ∩ S).card + ∑ u ∈ S', (G.neighborFinset u ∩ S).card := by
        rw [← Finset.add_sum_erase S _ hw]
      have hterm : ∀ u ∈ S',
          (G.neighborFinset u ∩ S).card =
            (G.neighborFinset u ∩ S').card +
              if u ∈ G.neighborFinset w ∩ S' then 1 else 0 := by
        intro u hu
        by_cases hadj : G.Adj w u
        · have hu_in : u ∈ G.neighborFinset w ∩ S' :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr hadj, hu⟩
          have hw_in : w ∈ G.neighborFinset u ∩ S :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr hadj.symm, hw⟩
          have herase : (G.neighborFinset u ∩ S).erase w = G.neighborFinset u ∩ S' := by
            ext x
            simp [S', Finset.mem_erase, and_left_comm]
          simp only [hu_in, ↓reduceIte, ← herase]
          exact (Finset.card_erase_add_one hw_in).symm
        · have hu_not : u ∉ G.neighborFinset w ∩ S' := fun h =>
            hadj ((G.mem_neighborFinset w u).mp (Finset.mem_inter.mp h).1)
          have heq : G.neighborFinset u ∩ S = G.neighborFinset u ∩ S' := by
            ext x
            simp only [S', Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
            constructor
            · rintro ⟨hux, hxS⟩
              refine ⟨hux, ⟨?_, hxS⟩⟩
              rintro rfl
              exact hadj hux.symm
            · rintro ⟨hux, _, hxS⟩
              exact ⟨hux, hxS⟩
          simp [hu_not, heq]
      have hsum' :
          ∑ u ∈ S', (G.neighborFinset u ∩ S).card =
            (∑ u ∈ S', (G.neighborFinset u ∩ S').card) +
              (G.neighborFinset w ∩ S').card := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        congr 1
        rw [← Finset.card_filter]
        congr 1
        ext u
        simp [Finset.mem_inter, and_comm]
      have hsub_w : G.neighborFinset w ∩ S' ⊆ G.neighborFinset w ∩ S :=
        Finset.inter_subset_inter_left (Finset.erase_subset w S)
      have hdw' : (G.neighborFinset w ∩ S').card ≤ 1 :=
        (Finset.card_le_card hsub_w).trans hdw
      rw [hsplit, hsum', hcard]
      rw [hcard'] at hih
      omega

/-- Double-counting edges across any two vertex subsets `A` and `B` of a simple graph `G`. -/
lemma sum_neighborFinset_inter_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card =
      ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have hrew : ∀ (X : Finset V) (u : V),
      (G.neighborFinset u ∩ X).card = ∑ x ∈ X, if G.Adj u x then 1 else 0 := by
    intro X u
    have hEq : G.neighborFinset u ∩ X = X.filter (fun x => G.Adj u x) := by
      ext x
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [hEq, Finset.card_filter]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases h : G.Adj a b
  · have h' : G.Adj b a := h.symm
    simp [h, h']
  · have h' : ¬ G.Adj b a := fun hba => h hba.symm
    simp [h, h']

/-! ## Shortest Cycle Chordlessness, Arc-Bridge Bounds, and Cubic Trichotomy -/

private lemma add_offset_mod_cancel {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + (b + m - a) % m) % m = b := by
  rw [Nat.add_mod_mod, show a + (b + m - a) = m + b by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hb]

private lemma mod_shift_inj {m base x y : ℕ} (hbase : base < m)
    (hx : x < m) (hy : y < m) (hEq : (base + x) % m = (base + y) % m) :
    x = y := by
  by_cases h1 : base + x < m <;> by_cases h2 : base + y < m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hEq
    omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hEq
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt h2] at hEq
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq
    omega

/-- In any simple graph `G`, a shortest simple cycle `C` has no chords: every vertex on `C` has
exact degree `2` inside `C.support`. -/
lemma shortest_cycle_internal_degree_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : SimpleCycle G) (hmin : ∀ C' : SimpleCycle G, C.len ≤ C'.len) :
    ∀ x ∈ C.support, (G.neighborFinset x ∩ C.support).card = 2 := by
  intro x hx
  rcases (C.mem_support_iff x).mp hx with ⟨i, rfl⟩
  have hm3 : 3 ≤ C.len := C.three_le
  let iNext : Fin C.len := ⟨(i.1 + 1) % C.len, Nat.mod_lt _ (by omega)⟩
  let iPrev : Fin C.len := ⟨(i.1 + C.len - 1) % C.len, Nat.mod_lt _ (by omega)⟩
  have hNext_adj : G.Adj (C.verts i) (C.verts iNext) := C.adj_step i
  have hPrev_step : (⟨(iPrev.1 + 1) % C.len, Nat.mod_lt _ (by omega)⟩ : Fin C.len) = i := by
    apply Fin.ext
    change ((i.1 + C.len - 1) % C.len + 1) % C.len = i.1
    rw [Nat.mod_add_mod, show i.1 + C.len - 1 + 1 = C.len + i.1 by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
  have hPrev_adj : G.Adj (C.verts i) (C.verts iPrev) := by
    have := C.adj_step iPrev
    rw [hPrev_step] at this
    exact this.symm
  have hNP_ne : iNext ≠ iPrev := by
    intro hEq
    have hval : (i.1 + 1) % C.len = (i.1 + C.len - 1) % C.len := congrArg Fin.val hEq
    have hdiff := mod_shift_inj i.2 (x := 1) (y := C.len - 1) (by omega) (by omega)
      (by simpa [Nat.add_sub_assoc (by omega : 1 ≤ C.len)] using hval)
    omega
  have hEqSet : G.neighborFinset (C.verts i) ∩ C.support = {C.verts iNext, C.verts iPrev} := by
    apply Finset.Subset.antisymm
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyN, hyC⟩
      have hadj : G.Adj (C.verts i) y := (G.mem_neighborFinset _ _).mp hyN
      rcases (C.mem_support_iff y).mp hyC with ⟨j, rfl⟩
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hj_ne_i : j ≠ i := fun h => G.ne_of_adj hadj (congrArg C.verts h.symm)
      have hj_ne_next : j ≠ iNext := fun h => hnot.1 (congrArg C.verts h)
      have hj_ne_prev : j ≠ iPrev := fun h => hnot.2 (congrArg C.verts h)
      let d : ℕ := (j.1 + C.len - i.1) % C.len
      have hd_lt : d < C.len := Nat.mod_lt _ (by omega)
      have hij_mod : (i.1 + d) % C.len = j.1 := add_offset_mod_cancel i.2 j.2
      have hd_ne0 : d ≠ 0 := by
        intro hd0
        rw [hd0, add_zero, Nat.mod_eq_of_lt i.2] at hij_mod
        exact hj_ne_i (Fin.ext hij_mod.symm)
      have hd_ne1 : d ≠ 1 := by
        intro hd1
        rw [hd1] at hij_mod
        exact hj_ne_next (Fin.ext hij_mod.symm)
      have hd_nem1 : d ≠ C.len - 1 := by
        intro hdm1
        rw [hdm1] at hij_mod
        have : (i.1 + (C.len - 1)) % C.len = (i.1 + C.len - 1) % C.len := by
          congr 1; omega
        rw [this] at hij_mod
        exact hj_ne_prev (Fin.ext hij_mod.symm)
      have hd_bounds : 2 ≤ d ∧ d ≤ C.len - 2 := by omega
      let C' : SimpleCycle G := {
        len := d + 1
        three_le := by omega
        verts := fun t => C.verts ⟨(i.1 + t.1) % C.len, Nat.mod_lt _ (by omega)⟩
        injective := by
          intro t₁ t₂ hEq
          have hmod := Fin.mk.inj (C.injective hEq)
          exact Fin.ext (mod_shift_inj i.2 (by have := t₁.2; omega)
            (by have := t₂.2; omega) hmod)
        adj_step := by
          intro t
          by_cases hlast : t.1 + 1 < d + 1
          · have hmod_t : (t.1 + 1) % (d + 1) = t.1 + 1 := Nat.mod_eq_of_lt hlast
            have hstep := C.adj_step ⟨(i.1 + t.1) % C.len, Nat.mod_lt _ (by omega)⟩
            convert hstep using 2
            apply Fin.ext
            change (i.1 + (t.1 + 1) % (d + 1)) % C.len = ((i.1 + t.1) % C.len + 1) % C.len
            rw [hmod_t, Nat.mod_add_mod, ← Nat.add_assoc]
          · have htd : t.1 = d := by have := t.2; omega
            have hmod0 : (t.1 + 1) % (d + 1) = 0 := by
              rw [htd, Nat.mod_self]
            have hleft : (⟨(i.1 + t.1) % C.len, Nat.mod_lt _ (by omega)⟩ : Fin C.len) = j := by
              apply Fin.ext
              change (i.1 + t.1) % C.len = j.1
              rw [htd, hij_mod]
            have hright :
                (⟨(i.1 + (t.1 + 1) % (d + 1)) % C.len, Nat.mod_lt _ (by omega)⟩ : Fin C.len) = i := by
              apply Fin.ext
              change (i.1 + (t.1 + 1) % (d + 1)) % C.len = i.1
              rw [hmod0, add_zero, Nat.mod_eq_of_lt i.2]
            rw [hleft, hright]
            exact hadj.symm
      }
      have hminC' : C.len ≤ d + 1 := hmin C'
      omega
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hNext_adj, C.verts_mem_support _⟩
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hPrev_adj, C.verts_mem_support _⟩
  rw [hEqSet, Finset.card_pair (fun h => hNP_ne (C.injective h))]

/-- Arc-bridge bound: if an external vertex `w ∉ C.support` is adjacent to two distinct cycle
vertices `C.verts i` and `C.verts j` (`i ≠ j`) of a shortest cycle `C`, then `w` plus the forward
cycle arc from `i` to `j` forms a simple cycle of length `((j - i) mod C.len) + 2`, forcing
`C.len - 2 ≤ (j.1 + C.len - i.1) % C.len`. -/
lemma shortest_cycle_external_bridge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : SimpleCycle G) (hmin : ∀ C' : SimpleCycle G, C.len ≤ C'.len)
    (w : V) (hw : w ∉ C.support)
    (i j : Fin C.len) (hij_ne : i ≠ j)
    (hadj_i : G.Adj w (C.verts i)) (hadj_j : G.Adj w (C.verts j)) :
    C.len - 2 ≤ (j.1 + C.len - i.1) % C.len := by
  have hm3 : 3 ≤ C.len := C.three_le
  let δ : ℕ := (j.1 + C.len - i.1) % C.len
  have hδ_lt : δ < C.len := Nat.mod_lt _ (by omega)
  have hij_mod : (i.1 + δ) % C.len = j.1 := add_offset_mod_cancel i.2 j.2
  have hδ_pos : 1 ≤ δ := by
    by_contra h0
    have hd0 : δ = 0 := by omega
    rw [hd0, add_zero, Nat.mod_eq_of_lt i.2] at hij_mod
    exact hij_ne (Fin.ext hij_mod)
  let verts' : Fin (δ + 2) → V := fun t =>
    if t.1 = 0 then w
    else C.verts ⟨(i.1 + (t.1 - 1)) % C.len, Nat.mod_lt _ (by omega)⟩
  let C' : SimpleCycle G := {
    len := δ + 2
    three_le := by omega
    verts := verts'
    injective := by
      intro t₁ t₂ hEq
      dsimp [verts'] at hEq
      by_cases h1 : t₁.1 = 0 <;> by_cases h2 : t₂.1 = 0
      · exact Fin.ext (by omega)
      · simp only [h1, h2, ↓reduceIte] at hEq
        exact (hw (hEq ▸ C.verts_mem_support _)).elim
      · simp only [h1, h2, ↓reduceIte] at hEq
        exact (hw (hEq.symm ▸ C.verts_mem_support _)).elim
      · simp only [h1, h2, ↓reduceIte] at hEq
        have hmod := Fin.mk.inj (C.injective hEq)
        have heq_sub := mod_shift_inj i.2 (by have := t₁.2; omega)
          (by have := t₂.2; omega) hmod
        exact Fin.ext (by omega)
    adj_step := by
      intro t
      by_cases ht0 : t.1 = 0
      · have hleft : verts' t = w := by dsimp [verts']; simp [ht0]
        have hright :
            verts' ⟨(t.1 + 1) % (δ + 2), Nat.mod_lt _ (by omega)⟩ = C.verts i := by
          have hmod1 : (t.1 + 1) % (δ + 2) = 1 := by
            rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
          dsimp [verts']
          simp only [hmod1, one_ne_zero, ↓reduceIte, Nat.sub_self, add_zero]
          congr 1
          apply Fin.ext
          exact Nat.mod_eq_of_lt i.2
        rw [hleft, hright]
        exact hadj_i
      · by_cases hlast : t.1 + 1 < δ + 2
        · have hmod : (t.1 + 1) % (δ + 2) = t.1 + 1 := Nat.mod_eq_of_lt hlast
          have hne0 : (t.1 + 1) % (δ + 2) ≠ 0 := by omega
          dsimp [verts']
          simp only [ht0, hne0, ↓reduceIte]
          have hstep := C.adj_step ⟨(i.1 + (t.1 - 1)) % C.len, Nat.mod_lt _ (by omega)⟩
          convert hstep using 2
          apply Fin.ext
          change (i.1 + ((t.1 + 1) % (δ + 2) - 1)) % C.len =
            ((i.1 + (t.1 - 1)) % C.len + 1) % C.len
          rw [hmod, Nat.add_sub_cancel, Nat.mod_add_mod,
              show i.1 + (t.1 - 1) + 1 = i.1 + t.1 by omega]
        · have htd : t.1 = δ + 1 := by have := t.2; omega
          have hmod0 : (t.1 + 1) % (δ + 2) = 0 := by
            rw [htd, Nat.mod_self]
          dsimp [verts']
          simp only [ht0, hmod0, ↓reduceIte]
          have hidx : (⟨(i.1 + (t.1 - 1)) % C.len, Nat.mod_lt _ (by omega)⟩ : Fin C.len) = j := by
            apply Fin.ext
            change (i.1 + (t.1 - 1)) % C.len = j.1
            rw [htd, Nat.add_sub_cancel, hij_mod]
          rw [hidx]
          exact hadj_j.symm
  }
  have hminC' : C.len ≤ δ + 2 := hmin C'
  dsimp [δ] at hminC'
  omega

/-- **Dynnikov's Cubic Vertex-Link Trichotomy (`arXiv:2608.23331`, Conditions `(K1)`/`(K5)`/`(K6)`)**:
Every nonempty finite `3`-regular (`cubic`) simple graph `G` is either isomorphic to `K_4`,
isomorphic to `K_{3,3}`, or contains two vertex-disjoint simple cycles. -/
private lemma exists_shortest_simpleCycle {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hCubic : IsCubicGraph G) :
    ∃ C : SimpleCycle G, ∀ C' : SimpleCycle G, C.len ≤ C'.len := by
  classical
  have hex_cycle : ∃ n : ℕ, ∃ C : SimpleCycle G, C.len = n := by
    have hdeg_univ : ∀ u ∈ (Finset.univ : Finset V),
        2 ≤ (G.neighborFinset u ∩ Finset.univ).card := by
      intro u _
      rw [Finset.inter_univ, hCubic u]
      decide
    rcases exists_simpleCycle_in_finset G Finset.univ Finset.univ_nonempty hdeg_univ with ⟨C₀, _⟩
    exact ⟨C₀.len, C₀, rfl⟩
  rcases Nat.find_spec hex_cycle with ⟨C, hCm⟩
  exact ⟨C, fun C' => by rw [hCm]; exact Nat.find_min' hex_cycle ⟨C', rfl⟩⟩

theorem cubicLinkGraph_trichotomy {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hCubic : IsCubicGraph G) :
    Nonempty (G ≃g graphK4) ∨ Nonempty (G ≃g graphK33) ∨ HasTwoDisjointCycles G := by
  classical
  by_cases hTwo : HasTwoDisjointCycles G
  · exact Or.inr (Or.inr hTwo)
  rcases exists_shortest_simpleCycle G hCubic with ⟨C, hmin⟩
  have hm3 : 3 ≤ C.len := C.three_le
  let F : Finset V := Finset.univ \ C.support
  have hdisj_CF : Disjoint C.support F := Finset.disjoint_sdiff
  have hacyc_F : ∀ C' : SimpleCycle G, ¬ (C'.support ⊆ F) := by
    intro C' hsub
    exact hTwo ⟨C, C', hdisj_CF.mono_right hsub⟩
  have hpart_deg : ∀ u : V,
      (G.neighborFinset u ∩ C.support).card + (G.neighborFinset u ∩ F).card = 3 := by
    intro u
    have hunion :
        (G.neighborFinset u ∩ C.support) ∪ (G.neighborFinset u ∩ F) = G.neighborFinset u := by
      ext y
      simp only [F, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      by_cases hy : y ∈ C.support <;> simp [hy]
    have hdisj_u : Disjoint (G.neighborFinset u ∩ C.support) (G.neighborFinset u ∩ F) :=
      hdisj_CF.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hdisj_u, hunion, hCubic u]
  have hC_out : ∀ x ∈ C.support, (G.neighborFinset x ∩ F).card = 1 := by
    intro x hx
    have hin := shortest_cycle_internal_degree_two G C hmin x hx
    have htot := hpart_deg x
    omega
  have hF_ne : F.Nonempty := by
    let x₀ : V := C.verts ⟨0, by omega⟩
    have hx₀ : x₀ ∈ C.support := C.verts_mem_support _
    have h1 : 0 < (G.neighborFinset x₀ ∩ F).card := by rw [hC_out x₀ hx₀]; decide
    rcases Finset.card_pos.mp h1 with ⟨w, hw⟩
    exact ⟨w, (Finset.mem_inter.mp hw).2⟩
  have hcut_eq : C.len = ∑ u ∈ F, (G.neighborFinset u ∩ C.support).card := by
    rw [← sum_neighborFinset_inter_comm G C.support F,
        Finset.sum_congr rfl hC_out, Finset.sum_const, smul_eq_mul, mul_one, C.card_support]
  have hF_card_le : F.card + 2 ≤ C.len := by
    have hpeel := acyclic_sum_deg_le G F hF_ne hacyc_F
    have hsum3 :
        (∑ u ∈ F, (G.neighborFinset u ∩ C.support).card) +
          (∑ u ∈ F, (G.neighborFinset u ∩ F).card) = 3 * F.card := by
      rw [← Finset.sum_add_distrib]
      have : ∑ u ∈ F, ((G.neighborFinset u ∩ C.support).card +
          (G.neighborFinset u ∩ F).card) = ∑ _u ∈ F, 3 :=
        Finset.sum_congr rfl fun u _ => hpart_deg u
      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hF_pos : 1 ≤ F.card := Finset.Nonempty.card_pos hF_ne
    omega
  by_cases hiso0 : ∃ w ∈ F, (G.neighborFinset w ∩ F).card = 0
  · -- Case 1: An isolated vertex in `F` has all `3` neighbors on `C`, forcing `C.len = 3`,
    -- `F.card = 1`, `Fintype.card V = 4`, and `G ≃g graphK4`.
    rcases hiso0 with ⟨w, hwF, _⟩
    have hw_not_C : w ∉ C.support := (Finset.mem_sdiff.mp hwF).2
    have hdegC3 : (G.neighborFinset w ∩ C.support).card = 3 := by
      have := hpart_deg w; omega
    let I : Finset (Fin C.len) := Finset.univ.filter (fun i => G.Adj w (C.verts i))
    have hI_im : I.image C.verts = G.neighborFinset w ∩ C.support := by
      ext y
      simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, SimpleGraph.mem_neighborFinset, C.mem_support_iff]
      constructor
      · rintro ⟨i, hadj, rfl⟩
        exact ⟨hadj, i, rfl⟩
      · rintro ⟨hadj, i, rfl⟩
        exact ⟨i, hadj, rfl⟩
    have hI_card : I.card = 3 := by
      have := congrArg Finset.card hI_im
      rwa [Finset.card_image_of_injective _ C.injective, hdegC3] at this
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
    let i₁ : Fin C.len := I.min' hI_ne
    have hi₁ : i₁ ∈ I := Finset.min'_mem I hI_ne
    have hIa_card : (I.erase i₁).card = 2 := by rw [Finset.card_erase_of_mem hi₁, hI_card]
    have hIa_ne : (I.erase i₁).Nonempty := Finset.card_pos.mp (by omega)
    let i₂ : Fin C.len := (I.erase i₁).min' hIa_ne
    have hi₂_er : i₂ ∈ I.erase i₁ := Finset.min'_mem _ hIa_ne
    have hi₂ : i₂ ∈ I := Finset.mem_of_mem_erase hi₂_er
    have hIab_card : ((I.erase i₁).erase i₂).card = 1 := by
      rw [Finset.card_erase_of_mem hi₂_er, hIa_card]
    have hIab_ne : ((I.erase i₁).erase i₂).Nonempty := Finset.card_pos.mp (by omega)
    let i₃ : Fin C.len := ((I.erase i₁).erase i₂).min' hIab_ne
    have hi₃_er2 : i₃ ∈ (I.erase i₁).erase i₂ := Finset.min'_mem _ hIab_ne
    have hi₃_er1 : i₃ ∈ I.erase i₁ := Finset.mem_of_mem_erase hi₃_er2
    have hi₃ : i₃ ∈ I := Finset.mem_of_mem_erase hi₃_er1
    have h12_lt : i₁.1 < i₂.1 := by
      have hle : i₁ ≤ i₂ := Finset.min'_le I i₂ hi₂
      have hne : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂_er).1
      exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm))
    have h23_lt : i₂.1 < i₃.1 := by
      have hle : i₂ ≤ i₃ := Finset.min'_le (I.erase i₁) i₃ hi₃_er1
      have hne : i₃ ≠ i₂ := (Finset.mem_erase.mp hi₃_er2).1
      exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm))
    have hadj1 : G.Adj w (C.verts i₁) := (Finset.mem_filter.mp hi₁).2
    have hadj2 : G.Adj w (C.verts i₂) := (Finset.mem_filter.mp hi₂).2
    have hadj3 : G.Adj w (C.verts i₃) := (Finset.mem_filter.mp hi₃).2
    have hb12 := shortest_cycle_external_bridge_bound G C hmin w hw_not_C
      i₁ i₂ (fun h => by have := congrArg Fin.val h; omega) hadj1 hadj2
    have hb23 := shortest_cycle_external_bridge_bound G C hmin w hw_not_C
      i₂ i₃ (fun h => by have := congrArg Fin.val h; omega) hadj2 hadj3
    have hb31 := shortest_cycle_external_bridge_bound G C hmin w hw_not_C
      i₃ i₁ (fun h => by have := congrArg Fin.val h; omega) hadj3 hadj1
    have hm12 : (i₂.1 + C.len - i₁.1) % C.len = i₂.1 - i₁.1 := by
      rw [show i₂.1 + C.len - i₁.1 = C.len + (i₂.1 - i₁.1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by have := i₂.2; omega)]
    have hm23 : (i₃.1 + C.len - i₂.1) % C.len = i₃.1 - i₂.1 := by
      rw [show i₃.1 + C.len - i₂.1 = C.len + (i₃.1 - i₂.1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by have := i₃.2; omega)]
    have hm31 : (i₁.1 + C.len - i₃.1) % C.len = C.len + i₁.1 - i₃.1 := by
      rw [show i₁.1 + C.len - i₃.1 = C.len + i₁.1 - i₃.1 by omega]
      exact Nat.mod_eq_of_lt (by have := i₃.2; omega)
    rw [hm12] at hb12
    rw [hm23] at hb23
    rw [hm31] at hb31
    have hClen3 : C.len = 3 := by omega
    have hFcard1 : F.card = 1 := by
      have := Finset.Nonempty.card_pos hF_ne; omega
    have hcardV4 : Fintype.card V = 4 := by
      have hunion : C.support ∪ F = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hcard_u := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj_CF, C.card_support, hClen3, hFcard1,
          Finset.card_univ] at hcard_u
      exact hcard_u.symm
    let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq hcardV4
    have hcomplete : ∀ u v : V, G.Adj u v ↔ u ≠ v := by
      intro u v
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
        intro z hz
        exact Finset.mem_erase.mpr
          ⟨fun h => G.ne_of_adj ((G.mem_neighborFinset u z).mp hz) h.symm,
            Finset.mem_univ z⟩
      have hEq : G.neighborFinset u = Finset.univ.erase u := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcardV4, hCubic u]
      rw [← G.mem_neighborFinset, hEq, Finset.mem_erase]
      simp [ne_comm]
    refine Or.inl ⟨{
      toEquiv := e
      map_rel_iff' := by
        intro u v
        simp [graphK4, hcomplete u v, e.injective.eq_iff]
    }⟩
  · -- Case 2: Every vertex in `F` has internal degree `≥ 1` in `F`, while `F` has a leaf of
    -- internal degree `1`, forcing `C.len = 4`, `F.card = 2`, and `G ≃g graphK33`.
    push Not at hiso0
    rcases acyclic_exists_deg_le_one G F hF_ne hacyc_F with ⟨w, hwF, hdw_le⟩
    have hdw_ne0 : (G.neighborFinset w ∩ F).card ≠ 0 := hiso0 w hwF
    have hdw1 : (G.neighborFinset w ∩ F).card = 1 := by omega
    have hF_ge2 : 2 ≤ F.card := by
      rcases Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w ∩ F).card) with ⟨z, hz⟩
      have hzF : z ∈ F := (Finset.mem_inter.mp hz).2
      have hzw : z ≠ w := fun h =>
        G.ne_of_adj ((G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hz).1) h.symm
      have hsub : ({w, z} : Finset V) ⊆ F := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hpair := Finset.card_le_card hsub
      rwa [Finset.card_pair hzw.symm] at hpair
    have antipodal_of_degC2 :
        ∀ u ∈ F, (G.neighborFinset u ∩ C.support).card = 2 →
          ∃ i₁ i₂ : Fin C.len, i₁.1 < i₂.1 ∧
            G.Adj u (C.verts i₁) ∧ G.Adj u (C.verts i₂) ∧
            C.len - 2 ≤ i₂.1 - i₁.1 ∧ C.len - 2 ≤ C.len + i₁.1 - i₂.1 := by
      intro u huF hdegC2
      have hu_not_C : u ∉ C.support := (Finset.mem_sdiff.mp huF).2
      let I : Finset (Fin C.len) := Finset.univ.filter (fun i => G.Adj u (C.verts i))
      have hI_im : I.image C.verts = G.neighborFinset u ∩ C.support := by
        ext y
        simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, SimpleGraph.mem_neighborFinset, C.mem_support_iff]
        constructor
        · rintro ⟨i, hadj, rfl⟩; exact ⟨hadj, i, rfl⟩
        · rintro ⟨hadj, i, rfl⟩; exact ⟨i, hadj, rfl⟩
      have hI_card : I.card = 2 := by
        have := congrArg Finset.card hI_im
        rwa [Finset.card_image_of_injective _ C.injective, hdegC2] at this
      have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
      let i₁ : Fin C.len := I.min' hI_ne
      have hi₁ : i₁ ∈ I := Finset.min'_mem I hI_ne
      have hIa_card : (I.erase i₁).card = 1 := by rw [Finset.card_erase_of_mem hi₁, hI_card]
      have hIa_ne : (I.erase i₁).Nonempty := Finset.card_pos.mp (by omega)
      let i₂ : Fin C.len := (I.erase i₁).min' hIa_ne
      have hi₂_er : i₂ ∈ I.erase i₁ := Finset.min'_mem _ hIa_ne
      have hi₂ : i₂ ∈ I := Finset.mem_of_mem_erase hi₂_er
      have h12_lt : i₁.1 < i₂.1 := by
        have hle : i₁ ≤ i₂ := Finset.min'_le I i₂ hi₂
        have hne : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂_er).1
        exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm))
      have hadj1 : G.Adj u (C.verts i₁) := (Finset.mem_filter.mp hi₁).2
      have hadj2 : G.Adj u (C.verts i₂) := (Finset.mem_filter.mp hi₂).2
      have hb12 := shortest_cycle_external_bridge_bound G C hmin u hu_not_C
        i₁ i₂ (fun h => by have := congrArg Fin.val h; omega) hadj1 hadj2
      have hb21 := shortest_cycle_external_bridge_bound G C hmin u hu_not_C
        i₂ i₁ (fun h => by have := congrArg Fin.val h; omega) hadj2 hadj1
      have hm12 : (i₂.1 + C.len - i₁.1) % C.len = i₂.1 - i₁.1 := by
        rw [show i₂.1 + C.len - i₁.1 = C.len + (i₂.1 - i₁.1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by have := i₂.2; omega)]
      have hm21 : (i₁.1 + C.len - i₂.1) % C.len = C.len + i₁.1 - i₂.1 := by
        rw [show i₁.1 + C.len - i₂.1 = C.len + i₁.1 - i₂.1 by omega]
        exact Nat.mod_eq_of_lt (by have := i₂.2; omega)
      rw [hm12] at hb12
      rw [hm21] at hb21
      exact ⟨i₁, i₂, h12_lt, hadj1, hadj2, hb12, hb21⟩
    have hdwC2 : (G.neighborFinset w ∩ C.support).card = 2 := by
      have := hpart_deg w; omega
    rcases antipodal_of_degC2 w hwF hdwC2 with ⟨i₁, i₂, h12_lt, _, _, hb12, hb21⟩
    have hClen4 : C.len = 4 := by omega
    have hFcard2 : F.card = 2 := by omega
    rcases Finset.card_eq_two.mp hFcard2 with ⟨w₁, w₂, hw12_ne, hF_pair⟩
    have hw₁F : w₁ ∈ F := by simp [hF_pair]
    have hw₂F : w₂ ∈ F := by simp [hF_pair]
    have hw₁_not_C : w₁ ∉ C.support := (Finset.mem_sdiff.mp hw₁F).2
    have hw₂_not_C : w₂ ∉ C.support := (Finset.mem_sdiff.mp hw₂F).2
    have hadj_w12 : G.Adj w₁ w₂ := by
      have hpos : 0 < (G.neighborFinset w₁ ∩ F).card :=
        Nat.pos_of_ne_zero (hiso0 w₁ hw₁F)
      rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
      rcases Finset.mem_inter.mp hz with ⟨hzN, hzF⟩
      have hadj_z : G.Adj w₁ z := (G.mem_neighborFinset _ _).mp hzN
      rw [hF_pair] at hzF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
      rcases hzF with rfl | rfl
      · exact (G.ne_of_adj hadj_z rfl).elim
      · exact hadj_z
    have hdeg_w₁F : (G.neighborFinset w₁ ∩ F).card = 1 := by
      have hEq : G.neighborFinset w₁ ∩ F = {w₂} := by
        ext z
        simp only [hF_pair, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, rfl | rfl⟩
          · exact (G.ne_of_adj hadj rfl).elim
          · rfl
        · rintro rfl
          exact ⟨hadj_w12, Or.inr rfl⟩
      rw [hEq, Finset.card_singleton]
    have hdeg_w₁C : (G.neighborFinset w₁ ∩ C.support).card = 2 := by
      have := hpart_deg w₁; omega
    rcases antipodal_of_degC2 w₁ hw₁F hdeg_w₁C with ⟨a₁, a₂, ha_lt, hadj_a1, hadj_a2, hba1, hba2⟩
    have ha_cases : (a₁.1 = 0 ∧ a₂.1 = 2) ∨ (a₁.1 = 1 ∧ a₂.1 = 3) := by
      have := a₂.2; omega
    have hex_c0 : ∃ c₀ : Fin 4 → V,
        Function.Injective c₀ ∧
        (∀ k : Fin 4, c₀ k ∈ C.support) ∧
        (∀ k : Fin 4, G.Adj (c₀ k) (c₀ ⟨(k.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩)) ∧
        G.Adj w₁ (c₀ 1) ∧ G.Adj w₁ (c₀ 3) := by
      rcases ha_cases with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · let c₀ : Fin 4 → V := fun k => C.verts ⟨(k.1 + 1) % 4, by omega⟩
        refine ⟨c₀, ?_, ?_, ?_, ?_, ?_⟩
        · intro k₁ k₂ hEq
          have hmod : (k₁.1 + 1) % 4 = (k₂.1 + 1) % 4 := Fin.mk.inj (C.injective hEq)
          exact Fin.ext (by have := k₁.2; have := k₂.2; omega)
        · intro k; exact C.verts_mem_support _
        · intro k
          have hstep := C.adj_step ⟨(k.1 + 1) % 4, by omega⟩
          convert hstep using 2
          apply Fin.ext
          change (((k.1 + 1) % 4) + 1) % 4 = ((k.1 + 1) % 4 + 1) % C.len
          rw [hClen4]
        · convert hadj_a2 using 2
          apply Fin.ext; dsimp; omega
        · convert hadj_a1 using 2
          apply Fin.ext; dsimp; omega
      · let c₀ : Fin 4 → V := fun k => C.verts ⟨k.1, by have := k.2; omega⟩
        refine ⟨c₀, ?_, ?_, ?_, ?_, ?_⟩
        · intro k₁ k₂ hEq
          exact Fin.ext (Fin.mk.inj (C.injective hEq))
        · intro k; exact C.verts_mem_support _
        · intro k
          have hstep := C.adj_step ⟨k.1, by have := k.2; omega⟩
          convert hstep using 2
          apply Fin.ext; dsimp; rw [hClen4]
        · convert hadj_a1 using 2
          apply Fin.ext; dsimp; omega
        · convert hadj_a2 using 2
          apply Fin.ext; dsimp; omega
    rcases hex_c0 with ⟨c₀, hc₀_inj, hc₀_mem, hc₀_step, hadj_w1_c1, hadj_w1_c3⟩
    have hc01 : G.Adj (c₀ 0) (c₀ 1) := hc₀_step 0
    have hc12 : G.Adj (c₀ 1) (c₀ 2) := hc₀_step 1
    have hc23 : G.Adj (c₀ 2) (c₀ 3) := hc₀_step 2
    have hc30 : G.Adj (c₀ 3) (c₀ 0) := hc₀_step 3
    have hc_ne_w1 : ∀ k : Fin 4, c₀ k ≠ w₁ := fun k h => hw₁_not_C (h ▸ hc₀_mem k)
    have hc_ne_w2 : ∀ k : Fin 4, c₀ k ≠ w₂ := fun k h => hw₂_not_C (h ▸ hc₀_mem k)
    have htriple_eq : ∀ (u x y z : V),
        x ≠ y → x ≠ z → y ≠ z →
        G.Adj u x → G.Adj u y → G.Adj u z →
        G.neighborFinset u = {x, y, z} := by
      intro u x y z hxy hxz hyz hux huy huz
      have hsub : ({x, y, z} : Finset V) ⊆ G.neighborFinset u := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rw [G.mem_neighborFinset]
        rcases ht with rfl | rfl | rfl <;> assumption
      have hcard3 : ({x, y, z} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
      apply (Finset.eq_of_subset_of_card_le hsub (by rw [hCubic u, hcard3])).symm
    have hN_w1 : G.neighborFinset w₁ = {c₀ 1, c₀ 3, w₂} :=
      htriple_eq w₁ (c₀ 1) (c₀ 3) w₂
        (fun h => absurd (hc₀_inj h) (by decide)) (hc_ne_w2 1) (hc_ne_w2 3)
        hadj_w1_c1 hadj_w1_c3 hadj_w12
    have hadj_c0_w2 : G.Adj (c₀ 0) w₂ := by
      have h1 : 0 < (G.neighborFinset (c₀ 0) ∩ F).card := by
        rw [hC_out (c₀ 0) (hc₀_mem 0)]; decide
      rcases Finset.card_pos.mp h1 with ⟨z, hz⟩
      rcases Finset.mem_inter.mp hz with ⟨hzN, hzF⟩
      have hadj_z : G.Adj (c₀ 0) z := (G.mem_neighborFinset _ _).mp hzN
      rw [hF_pair] at hzF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
      rcases hzF with hzw1 | rfl
      · exfalso
        rw [hzw1] at hadj_z
        have hmem : c₀ 0 ∈ G.neighborFinset w₁ :=
          (G.mem_neighborFinset _ _).mpr hadj_z.symm
        rw [hN_w1] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact absurd (hc₀_inj h) (by decide)
        · exact absurd (hc₀_inj h) (by decide)
        · exact hc_ne_w2 0 h
      · exact hadj_z
    have hadj_c2_w2 : G.Adj (c₀ 2) w₂ := by
      have h1 : 0 < (G.neighborFinset (c₀ 2) ∩ F).card := by
        rw [hC_out (c₀ 2) (hc₀_mem 2)]; decide
      rcases Finset.card_pos.mp h1 with ⟨z, hz⟩
      rcases Finset.mem_inter.mp hz with ⟨hzN, hzF⟩
      have hadj_z : G.Adj (c₀ 2) z := (G.mem_neighborFinset _ _).mp hzN
      rw [hF_pair] at hzF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
      rcases hzF with hzw1 | rfl
      · exfalso
        rw [hzw1] at hadj_z
        have hmem : c₀ 2 ∈ G.neighborFinset w₁ :=
          (G.mem_neighborFinset _ _).mpr hadj_z.symm
        rw [hN_w1] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact absurd (hc₀_inj h) (by decide)
        · exact absurd (hc₀_inj h) (by decide)
        · exact hc_ne_w2 2 h
      · exact hadj_z
    have hN_c0 : G.neighborFinset (c₀ 0) = {c₀ 1, c₀ 3, w₂} :=
      htriple_eq (c₀ 0) (c₀ 1) (c₀ 3) w₂
        (fun h => absurd (hc₀_inj h) (by decide)) (hc_ne_w2 1) (hc_ne_w2 3)
        hc01 hc30.symm hadj_c0_w2
    have hN_c2 : G.neighborFinset (c₀ 2) = {c₀ 1, c₀ 3, w₂} :=
      htriple_eq (c₀ 2) (c₀ 1) (c₀ 3) w₂
        (fun h => absurd (hc₀_inj h) (by decide)) (hc_ne_w2 1) (hc_ne_w2 3)
        hc12.symm hc23 hadj_c2_w2
    have hN_w2 : G.neighborFinset w₂ = {c₀ 0, c₀ 2, w₁} :=
      htriple_eq w₂ (c₀ 0) (c₀ 2) w₁
        (fun h => absurd (hc₀_inj h) (by decide)) (hc_ne_w1 0) (hc_ne_w1 2)
        hadj_c0_w2.symm hadj_c2_w2.symm hadj_w12.symm
    have hN_c1 : G.neighborFinset (c₀ 1) = {c₀ 0, c₀ 2, w₁} :=
      htriple_eq (c₀ 1) (c₀ 0) (c₀ 2) w₁
        (fun h => absurd (hc₀_inj h) (by decide)) (hc_ne_w1 0) (hc_ne_w1 2)
        hc01.symm hc12 hadj_w1_c1.symm
    have hN_c3 : G.neighborFinset (c₀ 3) = {c₀ 0, c₀ 2, w₁} :=
      htriple_eq (c₀ 3) (c₀ 0) (c₀ 2) w₁
        (fun h => absurd (hc₀_inj h) (by decide)) (hc_ne_w1 0) (hc_ne_w1 2)
        hc30 hc23.symm hadj_w1_c3.symm
    let φ : Bool × Fin 3 → V := fun p =>
      match p.1, p.2.1 with
      | false, 0 => c₀ 0
      | false, 1 => c₀ 2
      | false, _ => w₁
      | true, 0 => c₀ 1
      | true, 1 => c₀ 3
      | true, _ => w₂
    have hφ_inj : Function.Injective φ := by
      rintro ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ hEq
      cases b₁ <;> cases b₂ <;> fin_cases r₁ <;> fin_cases r₂
      all_goals
        dsimp [φ] at hEq
        try rfl
        try exact absurd (hc₀_inj hEq) (by decide)
        try exact (hc_ne_w1 _ hEq).elim
        try exact (hc_ne_w1 _ hEq.symm).elim
        try exact (hc_ne_w2 _ hEq).elim
        try exact (hc_ne_w2 _ hEq.symm).elim
        try exact (hw12_ne hEq).elim
        try exact (hw12_ne hEq.symm).elim
    have hcardV6 : Fintype.card V = Fintype.card (Bool × Fin 3) := by
      have hunion : C.support ∪ F = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hcard_u := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj_CF, C.card_support, hClen4, hFcard2,
          Finset.card_univ] at hcard_u
      have h6 : Fintype.card (Bool × Fin 3) = 6 := by decide
      omega
    have hφ_bij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcardV6.symm⟩
    let e : Bool × Fin 3 ≃ V := Equiv.ofBijective φ hφ_bij
    have hN_left : ∀ r : Fin 3, G.neighborFinset (φ (false, r)) = {c₀ 1, c₀ 3, w₂} := by
      intro r; fin_cases r <;> dsimp [φ] <;> assumption
    have hN_right : ∀ r : Fin 3, G.neighborFinset (φ (true, r)) = {c₀ 0, c₀ 2, w₁} := by
      intro r; fin_cases r <;> dsimp [φ] <;> assumption
    have hmem_right_set : ∀ q : Bool × Fin 3, φ q ∈ ({c₀ 1, c₀ 3, w₂} : Finset V) ↔ q.1 = true := by
      rintro ⟨b, r⟩
      have heq : ({c₀ 1, c₀ 3, w₂} : Finset V) = {φ (true, 0), φ (true, 1), φ (true, 2)} := rfl
      rw [heq]
      simp only [Finset.mem_insert, Finset.mem_singleton, hφ_inj.eq_iff, Prod.mk.injEq]
      cases b <;> fin_cases r <;> decide
    have hmem_left_set : ∀ q : Bool × Fin 3, φ q ∈ ({c₀ 0, c₀ 2, w₁} : Finset V) ↔ q.1 = false := by
      rintro ⟨b, r⟩
      have heq : ({c₀ 0, c₀ 2, w₁} : Finset V) = {φ (false, 0), φ (false, 1), φ (false, 2)} := rfl
      rw [heq]
      simp only [Finset.mem_insert, Finset.mem_singleton, hφ_inj.eq_iff, Prod.mk.injEq]
      cases b <;> fin_cases r <;> decide
    let isoRev : graphK33 ≃g G := {
      toEquiv := e
      map_rel_iff' := by
        rintro ⟨b₁, r₁⟩ q
        change G.Adj (φ (b₁, r₁)) (φ q) ↔ graphK33.Adj (b₁, r₁) q
        rw [← G.mem_neighborFinset, graphK33_adj]
        cases b₁
        · rw [hN_left r₁, hmem_right_set q]
          dsimp; cases q.1 <;> decide
        · rw [hN_right r₁, hmem_left_set q]
          dsimp; cases q.1 <;> decide
    }
    exact Or.inr (Or.inl ⟨isoRev.symm⟩)

/-- Pairwise mutual exclusivity of the three branches in `cubicLinkGraph_trichotomy`. -/
theorem cubicLinkGraph_exclusive {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ¬ (Nonempty (G ≃g graphK4) ∧ Nonempty (G ≃g graphK33)) ∧
    ¬ (Nonempty (G ≃g graphK4) ∧ HasTwoDisjointCycles G) ∧
    ¬ (Nonempty (G ≃g graphK33) ∧ HasTwoDisjointCycles G) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨e₄⟩, ⟨e₃₃⟩⟩
    exact isEmpty_iso_graphK4_graphK33.false (e₄.symm.trans e₃₃)
  · rintro ⟨⟨e₄⟩, hTwo⟩
    exact not_hasTwoDisjointCycles_graphK4 (hTwo.mapIso e₄)
  · rintro ⟨⟨e₃₃⟩, hTwo⟩
    exact not_hasTwoDisjointCycles_graphK33 (hTwo.mapIso e₃₃)

end TruthMines.ZeemanCollapsibilityConjecture
