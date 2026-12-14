/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# The Erdős–Hajnal Conjecture: Core Definitions, Complement Duality, and Blockades

This module sets up the exact Mathlib-native model for the **Erdős–Hajnal Conjecture** (Erdős and
Hajnal, *Discrete Appl. Math.* **25**, 37–52, 1989; Erdős Problem #61):

* `InducedFree H G`: `IsEmpty (H ↪g G)`, i.e., `G` contains no induced subgraph isomorphic to `H`.
* `homogNum G`: `max G.cliqueNum G.indepNum`, the maximum order of a homogeneous set (clique or
  independent set) in `G`.
* `HasErdosHajnalProperty H`: existence of `c > 0` such that every `n`-vertex `H`-free simple graph
  `G` satisfies `(n : ℝ) ^ c ≤ (homogNum G : ℝ)`.
* `ErdosHajnalConjecture`: `∀ (k : ℕ) (H : SimpleGraph (Fin k)), HasErdosHajnalProperty H`.
* `hasErdosHajnalProperty_compl_iff`: exact complementation invariance
  `HasErdosHajnalProperty Hᶜ ↔ HasErdosHajnalProperty H`.
* `cycleGraph k`: the `k`-vertex cycle graph `C_k` (`k ≥ 3`), in particular the minimal open cycle
  `C_6 = cycleGraph 6`.
* Pure pairs, complete/anticomplete blockades, and `ε`-sparse / `(1 - ε)`-dense subgraphs for the
  iterative sparsification and polynomial Rödl framework.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Induced Subgraph Freeness and Homogeneous Sets -/

/-- `G` is `H`-free in the induced sense if there is no graph embedding `H ↪g G`. -/
def InducedFree {U V : Type*} (H : SimpleGraph U) (G : SimpleGraph V) : Prop :=
  IsEmpty (H ↪g G)

/-- Maximum size `max(ω(G), α(G))` of a clique or independent set in `G`. -/
noncomputable def homogNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  max G.cliqueNum G.indepNum

/-- Graph embedding of complements `(H ↪g G) → (Hᶜ ↪g Gᶜ)` for irreflexive injections. -/
def embeddingCompl {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (φ : H ↪g G) : Hᶜ ↪g Gᶜ where
  toEmbedding := φ.toEmbedding
  map_rel_iff' := by
    intro u v
    simp only [compl_adj]
    exact and_congr (not_congr (φ.toEmbedding.apply_eq_iff_eq (x := u) (y := v)))
      (not_congr φ.map_rel_iff)

theorem inducedFree_compl_iff {U V : Type*} (H : SimpleGraph U) (G : SimpleGraph V) :
    InducedFree Hᶜ Gᶜ ↔ InducedFree H G := by
  unfold InducedFree
  constructor
  · intro h
    refine ⟨fun φ => h.false (embeddingCompl φ)⟩
  · intro h
    refine ⟨fun ψ => ?_⟩
    have ψ' : Hᶜᶜ ↪g Gᶜᶜ := embeddingCompl ψ
    rw [compl_compl, compl_compl] at ψ'
    exact h.false ψ'

theorem cliqueNum_compl {V : Type*} (G : SimpleGraph V) :
    Gᶜ.cliqueNum = G.indepNum := by
  unfold SimpleGraph.cliqueNum SimpleGraph.indepNum
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, isNClique_compl]

theorem indepNum_compl {V : Type*} (G : SimpleGraph V) :
    Gᶜ.indepNum = G.cliqueNum := by
  have h := cliqueNum_compl Gᶜ
  rw [compl_compl] at h
  exact h.symm

@[simp]
theorem homogNum_compl {V : Type*} (G : SimpleGraph V) :
    homogNum Gᶜ = homogNum G := by
  rw [homogNum, cliqueNum_compl, indepNum_compl, max_comm, ← homogNum]

/-- Every non-empty finite graph (`n ≥ 1`) has `1 ≤ homogNum G`. -/
theorem one_le_homogNum {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    1 ≤ homogNum G := by
  have hv : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v⟩ := hv
  have h1 : 1 ≤ G.cliqueNum := by
    have hcl : G.IsNClique 1 ({v} : Finset (Fin n)) := by simp
    have hbdd : BddAbove {m : ℕ | ∃ s : Finset (Fin n), G.IsNClique m s} := by
      refine ⟨n, ?_⟩
      rintro m ⟨s, hs⟩
      calc
        m = s.card := hs.2.symm
        _ ≤ Fintype.card (Fin n) := Finset.card_le_univ s
        _ = n := Fintype.card_fin n
    exact le_csSup hbdd ⟨{v}, hcl⟩
  exact h1.trans (le_max_left _ _)

/-! ## The Erdős–Hajnal Property and Conjecture -/

/-- A finite graph `H` has the **Erdős–Hajnal property** if there exists `c > 0` such that every
`n`-vertex induced-`H`-free graph `G` contains a clique or independent set of size at least `n^c`. -/
def HasErdosHajnalProperty {U : Type*} (H : SimpleGraph U) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      InducedFree H G → (n : ℝ) ^ c ≤ (homogNum G : ℝ)

/-- **The Erdős–Hajnal Conjecture** (Erdős and Hajnal 1989; Erdős Problem #61):
Every finite simple graph `H` has the Erdős–Hajnal property. -/
def ErdosHajnalConjecture : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), HasErdosHajnalProperty H

/-- **Complementation Invariance of the Erdős–Hajnal Property**:
`Hᶜ` satisfies the Erdős–Hajnal conjecture if and only if `H` does (with the exact same exponent). -/
theorem hasErdosHajnalProperty_compl_iff {U : Type*} (H : SimpleGraph U) :
    HasErdosHajnalProperty Hᶜ ↔ HasErdosHajnalProperty H := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun n G hfree => ?_⟩
    have hfree' : InducedFree Hᶜ Gᶜ := (inducedFree_compl_iff H G).mpr hfree
    simpa [homogNum_compl] using h n Gᶜ hfree'
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun n G hfree => ?_⟩
    have hfree' : InducedFree H Gᶜ := by
      have hc2 : InducedFree Hᶜᶜ Gᶜ := (inducedFree_compl_iff Hᶜ G).mpr hfree
      rwa [compl_compl] at hc2
    simpa [homogNum_compl] using h n Gᶜ hfree'

theorem hasErdosHajnalProperty_of_iso {U₁ U₂ : Type*}
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} (e : H₁ ≃g H₂) :
    HasErdosHajnalProperty H₁ ↔ HasErdosHajnalProperty H₂ := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun n G hfree => h n G ⟨fun φ => hfree.false (φ.comp e.symm.toEmbedding)⟩⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun n G hfree => h n G ⟨fun φ => hfree.false (φ.comp e.toEmbedding)⟩⟩

/-! ## Cycle Graphs `C_k` (in particular `C_6`) -/

/-- The `k`-vertex cycle graph `C_k` on `Fin k` (for `k ≥ 3`, vertices `i ≠ j` are adjacent iff
`i + 1 ≡ j (mod k)` or `j + 1 ≡ i (mod k)`). -/
def cycleGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ ((i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-! ## Pure Pairs, Blockades, and Polynomial Rödl Dichotomy -/

/-- Two disjoint vertex subsets `A, B` of `G` are *complete* to each other if every `a ∈ A` is
adjacent to every `b ∈ B`. -/
def IsCompletePair {V : Type*} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

/-- Two disjoint vertex subsets `A, B` of `G` are *anticomplete* to each other if no `a ∈ A` is
adjacent to any `b ∈ B`. -/
def IsAnticompletePair {V : Type*} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

/-- A *pure pair* in `G` is a disjoint pair `(A, B)` that is either complete or anticomplete. -/
def IsPurePair {V : Type*} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  IsCompletePair G A B ∨ IsAnticompletePair G A B

theorem isCompletePair_compl_iff {V : Type*} (G : SimpleGraph V) (A B : Finset V) :
    IsCompletePair Gᶜ A B ↔ IsAnticompletePair G A B := by
  unfold IsCompletePair IsAnticompletePair
  refine and_congr_right fun hdisj => ?_
  refine forall₂_congr fun a ha => forall₂_congr fun b hb => ?_
  have hne : a ≠ b := fun hab => (Finset.disjoint_left.mp hdisj ha) (hab ▸ hb)
  simp [compl_adj, hne]

theorem isPurePair_compl_iff {V : Type*} (G : SimpleGraph V) (A B : Finset V) :
    IsPurePair Gᶜ A B ↔ IsPurePair G A B := by
  unfold IsPurePair
  rw [isCompletePair_compl_iff, ← isCompletePair_compl_iff Gᶜ, compl_compl, or_comm]

/-- A subset `S ⊆ V(G)` is *`ε`-restricted* (`ε`-sparse in `G` or `ε`-sparse in `Gᶜ`) if in either
`G[S]` or `Gᶜ[S]`, every vertex `u ∈ S` has degree less than `ε * |S|`. -/
def IsRestrictedSubgraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (S : Finset V) : Prop :=
  (∀ u ∈ S, ((S.filter (fun v => G.Adj u v)).card : ℝ) < ε * (S.card : ℝ)) ∨
  (∀ u ∈ S, ((S.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card : ℝ) < ε * (S.card : ℝ))

/-- A graph `H` satisfies the **polynomial Rödl property** if there exists `d > 0` such that for
every `ε ∈ (0, 1/2)` and every `n`-vertex induced-`H`-free graph `G`, there is a vertex subset
`S` with `|S| ≥ ε^d * n` that is `ε`-sparse in `G` or in `Gᶜ`. -/
def HasPolynomialRodlProperty {U : Type*} (H : SimpleGraph U) : Prop :=
  ∃ d : ℝ, 0 < d ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {ε : ℝ},
      0 < ε → ε < 1 / 2 → InducedFree H G →
      ∃ S : Finset (Fin n), ε ^ d * (n : ℝ) ≤ (S.card : ℝ) ∧ IsRestrictedSubgraph G ε S

end TruthMines.ErdosHajnal
