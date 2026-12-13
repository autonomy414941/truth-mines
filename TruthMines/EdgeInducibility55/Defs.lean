module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# `(κ, ℓ)`-Edge-Inducibility of Simple Graphs: Definitions

Formalizes the `(κ, ℓ)`-edge-inducibility problem introduced by Alon, Hefetz, Krivelevich,
and Tyomkyn (*Combin. Probab. Comput.* **29**(1), 2020) and studied systematically via flag
algebras by Bodnár and Pikhurko (*Electron. J. Combin.* **33**(2), #P2.39, 2026):

* `edgeInducibilityCount κ ℓ G`: the number `Λ_{κ, ℓ}(G)` of `κ`-element vertex subsets
  `S ⊆ Fin n` whose induced subgraph `G.induce (S : Set (Fin n))` has exactly `ℓ` edges.
* `edgeInducibilityDensity κ ℓ G`: the normalized density `Λ_{κ, ℓ}(G) / C(n, κ) ∈ [0, 1]`.
* `maxEdgeInducibilityDensity κ ℓ n`: the maximum `Λ_{κ, ℓ}(n) / C(n, κ)` over all simple
  graphs `G` on `Fin n`.
* `edgeInducibility κ ℓ` and `edgeInducibilityUpper κ ℓ`: the lower and upper asymptotic
  limits (`liminf` and `limsup` as `n → ∞`) of `maxEdgeInducibilityDensity κ ℓ n`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Topology

namespace TruthMines.EdgeInducibility55

/-- Number `Λ_{κ, ℓ}(G)` of `κ`-element subsets `S ⊆ Fin n` inducing a subgraph of `G`
with exactly `ℓ` edges. -/
noncomputable def edgeInducibilityCount (κ ℓ : ℕ) {n : ℕ}
    (G : SimpleGraph (Fin n)) : ℕ :=
  open Classical in
  ((Finset.powersetCard κ (Finset.univ : Finset (Fin n))).filter
    (fun (S : Finset (Fin n)) =>
      (G.induce (S : Set (Fin n))).edgeFinset.card = ℓ)).card

/-- Normalized `(κ, ℓ)`-edge-inducibility density `Λ_{κ, ℓ}(G) / C(n, κ)`. -/
noncomputable def edgeInducibilityDensity (κ ℓ : ℕ) {n : ℕ}
    (G : SimpleGraph (Fin n)) : ℝ :=
  (edgeInducibilityCount κ ℓ G : ℝ) / (Nat.choose n κ : ℝ)

theorem edgeInducibilityCount_le_choose (κ ℓ : ℕ) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    edgeInducibilityCount κ ℓ G ≤ Nat.choose n κ := by
  unfold edgeInducibilityCount
  open Classical in
  have hcard :
      ((Finset.powersetCard κ (Finset.univ : Finset (Fin n))).filter
        (fun (S : Finset (Fin n)) =>
          (G.induce (S : Set (Fin n))).edgeFinset.card = ℓ)).card ≤
      (Finset.powersetCard κ (Finset.univ : Finset (Fin n))).card :=
    Finset.card_filter_le _ _
  have hchoose :
      (Finset.powersetCard κ (Finset.univ : Finset (Fin n))).card = Nat.choose n κ := by
    simp [Finset.card_powersetCard, Fintype.card_fin]
  exact hcard.trans_eq hchoose

theorem edgeInducibilityDensity_nonneg (κ ℓ : ℕ) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    0 ≤ edgeInducibilityDensity κ ℓ G := by
  unfold edgeInducibilityDensity
  positivity

theorem edgeInducibilityDensity_le_one (κ ℓ : ℕ) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    edgeInducibilityDensity κ ℓ G ≤ 1 := by
  unfold edgeInducibilityDensity
  by_cases h0 : Nat.choose n κ = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Nat.choose n κ : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    rw [div_le_one hpos]
    exact_mod_cast edgeInducibilityCount_le_choose κ ℓ G

/-- Maximum `(κ, ℓ)`-edge-inducibility density `Λ_{κ, ℓ}(n) / C(n, κ)` over all simple
graphs on `Fin n`. -/
noncomputable def maxEdgeInducibilityDensity (κ ℓ n : ℕ) : ℝ :=
  sSup { d : ℝ | ∃ G : SimpleGraph (Fin n), d = edgeInducibilityDensity κ ℓ G }

theorem edgeInducibilityDensity_le_max (κ ℓ : ℕ) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    edgeInducibilityDensity κ ℓ G ≤ maxEdgeInducibilityDensity κ ℓ n := by
  unfold maxEdgeInducibilityDensity
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro d ⟨G', rfl⟩
    exact edgeInducibilityDensity_le_one κ ℓ G'
  · exact ⟨G, rfl⟩

theorem maxEdgeInducibilityDensity_le_of_forall (κ ℓ n : ℕ) (B : ℝ)
    (hB : ∀ G : SimpleGraph (Fin n), edgeInducibilityDensity κ ℓ G ≤ B) :
    maxEdgeInducibilityDensity κ ℓ n ≤ B := by
  unfold maxEdgeInducibilityDensity
  apply csSup_le
  · exact ⟨edgeInducibilityDensity κ ℓ (⊥ : SimpleGraph (Fin n)), ⊥, rfl⟩
  · rintro d ⟨G, rfl⟩
    exact hB G

theorem maxEdgeInducibilityDensity_nonneg (κ ℓ n : ℕ) :
    0 ≤ maxEdgeInducibilityDensity κ ℓ n :=
  (edgeInducibilityDensity_nonneg κ ℓ (⊥ : SimpleGraph (Fin n))).trans
    (edgeInducibilityDensity_le_max κ ℓ ⊥)

theorem maxEdgeInducibilityDensity_le_one (κ ℓ n : ℕ) :
    maxEdgeInducibilityDensity κ ℓ n ≤ 1 :=
  maxEdgeInducibilityDensity_le_of_forall κ ℓ n 1 (edgeInducibilityDensity_le_one κ ℓ)

/-- Lower asymptotic `(κ, ℓ)`-edge-inducibility `liminf_{n → ∞} Λ_{κ, ℓ}(n) / C(n, κ)`. -/
noncomputable def edgeInducibility (κ ℓ : ℕ) : ℝ :=
  Filter.liminf (maxEdgeInducibilityDensity κ ℓ) Filter.atTop

/-- Upper asymptotic `(κ, ℓ)`-edge-inducibility `limsup_{n → ∞} Λ_{κ, ℓ}(n) / C(n, κ)`. -/
noncomputable def edgeInducibilityUpper (κ ℓ : ℕ) : ℝ :=
  Filter.limsup (maxEdgeInducibilityDensity κ ℓ) Filter.atTop

theorem edgeInducibility_eq_of_tendsto (κ ℓ : ℕ) (L : ℝ)
    (h : Filter.Tendsto (maxEdgeInducibilityDensity κ ℓ) Filter.atTop (𝓝 L)) :
    edgeInducibility κ ℓ = L :=
  h.liminf_eq

theorem edgeInducibilityUpper_eq_of_tendsto (κ ℓ : ℕ) (L : ℝ)
    (h : Filter.Tendsto (maxEdgeInducibilityDensity κ ℓ) Filter.atTop (𝓝 L)) :
    edgeInducibilityUpper κ ℓ = L :=
  h.limsup_eq

/-- Helper to construct a `SimpleGraph (Fin n)` from a symmetric irreflexive Boolean relation. -/
def mkBoolGraph {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) :
    SimpleGraph (Fin n) where
  Adj u v := adj u v = true
  symm := ⟨fun u v h => by rw [hsym v u]; exact h⟩
  loopless := ⟨fun u h => by rw [hirr u] at h; exact Bool.false_ne_true h⟩

end TruthMines.EdgeInducibility55
