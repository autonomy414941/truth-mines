module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Six-Vertex Graph Inducibility: Definitions

Standard definitions of induced subgraph count, induced density, maximum `n`-vertex induced
density, and the inducibility constant `λ_H = liminf_{n → ∞} max_{|V(G)| = n} p_ind(H, G)`
for finite simple graphs `H` on `Fin k` (following Pippenger–Golumbic 1975 and
Bodnár–Gao–León–Liu–Pikhurko–Sun, `arXiv:2606.00290v4`, 2026).

Also defines the concrete 6-vertex open graph `graph33` (`F_{33}`) from
`arXiv:2606.00290v4` (Table 3 / `guess_rows.tex`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.SixVertexInducibility

/-- Number of `k`-element vertex subsets `S ⊆ Fin n` inducing a subgraph isomorphic to `H`. -/
noncomputable def inducedCount {k n : ℕ} (H : SimpleGraph (Fin k))
    (G : SimpleGraph (Fin n)) : ℕ :=
  open Classical in
  ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
    (fun (S : Finset (Fin n)) => Nonempty (H ≃g G.induce (S : Set (Fin n))))).card

/-- Induced density `p_ind(H, G) = inducedCount H G / C(n, k)` as a real number. -/
noncomputable def inducedDensity {k n : ℕ} (H : SimpleGraph (Fin k))
    (G : SimpleGraph (Fin n)) : ℝ :=
  (inducedCount H G : ℝ) / (Nat.choose n k : ℝ)

theorem inducedDensity_nonneg {k n : ℕ} (H : SimpleGraph (Fin k))
    (G : SimpleGraph (Fin n)) : 0 ≤ inducedDensity H G := by
  unfold inducedDensity
  positivity

theorem inducedDensity_le_one {k n : ℕ} (H : SimpleGraph (Fin k))
    (G : SimpleGraph (Fin n)) : inducedDensity H G ≤ 1 := by
  unfold inducedDensity inducedCount
  by_cases h0 : Nat.choose n k = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [div_le_one hpos]
    open Classical in
    have hcard : ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
        (fun (S : Finset (Fin n)) => Nonempty (H ≃g G.induce (S : Set (Fin n))))).card ≤
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card :=
      Finset.card_filter_le _ _
    have hchoose : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card =
        Nat.choose n k := by
      simp [Finset.card_powersetCard, Fintype.card_fin]
    exact_mod_cast hcard.trans_eq hchoose

/-- Maximum induced density of `H` over all `n`-vertex simple graphs on `Fin n`. -/
noncomputable def maxInducedDensity {k : ℕ} (H : SimpleGraph (Fin k)) (n : ℕ) : ℝ :=
  sSup { d : ℝ | ∃ G : SimpleGraph (Fin n), d = inducedDensity H G }

theorem inducedDensity_le_maxInducedDensity {k n : ℕ} (H : SimpleGraph (Fin k))
    (G : SimpleGraph (Fin n)) : inducedDensity H G ≤ maxInducedDensity H n := by
  unfold maxInducedDensity
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro d ⟨G', rfl⟩
    exact inducedDensity_le_one H G'
  · exact ⟨G, rfl⟩

theorem maxInducedDensity_nonneg {k : ℕ} (H : SimpleGraph (Fin k)) (n : ℕ) :
    0 ≤ maxInducedDensity H n :=
  (inducedDensity_nonneg H (⊥ : SimpleGraph (Fin n))).trans
    (inducedDensity_le_maxInducedDensity H ⊥)

theorem maxInducedDensity_le_one {k : ℕ} (H : SimpleGraph (Fin k)) (n : ℕ) :
    maxInducedDensity H n ≤ 1 := by
  unfold maxInducedDensity
  apply csSup_le
  · exact ⟨inducedDensity H ⊥, ⊥, rfl⟩
  · rintro d ⟨G, rfl⟩
    exact inducedDensity_le_one H G

/-- Inducibility constant `λ_H = liminf_{n → ∞} max_{|V(G)| = n} p_ind(H, G)`. -/
noncomputable def inducibility {k : ℕ} (H : SimpleGraph (Fin k)) : ℝ :=
  Filter.liminf (fun n => maxInducedDensity H n) Filter.atTop

/-- Upper inducibility `limsup_{n → ∞} max_{|V(G)| = n} p_ind(H, G)`. -/
noncomputable def inducibilityUpper {k : ℕ} (H : SimpleGraph (Fin k)) : ℝ :=
  Filter.limsup (fun n => maxInducedDensity H n) Filter.atTop

theorem inducibility_le_inducibilityUpper {k : ℕ} (H : SimpleGraph (Fin k)) :
    inducibility H ≤ inducibilityUpper H := by
  unfold inducibility inducibilityUpper
  apply Filter.liminf_le_limsup
  · exact ⟨1, Filter.eventually_atTop.mpr ⟨0, fun n _ => maxInducedDensity_le_one H n⟩⟩
  · exact ⟨0, Filter.eventually_atTop.mpr ⟨0, fun n _ => maxInducedDensity_nonneg H n⟩⟩

theorem le_inducibility_of_eventually {k : ℕ} (H : SimpleGraph (Fin k)) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ G : SimpleGraph (Fin n), c - ε ≤ inducedDensity H G) :
    c ≤ inducibility H := by
  unfold inducibility
  by_contra hlt
  push Not at hlt
  let ε := (c - Filter.liminf (fun n => maxInducedDensity H n) Filter.atTop) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N, hN⟩ := h ε hε
  have hle : c - ε ≤ Filter.liminf (fun n => maxInducedDensity H n) Filter.atTop := by
    apply Filter.le_liminf_of_le
    · refine Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨1, Filter.eventually_atTop.mpr ⟨0, fun n _ => maxInducedDensity_le_one H n⟩⟩
    · rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨G, hG⟩ := hN n hn
      exact hG.trans (inducedDensity_le_maxInducedDensity H G)
  dsimp [ε] at hle
  linarith

/-- Helper to build a `SimpleGraph (Fin n)` from a symmetric irreflexive boolean adjacency
function. -/
def mkGraph {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) :
    SimpleGraph (Fin n) where
  Adj u v := adj u v = true
  symm := ⟨fun u v h => by rw [hsym v u]; exact h⟩
  loopless := ⟨fun u h => by rw [hirr u] at h; exact Bool.false_ne_true h⟩

/-- Graph 33 from Bodnár–Gao–Leon–Pikhurko–Sun (`arXiv:2606.00290v4`, `guess_rows.tex`):
edges `{0/1, 0/2, 0/4, 0/5, 1/2, 1/5}` on `Fin 6` (vertex `3` isolated). -/
def graph33Adj (u v : Fin 6) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 1 || b == 2 || b == 4 || b == 5)) ||
  (a == 1 && (b == 2 || b == 5))

def graph33 : SimpleGraph (Fin 6) :=
  mkGraph graph33Adj
    (by decide)
    (by decide)

end TruthMines.SixVertexInducibility
