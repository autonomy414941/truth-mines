import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.Defs

/-!
# Closed trails, cyclic edge connectivity and transitions around a cycle
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- `G` contains a closed distinct-edge trail of length `m ≥ 1` (`m = 1` captures self-loops,
`m = 2` captures parallel edge pairs, and `m ≥ 3` captures `m`-cycles and closed trails). -/
def HasClosedTrailOfLength {V E : Type} (G : OrientedGraph V E) (m : ℕ) : Prop :=
  ∃ (_ : NeZero m) (v : ZMod m → V) (cEdge : ZMod m → E),
    Function.Injective cEdge ∧
    ∀ j : ZMod m,
      (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
      (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j)

/-- The induced subgraph `G[S]` on `S ⊆ V` contains a cycle (a closed distinct-edge trail of length
`m ≥ 1` whose vertices all belong to `S`). -/
def ContainsCycleIn {V E : Type} (G : OrientedGraph V E) (S : Finset V) : Prop :=
  ∃ (m : ℕ) (_ : NeZero m) (v : ZMod m → V) (cEdge : ZMod m → E),
    1 ≤ m ∧
    (∀ j : ZMod m, v j ∈ S) ∧
    Function.Injective cEdge ∧
    ∀ j : ZMod m,
      (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
      (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j)

/-- `G` is **cyclically `k`-edge-connected**: every cycle-separating cut `(S, V \ S)` (where both
`G[S]` and `G[V \ S]` contain cycles) satisfies `k ≤ (cutEdges G S).card`. -/
def IsCyclicallyKEdgeConnected {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : OrientedGraph V E) (k : ℕ) : Prop :=
  ∀ S : Finset V,
    ContainsCycleIn G S → ContainsCycleIn G (Finset.univ \ S) →
    k ≤ (cutEdges G S).card

/-! ### Transitions on a cyclically ordered set -/

def b2n (x : Bool) : ℕ := if x then 1 else 0

lemma b2n_le_one (x : Bool) : b2n x ≤ 1 := by
  cases x <;> decide

lemma two_le_transitions_of_nonconst {L : ℕ} (hL : 2 ≤ L) [NeZero L]
    (P : ZMod L → Bool) {a b : ZMod L} (hab : P a ≠ P b) :
    2 ≤ ((Finset.univ : Finset (ZMod L)).filter (fun r => P r ≠ P (r + 1))).card := by
  let Trans : Finset (ZMod L) := Finset.univ.filter (fun r => P r ≠ P (r + 1))
  change 2 ≤ Trans.card
  have hconst_walk : ∀ (r₀ : ZMod L) (k : ℕ),
      (∀ s < k, r₀ + (s : ZMod L) ∉ Trans) → P (r₀ + (k : ZMod L)) = P r₀ := by
    intro r₀ k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hno
      have hk_prev := ih (fun s hs => hno s (Nat.lt_succ_of_lt hs))
      have hk_not : r₀ + (k : ZMod L) ∉ Trans := hno k (Nat.lt_succ_self k)
      have hstep_eq : P (r₀ + (k : ZMod L)) = P (r₀ + (k : ZMod L) + 1) := by
        by_contra hne
        exact hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have hcast : r₀ + ((k + 1 : ℕ) : ZMod L) = r₀ + (k : ZMod L) + 1 := by
        push_cast; ring
      rw [hcast, ← hstep_eq, hk_prev]
  by_contra hlt2
  have h01 : Trans.card = 0 ∨ Trans.card = 1 := by omega
  rcases h01 with h0 | h1
  · have hemp : Trans = ∅ := Finset.card_eq_zero.mp h0
    have hall : ∀ x : ZMod L, P x = P 0 := by
      intro x
      have hx := hconst_walk 0 x.val (fun s _ => by simp [hemp])
      simpa [ZMod.natCast_zmod_val] using hx
    exact hab ((hall a).trans (hall b).symm)
  · rcases Finset.card_eq_one.mp h1 with ⟨r₁, hr₁⟩
    have hr₁_mem : r₁ ∈ Trans := hr₁ ▸ Finset.mem_singleton_self r₁
    have hr₁_ne : P r₁ ≠ P (r₁ + 1) := (Finset.mem_filter.mp hr₁_mem).2
    have hno_hit : ∀ s < L - 1, (r₁ + 1) + (s : ZMod L) ∉ Trans := by
      intro s hs hmem
      rw [hr₁, Finset.mem_singleton] at hmem
      have hzero : ((s + 1 : ℕ) : ZMod L) = 0 := by
        calc
          ((s + 1 : ℕ) : ZMod L) = (r₁ + 1 + (s : ZMod L)) - r₁ := by push_cast; ring
          _ = r₁ - r₁ := by rw [hmem]
          _ = 0 := sub_self r₁
      have hv := congrArg ZMod.val hzero
      have hlt_L : s + 1 < L := by omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_L, ZMod.val_zero] at hv
      omega
    have hwalk := hconst_walk (r₁ + 1) (L - 1) hno_hit
    have hend : r₁ + 1 + ((L - 1 : ℕ) : ZMod L) = r₁ := by
      have hsumL : (1 : ZMod L) + ((L - 1 : ℕ) : ZMod L) = ((L : ℕ) : ZMod L) := by
        have hnat : 1 + (L - 1) = L := by omega
        calc
          (1 : ZMod L) + ((L - 1 : ℕ) : ZMod L) = ((1 + (L - 1) : ℕ) : ZMod L) := by push_cast; rfl
          _ = ((L : ℕ) : ZMod L) := by rw [hnat]
      calc
        r₁ + 1 + ((L - 1 : ℕ) : ZMod L) = r₁ + ((1 : ZMod L) + ((L - 1 : ℕ) : ZMod L)) := by ring
        _ = r₁ + ((L : ℕ) : ZMod L) := by rw [hsumL]
        _ = r₁ := by simp
    rw [hend] at hwalk
    exact hr₁_ne hwalk

end TruthMines.TutteFiveFlowConjecture
