module

public import TruthMines.Core.Automata.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# Definitions and Claims for Superlinear Reset Thresholds of Small-Rank Automata

Defines `modular` and `padded` binary synchronizing automata on `Fin n` over
`TruthMines.Core.Automata.Automaton`, and declares the four headline claims establishing exact
reset thresholds and unconditional `Ω(n^{4/3})` lower bounds in Volkov's small-rank class A7
(`arXiv:2508.15655`).
-/

@[expose] public section

namespace TruthMines.Results.SmallRankReset

open Finset TruthMines.Core.Automata

/-- Binary circular automaton on `Fin n` with `false` acting as `x ↦ x mod r` (rank `r`)
and `true` acting as `x ↦ (x + 1) mod n`. -/
def modular (n r : ℕ) (hr : 0 < r) (hrn : r < n) : Automaton (Fin n) Bool where
  step x b :=
    if b then
      ⟨(x.val + 1) % n, Nat.mod_lt _ (Nat.lt_trans hr hrn)⟩
    else
      ⟨x.val % r, Nat.lt_trans (Nat.mod_lt _ hr) hrn⟩

/-- Extension of `modular m r` to `Fin n` (`m ≤ n`) mapping states `≥ m` to `0` under both letters. -/
def padded (n r m : ℕ) (hr : 0 < r) (hrm : r < m) (hmn : m ≤ n) : Automaton (Fin n) Bool where
  step x b :=
    if x.val < m then
      if b then
        ⟨(x.val + 1) % m, lt_of_lt_of_le (Nat.mod_lt _ (Nat.lt_trans hr hrm)) hmn⟩
      else
        ⟨x.val % r, lt_of_lt_of_le (Nat.lt_trans (Nat.mod_lt _ hr) hrm) hmn⟩
    else
      ⟨0, lt_of_lt_of_le (Nat.lt_trans hr hrm) hmn⟩

/-! ## Claims -/

/-- Exact reset threshold `(r - 1) * n + n % r` for `modular n r` whenever `2 ≤ r < n`
and `Nat.Coprime n r`. -/
def Claim.modular_resetThreshold : Prop :=
  ∀ {n r : ℕ} (hr : 2 ≤ r) (hrn : r < n),
    Nat.Coprime n r →
    let A := modular n r (by omega) hrn
    A.IsStronglyConnected ∧
    A.IsSynchronizing ∧
    (A.image Finset.univ [false]).card = r ∧
    A.resetThreshold = (r - 1) * n + n % r

/-- Exact reset threshold `(r - 1) * m + m % r` for `padded n r m` whenever `2 ≤ r < m ≤ n`
and `Nat.Coprime m r`. -/
def Claim.padded_resetThreshold : Prop :=
  ∀ {n r m : ℕ} (hr : 2 ≤ r) (hrm : r < m) (hmn : m ≤ n),
    Nat.Coprime m r →
    let A := padded n r m (by omega) hrm hmn
    A.IsSynchronizing ∧
    (A.image Finset.univ [false]).card = r ∧
    A.resetThreshold = (r - 1) * m + m % r

/-- Infinite strongly connected binary family in Volkov's small-rank class A7
(`|Q · a|^3 + 6 ≤ 6 |Q|`) achieving exact reset threshold `(r - 1) * n + 1` and
`3 * n^4 ≤ 4 * rt^3` for all `r ≥ 2`. -/
def Claim.small_rank_strongly_connected_family : Prop :=
  ∀ (r : ℕ), 2 ≤ r →
    let n := ((r ^ 2 + 5) / 6) * r + 1
    ∃ A : Automaton (Fin n) Bool,
      A.IsStronglyConnected ∧
      A.IsSynchronizing ∧
      (A.image Finset.univ [false]).card = r ∧
      (A.image Finset.univ [false]).card ^ 3 + 6 ≤ 6 * Fintype.card (Fin n) ∧
      6 * Fintype.card (Fin n) ≤ r ^ 3 + 5 * r + 6 ∧
      A.resetThreshold = (r - 1) * n + 1 ∧
      3 * n ^ 4 ≤ 4 * A.resetThreshold ^ 3

/-- For every state count `n ≥ 3`, there exists a complete binary synchronizing automaton on
`Fin n` with a letter satisfying Volkov's small-rank condition `|Q · a|^3 + 6 ≤ 6 |Q|` (Entry A7)
whose reset threshold satisfies `n^4 ≤ 4 * rt^3`. -/
def Claim.small_rank_all_orders_lower_bound : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∃ A : Automaton (Fin n) Bool,
      A.IsSynchronizing ∧
      (∃ a : Bool, (A.image Finset.univ [a]).card ^ 3 + 6 ≤ 6 * Fintype.card (Fin n)) ∧
      n ^ 4 ≤ 4 * A.resetThreshold ^ 3

end TruthMines.Results.SmallRankReset
