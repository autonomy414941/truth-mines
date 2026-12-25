module

public import TruthMines.Results.AlternatingSperner.Triples
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.AlternatingSperner

/-- A full ordered family on the path from 1 to 2r. Every word
must touch an endpoint so the apex can be placed first. -/
structure Skeleton (r d : ℕ) where
  I : Type
  [finite : Fintype I]
  [linear : LinearOrder I]
  count : Fintype.card I = 2 ^ d
  word : I → Fin d → ℕ
  bounds : ∀ i j, 1 ≤ word i j ∧ word i j ≤ 2 * r
  boundary : ∀ i, ∃ j, word i j = 1 ∨ word i j = 2 * r
  ordered : ∀ i i', i < i' → ∃ j, Arc (word i j) (word i' j)

attribute [instance] Skeleton.finite Skeleton.linear

def initial : Skeleton 2 2 where
  I := Fin 4
  count := by decide
  word := ![![3, 1], ![4, 3], ![1, 2], ![2, 4]]
  bounds := by decide +kernel
  boundary := by decide +kernel
  ordered := by decide +kernel

variable {r d : ℕ}

/-- Choose the four copies independently at every position. Order
words by the original index first, then lexicographically by the choices. -/
def expand (hr : 2 ≤ r) (S : Skeleton r d) : Skeleton (r + 1) (d * 3) where
  I := S.I ×ₗ Lex (Fin d → Fin 4)
  count := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_lex, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, S.count, ← mul_pow, Nat.mul_comm d, pow_mul]
    rfl
  word i j :=
    let t := finProdFinEquiv.symm j
    triple (S.word (ofLex i).1 t.1) ((ofLex i).2 t.1) t.2
  bounds i j := triple_bounds hr (S.bounds _ _).1 (S.bounds _ _).2 _ _
  boundary i := by
    obtain ⟨j, hj⟩ := S.boundary (ofLex i).1
    obtain ⟨k, hk⟩ := triple_exposed hr hj ((ofLex i).2 j)
    exact ⟨finProdFinEquiv (j, k), by simpa using hk⟩
  ordered i i' h := by
    rcases Prod.Lex.lt_iff.mp h with h | ⟨he, h⟩
    · obtain ⟨j, hj⟩ := S.ordered _ _ h
      obtain ⟨k, hk⟩ := triple_cross (S.bounds _ j).1 hj ((ofLex i).2 j) ((ofLex i').2 j)
      exact ⟨finProdFinEquiv (j, k), by simpa using hk⟩
    · obtain ⟨j, _, hj⟩ := h
      obtain ⟨k, hk⟩ := triple_order (S.bounds (ofLex i').1 j).1 hj
      exact ⟨finProdFinEquiv (j, k), by simpa [he] using hk⟩

theorem skeleton (s : ℕ) : Nonempty (Skeleton (s + 2) (2 * 3 ^ s)) := by
  induction s with
  | zero => simpa using (show Nonempty (Skeleton 2 2) from ⟨initial⟩)
  | succ s ih =>
    rw [pow_succ, ← mul_assoc]
    exact ⟨expand (by omega) ih.some⟩

end TruthMines.Results.AlternatingSperner
