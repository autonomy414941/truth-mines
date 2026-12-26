module

public import TruthMines.Results.ParityPolicy.Statement.Algorithm

/-!
# Deterministic Parity Decision Tree Policy — Statements

Formal statements of `build_work` and `deterministic_policy`.
-/

@[expose] public section

namespace TruthMines.Results.ParityPolicy.Claim

open TruthMines.AlternatingRank TruthMines.ParityPolicy

/-- Whenever the search is used, it runs through at most `n` degree levels on tables of total
width at most `4n` times the support size, and `Tables.Covered` holds on all continuations. -/
def build_work : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : ANF ι) (k : ℕ) (h : maxDegree A ≤ k+2)
    (_hn : 2^k < Fintype.card ι),
    let T := encode A (k+2) h
    build A k h = T.policy (k+1) ∧ k+1 ≤ Fintype.card ι ∧
      Tables.width A (Fin (k+2)) ≤ A.card * (4 * Fintype.card ι) ∧ T.Covered (k+1)

/-- Every branch computes the input exactly, with the paired alternating-rank depth bound. -/
def deterministic_policy : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : ANF ι) (k : ℕ) (h : maxDegree A ≤ k+2),
    (∀ x, (build A k h).run x = anf A x) ∧
    3^(k/2) * (build A k h).depth ≤ 3^(k/2) +
      2 * 32^(k/2) * 4^(k%2) * Nat.clog 2 (xorTable (anf A)).rank

end TruthMines.Results.ParityPolicy.Claim
