import TruthMines.ParityPolicy.Policy
import TruthMines.ParityPolicy.Nonlinear

/-!
The deterministic on-demand policy for an explicit input of degree at
most k+2. No rank or sparsity promise is supplied to the algorithm.
-/

open Module TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- At high degree, use the affine shortcut or ask every bit. Only
construct local truth tables in the range where they are small. -/
def build (A : ANF ι) (k : ℕ) (h : maxDegree A ≤ k+2) : AlternatingRank.Tree ι :=
  if Fintype.card ι ≤ 2^k then
    if maxDegree A ≤ 1 then finish (anf A) else allBits (anf A)
  else
    (encode A (k+2) h).policy (k+1)

private theorem charge_lower {b : ℕ} (hb : 1 ≤ b) (k : ℕ) : 2^k ≤ charge b k := by
  rw [charge,Nat.le_div_iff_mul_le (by positivity),mul_comm]
  apply Nat.mul_le_mul
  · exact (Nat.pow_le_pow_left (by decide : 3 ≤ 8) _).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  · exact Nat.le_mul_of_pos_right _ hb

/-- Whenever the search is used, it runs through at most n degree
levels on tables of total width at most 4n times the support size.
Covered supplies the iteration counts, frontier sizes, test budgets
and polynomial degree bounds on all continuations. -/
theorem build_work (A : ANF ι) (k : ℕ) (h : maxDegree A ≤ k+2)
    (hn : 2^k < Fintype.card ι) :
    let T := encode A (k+2) h
    build A k h = T.policy (k+1) ∧ k+1 ≤ Fintype.card ι ∧
      Tables.width A (Fin (k+2)) ≤ A.card * (4 * Fintype.card ι) ∧ T.Covered (k+1) := by
  have hc : k < 2^k := Nat.lt_two_pow_self
  have he := Tables.policy_spec (encode A (k+2) h) (k+1)
    (Nat.clog 2 (xorTable (anf A)).rank)
    (by rw [encode_value]; exact anf_degree A _ h)
    (by rw [encode_value]; exact Nat.le_pow_clog (by decide) _)
  refine ⟨by rw [build,ite_eq_right hn.not_ge],by omega,?_,he.1⟩
  rw [Tables.width,Fintype.card_fin,Fintype.card_coe,pow_add,mul_comm (2^k)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hn.le)

/-- Every branch computes the input exactly, with the paired
alternating-rank depth bound. -/
theorem deterministic_policy (A : ANF ι) (k : ℕ) (h : maxDegree A ≤ k+2) :
    (∀ x, (build A k h).run x = anf A x) ∧
    3^(k/2) * (build A k h).depth ≤ 3^(k/2) +
      2 * 32^(k/2) * 4^(k%2) * Nat.clog 2 (xorTable (anf A)).rank := by
  let b := Nat.clog 2 (xorTable (anf A)).rank
  have hb : (xorTable (anf A)).rank ≤ 2^b := Nat.le_pow_clog (by decide) _
  suffices hh : (build A k h).depth ≤ 1 + 2 * charge b k ∧
      ∀ x, (build A k h).run x = anf A x by
    refine ⟨hh.2,?_⟩
    have hu := hh.1
    rw [charge_eq] at hu
    have ht := Nat.mul_le_mul_left (3^(k/2)) hu
    have hd := Nat.div_mul_le_self (32^(k/2) * 4^(k%2) * b) (3^(k/2))
    unfold b at *
    nlinarith only [ht,hd]
  unfold build
  split
  next hn =>
    split
    next ha =>
      obtain ⟨hd,hx⟩ := finish_spec _ (anf_degree A 1 ha)
      exact ⟨hd.trans (Nat.le_add_right _ _),hx⟩
    next ha =>
      obtain ⟨hd,hx⟩ := allBits_spec (anf A)
      have hr := (nonlinear_rank (lt_of_not_ge ha)).trans hb
      have hp : 1 ≤ b := by
        by_contra! hlt
        rw [show b = 0 by omega,pow_zero] at hr
        omega
      have hc := charge_lower hp k
      exact ⟨by omega,hx⟩
  · obtain ⟨_,hd,hx⟩ := Tables.policy_spec (encode A (k+2) h) (k+1) b
      (by rw [encode_value]; exact anf_degree A _ h) (by rwa [encode_value])
    rw [encode_value] at hx
    exact ⟨hd.trans (cost_bound _ _),hx⟩

end

end TruthMines.ParityPolicy
