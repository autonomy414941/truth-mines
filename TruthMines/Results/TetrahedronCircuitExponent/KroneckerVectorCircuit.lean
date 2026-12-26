module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Accumulation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# The existing Kronecker vector circuit

The application's Yates circuit and its original gate-count and formal-value proofs.
These declarations depend only on the shared division-free circuit and finite sums,
not on the surrounding tensor-exponent or matrix-rank comparison theorems.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.TetrahedronCircuitExponent

open TruthMines.Core.Complexity.DivisionFree
open scoped BigOperators Classical

/-- Inductive Yates `MultiCircuit` computing all `|Ω|^M` Kronecker inner-product linear forms
`u ↦ ∑ d : Fin M → Fin n, C (∏ l : Fin M, W (u l) (d l)) * X d` simultaneously. -/
noncomputable def kroneckerVecCircuit {K Ω : Type*} [CommRing K] [Fintype Ω] {n : ℕ}
    (W : Ω → Fin n → K) : (M : ℕ) → MultiCircuit K (Fin M → Fin n) (Fin M → Ω)
  | 0 => MultiCircuit.ofLeaves (fun _ => .inl (fun x => Fin.elim0 x))
  | M + 1 =>
      let prev := kroneckerVecCircuit W M
      let stage1 : MultiCircuit K (Fin (M + 1) → Fin n) (Fin n × (Fin M → Ω)) :=
        MultiCircuit.piConst fun d₀ : Fin n =>
          (MultiCircuit.ofLeaves (fun d' : Fin M → Fin n =>
            (Sum.inl (Fin.cons d₀ d') : (Fin (M + 1) → Fin n) ⊕ K))).splice prev
      let stage2 : MultiCircuit K (Fin n × (Fin M → Ω)) (Fin (M + 1) → Ω) :=
        (MultiCircuit.piConst fun u : Fin (M + 1) → Ω =>
          (linearVarsCircuit n (fun d₀ => W (u 0) d₀)
            (fun d₀ => (d₀, fun l => u l.succ))).toMulti).reindexOut (fun u => (u, ()))
      stage1.splice stage2

lemma size_kroneckerVecCircuit_le {K Ω : Type*} [CommRing K] [Fintype Ω] {n : ℕ}
    (hnΩ : n ≤ Fintype.card Ω) (W : Ω → Fin n → K) :
    ∀ M : ℕ, (kroneckerVecCircuit W M).size ≤ 2 * M * (Fintype.card Ω) ^ M * n
  | 0 => by simp [kroneckerVecCircuit]
  | M + 1 => by
      dsimp only [kroneckerVecCircuit]
      rw [MultiCircuit.size_splice, MultiCircuit.size_piConst, MultiCircuit.size_reindexOut,
        MultiCircuit.size_piConst]
      simp only [MultiCircuit.size_splice, MultiCircuit.size_ofLeaves, zero_add,
        ArithmeticCircuit.size_toMulti, size_linearVarsCircuit, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Fintype.card_pi, Finset.prod_const, smul_eq_mul]
      have ih := size_kroneckerVecCircuit_le hnΩ W M
      have h1 : n * (kroneckerVecCircuit W M).size ≤ n * (2 * M * (Fintype.card Ω) ^ M * n) :=
        Nat.mul_le_mul_left n ih
      have h2 : n * (2 * M * (Fintype.card Ω) ^ M * n) ≤
          2 * M * (Fintype.card Ω) ^ (M + 1) * n := by
        calc
          n * (2 * M * (Fintype.card Ω) ^ M * n)
              = 2 * M * (Fintype.card Ω) ^ M * n * n := by ring
          _ ≤ 2 * M * (Fintype.card Ω) ^ M * n * Fintype.card Ω :=
                Nat.mul_le_mul_left _ hnΩ
          _ = 2 * M * (Fintype.card Ω) ^ (M + 1) * n := by rw [pow_succ]; ring
      calc
        n * (kroneckerVecCircuit W M).size + (Fintype.card Ω) ^ (M + 1) * (2 * n)
            ≤ 2 * M * (Fintype.card Ω) ^ (M + 1) * n + 2 * (Fintype.card Ω) ^ (M + 1) * n := by
              have hEq : (Fintype.card Ω) ^ (M + 1) * (2 * n) =
                  2 * (Fintype.card Ω) ^ (M + 1) * n := by ring
              rw [hEq]
              exact Nat.add_le_add_right (h1.trans h2) _
        _ = 2 * (M + 1) * (Fintype.card Ω) ^ (M + 1) * n := by ring

lemma eval_kroneckerVecCircuit {K Ω : Type*} [CommRing K] [Fintype Ω] {n : ℕ}
    (W : Ω → Fin n → K) :
    ∀ (M : ℕ) (u : Fin M → Ω),
      (kroneckerVecCircuit W M).eval u =
        ∑ d : (Fin M → Fin n), MvPolynomial.C (∏ l : Fin M, W (u l) (d l)) * MvPolynomial.X d
  | 0, u => by
      dsimp only [kroneckerVecCircuit]
      rw [MultiCircuit.eval_ofLeaves, Sum.elim_inl]
      have huniq : (Finset.univ : Finset (Fin 0 → Fin n)) = {fun x => Fin.elim0 x} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext x
        exact Fin.elim0 x
      rw [huniq, Finset.sum_singleton]
      simp
  | M + 1, u => by
      dsimp only [kroneckerVecCircuit]
      rw [MultiCircuit.eval_splice, MultiCircuit.eval_reindexOut, MultiCircuit.eval_piConst,
        ArithmeticCircuit.eval_toMulti, eval_linearVarsCircuit]
      simp only [map_sum, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
      have hstep :
          ∀ d₀ : Fin n,
            (MultiCircuit.piConst fun d₀ : Fin n =>
              (MultiCircuit.ofLeaves fun d' : Fin M → Fin n =>
                (Sum.inl (Fin.cons d₀ d') : (Fin (M + 1) → Fin n) ⊕ K)).splice
                (kroneckerVecCircuit W M)).eval (d₀, fun l => u l.succ) =
            ∑ d' : (Fin M → Fin n),
              MvPolynomial.C (∏ l : Fin M, W (u l.succ) (d' l)) *
                MvPolynomial.X (Fin.cons d₀ d') := by
        intro d₀
        rw [MultiCircuit.eval_piConst, MultiCircuit.eval_splice,
          eval_kroneckerVecCircuit W M (fun l => u l.succ)]
        simp only [map_sum, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
          MultiCircuit.eval_ofLeaves, Sum.elim_inl]
      simp_rw [hstep, Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (M + 1) => Fin n))
      intro ⟨d₀, d'⟩
      rw [Fin.prod_univ_succ]
      dsimp only [Fin.consEquiv, Equiv.coe_fn_mk]
      simp only [Fin.cons_zero, Fin.cons_succ, map_mul, mul_assoc]

end TruthMines.TetrahedronCircuitExponent
