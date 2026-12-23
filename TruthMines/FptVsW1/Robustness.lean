module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import TruthMines.FptVsW1.Statement

/-!
# `k`-Clique and fixed-parameter tractability: the statement does not depend on the bookkeeping

Checks on the statement in `Statement.lean`.  None of them bears on whether `KCliqueFPT` holds.

* `kCliqueFPT_iff_length`: measuring the instance by the length of the input word instead of the
  number of vertices gives the same notion.
* `kCliqueFPT_of_cliqueInP`: a polynomial-time machine for the clique problem with `k` in the
  input is a fixed-parameter algorithm.  So refuting `KCliqueFPT` refutes `CliqueInP`, on the same
  machines.
* `cliqueInP_iff_polyTime`: `CliqueInP` is Mathlib's `TM2ComputableInPolyTime` for the decision
  function, together with finite alphabets.
-/

@[expose] public section

namespace TruthMines.FptVsW1

open Turing

/-- A larger step bound is still a step bound. -/
theorem DecidesCliqueWithin.mono {M : TM2ComputableAux (Option Bool) Bool}
    {T T' : CliqueInstance → ℕ} (h : DecidesCliqueWithin M T) (hT : ∀ I, T I ≤ T' I) :
    DecidesCliqueWithin M T' := by
  intro I
  obtain ⟨e⟩ := h I
  exact ⟨⟨e.toEvalsTo, e.steps_le_m.trans (hT I)⟩⟩

theorem CliqueInstance.succ_n_le_length_code (I : CliqueInstance) : I.n + 1 ≤ I.code.length := by
  rw [I.length_code]
  have : I.n ≤ I.n * I.n := Nat.le_mul_self I.n
  omega

theorem CliqueInstance.length_code_le (I : CliqueInstance) :
    I.code.length ≤ (I.k + 1) * (I.n + 1) ^ 2 := by
  rw [I.length_code]
  nlinarith [Nat.zero_le I.k, Nat.zero_le I.n, Nat.zero_le (I.k * I.n * I.n),
    Nat.zero_le (I.k * I.n)]

/-- Exponentiation on `ℕ` is primitive recursive. -/
theorem primrec₂_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- Multiplying a computable function by a fixed power of `k + 1` keeps it computable. -/
theorem computable_mul_succ_pow {f : ℕ → ℕ} (hf : Computable f) (C : ℕ) :
    Computable fun k => f k * (k + 1) ^ C :=
  Primrec.nat_mul.to_comp.comp hf
    (primrec₂_pow.comp Primrec.succ (Primrec.const C)).to_comp

/-- The fixed-parameter bound may be stated in the length of the input word. -/
theorem kCliqueFPT_iff_length :
    KCliqueFPT ↔ ∃ (M : TM2ComputableAux (Option Bool) Bool) (f : ℕ → ℕ) (C : ℕ),
      (∀ i, Finite (M.tm.Γ i)) ∧ Computable f ∧
        DecidesCliqueWithin M fun I => f I.k * I.code.length ^ C := by
  constructor
  · rintro ⟨M, f, C, hM, hf, h⟩
    refine ⟨M, f, C, hM, hf, h.mono fun I => ?_⟩
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left I.succ_n_le_length_code C)
  · rintro ⟨M, f, C, hM, hf, h⟩
    refine ⟨M, fun k => f k * (k + 1) ^ C, 2 * C, hM, computable_mul_succ_pow hf C,
      h.mono fun I => ?_⟩
    calc f I.k * I.code.length ^ C
        ≤ f I.k * ((I.k + 1) * (I.n + 1) ^ 2) ^ C :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left I.length_code_le C)
      _ = f I.k * (I.k + 1) ^ C * (I.n + 1) ^ (2 * C) := by
          rw [mul_pow, ← pow_mul, mul_assoc]

/-- A polynomial with natural coefficients is bounded by its value at `1` times a power. -/
theorem polynomial_eval_le (p : Polynomial ℕ) (m : ℕ) :
    p.eval m ≤ p.eval 1 * (m + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [one_pow, mul_one]
  refine Nat.mul_le_mul_left _ ?_
  calc m ^ i ≤ (m + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ m) i
    _ ≤ (m + 1) ^ p.natDegree := Nat.pow_le_pow_right (Nat.succ_pos m) hi'

/-- A polynomial-time machine for the clique problem is a fixed-parameter algorithm. -/
theorem kCliqueFPT_of_cliqueInP (h : CliqueInP) : KCliqueFPT := by
  obtain ⟨M, p, hM, h⟩ := h
  rw [kCliqueFPT_iff_length]
  refine ⟨M, fun _ => p.eval 1 * 2 ^ p.natDegree, p.natDegree, hM, Computable.const _,
    h.mono fun I => ?_⟩
  have hpos : 1 ≤ I.code.length := by
    rw [I.length_code]
    omega
  calc p.eval I.code.length
      ≤ p.eval 1 * (I.code.length + 1) ^ p.natDegree := polynomial_eval_le _ _
    _ ≤ p.eval 1 * (2 * I.code.length) ^ p.natDegree :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = p.eval 1 * 2 ^ p.natDegree * I.code.length ^ p.natDegree := by
        rw [mul_pow, mul_assoc]

/-- `CliqueInP` in terms of Mathlib's polynomial-time computability of the decision function. -/
theorem cliqueInP_iff_polyTime :
    CliqueInP ↔ ∃ c : TM2ComputableInPolyTime CliqueInstance.code bitCode CliqueInstance.hasClique,
      ∀ i, Finite (c.tm.Γ i) := by
  constructor
  · rintro ⟨M, p, hM, h⟩
    exact ⟨⟨M, p, fun I => (h I).some⟩, hM⟩
  · rintro ⟨c, hc⟩
    exact ⟨c.toTM2ComputableAux, c.time, hc, fun I => ⟨c.outputsFun I⟩⟩

/-- Refuting fixed-parameter tractability of `k`-Clique refutes polynomial-time decidability of
the clique problem. -/
theorem not_cliqueInP_of_not_kCliqueFPT (h : ¬ KCliqueFPT) : ¬ CliqueInP :=
  fun hP => h (kCliqueFPT_of_cliqueInP hP)

end TruthMines.FptVsW1
