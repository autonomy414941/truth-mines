-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Group the definitions and proofs from
-- Rational.ListBound, Rational.ListAux.
module

public import TruthMines.Core.NumberTheory.ABC.Rational.BaseBounds
public import TruthMines.Core.NumberTheory.ABC.Scale
public import TruthMines.Core.NumberTheory.ABC.ScaleBounds

/-!
# Length and spacing for a list of exceptional triples

`Forbidden` is our finite-list conclusion, corresponding to Proposition
`rational:finite`. It uses one master scale for the obstruction
constants (`Scale`) and the inputs set up in `Base`.
The initial threshold, list length and spacing ratio are all explicit
given `P : Param`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.ABC.Rational

namespace Param

variable (P : Param)

/-- Further lower bound on the digit parameter needed by the obstruction.
We take the digit parameter to be a power of two, to simplify the
choice of channel count. -/
def InScale : Prop :=
  Real.exp ((P.s : ℝ) ^ 225) ≤ P.k ∧ ∃ l : ℕ, P.k = 2 ^ l

/-- Use the Witt length itself as obstruction scale, with `k ^ 6` channels. -/
def scale : Scale where
  S := P.s
  hS := P.s_lower
  n := P.k ^ 6
  hn := one_le_pow₀ (by exact_mod_cast P.one_le_k)

/-- Exclusion bound from §3 (`zBad s (s ^ 6)`). -/
def exclusions : ℕ :=
  (8 * P.s ^ 6) ^ (2 ^ P.s)

/-- Required starting list length. -/
def length : ℕ :=
  (P.k + 1) ^ (3 * P.E) * (P.scale.N + P.exclusions)

/-- Spacing condition in the finite-list argument. -/
def Spaced {n : ℕ} (t : Fin n → Triple) : Prop :=
  ∀ i j, i < j → P.scale.separation * (t i).H ≤ (t j).H

end Param

/-- Finite-list assertion.
There cannot be this many well-spaced exceptional triples above the initial
threshold with the given defect. -/
def Forbidden : Prop :=
  ∀ P : Param, P.InScale →
    ∀ t : Fin P.length → Triple,
      (∀ i, P.Bad (t i)) → ¬ P.Spaced t

end TruthMines.Core.NumberTheory.ABC.Rational
end
end

/-!
# Choosing the finite-list parameters -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.ABC.Rational

namespace Param

theorem Spaced.strictMono {P : Param} {n : ℕ} {t : Fin n → Triple}
    (h : P.Spaced t) : StrictMono (fun i => (t i).H) := by
  intro i j hij
  apply lt_of_lt_of_le _ (h i j hij)
  exact lt_mul_of_one_lt_left (t i).H_pos P.scale.separation_gt_one

/-- Choose parameters given prescribed radical defect `η`.
First choose Witt length `s` to meet the vanishing estimates of §3.
Then choose the digit parameter `k` to meet both §4 probes and §2
obstruction requirements. No list data are needed. -/
theorem choose {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ P : Param, P.InScale ∧ 100 * P.eps = η ∧
      P.s = ⌈Real.exp (10 ^ 9 / η)⌉₊ ∧
      (P.k : ℝ) ≤ 2 * Real.exp ((P.s : ℝ) ^ 225) := by
  let s := ⌈Real.exp (10 ^ 9 / η)⌉₊
  have hs : Real.exp (10 ^ 9 / η) ≤ (s : ℝ) := Nat.le_ceil _
  have hs' : 1 ≤ (s : ℝ) := (Real.one_le_exp (by positivity)).trans hs

  have hlog : 10 ^ 9 / η ≤ Real.log s := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hs

  obtain ⟨l, hlo, hhi⟩ := exists_nat_pow_near
    (Real.one_le_exp (by positivity : 0 ≤ (s : ℝ) ^ 225)) (by norm_num : (1 : ℝ) < 2)
  let k := 2 ^ (l + 1)
  have hk : Real.exp ((s : ℝ) ^ 225) ≤ (k : ℝ) := by
    simpa only [k, Nat.cast_pow, Nat.cast_ofNat] using hhi.le
  let P : Param :=
    { eps := η / 100, s := s, k := k
      epos := by positivity
      ele := by gcongr
      sbig := calc
        _ ≤ 10 ^ 7 := by norm_num
        _ = η / 100 * (10 ^ 9 / η) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
      klim := calc
        _ ≤ (s : ℝ) ^ 225 := pow_le_pow_right₀ hs' (by decide)
        _ ≤ Real.exp _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
        _ ≤ _ := hk }
  refine ⟨P, ⟨hk, l + 1, rfl⟩, ?_, rfl, ?_⟩
  · change 100 * (η / 100) = η
    ring
  · calc
      _ = 2 * 2 ^ l := by
        change (((2 ^ (l + 1)) : ℕ) : ℝ) = _
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by norm_num)

end Param

end TruthMines.Core.NumberTheory.ABC.Rational
