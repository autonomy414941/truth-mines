import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TruthMines.ChowdhuryArcMatrixRankSeparation.Projective

/-!
# Frobenius-Socle Slack Invariant, Fan Threshold Excess, and Characteristic-Three Zero-Slack Boundary

For an odd prime `p`, ambient dimension `k = b + 1`, lift degree `e`, and arc size `m`, two
integer invariants govern rank deficiency of Chowdhury's lifted matrix `M_v^{↑e}`:

1. **Frobenius-socle slack** `frobeniusSlack p b e m = m - b - (e + 1) (p - 1)`:
   in the squarefree exterior algebra `F[X_0, ..., X_{m-1}] / (X_i^2)` over a field of
   characteristic `p`, the Frobenius socle `∏_{r=0}^e L_r^{p-1}` has degree `(e + 1) (p - 1)`.
   It admits nonzero projection onto `b`-element row complements (`|univ \ C| = m - b`) whenever
   `frobeniusSlack p b e m ≥ 0` (provided `e + 2 ≤ b`).
2. **Fan threshold excess** `fanGap p q k = (2 p - 3) k - ((p - 2) q + 6 p - 10)`:
   measures the excess of `k` above Fan's (`arXiv:2610.03740v2`) field-independent full-row-rank
   threshold `p + e (p - 2)` at `e = q - 2 k + 5`.

This module proves:
- Exact invariance of `frobeniusSlack` and GRS dual degree `grsDualDegree b e m = m - b - e - 1`
  along single-point projections `(b, e, m) ↦ (b - 1, e, m - 1)`;
- Exact bridge `frobeniusSlack p (k - 1) e (2 k - 3 + e) = fanGap p q k - 1` at `e = q - 2 k + 5`,
  identifying Fan's full-row-rank regime `k ≤ fanBound p q` with strictly negative Frobenius slack
  `frobeniusSlack < 0`, and the one-step boundary `fanGap = 1` with zero Frobenius slack;
- **Characteristic-three uniqueness of the zero-slack boundary beyond Fan’s bound**
  (`firstOpen_frobeniusSlack_eq_zero_iff`): for every odd prime `p` and prime power `q = p ^ h`
  (`h ≥ 1`), the first dimension beyond Fan’s bound `k = fanBound p (p ^ h) + 1` satisfies `frobeniusSlack = 0`
  if and only if `p = 3` (whereas `p ≥ 5` forces strictly positive Frobenius slack `≥ 1`);
- **All-dimension nonnegative/zero-slack NRC rank deficiency** (`nonnegSlack_nrc_rank_deficient`,
  `charThree_firstOpen_level_nrc_rank_deficient`): over any field of characteristic `p`, every
  normal rational subarc at a nonnegative-slack parameter tuple with `1 ≤ b` (and in particular
  every normal rational `(3 k - 7)`-arc in `PG(k - 1, F)` in characteristic `3` for `k ≥ 5`) has
  rank-deficient `chowdhury v e`.
-/

set_option autoImplicit false

namespace TruthMines.ChowdhuryBinaryFormDuality

open Matrix TruthMines.ArcMatrix TruthMines.ChowdhuryArcMatrixRankSeparation

/-! ### Frobenius-socle slack and GRS dual degree invariants -/

/-- Integer GRS dual degree `d = m - b - e - 1` of a local quotient-line binary form for `M_v^{↑e}`. -/
def grsDualDegreeInt (b e m : ℤ) : ℤ := m - b - e - 1

/-- Frobenius-socle slack `σ_F = m - b - (e + 1) (p - 1)` measuring excess complement size over
the Frobenius socle degree `(e + 1) (p - 1)` in characteristic `p`. -/
def frobeniusSlack (p b e m : ℤ) : ℤ := m - b - (e + 1) * (p - 1)

/-- Single-point projection `(b, e, m) ↦ (b - 1, e, m - 1)` preserves `grsDualDegreeInt`. -/
theorem grsDualDegreeInt_project_one (b e m : ℤ) :
    grsDualDegreeInt (b - 1) e (m - 1) = grsDualDegreeInt b e m := by
  unfold grsDualDegreeInt
  ring

/-- Single-point projection `(b, e, m) ↦ (b - 1, e, m - 1)` preserves `frobeniusSlack`. -/
theorem frobeniusSlack_project_one (p b e m : ℤ) :
    frobeniusSlack p (b - 1) e (m - 1) = frobeniusSlack p b e m := by
  unfold frobeniusSlack
  ring

/-- Iterated `t`-center projection `(b, e, m) ↦ (b - t, e, m - t)` preserves `frobeniusSlack`. -/
theorem frobeniusSlack_project_iter (p b e m t : ℤ) :
    frobeniusSlack p (b - t) e (m - t) = frobeniusSlack p b e m := by
  unfold frobeniusSlack
  ring

/-- Exact relation between `frobeniusSlack` and `grsDualDegreeInt`. -/
theorem frobeniusSlack_eq_grsDualDegreeInt_sub (p b e m : ℤ) :
    frobeniusSlack p b e m = grsDualDegreeInt b e m - (e + 1) * (p - 2) := by
  unfold frobeniusSlack grsDualDegreeInt
  ring

/-! ### Fan's threshold bound, excess `fanGap`, and exact bridge to `frobeniusSlack` -/

/-- Numerator `(p - 2) q + 6 p - 10` of Fan's odd-characteristic MDS dimension bound. -/
def fanNumerator (p q : ℕ) : ℕ := (p - 2) * q + 6 * p - 10

/-- Denominator `2 p - 3` of Fan's odd-characteristic MDS dimension bound. -/
def fanDenominator (p : ℕ) : ℕ := 2 * p - 3

/-- Fan's dimension bound `B(p, q) = ⌊((p - 2) q + 6 p - 10) / (2 p - 3)⌋` (`arXiv:2610.03740v2`). -/
def fanBound (p q : ℕ) : ℕ := fanNumerator p q / fanDenominator p

/-- Excess `g(p, q, k) = (2 p - 3) k - ((p - 2) q + 6 p - 10)` of dimension `k` over Fan's
field-independent rank threshold `p + e (p - 2)` at `e = q - 2 k + 5`. -/
def fanGap (p q k : ℕ) : ℤ :=
  (2 * (p : ℤ) - 3) * (k : ℤ) - (((p : ℤ) - 2) * (q : ℤ) + 6 * (p : ℤ) - 10)

theorem fanGap_eq_rank_excess (p q k : ℕ) :
    fanGap p q k = (k : ℤ) - ((p : ℤ) + ((q : ℤ) - 2 * (k : ℤ) + 5) * ((p : ℤ) - 2)) := by
  unfold fanGap
  ring

/-- **Exact Slack–Excess Identity**: at Fan's subarc parameters `b = k - 1`, `e = q - 2 k + 5`,
and `m = 2 k - 3 + e = q + 2`, the Frobenius-socle slack equals `fanGap p q k - 1`.
Thus Fan's full-row-rank regime `fanGap ≤ 0` is literally `frobeniusSlack < 0`, and the one-step
excess `fanGap = 1` is literally the zero-slack Frobenius boundary `frobeniusSlack = 0`. -/
theorem frobeniusSlack_at_fanSubarc_eq_fanGap_sub_one (p q k : ℕ) :
    frobeniusSlack (p : ℤ) ((k : ℤ) - 1) ((q : ℤ) - 2 * (k : ℤ) + 5) ((q : ℤ) + 2) =
      fanGap p q k - 1 := by
  unfold frobeniusSlack fanGap
  ring

private lemma cast_fanNumerator {p q : ℕ} (hp : 3 ≤ p) :
    ((fanNumerator p q : ℕ) : ℤ) = ((p : ℤ) - 2) * (q : ℤ) + 6 * (p : ℤ) - 10 := by
  unfold fanNumerator
  have hSubTwo : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by
    push_cast [Nat.cast_sub (by omega : 2 ≤ p)]
    rfl
  rw [Nat.cast_sub (by nlinarith : 10 ≤ (p - 2) * q + 6 * p), Nat.cast_add, Nat.cast_mul, hSubTwo]
  push_cast
  ring

private lemma cast_fanDenominator {p : ℕ} (hp : 3 ≤ p) :
    ((fanDenominator p : ℕ) : ℤ) = 2 * (p : ℤ) - 3 := by
  unfold fanDenominator
  push_cast [Nat.cast_sub (by omega : 3 ≤ 2 * p)]
  ring

private lemma fanDenominator_pos {p : ℕ} (hp : 3 ≤ p) : 0 < fanDenominator p := by
  unfold fanDenominator
  omega

private lemma fanGap_eq_nat_diff (p q k : ℕ) (hp : 3 ≤ p) :
    fanGap p q k = (fanDenominator p : ℤ) * (k : ℤ) - (fanNumerator p q : ℤ) := by
  rw [cast_fanNumerator hp, cast_fanDenominator hp]
  rfl

/-- At `k ≤ fanBound p q`, Fan's excess satisfies `fanGap p q k ≤ 0` (equivalently
`frobeniusSlack < 0` at `m = q + 2`). -/
theorem fanGap_nonpos_of_le_fanBound {p q k : ℕ} (hp : 3 ≤ p) (hk : k ≤ fanBound p q) :
    fanGap p q k ≤ 0 := by
  rw [fanGap_eq_nat_diff p q k hp]
  have hDivMod := Nat.div_add_mod (fanNumerator p q) (fanDenominator p)
  have hMulLe : fanDenominator p * k ≤ fanNumerator p q := by
    calc fanDenominator p * k
        ≤ fanDenominator p * (fanBound p q) := Nat.mul_le_mul_left _ hk
      _ ≤ fanDenominator p * (fanNumerator p q / fanDenominator p) +
          fanNumerator p q % fanDenominator p := Nat.le_add_right _ _
      _ = fanNumerator p q := hDivMod
  have hCast : ((fanDenominator p * k : ℕ) : ℤ) ≤ (fanNumerator p q : ℤ) := by
    exact_mod_cast hMulLe
  push_cast at hCast
  linarith

private lemma fanGap_fanBound_succ_eq_rem (p q : ℕ) (hp : 3 ≤ p) :
    fanGap p q (fanBound p q + 1) =
      (fanDenominator p : ℤ) - ((fanNumerator p q % fanDenominator p : ℕ) : ℤ) := by
  rw [fanGap_eq_nat_diff p q _ hp, fanBound]
  have hDivMod := Nat.div_add_mod (fanNumerator p q) (fanDenominator p)
  generalize fanNumerator p q / fanDenominator p = quotVal at hDivMod ⊢
  generalize fanNumerator p q % fanDenominator p = remVal at hDivMod ⊢
  have hCast : ((fanDenominator p * quotVal + remVal : ℕ) : ℤ) = (fanNumerator p q : ℤ) := by
    exact_mod_cast hDivMod
  push_cast at hCast ⊢
  linarith

/-- At the first dimension beyond Fan’s bound `fanBound p q + 1`, the excess satisfies
`1 ≤ fanGap p q (fanBound p q + 1) ≤ 2 p - 3`, so `frobeniusSlack ≥ 0`. -/
theorem fanGap_fanBound_succ_bounds (p q : ℕ) (hp : 3 ≤ p) :
    1 ≤ fanGap p q (fanBound p q + 1) ∧
      fanGap p q (fanBound p q + 1) ≤ 2 * (p : ℤ) - 3 := by
  rw [fanGap_fanBound_succ_eq_rem p q hp]
  have hModLt := Nat.mod_lt (fanNumerator p q) (fanDenominator_pos hp)
  have hCastLt : ((fanNumerator p q % fanDenominator p : ℕ) : ℤ) < (fanDenominator p : ℤ) := by
    exact_mod_cast hModLt
  have hNonneg : (0 : ℤ) ≤ ((fanNumerator p q % fanDenominator p : ℕ) : ℤ) :=
    Int.natCast_nonneg _
  rw [cast_fanDenominator hp] at hCastLt ⊢
  exact ⟨by linarith, by linarith⟩

private lemma fanGap_succ_eq_one_iff_dvd (p q : ℕ) (hp : 3 ≤ p) (hq : 1 ≤ q) :
    fanGap p q (fanBound p q + 1) = 1 ↔ fanDenominator p ∣ (p - 2) * q := by
  rw [fanGap_fanBound_succ_eq_rem p q hp]
  set d := fanDenominator p with hd
  have hdPos : 0 < d := fanDenominator_pos hp
  have hProdPos : 1 ≤ (p - 2) * q := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hNumDecomp : fanNumerator p q = ((p - 2) * q - 1) + d * 3 := by
    simp only [fanNumerator, hd, fanDenominator]
    zify [hProdPos, (by omega : 2 ≤ p), (by omega : 3 ≤ 2 * p),
      (by nlinarith : 10 ≤ (p - 2) * q + 6 * p)]
    ring
  have hModEq : fanNumerator p q % d = ((p - 2) * q - 1) % d := by
    rw [hNumDecomp, Nat.add_mul_mod_self_left]
  rw [hModEq]
  have hRemDvd : ((p - 2) * q - 1) % d = d - 1 ↔ d ∣ (p - 2) * q := by
    constructor
    · intro hRem
      have hDivMod := Nat.div_add_mod ((p - 2) * q - 1) d
      refine ⟨((p - 2) * q - 1) / d + 1, ?_⟩
      rw [hRem] at hDivMod
      rw [Nat.mul_add, Nat.mul_one]
      omega
    · rintro ⟨mult, hMult⟩
      have hMultPos : 1 ≤ mult := by
        rcases Nat.eq_zero_or_pos mult with hZero | hPos
        · rw [hZero, Nat.mul_zero] at hMult; omega
        · exact hPos
      have hShift : (p - 2) * q - 1 = (d - 1) + d * (mult - 1) := by
        rw [hMult, Nat.mul_sub, Nat.mul_one]
        have : d ≤ d * mult := Nat.le_mul_of_pos_right d hMultPos
        omega
      rw [hShift, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [← hRemDvd]
  have hModLt := Nat.mod_lt ((p - 2) * q - 1) hdPos
  generalize ((p - 2) * q - 1) % d = r at hModLt ⊢
  constructor
  · intro hEq
    have : (r : ℤ) = (d : ℤ) - 1 := by linarith
    omega
  · intro hEq
    rw [hEq]
    push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
    ring

/-- **Characteristic-three uniqueness of the zero-slack Frobenius boundary**:
for any odd prime `p` and prime power `q = p ^ h` (`h ≥ 1`), the first dimension beyond Fan’s bound
`k = fanBound p (p ^ h) + 1` hits the zero-slack Frobenius boundary
`frobeniusSlack p (k - 1) (q - 2 k + 5) (q + 2) = 0` (equivalently `fanGap p q k = 1`)
if and only if `p = 3`. -/
theorem firstOpen_frobeniusSlack_eq_zero_iff (p h : ℕ)
    (hp : p.Prime) (hpNeTwo : p ≠ 2) (hh : 1 ≤ h) :
    let q := p ^ h
    let k := fanBound p q + 1
    frobeniusSlack (p : ℤ) ((k : ℤ) - 1) ((q : ℤ) - 2 * (k : ℤ) + 5) ((q : ℤ) + 2) = 0 ↔
      p = 3 := by
  dsimp only
  rw [frobeniusSlack_at_fanSubarc_eq_fanGap_sub_one]
  have hpGeThree : 3 ≤ p := by have := hp.two_le; omega
  have hSubZero :
      fanGap p (p ^ h) (fanBound p (p ^ h) + 1) - 1 = 0 ↔
        fanGap p (p ^ h) (fanBound p (p ^ h) + 1) = 1 := by
    constructor <;> intro hEq <;> linarith
  rw [hSubZero, fanGap_succ_eq_one_iff_dvd p (p ^ h) hpGeThree (Nat.one_le_pow _ _ hp.pos)]
  constructor
  · intro hDvd
    by_contra hNeThree
    have hCopSub : Nat.Coprime (fanDenominator p) (p - 2) := by
      have : fanDenominator p = (p - 2) * 2 + 1 := by unfold fanDenominator; omega
      rw [this]
      exact (Nat.coprime_mul_left_add_left 1 (p - 2) 2).mpr (Nat.coprime_one_left _)
    have hCopPrime : Nat.Coprime (fanDenominator p) p := by
      rcases Nat.coprime_or_dvd_of_prime hp (fanDenominator p) with hCop | hDivP
      · exact hCop.symm
      · exfalso
        have hDivThree : p ∣ 3 := by
          have hTwoP : p ∣ 2 * p := dvd_mul_left p 2
          have : 2 * p = fanDenominator p + 3 := by unfold fanDenominator; omega
          rw [this] at hTwoP
          exact (Nat.dvd_add_right hDivP).mp hTwoP
        exact hNeThree ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hDivThree)
    have hDvdPow : fanDenominator p ∣ p ^ h := Nat.Coprime.dvd_of_dvd_mul_left hCopSub hDvd
    have hEqOne := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right h hCopPrime) hDvdPow
    unfold fanDenominator at hEqOne
    omega
  · rintro rfl
    refine ⟨3 ^ (h - 1), ?_⟩
    have hPow : 3 ^ h = 3 * 3 ^ (h - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hPow]
    unfold fanDenominator
    ring

/-- For every prime `p ≥ 5` and `h ≥ 1`, the first dimension beyond Fan’s bound over `F_{p^h}` already lies
in the strictly positive Frobenius-slack regime `frobeniusSlack ≥ 1`. -/
theorem firstOpen_frobeniusSlack_pos_of_prime_ge_five (p h : ℕ)
    (hp : p.Prime) (hpGeFive : 5 ≤ p) (hh : 1 ≤ h) :
    let q := p ^ h
    let k := fanBound p q + 1
    1 ≤ frobeniusSlack (p : ℤ) ((k : ℤ) - 1) ((q : ℤ) - 2 * (k : ℤ) + 5) ((q : ℤ) + 2) := by
  dsimp only
  have hBounds := fanGap_fanBound_succ_bounds p (p ^ h) (by omega)
  have hNeZero :
      frobeniusSlack (p : ℤ) (((fanBound p (p ^ h) + 1 : ℕ) : ℤ) - 1)
        (((p ^ h : ℕ) : ℤ) - 2 * ((fanBound p (p ^ h) + 1 : ℕ) : ℤ) + 5)
        (((p ^ h : ℕ) : ℤ) + 2) ≠ 0 := by
    intro hZero
    have hThree := (firstOpen_frobeniusSlack_eq_zero_iff p h hp (by omega) hh).mp hZero
    omega
  rw [frobeniusSlack_at_fanSubarc_eq_fanGap_sub_one] at hNeZero ⊢
  omega

/-- Over `F_{3^h}` (`h ≥ 1`), Fan's bound is `B(3, 3^h) = 3^(h - 1) + 2`, and the next
dimension `k = 3^(h - 1) + 3` has `e = k - 4`, `q + 2 = 3 k - 7`, GRS dual degree `k - 3`, and
zero Frobenius slack. -/
theorem charThree_firstOpen_parameters (h : ℕ) (hh : 1 ≤ h) :
    let q := 3 ^ h
    let k := fanBound 3 q + 1
    k = 3 ^ (h - 1) + 3 ∧
    (q : ℤ) - 2 * (k : ℤ) + 5 = (k : ℤ) - 4 ∧
    q + 2 = 3 * k - 7 ∧
    grsDualDegreeInt ((k : ℤ) - 1) ((k : ℤ) - 4) (3 * (k : ℤ) - 7) = (k : ℤ) - 3 ∧
    frobeniusSlack 3 ((k : ℤ) - 1) ((k : ℤ) - 4) (3 * (k : ℤ) - 7) = 0 := by
  dsimp only
  have hPow : 3 ^ h = 3 * 3 ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
  have hBound : fanBound 3 (3 ^ h) = 3 ^ (h - 1) + 2 := by
    simp only [fanBound, fanNumerator, fanDenominator, hPow]
    omega
  have hk : fanBound 3 (3 ^ h) + 1 = 3 ^ (h - 1) + 3 := by omega
  refine ⟨hk, ?_, ?_, ?_, ?_⟩
  · rw [hk, hPow]; push_cast; ring
  · rw [hk, hPow]; omega
  · unfold grsDualDegreeInt; ring
  · unfold frobeniusSlack; ring

/-- **Nonnegative Frobenius-slack NRC rank deficiency**: over any field `F` of prime
characteristic `p`, every normal rational subarc `v : Matrix (Fin m) (Fin (b + 1)) F` (`1 ≤ b`)
with `0 ≤ frobeniusSlack p b e m` has rank-deficient `chowdhury v e`. -/
theorem nonnegSlack_nrc_rank_deficient {F : Type*} [Field F] {p m b e : ℕ}
    [hp : Fact p.Prime] [CharP F p]
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsNormalRationalSubarc v) (hb : 1 ≤ b)
    (hSlack : 0 ≤ frobeniusSlack (p : ℤ) (b : ℤ) (e : ℤ) (m : ℤ)) :
    (chowdhury v e).rank < Fintype.card (Row m b) := by
  apply nrc_rank_deficient (p := p) hv hb
  unfold frobeniusSlack at hSlack
  have hpTwo : 2 ≤ p := hp.out.two_le
  have hMinLe : min (b - 1) ((e + 1) * (p - 2)) ≤ (e + 1) * (p - 2) := Nat.min_le_right _ _
  have hSlackNat : b + e + (e + 1) * (p - 2) + 1 ≤ m := by
    zify [hpTwo] at hSlack ⊢
    linarith
  omega

/-- **All-dimension characteristic-three `H4*(k)` NRC rank deficiency**: over any field `F` of
characteristic `3` and every ambient dimension `k ≥ 5`, every `(3 k - 7)`-point normal rational
subarc `v` in `PG(k - 1, F)` has rank-deficient `chowdhury v (k - 4)`. -/
theorem charThree_firstOpen_level_nrc_rank_deficient {F : Type*} [Field F] [CharP F 3]
    {k : ℕ} (hk : 5 ≤ k)
    {v : Matrix (Fin (3 * k - 7)) (Fin ((k - 1) + 1)) F}
    (hv : IsNormalRationalSubarc v) :
    (chowdhury v (k - 4)).rank < Fintype.card (Row (3 * k - 7) (k - 1)) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply nonnegSlack_nrc_rank_deficient (p := 3) hv (by omega)
  unfold frobeniusSlack
  zify [(by omega : 1 ≤ k), (by omega : 4 ≤ k), (by omega : 7 ≤ 3 * k)]
  linarith

end TruthMines.ChowdhuryBinaryFormDuality
