import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import TruthMines.ValiantMatrixRigidity.TernaryPhaseOverlapEngine

/-!
# Improved Quadratic-Logarithmic Walsh–Hadamard Rigidity over `𝔽₃` and Exact Phase-Transition Barrier

This module builds on `CircuitSeparatorAndProductReductions`,
`WalshHadamardPolynomialNonRigidity`, and `TernaryPhaseOverlapEngine` to establish two new sets of
results on Valiant's matrix rigidity problem (1977) for the `2 ^ n × 2 ^ n` Walsh–Hadamard
transform `H_n` over `𝔽₃ = ZMod 3`:

1. **Strict World-Record Quadratic-Logarithmic Rigidity Lower Bounds over `𝔽₃`**
   (improving Josh Alman, `arXiv:2608.06592`, August 2026, Theorem 1, which proved
   `R_{H_n}^{𝔽₃}(⌊n² / 80⌋) > 2^{2 n} / 100` for `n ≥ 2000`):
   * `walshHadamard_ternary_rigidity_onePercent_div_sixteen`:
     `2 ^ (2 * n) / 100 < matrixRigidity (walshHadamard (ZMod 3) n) (n ^ 2 / 16)` for **all**
     `n ≥ 14` (`5×` higher target rank and `142×` lower dimension threshold).
   * `walshHadamard_ternary_rigidity_onePercent_div_fifteen`:
     `2 ^ (2 * n) / 100 < matrixRigidity (walshHadamard (ZMod 3) n) (n ^ 2 / 15)` for **all**
     `n ≥ 22` (`5.33×` higher target rank and `90×` lower dimension threshold).
   * `walshHadamard_ternary_rigidity_fivePercent_div_thirtyTwo`:
     `2 ^ (2 * n) / 20 < matrixRigidity (walshHadamard (ZMod 3) n) (n ^ 2 / 32)` for **all**
     `n ≥ 23` (`5%` corruption fraction at `2.5×` Alman's rank).
   * `walshHadamard_ternary_rigidity_eightPercent_div_hundredThirtyFive`:
     `(2 * 2 ^ (2 * n)) / 25 < matrixRigidity (walshHadamard (ZMod 3) n) (n ^ 2 / 135)` for **all**
     `n ≥ 527` (`8%` corruption fraction right below the critical threshold `(2 - √3) / 3 ≈ 8.93%`).
   * `walshHadamard_ternary_quadratic_rigidity_below_critical_threshold`:
     for **every** `δ ∈ (0, (2 - √3) / 3)`, there exist `c > 0` and `N ∈ ℕ` such that
     `δ * 2^{2 n} < R_{H_n}^{𝔽₃}(⌊c n²⌋)` for all `n ≥ N`.

2. **Exact Phase-Transition Obstruction at `δ_* = (2 - √3) / 3`**:
   * `nontrivial_ternary_character_re_im_locked`: every nontrivial additive character
     `ψ : ZMod 3 → ℂ` satisfies `Re ψ(±1) = -1 / 2` and `(Im ψ(±1))² = 3 / 4`, locking the signal
     slope `1 - (3 / 2) δ` and Fourier variance `3 / 4`.
   * `diagonal_fourier_overlap_moment_ge` and
     `signed_column_phase_method_collapses_at_critical_threshold`: via an explicit `𝔽₂`-linear
     transvection involution on total-XOR fibers of `indepCubeTuples n k` and sign-orthogonality
     extraction of the top Walsh–Fourier mode `u = (true, …, true)`, the actual unrelaxed
     overlap moment satisfies
     `𝔼_{β ∈ Ω} |⟨p_α, p_β⟩| ^ s ≥ (3 / 4) ^ (k * s) / (2 ^ n - 1)` for **all** `1 ≤ k ≤ n`,
     **all** `1 ≤ s` (odd and even), and **all** `α ∈ Ω`. Consequently, for **every**
     `δ ∈ [(2 - √3) / 3, 2 / 3]`, the unrelaxed Lemma 2 `TT*` bound
     `(1 - (3 / 2) δ) ^ (2 * k * s) / 𝔼_β |⟨p_α, p_β⟩| ^ s` is strictly less than `2 ^ n`
     (`r < (log₃ 2) n = O(log N)`) for **every** choice of `(k, s)`.
-/

set_option autoImplicit false

namespace TruthMines.ValiantMatrixRigidity

instance factPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

@[local ext]
private theorem complex_ext {z w : ℂ} (hre : z.re = w.re) (him : z.im = w.im) : z = w :=
  Complex.ext hre him

/-! ## Section 1: Ternary Roots of Unity and Additive Character Lock -/

/-- Canonical primitive cube-root-of-unity phase `ω ^ a ∈ ℂ` for `a : ZMod 3`. -/
noncomputable def ternaryPhase (a : ZMod 3) : ℂ :=
  if a = 0 then ⟨1, 0⟩
  else if a = 1 then ⟨-(1 : ℝ) / 2, Real.sqrt 3 / 2⟩
  else ⟨-(1 : ℝ) / 2, -Real.sqrt 3 / 2⟩

/-- Sign embedding `Bool → {+1, -1} ⊆ ZMod 3` (`false ↦ +1`, `true ↦ -1`). -/
def ternarySign (b : Bool) : ZMod 3 :=
  if b then -1 else 1

/-- Real sign `Bool → {+1, -1} ⊆ ℝ` (`false ↦ +1`, `true ↦ -1`). -/
def realBoolSign (b : Bool) : ℝ :=
  if b then -1 else 1

theorem realBoolSign_mul_self (b : Bool) : realBoolSign b * realBoolSign b = 1 := by
  cases b <;> norm_num [realBoolSign]

theorem ternaryPhase_zero : ternaryPhase 0 = ⟨1, 0⟩ := by
  simp [ternaryPhase]

theorem cSq_ternaryPhase (a : ZMod 3) : cSq (ternaryPhase a) = 1 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases a
  all_goals
    simp only [ternaryPhase, cSq]
    split_ifs <;> nlinarith only [hsq]

theorem ternaryPhase_re_le_one (a : ZMod 3) : (ternaryPhase a).re ≤ 1 := by
  fin_cases a
  all_goals
    simp only [ternaryPhase]
    split_ifs <;> norm_num

theorem ternaryPhase_one : ternaryPhase 1 = ⟨-(1 : ℝ) / 2, Real.sqrt 3 / 2⟩ := by
  have hne : (1 : ZMod 3) ≠ 0 := by decide
  simp [ternaryPhase, hne]

theorem ternaryPhase_two : ternaryPhase 2 = ⟨-(1 : ℝ) / 2, -Real.sqrt 3 / 2⟩ := by
  have hne_zero : (2 : ZMod 3) ≠ 0 := by decide
  have hne_one : (2 : ZMod 3) ≠ 1 := by decide
  simp [ternaryPhase, hne_zero, hne_one]

private theorem zmod_three_cases : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by
  decide

theorem ternaryPhase_add (a b : ZMod 3) :
    ternaryPhase (a + b) = ternaryPhase a * ternaryPhase b := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rcases zmod_three_cases a with rfl | rfl | rfl <;>
    rcases zmod_three_cases b with rfl | rfl | rfl
  · rw [show (0 : ZMod 3) + 0 = 0 by decide, ternaryPhase_zero]; ext <;> norm_num
  · rw [show (0 : ZMod 3) + 1 = 1 by decide, ternaryPhase_zero, ternaryPhase_one]; ext <;> simp
  · rw [show (0 : ZMod 3) + 2 = 2 by decide, ternaryPhase_zero, ternaryPhase_two]; ext <;> simp
  · rw [show (1 : ZMod 3) + 0 = 1 by decide, ternaryPhase_zero, ternaryPhase_one]; ext <;> simp
  · rw [show (1 : ZMod 3) + 1 = 2 by decide, ternaryPhase_one, ternaryPhase_two]
    ext <;> (simp only [Complex.mul_re, Complex.mul_im]; nlinarith only [hsq])
  · rw [show (1 : ZMod 3) + 2 = 0 by decide, ternaryPhase_zero, ternaryPhase_one, ternaryPhase_two]
    ext <;> (simp only [Complex.mul_re, Complex.mul_im]; nlinarith only [hsq])
  · rw [show (2 : ZMod 3) + 0 = 2 by decide, ternaryPhase_zero, ternaryPhase_two]; ext <;> simp
  · rw [show (2 : ZMod 3) + 1 = 0 by decide, ternaryPhase_zero, ternaryPhase_one, ternaryPhase_two]
    ext <;> (simp only [Complex.mul_re, Complex.mul_im]; nlinarith only [hsq])
  · rw [show (2 : ZMod 3) + 2 = 1 by decide, ternaryPhase_one, ternaryPhase_two]
    ext <;> (simp only [Complex.mul_re, Complex.mul_im]; nlinarith only [hsq])

theorem ternaryPhase_sub (a b : ZMod 3) :
    ternaryPhase (a - b) = cConj (ternaryPhase b) * ternaryPhase a := by
  have hneg : ternaryPhase (-b) = cConj (ternaryPhase b) := by
    rcases zmod_three_cases b with rfl | rfl | rfl
    · rw [show -(0 : ZMod 3) = 0 by decide, ternaryPhase_zero]; ext <;> simp [cConj]
    · rw [show -(1 : ZMod 3) = 2 by decide, ternaryPhase_one, ternaryPhase_two]
      ext
      · simp [cConj]
      · simp [cConj]; ring
    · rw [show -(2 : ZMod 3) = 1 by decide, ternaryPhase_one, ternaryPhase_two]
      ext
      · simp [cConj]
      · simp [cConj]; ring
  rw [sub_eq_neg_add, ternaryPhase_add, hneg]

theorem ternaryPhase_sum {ι : Type*} (S : Finset ι) (f : ι → ZMod 3) :
    ternaryPhase (∑ i ∈ S, f i) = ∏ i ∈ S, ternaryPhase (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext <;> simp [ternaryPhase_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ternaryPhase_add, Finset.prod_insert hi, ih]

theorem ternaryPhase_sign_sum (a : ZMod 3) :
    ternaryPhase (ternarySign false * a) + ternaryPhase (ternarySign true * a) =
      if a = 0 then ⟨2, 0⟩ else ⟨-1, 0⟩ := by
  have hne_one : (1 : ZMod 3) ≠ 0 := by decide
  have hne_two : (2 : ZMod 3) ≠ 0 := by decide
  rcases zmod_three_cases a with rfl | rfl | rfl
  · simp only [ternarySign, Bool.false_eq_true, ↓reduceIte, mul_zero, ternaryPhase_zero]
    ext <;> norm_num
  · simp only [ternarySign, Bool.false_eq_true, ↓reduceIte, mul_one,
      show -(1 : ZMod 3) = 2 by decide, ternaryPhase_one, ternaryPhase_two, hne_one]
    ext <;> (simp only [Complex.add_re, Complex.add_im]; ring)
  · simp only [ternarySign, Bool.false_eq_true, ↓reduceIte,
      show (1 : ZMod 3) * 2 = 2 by decide, show -(1 : ZMod 3) * 2 = 1 by decide,
      ternaryPhase_one, ternaryPhase_two, hne_two]
    ext <;> (simp only [Complex.add_re, Complex.add_im]; ring)

/-- **Barrier Part A — Nontrivial `𝔽₃` Additive Character Lock**:
Every nontrivial additive character `ψ : ZMod 3 → ℂ` (`ψ 0 = 1`,
`∀ a b, ψ (a + b) = ψ a * ψ b`, `ψ 1 ≠ 1`) has real and squared-imaginary parts uniquely locked to
`Re ψ(±1) = -1 / 2` and `(Im ψ(±1))² = 3 / 4`. -/
theorem nontrivial_ternary_character_re_im_locked
    (ψ : ZMod 3 → ℂ)
    (hzero : ψ 0 = 1)
    (hadd : ∀ a b : ZMod 3, ψ (a + b) = ψ a * ψ b)
    (hne : ψ 1 ≠ 1) :
    (ψ 1).re = -(1 : ℝ) / 2 ∧
    (ψ (-1)).re = -(1 : ℝ) / 2 ∧
    ((ψ 1).im) ^ (2 : ℕ) = (3 : ℝ) / 4 ∧
    ((ψ (-1)).im) ^ (2 : ℕ) = (3 : ℝ) / 4 ∧
    cSq (ψ 1) = 1 := by
  have htriple : ((1 : ZMod 3) + 1) + 1 = 0 := by decide
  have hcube : ψ 1 ^ (3 : ℕ) = 1 := by
    have htwo := hadd 1 1
    have hthree := hadd (1 + 1) 1
    rw [htriple, hzero, htwo] at hthree
    simpa [pow_succ, pow_zero] using hthree.symm
  have hcyclo : ψ 1 ^ (2 : ℕ) + ψ 1 + 1 = 0 := by
    have hfac : (ψ 1 - 1) * (ψ 1 ^ (2 : ℕ) + ψ 1 + 1) = 0 := by
      calc
        (ψ 1 - 1) * (ψ 1 ^ (2 : ℕ) + ψ 1 + 1) = ψ 1 ^ (3 : ℕ) - 1 := by ring
        _ = 0 := by rw [hcube, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hnorm_cube : (cSq (ψ 1)) ^ (3 : ℕ) = 1 := by
    have hc : cSq (ψ 1 ^ (3 : ℕ)) = 1 := by
      rw [hcube]
      unfold cSq
      norm_num
    have hm : cSq (ψ 1 ^ (3 : ℕ)) = (cSq (ψ 1)) ^ (3 : ℕ) := by
      simp only [pow_succ, pow_zero, one_mul, cSq_mul]
    linarith
  have hnorm : cSq (ψ 1) = 1 := by
    have hnn := cSq_nonneg (ψ 1)
    have hsub : (cSq (ψ 1) - 1) * ((cSq (ψ 1)) ^ (2 : ℕ) + cSq (ψ 1) + 1) = 0 := by
      nlinarith only [hnorm_cube]
    rcases mul_eq_zero.mp hsub with hleft | hright
    · linarith
    · exfalso; nlinarith only [hnn, hright]
  let x := (ψ 1).re
  let y := (ψ 1).im
  have hxy_norm : x * x + y * y = 1 := hnorm
  have hre_zero : x * x - y * y + x + 1 = 0 := by
    have := congrArg Complex.re hcyclo
    simpa [x, y, sq] using this
  have him_zero : 2 * x * y + y = 0 := by
    have h0 := congrArg Complex.im hcyclo
    simp only [Complex.zero_im] at h0
    have him_exp : (ψ 1 ^ (2 : ℕ) + ψ 1 + 1).im = x * y + y * x + y := by
      simp [x, y, sq]
    linarith
  have hy_ne : y ≠ 0 := by
    intro hyz
    have hx_eq : x * x + x + 1 = 0 := by nlinarith only [hre_zero, hyz]
    nlinarith only [hx_eq, sq_nonneg (x + (1 : ℝ) / 2)]
  have hfac_im : y * (2 * x + 1) = 0 := by linarith
  have hx_val : x = -(1 : ℝ) / 2 := by
    have hlin := (mul_eq_zero.mp hfac_im).resolve_left hy_ne
    linarith
  have hy_sq : y ^ (2 : ℕ) = (3 : ℝ) / 4 := by
    nlinarith only [hxy_norm, hx_val]
  have hmul_inv : ψ (-1) * ψ 1 = 1 := by
    rw [← hadd (-1) 1, neg_add_cancel, hzero]
  have hpsi_ne_zero : ψ 1 ≠ 0 := by
    intro hz
    rw [hz] at hnorm
    unfold cSq at hnorm
    norm_num at hnorm
  have hconj_mul : cConj (ψ 1) * ψ 1 = 1 := by
    rw [cConj_mul_self, hnorm]
    rfl
  have hneg_eq : ψ (-1) = cConj (ψ 1) :=
    mul_right_cancel₀ hpsi_ne_zero (hmul_inv.trans hconj_mul.symm)
  refine ⟨hx_val, ?_, hy_sq, ?_, hnorm⟩
  · rw [hneg_eq]; exact hx_val
  · rw [hneg_eq]; simp only [cConj]; nlinarith only [hy_sq]

/-! ## Section 2: Signed Column Probes, Phase Encoding, and Signal Lower Bound (Lemma 3) -/

/-- Domain `Ω = indepCubeTuples n k × BoolCube k` of ordered linearly independent `k`-tuples of
columns together with `k` independent `{±1}` signs. -/
def probeDomain (n k : ℕ) : Finset ((Fin k → BoolCube n) × BoolCube k) :=
  indepCubeTuples n k ×ˢ (Finset.univ : Finset (BoolCube k))

theorem card_probeDomain (n k : ℕ) :
    (probeDomain n k).card = (indepCubeTuples n k).card * 2 ^ k := by
  unfold probeDomain
  rw [Finset.card_product, Finset.card_univ, card_boolCube]

theorem indepCubeTuples_nonempty {n k : ℕ} (hkn : k ≤ n) :
    (indepCubeTuples n k).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hc := card_indepCubeTuples n k
  rw [hemp, Finset.card_empty] at hc
  have hpos : 0 < ∏ j ∈ Finset.range k, (2 ^ n - 2 ^ j) := by
    refine Finset.prod_pos ?_
    intro j hj
    have hjn : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) hkn
    have hpow : 2 ^ j < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hjn
    omega
  omega

theorem probeDomain_nonempty {n k : ℕ} (hkn : k ≤ n) :
    (probeDomain n k).Nonempty :=
  (indepCubeTuples_nonempty hkn).product ⟨cubeZero k, Finset.mem_univ _⟩

/-- Signed `k`-sparse probe vector `a_{(ys, eps)} = ∑_{j < k} ε_j e_{ys j} ∈ (ZMod 3)^{BoolCube n}`. -/
def probeVec {n k : ℕ} (ys : Fin k → BoolCube n) (eps : BoolCube k) : BoolCube n → ZMod 3 :=
  fun y => ∑ j : Fin k, if y = ys j then ternarySign (eps j) else 0

theorem mulVec_probeVec {n k : ℕ}
    (A : Matrix (BoolCube n) (BoolCube n) (ZMod 3))
    (ys : Fin k → BoolCube n) (eps : BoolCube k) (x : BoolCube n) :
    A.mulVec (probeVec ys eps) x = ∑ j : Fin k, ternarySign (eps j) * A x (ys j) := by
  unfold Matrix.mulVec dotProduct probeVec
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hite : ∀ y : BoolCube n,
      A x y * (if y = ys j then ternarySign (eps j) else 0) =
        if y = ys j then ternarySign (eps j) * A x (ys j) else 0 := by
    intro y
    split_ifs with hy
    · subst hy; ring
    · ring
  simp [hite]

/-- Normalized complex phase encoding `enc(v)_x = 2 ^ (-n / 2) * ω ^ {v x}` in `ℂ^{BoolCube n}`. -/
noncomputable def phaseEncode {n : ℕ} (v : BoolCube n → ZMod 3) : BoolCube n → ℂ :=
  fun x => ⟨1 / Real.sqrt ((2 : ℝ) ^ n), 0⟩ * ternaryPhase (v x)

theorem cNormSqVec_phaseEncode {n : ℕ} (v : BoolCube n → ZMod 3) :
    cNormSqVec (phaseEncode v) = 1 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsq_scale : cSq (⟨1 / Real.sqrt ((2 : ℝ) ^ n), 0⟩ : ℂ) = 1 / (2 : ℝ) ^ n := by
    unfold cSq
    dsimp
    have hsqrt_sq : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n :=
      Real.mul_self_sqrt hpow_pos.le
    have hsqrt_ne : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpow_pos)
    field_simp [hsqrt_ne]
    linarith
  unfold cNormSqVec phaseEncode
  have hterm : ∀ x : BoolCube n,
      cSq (⟨1 / Real.sqrt ((2 : ℝ) ^ n), 0⟩ * ternaryPhase (v x)) = 1 / (2 : ℝ) ^ n := by
    intro x
    rw [cSq_mul, hsq_scale, cSq_ternaryPhase, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, card_boolCube, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp [ne_of_gt hpow_pos]

theorem cInner_phaseEncode {n : ℕ} (u v : BoolCube n → ZMod 3) :
    cInner (phaseEncode u) (phaseEncode v) =
      ⟨1 / (2 : ℝ) ^ n, 0⟩ * ∑ x : BoolCube n, ternaryPhase (v x - u x) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hscale_mul :
      cConj (⟨1 / Real.sqrt ((2 : ℝ) ^ n), 0⟩ : ℂ) * ⟨1 / Real.sqrt ((2 : ℝ) ^ n), 0⟩ =
        ⟨1 / (2 : ℝ) ^ n, 0⟩ := by
    have hsqrt_sq : (Real.sqrt ((2 : ℝ) ^ n)) ^ (2 : ℕ) = (2 : ℝ) ^ n :=
      Real.sq_sqrt hpow_pos.le
    have hsqrt_ne : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpow_pos)
    ext
    · simp only [cConj, Complex.mul_re]
      field_simp [hsqrt_ne]
      rw [hsqrt_sq]
      ring
    · simp [cConj]
  unfold cInner phaseEncode
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [cConj_mul, ternaryPhase_sub]
  calc
    (cConj ⟨1 / Real.sqrt ((2 : ℝ) ^ n), 0⟩ * cConj (ternaryPhase (u x))) *
        (⟨1 / Real.sqrt ((2 : ℝ) ^ n), 0⟩ * ternaryPhase (v x))
      = (cConj ⟨1 / Real.sqrt ((2 : ℝ) ^ n), 0⟩ * ⟨1 / Real.sqrt ((2 : ℝ) ^ n), 0⟩) *
          (cConj (ternaryPhase (u x)) * ternaryPhase (v x)) := by ring
    _ = ⟨1 / (2 : ℝ) ^ n, 0⟩ * (cConj (ternaryPhase (u x)) * ternaryPhase (v x)) := by
          rw [hscale_mul]

theorem card_image_phaseEncode_probe_le {n k r : ℕ}
    {L : Matrix (BoolCube n) (BoolCube n) (ZMod 3)} (hr : L.rank ≤ r) :
    ∀ [DecidableEq (BoolCube n → ℂ)],
      ((probeDomain n k).image
        (fun α => phaseEncode (L.mulVec (probeVec α.1 α.2)))).card ≤ 3 ^ r := by
  intro _
  have hcomp :
      (probeDomain n k).image (fun α => phaseEncode (L.mulVec (probeVec α.1 α.2))) =
        ((probeDomain n k).image (fun α => L.mulVec (probeVec α.1 α.2))).image phaseEncode := by
    rw [Finset.image_image]
    rfl
  rw [hcomp]
  have hfirst := Finset.card_image_le
    (s := (probeDomain n k).image (fun α => L.mulVec (probeVec α.1 α.2))) (f := phaseEncode)
  have hsecond := card_image_mulVec_le_pow L hr (probeDomain n k)
    (fun α => probeVec α.1 α.2)
  have hcard_ternary : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  rw [hcard_ternary] at hsecond
  exact le_trans hfirst hsecond

private theorem complex_finset_sum_re {α : Type*} (S : Finset α) (f : α → ℂ) :
    (∑ a ∈ S, f a).re = ∑ a ∈ S, (f a).re := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; simp [ih]

/-- **Alman Lemma 3 (Signal Survival Under Arbitrary Matrix Corruptions)**:
For even `k = 2 * h` with `2 * h ≤ n` and any `L : Matrix (BoolCube n) (BoolCube n) (ZMod 3)` at
normalized Hamming distance `δ = matrixMismatchCard (walshHadamard (ZMod 3) n) L / 2 ^ (2 * n)`,
whenever `0 ≤ (1 - (3 / 2) * δ) ^ (2 * h) - 2 ^ (2 * h) / 2 ^ n`, the expected real correlation
between `q α = phaseEncode (L a_α)` and `p α = phaseEncode (H_n a_α)` on `probeDomain n (2 * h)`
is at least `(1 - (3 / 2) * δ) ^ (2 * h) - 2 ^ (2 * h) / 2 ^ n`. -/
theorem probe_signal_real_expectation_ge {n h : ℕ} (hhn : 2 * h ≤ n)
    (L : Matrix (BoolCube n) (BoolCube n) (ZMod 3))
    (hsig_nn :
      0 ≤ (1 - ((3 : ℝ) / 2) *
            ((matrixMismatchCard (walshHadamard (ZMod 3) n) L : ℝ) / ((2 : ℝ) ^ (2 * n)))) ^
              (2 * h) - (2 : ℝ) ^ (2 * h) / (2 : ℝ) ^ n) :
    let k := 2 * h
    let H := walshHadamard (ZMod 3) n
    let δ : ℝ := (matrixMismatchCard H L : ℝ) / ((2 : ℝ) ^ (2 * n))
    let p : (Fin k → BoolCube n) × BoolCube k → (BoolCube n → ℂ) :=
      fun α => phaseEncode (H.mulVec (probeVec α.1 α.2))
    let q : (Fin k → BoolCube n) × BoolCube k → (BoolCube n → ℂ) :=
      fun α => phaseEncode (L.mulVec (probeVec α.1 α.2))
    (1 - ((3 : ℝ) / 2) * δ) ^ k - (2 : ℝ) ^ k / (2 : ℝ) ^ n ≤
      (∑ α ∈ probeDomain n k, (cInner (q α) (p α)).re) / ((probeDomain n k).card : ℝ) := by
  intro k H δ p q
  classical
  let N : ℝ := (2 : ℝ) ^ n
  have hN_pos : 0 < N := by dsimp [N]; positivity
  let z : (Fin k → BoolCube n) → BoolCube k → ℝ :=
    fun ys eps => (cInner (q (ys, eps)) (p (ys, eps))).re
  have hz_formula : ∀ (ys : Fin k → BoolCube n) (eps : BoolCube k),
      z ys eps =
        (1 / N) * ∑ x : BoolCube n,
          (∏ j : Fin k, ternaryPhase (ternarySign (eps j) * (H x (ys j) - L x (ys j)))).re := by
    intro ys eps
    dsimp [z, p, q]
    rw [cInner_phaseEncode]
    have hre_scale : ∀ w : ℂ, ((⟨1 / N, 0⟩ : ℂ) * w).re = (1 / N) * w.re := fun w => by simp
    change ((⟨1 / N, 0⟩ : ℂ) * _).re = _
    rw [hre_scale, complex_finset_sum_re]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [mulVec_probeVec, mulVec_probeVec, ← Finset.sum_sub_distrib]
    have hsub_term :
        (∑ j : Fin k, (ternarySign (eps j) * H x (ys j) - ternarySign (eps j) * L x (ys j))) =
          ∑ j : Fin k, ternarySign (eps j) * (H x (ys j) - L x (ys j)) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hsub_term, ternaryPhase_sum]
  have hz_le_one : ∀ (ys : Fin k → BoolCube n) (eps : BoolCube k), z ys eps ≤ 1 := by
    intro ys eps
    dsimp [z, p, q]
    rw [cInner_phaseEncode]
    have hsum_re :
        (∑ x : BoolCube n, ternaryPhase
            (H.mulVec (probeVec ys eps) x - L.mulVec (probeVec ys eps) x)).re ≤ N := by
      rw [complex_finset_sum_re]
      calc
        ∑ x : BoolCube n,
            (ternaryPhase (H.mulVec (probeVec ys eps) x - L.mulVec (probeVec ys eps) x)).re
          ≤ ∑ _x : BoolCube n, (1 : ℝ) :=
            Finset.sum_le_sum (fun _ _ => ternaryPhase_re_le_one _)
        _ = N := by simp [N]
    have hre_scale : ∀ w : ℂ, ((⟨1 / N, 0⟩ : ℂ) * w).re = (1 / N) * w.re := fun w => by simp
    change ((⟨1 / N, 0⟩ : ℂ) * _).re ≤ 1
    rw [hre_scale]
    calc
      (1 / N) * (∑ x : BoolCube n, ternaryPhase _).re ≤ (1 / N) * N :=
        mul_le_mul_of_nonneg_left hsum_re (by positivity)
      _ = 1 := one_div_mul_cancel (ne_of_gt hN_pos)
  let rowMismatch : BoolCube n → ℕ :=
    fun x => ((Finset.univ : Finset (BoolCube n)).filter (fun y => H x y ≠ L x y)).card
  have hsum_rowMismatch : (∑ x : BoolCube n, rowMismatch x) = matrixMismatchCard H L := by
    dsimp [rowMismatch]
    unfold matrixMismatchCard
    have hprod :
        ((Finset.univ : Finset (BoolCube n × BoolCube n)).filter
            (fun pair => H pair.1 pair.2 ≠ L pair.1 pair.2)) =
          (Finset.univ : Finset (BoolCube n)).biUnion (fun x =>
            ((Finset.univ : Finset (BoolCube n)).filter (fun y => H x y ≠ L x y)).image
              (fun y => (x, y))) := by
      ext ⟨x, y⟩
      simp
    rw [hprod, Finset.card_biUnion]
    · refine Finset.sum_congr rfl ?_
      intro x _
      rw [Finset.card_image_of_injective _ (fun _ _ hEq => congrArg Prod.snd hEq)]
    · intro x_left _ x_right _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro pair hp_left hp_right
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp_left
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp_right
      exact hne (congrArg Prod.fst hEq).symm
  have hfull_sum :
      ∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k, z ys eps =
        (1 / N) * ∑ x : BoolCube n,
          ((2 * N : ℝ) ^ k) * (1 - ((3 : ℝ) / 2) * ((rowMismatch x : ℝ) / N)) ^ k := by
    have hpull_one :
        ∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k,
            (1 / N) * ∑ x : BoolCube n,
              (∏ j : Fin k, ternaryPhase (ternarySign (eps j) * (H x (ys j) - L x (ys j)))).re =
          (1 / N) * ∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k, ∑ x : BoolCube n,
              (∏ j : Fin k, ternaryPhase (ternarySign (eps j) * (H x (ys j) - L x (ys j)))).re := by
      calc
        ∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k,
            (1 / N) * ∑ x : BoolCube n,
              (∏ j : Fin k, ternaryPhase (ternarySign (eps j) * (H x (ys j) - L x (ys j)))).re
          = ∑ ys : Fin k → BoolCube n,
              (1 / N) * ∑ eps : BoolCube k, ∑ x : BoolCube n,
                (∏ j : Fin k, ternaryPhase (ternarySign (eps j) * (H x (ys j) - L x (ys j)))).re :=
            Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
        _ = (1 / N) * ∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k, ∑ x : BoolCube n,
              (∏ j : Fin k, ternaryPhase (ternarySign (eps j) * (H x (ys j) - L x (ys j)))).re :=
            (Finset.mul_sum _ _ _).symm
    have hswap_three :
        (∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k, ∑ x : BoolCube n,
            (∏ j : Fin k, ternaryPhase (ternarySign (eps j) * (H x (ys j) - L x (ys j)))).re) =
          ∑ x : BoolCube n, ∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k,
            (∏ j : Fin k, ternaryPhase (ternarySign (eps j) * (H x (ys j) - L x (ys j)))).re := by
      calc
        _ = ∑ ys : Fin k → BoolCube n, ∑ x : BoolCube n, ∑ eps : BoolCube k,
              (∏ j : Fin k, ternaryPhase (ternarySign (eps j) * (H x (ys j) - L x (ys j)))).re :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    simp_rw [hz_formula]
    rw [hpull_one, hswap_three]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro x _
    have hsingle_sum :
        (∑ y : BoolCube n, ∑ b : Bool, ternaryPhase (ternarySign b * (H x y - L x y))) =
          ⟨(2 * N) * (1 - ((3 : ℝ) / 2) * ((rowMismatch x : ℝ) / N)), 0⟩ := by
      have hinner : ∀ y : BoolCube n,
          (∑ b : Bool, ternaryPhase (ternarySign b * (H x y - L x y))) =
            if H x y = L x y then ⟨2, 0⟩ else ⟨-1, 0⟩ := by
        intro y
        rw [Fintype.sum_bool]
        have := ternaryPhase_sign_sum (H x y - L x y)
        rw [add_comm]
        simpa [sub_eq_zero] using this
      simp_rw [hinner]
      let S_ne := (Finset.univ : Finset (BoolCube n)).filter (fun y => H x y ≠ L x y)
      let S_eq := (Finset.univ : Finset (BoolCube n)).filter (fun y => H x y = L x y)
      have hcard_part : S_ne.card + S_eq.card = 2 ^ n := by
        have hu : S_ne ∪ S_eq = Finset.univ := by ext y; simp [S_ne, S_eq]; tauto
        have hd : Disjoint S_ne S_eq := by
          rw [Finset.disjoint_left]
          intro y hleft hright
          exact (Finset.mem_filter.mp hleft).2 (Finset.mem_filter.mp hright).2
        have hc := Finset.card_union_of_disjoint hd
        rw [hu, Finset.card_univ, card_boolCube] at hc
        exact hc.symm
      have hsplit_sum :
          (∑ y : BoolCube n, if H x y = L x y then (⟨2, 0⟩ : ℂ) else ⟨-1, 0⟩) =
            (∑ y ∈ S_ne, (⟨-1, 0⟩ : ℂ)) + ∑ y ∈ S_eq, (⟨2, 0⟩ : ℂ) := by
        have hu : (Finset.univ : Finset (BoolCube n)) = S_ne ∪ S_eq := by
          ext y; simp [S_ne, S_eq]; tauto
        have hd : Disjoint S_ne S_eq := by
          rw [Finset.disjoint_left]
          intro y hleft hright
          exact (Finset.mem_filter.mp hleft).2 (Finset.mem_filter.mp hright).2
        conv_lhs => rw [hu]
        rw [Finset.sum_union hd]
        congr 1
        · refine Finset.sum_congr rfl (fun y hy => by simp [(Finset.mem_filter.mp hy).2])
        · refine Finset.sum_congr rfl (fun y hy => by simp [(Finset.mem_filter.mp hy).2])
      rw [hsplit_sum]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard_eq_real : (S_eq.card : ℝ) = N - (rowMismatch x : ℝ) := by
        have hcast : (S_ne.card : ℝ) + (S_eq.card : ℝ) = N := by
          dsimp [N]
          exact_mod_cast hcard_part
        dsimp [rowMismatch, S_ne] at hcast ⊢
        linarith
      ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
          mul_zero, sub_zero]
        dsimp [rowMismatch, S_ne] at hcard_eq_real ⊢
        rw [hcard_eq_real]
        field_simp [ne_of_gt hN_pos]
        ring
      · simp
    have hprod_expand :
        (∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k,
            ∏ j : Fin k, ternaryPhase (ternarySign (eps j) * (H x (ys j) - L x (ys j)))) =
          ∏ _j : Fin k,
            (∑ y : BoolCube n, ∑ b : Bool, ternaryPhase (ternarySign b * (H x y - L x y))) := by
      have step_inner : ∀ ys : Fin k → BoolCube n,
          (∑ eps : BoolCube k,
              ∏ j : Fin k, ternaryPhase (ternarySign (eps j) * (H x (ys j) - L x (ys j)))) =
            ∏ j : Fin k, ∑ b : Bool, ternaryPhase (ternarySign b * (H x (ys j) - L x (ys j))) := by
        intro ys
        exact (Fintype.prod_sum (fun (j : Fin k) (b : Bool) =>
          ternaryPhase (ternarySign b * (H x (ys j) - L x (ys j))))).symm
      simp_rw [step_inner]
      exact (Fintype.prod_sum (fun (_ : Fin k) (y : BoolCube n) =>
        ∑ b : Bool, ternaryPhase (ternarySign b * (H x y - L x y)))).symm
    have hsr_two :
        ∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k,
            (∏ j : Fin k, ternaryPhase (ternarySign (eps j) * (H x (ys j) - L x (ys j)))).re =
          (∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k,
            ∏ j : Fin k, ternaryPhase (ternarySign (eps j) * (H x (ys j) - L x (ys j)))).re := by
      simp_rw [← complex_finset_sum_re]
    rw [hsr_two, hprod_expand, hsingle_sum]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow_re : ∀ (m : ℕ) (r : ℝ), ((⟨r, 0⟩ : ℂ) ^ m).re = r ^ m := by
      intro m r
      induction m with
      | zero => simp
      | succ m' ih => rw [pow_succ, pow_succ]; simp [ih]
    rw [hpow_re, mul_pow]
  have hjensen :
      ((1 - ((3 : ℝ) / 2) * δ) ^ k) * ((2 * N) ^ k) ≤
        ∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k, z ys eps := by
    rw [hfull_sum]
    have hpull :
        (1 / N) * ∑ x : BoolCube n,
            ((2 * N : ℝ) ^ k) * (1 - ((3 : ℝ) / 2) * ((rowMismatch x : ℝ) / N)) ^ k =
          ((2 * N) ^ k) *
            ((∑ x ∈ (Finset.univ : Finset (BoolCube n)),
                (1 - ((3 : ℝ) / 2) * ((rowMismatch x : ℝ) / N)) ^ (2 * h)) /
              ((Finset.univ : Finset (BoolCube n)).card : ℝ)) := by
      have hcard_univ : ((Finset.univ : Finset (BoolCube n)).card : ℝ) = N := by
        simp [N]
      rw [hcard_univ, ← Finset.mul_sum]
      dsimp [k]
      ring
    rw [hpull]
    have hmean_eq :
        (∑ x ∈ (Finset.univ : Finset (BoolCube n)),
            (1 - ((3 : ℝ) / 2) * ((rowMismatch x : ℝ) / N))) /
          ((Finset.univ : Finset (BoolCube n)).card : ℝ) =
        1 - ((3 : ℝ) / 2) * δ := by
      have hcard_univ : ((Finset.univ : Finset (BoolCube n)).card : ℝ) = N := by
        simp [N]
      rw [hcard_univ, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      rw [Finset.sum_const, Finset.card_univ, card_boolCube]
      simp only [nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      have hcast_sum : (∑ x : BoolCube n, (rowMismatch x : ℝ)) = (matrixMismatchCard H L : ℝ) := by
        exact_mod_cast hsum_rowMismatch
      rw [hcast_sum]
      dsimp [δ, N]
      have hNsq : ((2 : ℝ) ^ n) * ((2 : ℝ) ^ n) = (2 : ℝ) ^ (2 * n) := by
        rw [← pow_add, two_mul]
      field_simp [ne_of_gt hN_pos]
      rw [← hNsq]
      ring
    have hne_univ : (Finset.univ : Finset (BoolCube n)).Nonempty :=
      ⟨cubeZero n, Finset.mem_univ _⟩
    have heven := even_pow_mean_le hne_univ
      (fun x => 1 - ((3 : ℝ) / 2) * ((rowMismatch x : ℝ) / N)) h
    rw [hmean_eq] at heven
    dsimp [k]
    calc
      ((1 - ((3 : ℝ) / 2) * δ) ^ (2 * h)) * ((2 * N) ^ (2 * h))
        = ((2 * N) ^ (2 * h)) * ((1 - ((3 : ℝ) / 2) * δ) ^ (2 * h)) := mul_comm _ _
      _ ≤ ((2 * N) ^ (2 * h)) *
            ((∑ x ∈ (Finset.univ : Finset (BoolCube n)),
                (1 - ((3 : ℝ) / 2) * ((rowMismatch x : ℝ) / N)) ^ (2 * h)) /
              ((Finset.univ : Finset (BoolCube n)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left heven (by positivity)
  let Ind := indepCubeTuples n k
  let Comp := (Finset.univ : Finset (Fin k → BoolCube n)) \ Ind
  have hInd_sub : Ind ⊆ Finset.univ := Finset.subset_univ _
  have hsplit_tuples :
      ∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k, z ys eps =
        (∑ α ∈ probeDomain n k, z α.1 α.2) +
          ∑ ys ∈ Comp, ∑ eps : BoolCube k, z ys eps := by
    have hu : (Finset.univ : Finset (Fin k → BoolCube n)) = Ind ∪ Comp := by
      ext ys
      simp only [Comp, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact iff_of_true trivial (em (ys ∈ Ind))
    have hd : Disjoint Ind Comp := Finset.disjoint_sdiff
    conv_lhs => rw [hu]
    rw [Finset.sum_union hd]
    congr 1
    unfold probeDomain
    rw [Finset.sum_product]
  have hcomp_le :
      ∑ ys ∈ Comp, ∑ eps : BoolCube k, z ys eps ≤ (Comp.card : ℝ) * (2 : ℝ) ^ k := by
    calc
      ∑ ys ∈ Comp, ∑ eps : BoolCube k, z ys eps
        ≤ ∑ _ys ∈ Comp, ∑ _eps : BoolCube k, (1 : ℝ) :=
          Finset.sum_le_sum (fun ys _ => Finset.sum_le_sum (fun eps _ => hz_le_one ys eps))
      _ = (Comp.card : ℝ) * (2 : ℝ) ^ k := by simp
  have hComp_card_le : (Comp.card : ℝ) ≤ ((2 : ℝ) ^ k / N) * (N ^ k) := by
    have hcc : Comp.card = (Finset.univ : Finset (Fin k → BoolCube n)).card - Ind.card := by
      dsimp [Comp]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hInd_sub, Finset.card_univ]
    have hle_card' : Ind.card ≤ (Finset.univ : Finset (Fin k → BoolCube n)).card :=
      Finset.card_le_card hInd_sub
    have huniv_card : ((Finset.univ : Finset (Fin k → BoolCube n)).card : ℝ) = N ^ k := by
      rw [Finset.card_univ, Fintype.card_pi_const, card_boolCube]
      simp [N]
    have hcast_comp : (Comp.card : ℝ) = N ^ k - (Ind.card : ℝ) := by
      rw [hcc, Nat.cast_sub hle_card', huniv_card]
    rw [hcast_comp]
    exact nonIndep_tuples_card_le n k
  have hΩ_card : ((probeDomain n k).card : ℝ) = (Ind.card : ℝ) * (2 : ℝ) ^ k := by
    exact_mod_cast card_probeDomain n k
  have hInd_pos : (0 : ℝ) < Ind.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (indepCubeTuples_nonempty hhn))
  have hInd_le_Nk : (Ind.card : ℝ) ≤ N ^ k := by
    have hle := Finset.card_le_card hInd_sub
    have huniv : ((Finset.univ : Finset (Fin k → BoolCube n)).card : ℝ) = N ^ k := by
      simp [N]
    rw [← huniv]
    exact_mod_cast hle
  have hpow_k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hΩ_pos : (0 : ℝ) < (probeDomain n k).card := by rw [hΩ_card]; positivity
  have hdiff :
      ((1 - ((3 : ℝ) / 2) * δ) ^ k - (2 : ℝ) ^ k / N) * ((Ind.card : ℝ) * (2 : ℝ) ^ k) ≤
        ∑ α ∈ probeDomain n k, z α.1 α.2 := by
    have hmul_pow : (2 * N) ^ k = (2 : ℝ) ^ k * N ^ k := mul_pow 2 N k
    have hstep_one : ((1 - ((3 : ℝ) / 2) * δ) ^ k - (2 : ℝ) ^ k / N) * N ^ k ≤
        (1 - ((3 : ℝ) / 2) * δ) ^ k * N ^ k - (Comp.card : ℝ) := by
      nlinarith only [hComp_card_le]
    have hsig_nn' : 0 ≤ (1 - ((3 : ℝ) / 2) * δ) ^ k - (2 : ℝ) ^ k / N := hsig_nn
    have hstep_two : ((1 - ((3 : ℝ) / 2) * δ) ^ k - (2 : ℝ) ^ k / N) * (Ind.card : ℝ) ≤
        ((1 - ((3 : ℝ) / 2) * δ) ^ k - (2 : ℝ) ^ k / N) * N ^ k :=
      mul_le_mul_of_nonneg_left hInd_le_Nk hsig_nn'
    calc
      ((1 - ((3 : ℝ) / 2) * δ) ^ k - (2 : ℝ) ^ k / N) * ((Ind.card : ℝ) * (2 : ℝ) ^ k)
        = (((1 - ((3 : ℝ) / 2) * δ) ^ k - (2 : ℝ) ^ k / N) * (Ind.card : ℝ)) * (2 : ℝ) ^ k := by
            ring
      _ ≤ (((1 - ((3 : ℝ) / 2) * δ) ^ k * N ^ k - (Comp.card : ℝ))) * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (le_trans hstep_two hstep_one) hpow_k_pos.le
      _ = ((1 - ((3 : ℝ) / 2) * δ) ^ k) * ((2 * N) ^ k) - (Comp.card : ℝ) * (2 : ℝ) ^ k := by
            rw [hmul_pow]; ring
      _ ≤ (∑ ys : Fin k → BoolCube n, ∑ eps : BoolCube k, z ys eps) -
            (∑ ys ∈ Comp, ∑ eps : BoolCube k, z ys eps) :=
            sub_le_sub hjensen hcomp_le
      _ = ∑ α ∈ probeDomain n k, z α.1 α.2 := by linarith [hsplit_tuples]
  rw [le_div_iff₀ hΩ_pos, hΩ_card]
  exact hdiff

/-! ## Section 3: Exact Plancherel Walsh–Fourier Expansion, Overlap Moment Bound, and Master Criterion -/

/-- Exact Walsh–Fourier coefficient `c_ε(u) = ∏_{j < k} (if u j then i * ε_j * √3 / 2 else -1 / 2)`. -/
noncomputable def probeFourierCoeff {k : ℕ} (eps u : BoolCube k) : ℂ :=
  ∏ j : Fin k,
    if u j then ⟨0, realBoolSign (eps j) * (Real.sqrt 3 / 2)⟩
    else ⟨-(1 : ℝ) / 2, 0⟩

theorem cSq_probeFourierCoeff {k : ℕ} (eps u : BoolCube k) :
    cSq (probeFourierCoeff eps u) = bernoulliThreeQuartersPMF u := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  unfold probeFourierCoeff bernoulliThreeQuartersPMF
  rw [cSq_prod]
  refine Finset.prod_congr rfl ?_
  intro j _
  cases u j
  · simp only [Bool.false_eq_true, ↓reduceIte, cSq]
    norm_num
  · simp only [↓reduceIte, cSq]
    have hs := realBoolSign_mul_self (eps j)
    nlinarith only [hsq, hs]

/-- Orthonormal Walsh character vector `χ_w(x) = (-1)^{|x ∧ w|} / √(2 ^ n)` in `ℂ^{BoolCube n}`. -/
noncomputable def walshCharComplex {n : ℕ} (w : BoolCube n) : BoolCube n → ℂ :=
  fun x => ⟨((-1 : ℝ) ^ hammingOverlap x w) / Real.sqrt ((2 : ℝ) ^ n), 0⟩

theorem cInner_walshCharComplex {n : ℕ} (w w' : BoolCube n) :
    cInner (walshCharComplex w) (walshCharComplex w') = if w = w' then 1 else 0 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsqrt_sq : (Real.sqrt ((2 : ℝ) ^ n)) ^ (2 : ℕ) = (2 : ℝ) ^ n :=
    Real.sq_sqrt hpow_pos.le
  have hsqrt_ne : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpow_pos)
  have horth_mat := congr_fun (congr_fun (walshHadamard_mul_self ℝ n) w) w'
  simp only [Matrix.mul_apply, walshHadamard, Matrix.of_apply, hammingOverlap_comm w] at horth_mat
  unfold cInner walshCharComplex
  have hterm : ∀ x : BoolCube n,
      cConj ⟨((-1 : ℝ) ^ hammingOverlap x w) / Real.sqrt ((2 : ℝ) ^ n), 0⟩ *
        ⟨((-1 : ℝ) ^ hammingOverlap x w') / Real.sqrt ((2 : ℝ) ^ n), 0⟩ =
      ⟨(1 / (2 : ℝ) ^ n) * (((-1 : ℝ) ^ hammingOverlap x w) * ((-1 : ℝ) ^ hammingOverlap x w')),
        0⟩ := by
    intro x
    ext
    · simp only [cConj, Complex.mul_re]
      field_simp [hsqrt_ne]
      rw [hsqrt_sq]
      ring
    · simp [cConj]
  simp_rw [hterm]
  ext
  · rw [complex_finset_sum_re]
    simp only [← Finset.mul_sum]
    rw [horth_mat]
    by_cases hEq : w = w'
    · subst hEq
      simp [ne_of_gt hpow_pos]
    · simp [hEq]
  · have him : ∀ (S : Finset (BoolCube n)) (f : BoolCube n → ℝ),
        (∑ x ∈ S, (⟨f x, 0⟩ : ℂ)).im = 0 := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha]; simp [ih]
    rw [him]
    split_ifs <;> simp

theorem neg_one_pow_hammingOverlap_eq_prod {n : ℕ} (x w : BoolCube n) :
    (-1 : ℝ) ^ hammingOverlap x w =
      ∏ i : Fin n, (if (x i && w i) = true then (-1 : ℝ) else 1) := by
  have hset :
      boolSupport x ∩ boolSupport w =
        (Finset.univ : Finset (Fin n)).filter (fun i => (x i && w i) = true) := by
    ext i
    simp [boolSupport]
  unfold hammingOverlap
  rw [hset, Finset.prod_ite]
  simp

theorem neg_one_pow_hammingOverlap_zero {n : ℕ} (x : BoolCube n) :
    (-1 : ℝ) ^ hammingOverlap x (cubeZero n) = 1 := by
  rw [neg_one_pow_hammingOverlap_eq_prod]
  simp [cubeZero]

theorem neg_one_pow_hammingOverlap_xor {n : ℕ} (x y z : BoolCube n) :
    (-1 : ℝ) ^ hammingOverlap x (cubeXor y z) =
      ((-1 : ℝ) ^ hammingOverlap x y) * ((-1 : ℝ) ^ hammingOverlap x z) := by
  rw [neg_one_pow_hammingOverlap_eq_prod, neg_one_pow_hammingOverlap_eq_prod,
    neg_one_pow_hammingOverlap_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  unfold cubeXor
  cases x i <;> cases y i <;> cases z i <;> norm_num

theorem neg_one_pow_hammingOverlap_tupleSpanVec {n : ℕ} :
    ∀ {k : ℕ} (x : BoolCube n) (ys : Fin k → BoolCube n) (u : BoolCube k),
      (-1 : ℝ) ^ hammingOverlap x (tupleSpanVec ys u) =
        ∏ j : Fin k, (if u j then (-1 : ℝ) ^ hammingOverlap x (ys j) else 1)
  | 0, x, ys, u => by
      have hu_eq : u = cubeZero 0 := Subsingleton.elim _ _
      rw [hu_eq, tupleSpanVec_zero, neg_one_pow_hammingOverlap_zero]
      simp
  | k + 1, x, ys, u => by
      have hsnoc_ys : ys = Fin.snoc (Fin.init ys) (ys (Fin.last k)) :=
        (Fin.snoc_init_self ys).symm
      have hsnoc_u : u = Fin.snoc (Fin.init u) (u (Fin.last k)) :=
        (Fin.snoc_init_self u).symm
      conv_lhs => rw [hsnoc_ys, hsnoc_u]
      rw [tupleSpanVec_snoc, Fin.prod_univ_castSucc]
      have ih := neg_one_pow_hammingOverlap_tupleSpanVec x (Fin.init ys) (Fin.init u)
      have hinit_prod :
          (∏ j : Fin k, (if u j.castSucc then (-1 : ℝ) ^ hammingOverlap x (ys j.castSucc) else 1)) =
            (-1 : ℝ) ^ hammingOverlap x (tupleSpanVec (Fin.init ys) (Fin.init u)) := by
        rw [ih]
        rfl
      rw [hinit_prod]
      cases u (Fin.last k)
      · simp
      · simp [neg_one_pow_hammingOverlap_xor]

private theorem ternaryPhase_signed_neg_one_pow (b : Bool) (m : ℕ) :
    ternaryPhase (ternarySign b * ((-1 : ZMod 3) ^ m)) =
      ⟨-(1 : ℝ) / 2, 0⟩ +
        ⟨0, realBoolSign b * (Real.sqrt 3 / 2)⟩ * ⟨(-1 : ℝ) ^ m, 0⟩ := by
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hz : (-1 : ZMod 3) ^ (r + r) = 1 := Even.neg_one_pow ⟨r, rfl⟩
    have hr : (-1 : ℝ) ^ (r + r) = 1 := Even.neg_one_pow ⟨r, rfl⟩
    rw [hz, hr, mul_one]
    cases b
    · simp only [ternarySign, realBoolSign, Bool.false_eq_true, ↓reduceIte, ternaryPhase_one]
      ext <;> (simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring)
    · simp only [ternarySign, realBoolSign, ↓reduceIte,
        show -(1 : ZMod 3) = 2 by decide, ternaryPhase_two]
      ext <;> (simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring)
  · have hz : (-1 : ZMod 3) ^ (2 * r + 1) = -1 := Odd.neg_one_pow ⟨r, rfl⟩
    have hr : (-1 : ℝ) ^ (2 * r + 1) = -1 := Odd.neg_one_pow ⟨r, rfl⟩
    rw [hz, hr]
    cases b
    · simp only [ternarySign, realBoolSign, Bool.false_eq_true, ↓reduceIte,
        show (1 : ZMod 3) * (-1) = 2 by decide, ternaryPhase_two]
      ext <;> (simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring)
    · simp only [ternarySign, realBoolSign, ↓reduceIte,
        show -(1 : ZMod 3) * (-1) = 1 by decide, ternaryPhase_one]
      ext <;> (simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring)

/-- **Exact Walsh–Fourier Expansion of `p_{(ys, eps)}`**:
`phaseEncode ((walshHadamard (ZMod 3) n).mulVec (probeVec ys eps)) x =
∑ u : BoolCube k, probeFourierCoeff eps u * walshCharComplex (tupleSpanVec ys u) x`. -/
theorem phaseEncode_walshHadamard_probeVec_eq {n k : ℕ}
    (ys : Fin k → BoolCube n) (eps : BoolCube k) (x : BoolCube n) :
    phaseEncode ((walshHadamard (ZMod 3) n).mulVec (probeVec ys eps)) x =
      ∑ u : BoolCube k, probeFourierCoeff eps u * walshCharComplex (tupleSpanVec ys u) x := by
  unfold phaseEncode
  rw [mulVec_probeVec, ternaryPhase_sum]
  have hfactor :
      (∏ j : Fin k,
          ternaryPhase (ternarySign (eps j) * (walshHadamard (ZMod 3) n x (ys j)))) =
        ∑ u : BoolCube k,
          probeFourierCoeff eps u * ⟨(-1 : ℝ) ^ hammingOverlap x (tupleSpanVec ys u), 0⟩ := by
    have hterm : ∀ j : Fin k,
        ternaryPhase (ternarySign (eps j) * (walshHadamard (ZMod 3) n x (ys j))) =
          ∑ b : Bool,
            if b then
              ⟨0, realBoolSign (eps j) * (Real.sqrt 3 / 2)⟩ *
                ⟨(-1 : ℝ) ^ hammingOverlap x (ys j), 0⟩
            else ⟨-(1 : ℝ) / 2, 0⟩ := by
      intro j
      rw [Fintype.sum_bool, add_comm]
      exact ternaryPhase_signed_neg_one_pow (eps j) (hammingOverlap x (ys j))
    simp_rw [hterm]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl ?_
    intro u _
    have hsplit :
        (∏ j : Fin k,
            if u j then
              ⟨0, realBoolSign (eps j) * (Real.sqrt 3 / 2)⟩ *
                ⟨(-1 : ℝ) ^ hammingOverlap x (ys j), 0⟩
            else ⟨-(1 : ℝ) / 2, 0⟩) =
          (∏ j : Fin k,
              if u j then ⟨0, realBoolSign (eps j) * (Real.sqrt 3 / 2)⟩
              else ⟨-(1 : ℝ) / 2, 0⟩) *
            (∏ j : Fin k,
              if u j then (⟨(-1 : ℝ) ^ hammingOverlap x (ys j), 0⟩ : ℂ) else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro j _
      cases u j <;> simp
    rw [hsplit]
    congr 1
    have hreal_prod : ∀ (S : Finset (Fin k)) (g : Fin k → ℝ),
        (∏ j ∈ S, (⟨g j, 0⟩ : ℂ)) = ⟨∏ j ∈ S, g j, 0⟩ := by
      intro S g
      induction S using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ih]
          ext <;> simp
    have hite_real : ∀ j : Fin k,
        (if u j then (⟨(-1 : ℝ) ^ hammingOverlap x (ys j), 0⟩ : ℂ) else 1) =
          ⟨if u j then (-1 : ℝ) ^ hammingOverlap x (ys j) else 1, 0⟩ := by
      intro j
      cases u j <;> rfl
    simp_rw [hite_real]
    rw [hreal_prod, ← neg_one_pow_hammingOverlap_tupleSpanVec x ys u]
  rw [hfactor, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro u _
  unfold walshCharComplex
  have hscale :
      (⟨1 / Real.sqrt ((2 : ℝ) ^ n), 0⟩ : ℂ) *
          ⟨(-1 : ℝ) ^ hammingOverlap x (tupleSpanVec ys u), 0⟩ =
        ⟨((-1 : ℝ) ^ hammingOverlap x (tupleSpanVec ys u)) / Real.sqrt ((2 : ℝ) ^ n), 0⟩ := by
    ext <;> simp [div_eq_inv_mul]
  calc
    (⟨1 / Real.sqrt ((2 : ℝ) ^ n), 0⟩ : ℂ) *
        (probeFourierCoeff eps u * ⟨(-1 : ℝ) ^ hammingOverlap x (tupleSpanVec ys u), 0⟩)
      = probeFourierCoeff eps u *
          (⟨1 / Real.sqrt ((2 : ℝ) ^ n), 0⟩ *
            ⟨(-1 : ℝ) ^ hammingOverlap x (tupleSpanVec ys u), 0⟩) := by ring
    _ = probeFourierCoeff eps u *
          ⟨((-1 : ℝ) ^ hammingOverlap x (tupleSpanVec ys u)) / Real.sqrt ((2 : ℝ) ^ n), 0⟩ := by
        rw [hscale]

/-- **Exact Plancherel Inner-Product Identity Between Encoded Walsh–Hadamard Probes**:
`⟨p_{(ys, eps)}, p_{(zs, eps')}⟩ = ∑_{u, v : BoolCube k} [ys(u) = zs(v)] conj(c_ε(u)) * c_{ε'}(v)`. -/
theorem cInner_probe_target_eq {n k : ℕ}
    (ys zs : Fin k → BoolCube n) (eps eps' : BoolCube k) :
    cInner
      (phaseEncode ((walshHadamard (ZMod 3) n).mulVec (probeVec ys eps)))
      (phaseEncode ((walshHadamard (ZMod 3) n).mulVec (probeVec zs eps'))) =
    ∑ u : BoolCube k, ∑ v : BoolCube k,
      if tupleSpanVec ys u = tupleSpanVec zs v then
        cConj (probeFourierCoeff eps u) * probeFourierCoeff eps' v
      else 0 := by
  have hc_sum : ∀ (S : Finset (BoolCube k)) (g : BoolCube k → ℂ),
      cConj (∑ u ∈ S, g u) = ∑ u ∈ S, cConj (g u) := by
    intro S g
    induction S using Finset.induction_on with
    | empty => ext <;> simp [cConj]
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cConj_add, ih]
  unfold cInner
  simp_rw [phaseEncode_walshHadamard_probeVec_eq, hc_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro v _
  have hfactor :
      (∑ x : BoolCube n,
          cConj (probeFourierCoeff eps u * walshCharComplex (tupleSpanVec ys u) x) *
            (probeFourierCoeff eps' v * walshCharComplex (tupleSpanVec zs v) x)) =
        (cConj (probeFourierCoeff eps u) * probeFourierCoeff eps' v) *
          cInner (walshCharComplex (tupleSpanVec ys u)) (walshCharComplex (tupleSpanVec zs v)) := by
    unfold cInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [cConj_mul]
    ring
  rw [hfactor, cInner_walshCharComplex]
  split_ifs <;> ring

/-- **Alman Lemma 4 Inner-Product Bridge**:
When `ys, zs ∈ indepCubeTuples n k` and `(tupleSpanFinset ys ∩ tupleSpanFinset zs).card ≤ 2 ^ t`,
`cSq ⟨p_{(ys, eps)}, p_{(zs, eps')}⟩ ≤ (3 / 4) ^ (2 * (k - t))`. -/
theorem cSq_cInner_probe_le_of_inter_card {n k t : ℕ}
    {ys zs : Fin k → BoolCube n}
    (hys : ys ∈ indepCubeTuples n k) (hzs : zs ∈ indepCubeTuples n k)
    (eps eps' : BoolCube k)
    (hcard : (tupleSpanFinset ys ∩ tupleSpanFinset zs).card ≤ 2 ^ t) :
    cSq (cInner
      (phaseEncode ((walshHadamard (ZMod 3) n).mulVec (probeVec ys eps)))
      (phaseEncode ((walshHadamard (ZMod 3) n).mulVec (probeVec zs eps')))) ≤
      ((3 : ℝ) / 4) ^ (2 * (k - t)) := by
  classical
  let W := tupleSpanFinset ys ∩ tupleSpanFinset zs
  have hW_sub : IsXorSubspace W :=
    isXorSubspace_inter (isXorSubspace_tupleSpanFinset ys) (isXorSubspace_tupleSpanFinset zs)
  have hinj_y : Function.Injective (tupleSpanVec ys) :=
    (mem_indepCubeTuples_iff_injective ys).mp hys
  have hinj_z : Function.Injective (tupleSpanVec zs) :=
    (mem_indepCubeTuples_iff_injective zs).mp hzs
  let D_y : Finset (BoolCube k) := (Finset.univ : Finset (BoolCube k)).filter
    (fun u => tupleSpanVec ys u ∈ W)
  let D_z : Finset (BoolCube k) := (Finset.univ : Finset (BoolCube k)).filter
    (fun v => tupleSpanVec zs v ∈ W)
  have hDy_closed : IsThreeXorClosed D_y := by
    refine isThreeXorClosed_of_isXorSubspace ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [tupleSpanVec_zero]; exact hW_sub.1⟩
    · intro u_left hu_left u_right hu_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [tupleSpanVec_xor]
        exact hW_sub.2 _ (Finset.mem_filter.mp hu_left).2 _ (Finset.mem_filter.mp hu_right).2⟩
  have hDz_closed : IsThreeXorClosed D_z := by
    refine isThreeXorClosed_of_isXorSubspace ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [tupleSpanVec_zero]; exact hW_sub.1⟩
    · intro v_left hv_left v_right hv_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [tupleSpanVec_xor]
        exact hW_sub.2 _ (Finset.mem_filter.mp hv_left).2 _ (Finset.mem_filter.mp hv_right).2⟩
  have hDy_card : D_y.card ≤ 2 ^ t := by
    have himg : D_y.image (tupleSpanVec ys) ⊆ W := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hu).2
    rw [← Finset.card_image_of_injective D_y hinj_y]
    exact le_trans (Finset.card_le_card himg) hcard
  have hDz_card : D_z.card ≤ 2 ^ t := by
    have himg : D_z.image (tupleSpanVec zs) ⊆ W := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hv).2
    rw [← Finset.card_image_of_injective D_z hinj_z]
    exact le_trans (Finset.card_le_card himg) hcard
  let F_y : BoolCube n → ℂ := fun w =>
    if w ∈ W then ∑ u ∈ (Finset.univ : Finset (BoolCube k)).filter (fun u => tupleSpanVec ys u = w),
      probeFourierCoeff eps u
    else 0
  let F_z : BoolCube n → ℂ := fun w =>
    if w ∈ W then ∑ v ∈ (Finset.univ : Finset (BoolCube k)).filter (fun v => tupleSpanVec zs v = w),
      probeFourierCoeff eps' v
    else 0
  have hIP_eq :
      cInner
        (phaseEncode ((walshHadamard (ZMod 3) n).mulVec (probeVec ys eps)))
        (phaseEncode ((walshHadamard (ZMod 3) n).mulVec (probeVec zs eps'))) =
      cInner F_y F_z := by
    rw [cInner_probe_target_eq]
    unfold cInner
    have hFy_conj : ∀ w : BoolCube n,
        cConj (F_y w) * F_z w =
          if w ∈ W then
            ∑ u ∈ (Finset.univ : Finset (BoolCube k)).filter (fun u => tupleSpanVec ys u = w),
              ∑ v ∈ (Finset.univ : Finset (BoolCube k)).filter (fun v => tupleSpanVec zs v = w),
                cConj (probeFourierCoeff eps u) * probeFourierCoeff eps' v
          else 0 := by
      intro w
      dsimp [F_y, F_z]
      by_cases hw : w ∈ W
      · simp only [hw, ↓reduceIte]
        have hc_sum : ∀ (S : Finset (BoolCube k)) (g : BoolCube k → ℂ),
            cConj (∑ u ∈ S, g u) = ∑ u ∈ S, cConj (g u) := by
          intro S g
          induction S using Finset.induction_on with
          | empty => ext <;> simp [cConj]
          | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cConj_add, ih]
        rw [hc_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
      · simp [hw]
    simp_rw [hFy_conj]
    rw [← Finset.sum_filter]
    symm
    calc
      ∑ w ∈ (Finset.univ : Finset (BoolCube n)).filter (fun w => w ∈ W),
          ∑ u ∈ (Finset.univ : Finset (BoolCube k)).filter (fun u => tupleSpanVec ys u = w),
            ∑ v ∈ (Finset.univ : Finset (BoolCube k)).filter (fun v => tupleSpanVec zs v = w),
              cConj (probeFourierCoeff eps u) * probeFourierCoeff eps' v
        = ∑ w ∈ W,
            ∑ u ∈ (Finset.univ : Finset (BoolCube k)).filter (fun u => tupleSpanVec ys u = w),
              ∑ v ∈ (Finset.univ : Finset (BoolCube k)).filter (fun v => tupleSpanVec zs v = w),
                cConj (probeFourierCoeff eps u) * probeFourierCoeff eps' v := by
            have hfw : (Finset.univ : Finset (BoolCube n)).filter (fun w => w ∈ W) = W := by
              ext w; simp
            rw [hfw]
      _ = ∑ u : BoolCube k, ∑ v : BoolCube k,
            if tupleSpanVec ys u = tupleSpanVec zs v then
              cConj (probeFourierCoeff eps u) * probeFourierCoeff eps' v
            else 0 := by
            have hswap :
                (∑ u : BoolCube k,
                    ∑ w ∈ W,
                      if tupleSpanVec ys u = w then
                        ∑ v ∈ (Finset.univ : Finset (BoolCube k)).filter
                            (fun v => tupleSpanVec zs v = w),
                          cConj (probeFourierCoeff eps u) * probeFourierCoeff eps' v
                      else 0) =
                  ∑ w ∈ W,
                    ∑ u ∈ (Finset.univ : Finset (BoolCube k)).filter
                        (fun u => tupleSpanVec ys u = w),
                      ∑ v ∈ (Finset.univ : Finset (BoolCube k)).filter
                          (fun v => tupleSpanVec zs v = w),
                        cConj (probeFourierCoeff eps u) * probeFourierCoeff eps' v := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl ?_
              intro w _
              rw [Finset.sum_filter]
            rw [← hswap]
            refine Finset.sum_congr rfl ?_
            intro u _
            by_cases huW : tupleSpanVec ys u ∈ W
            · rw [Finset.sum_ite_eq W (tupleSpanVec ys u)]
              simp only [huW, ↓reduceIte, Finset.sum_filter]
              refine Finset.sum_congr rfl ?_
              intro v _
              by_cases hEq : tupleSpanVec zs v = tupleSpanVec ys u
              · simp [hEq]
              · have hne : tupleSpanVec ys u ≠ tupleSpanVec zs v := fun h => hEq h.symm
                simp only [hEq, hne, ↓reduceIte]
            · have hzero_lhs :
                  (∑ w ∈ W,
                      if tupleSpanVec ys u = w then
                        ∑ v ∈ (Finset.univ : Finset (BoolCube k)).filter
                            (fun v => tupleSpanVec zs v = w),
                          cConj (probeFourierCoeff eps u) * probeFourierCoeff eps' v
                      else 0) = 0 := by
                refine Finset.sum_eq_zero ?_
                intro w hw
                have hne : tupleSpanVec ys u ≠ w := fun h => huW (h ▸ hw)
                simp [hne]
              rw [hzero_lhs]
              symm
              refine Finset.sum_eq_zero ?_
              intro v _
              have hne : tupleSpanVec ys u ≠ tupleSpanVec zs v := by
                intro hEq
                apply huW
                exact Finset.mem_inter.mpr
                  ⟨Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩,
                   Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hEq.symm⟩⟩
              simp only [hne, ↓reduceIte]
  have hnorm_Fy : cNormSqVec F_y = ∑ u ∈ D_y, bernoulliThreeQuartersPMF u := by
    unfold cNormSqVec
    have hterm : ∀ w : BoolCube n,
        cSq (F_y w) =
          if w ∈ W then
            ∑ u ∈ (Finset.univ : Finset (BoolCube k)).filter (fun u => tupleSpanVec ys u = w),
              bernoulliThreeQuartersPMF u
          else 0 := by
      intro w
      dsimp [F_y]
      by_cases hw : w ∈ W
      · simp only [hw, ↓reduceIte]
        have hsub : ((Finset.univ : Finset (BoolCube k)).filter
            (fun u => tupleSpanVec ys u = w)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro u_left hu_left u_right hu_right
          exact hinj_y ((Finset.mem_filter.mp hu_left).2.trans
            (Finset.mem_filter.mp hu_right).2.symm)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsub with hzero | hone
        · rw [Finset.card_eq_zero.mp hzero]
          unfold cSq; simp
        · obtain ⟨u_elem, hu_elem⟩ := Finset.card_eq_one.mp hone
          rw [hu_elem, Finset.sum_singleton, Finset.sum_singleton, cSq_probeFourierCoeff]
      · simp only [hw, ↓reduceIte]; unfold cSq; simp
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hfw : (Finset.univ : Finset (BoolCube n)).filter (fun w => w ∈ W) = W := by ext w; simp
    rw [hfw]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro u _
    rw [Finset.sum_ite_eq W (tupleSpanVec ys u)]
  have hnorm_Fz : cNormSqVec F_z = ∑ v ∈ D_z, bernoulliThreeQuartersPMF v := by
    unfold cNormSqVec
    have hterm : ∀ w : BoolCube n,
        cSq (F_z w) =
          if w ∈ W then
            ∑ v ∈ (Finset.univ : Finset (BoolCube k)).filter (fun v => tupleSpanVec zs v = w),
              bernoulliThreeQuartersPMF v
          else 0 := by
      intro w
      dsimp [F_z]
      by_cases hw : w ∈ W
      · simp only [hw, ↓reduceIte]
        have hsub : ((Finset.univ : Finset (BoolCube k)).filter
            (fun v => tupleSpanVec zs v = w)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro v_left hv_left v_right hv_right
          exact hinj_z ((Finset.mem_filter.mp hv_left).2.trans
            (Finset.mem_filter.mp hv_right).2.symm)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsub with hzero | hone
        · rw [Finset.card_eq_zero.mp hzero]
          unfold cSq; simp
        · obtain ⟨v_elem, hv_elem⟩ := Finset.card_eq_one.mp hone
          rw [hv_elem, Finset.sum_singleton, Finset.sum_singleton, cSq_probeFourierCoeff]
      · simp only [hw, ↓reduceIte]; unfold cSq; simp
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hfw : (Finset.univ : Finset (BoolCube n)).filter (fun w => w ∈ W) = W := by ext w; simp
    rw [hfw]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [Finset.sum_ite_eq W (tupleSpanVec zs v)]
  rw [hIP_eq]
  calc
    cSq (cInner F_y F_z) ≤ cNormSqVec F_y * cNormSqVec F_z := cInner_cauchy_schwarz F_y F_z
    _ = (∑ u ∈ D_y, bernoulliThreeQuartersPMF u) * (∑ v ∈ D_z, bernoulliThreeQuartersPMF v) := by
          rw [hnorm_Fy, hnorm_Fz]
    _ ≤ (((3 : ℝ) / 4) ^ (k - t)) * (((3 : ℝ) / 4) ^ (k - t)) :=
          mul_le_mul
            (threeXorClosed_bernoulliWeight_le k t D_y hDy_closed hDy_card)
            (threeXorClosed_bernoulliWeight_le k t D_z hDz_closed hDz_card)
            (Finset.sum_nonneg (fun _ _ => bernoulliThreeQuartersPMF_nonneg _))
            (by positivity)
    _ = ((3 : ℝ) / 4) ^ (2 * (k - t)) := by
          rw [two_mul, pow_add]

/-- **Generalized Proposition 6 (Closed-Form Even-Moment Overlap Bound)**:
For `2 * k ≤ n`, any `m : ℕ`, and any `α ∈ probeDomain n k`,
`𝔼_{β ∈ probeDomain n k} [(cSq ⟨p_α, p_β⟩) ^ m] ≤
∑ t ∈ Finset.range (k + 1), (1 / 2) ^ ((n - 2 * k) * t) * (3 / 4) ^ (2 * m * (k - t))`. -/
theorem probe_overlap_even_moment_sum_le {n k : ℕ} (h2kn : 2 * k ≤ n) (m : ℕ)
    {α : (Fin k → BoolCube n) × BoolCube k} (hα : α ∈ probeDomain n k) :
    let H := walshHadamard (ZMod 3) n
    let p : (Fin k → BoolCube n) × BoolCube k → (BoolCube n → ℂ) :=
      fun γ => phaseEncode (H.mulVec (probeVec γ.1 γ.2))
    (∑ β ∈ probeDomain n k, (cSq (cInner (p α) (p β))) ^ m) / ((probeDomain n k).card : ℝ) ≤
      ∑ t ∈ Finset.range (k + 1),
        ((1 / 2 : ℝ) ^ ((n - 2 * k) * t)) * (((3 : ℝ) / 4) ^ (2 * m * (k - t))) := by
  intro H p
  classical
  have hkn : k ≤ n := by omega
  have hys : α.1 ∈ indepCubeTuples n k := (Finset.mem_product.mp hα).1
  let Ind := indepCubeTuples n k
  have hInd_pos : (0 : ℝ) < Ind.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (indepCubeTuples_nonempty hkn))
  have hΩ_card : ((probeDomain n k).card : ℝ) = (Ind.card : ℝ) * (2 : ℝ) ^ k := by
    exact_mod_cast card_probeDomain n k
  have hpow_k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let Fiber : ℕ → Finset (Fin k → BoolCube n) :=
    fun t => Ind.filter (fun zs => (tupleSpanFinset α.1 ∩ tupleSpanFinset zs).card = 2 ^ t)
  have hcover_Ind : Ind = (Finset.range (k + 1)).biUnion Fiber := by
    ext zs
    simp only [Finset.mem_biUnion, Finset.mem_range, Fiber, Finset.mem_filter]
    constructor
    · intro hzs
      let W := tupleSpanFinset α.1 ∩ tupleSpanFinset zs
      have hW_sub : IsXorSubspace W :=
        isXorSubspace_inter (isXorSubspace_tupleSpanFinset α.1) (isXorSubspace_tupleSpanFinset zs)
      have hW_ne : W.Nonempty := ⟨cubeZero n, hW_sub.1⟩
      have hW_le : W.card ≤ 2 ^ k := by
        have hys_card : (tupleSpanFinset α.1).card = 2 ^ k := (Finset.mem_filter.mp hys).2
        rw [← hys_card]
        exact Finset.card_le_card Finset.inter_subset_left
      obtain ⟨t, _, hEq⟩ := exists_card_eq_two_pow_of_threeXorClosed hW_ne
        (isThreeXorClosed_of_isXorSubspace hW_sub)
      have htk : t < k + 1 := by
        rw [hEq] at hW_le
        have : t ≤ k := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hW_le
        omega
      exact ⟨t, htk, hzs, hEq⟩
    · rintro ⟨_, _, hzs, _⟩
      exact hzs
  have hdisj_Fiber :
      (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint Fiber := by
    intro t_left _ t_right _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro zs hleft hright
    have heq : 2 ^ t_left = 2 ^ t_right :=
      (Finset.mem_filter.mp hleft).2.symm.trans (Finset.mem_filter.mp hright).2
    exact hne (Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq)
  rw [hΩ_card]
  unfold probeDomain
  rw [Finset.sum_product]
  have hsum_split :
      ∑ zs ∈ Ind, ∑ eps' : BoolCube k, (cSq (cInner (p α) (p (zs, eps')))) ^ m =
        ∑ t ∈ Finset.range (k + 1),
          ∑ zs ∈ Fiber t, ∑ eps' : BoolCube k, (cSq (cInner (p α) (p (zs, eps')))) ^ m := by
    conv_lhs => rw [hcover_Ind]
    exact Finset.sum_biUnion hdisj_Fiber
  rw [hsum_split, Finset.sum_div]
  refine Finset.sum_le_sum ?_
  intro t ht
  have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hterm_le : ∀ zs ∈ Fiber t, ∀ eps' : BoolCube k,
      (cSq (cInner (p α) (p (zs, eps')))) ^ m ≤ (((3 : ℝ) / 4) ^ (2 * m * (k - t))) := by
    intro zs hzs eps'
    obtain ⟨hzs_ind, hcard_eq⟩ := Finset.mem_filter.mp hzs
    have hbase := cSq_cInner_probe_le_of_inter_card hys hzs_ind α.2 eps' (le_of_eq hcard_eq)
    have hpow := pow_le_pow_left₀ (cSq_nonneg _) hbase m
    have hexp : (((3 : ℝ) / 4) ^ (2 * (k - t))) ^ m = ((3 : ℝ) / 4) ^ (2 * m * (k - t)) := by
      rw [← pow_mul]
      ring_nf
    linarith
  have hFiber_card : ((Fiber t).card : ℝ) ≤ ((1 / 2 : ℝ) ^ ((n - 2 * k) * t)) * (Ind.card : ℝ) := by
    have hsub : Fiber t ⊆ Ind.filter
        (fun zs => 2 ^ t ≤ (tupleSpanFinset α.1 ∩ tupleSpanFinset zs).card) := by
      intro zs hzs
      obtain ⟨hzs_ind, hEq⟩ := Finset.mem_filter.mp hzs
      exact Finset.mem_filter.mpr ⟨hzs_ind, le_of_eq hEq.symm⟩
    have hle : ((Fiber t).card : ℝ) ≤
        ((Ind.filter (fun zs => 2 ^ t ≤ (tupleSpanFinset α.1 ∩ tupleSpanFinset zs).card)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact le_trans hle (grassmann_intersection_tail_le htk h2kn hys)
  calc
    (∑ zs ∈ Fiber t, ∑ eps' : BoolCube k, (cSq (cInner (p α) (p (zs, eps')))) ^ m) /
        ((Ind.card : ℝ) * (2 : ℝ) ^ k)
      ≤ (∑ _zs ∈ Fiber t, ∑ _eps' : BoolCube k, (((3 : ℝ) / 4) ^ (2 * m * (k - t)))) /
          ((Ind.card : ℝ) * (2 : ℝ) ^ k) := by
        refine div_le_div_of_nonneg_right ?_ (mul_nonneg hInd_pos.le hpow_k_pos.le)
        exact Finset.sum_le_sum (fun zs hzs => Finset.sum_le_sum (fun eps' _ => hterm_le zs hzs eps'))
    _ = (((Fiber t).card : ℝ) / (Ind.card : ℝ)) * (((3 : ℝ) / 4) ^ (2 * m * (k - t))) := by
        have hsum_const : ∀ (γ : Type) (S : Finset γ) (c : ℝ),
            (∑ _x ∈ S, c) = (S.card : ℝ) * c := by
          intro γ S c
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hsum_const (Fin k → BoolCube n) (Fiber t), hsum_const (BoolCube k) Finset.univ,
          Finset.card_univ, card_boolCube, Nat.cast_pow, Nat.cast_ofNat]
        have hcancel : ∀ a b c d : ℝ, d ≠ 0 → (a * (d * c)) / (b * d) = (a / b) * c := by
          intro a b c d hd
          field_simp [hd]
        exact hcancel _ _ _ _ (ne_of_gt hpow_k_pos)
    _ ≤ ((1 / 2 : ℝ) ^ ((n - 2 * k) * t)) * (((3 : ℝ) / 4) ^ (2 * m * (k - t))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ hInd_pos]
        exact hFiber_card

/-- **Master Even-Moment Contradiction Criterion for Walsh–Hadamard Ternary Rigidity**:
Given `4 * h ≤ n` (`k = 2 * h`), any `m r s_err : ℕ`, any `δ : ℝ` with
`(s_err : ℝ) ≤ δ * (2 : ℝ) ^ (2 * n)` and `0 ≤ 1 - (3 / 2) * δ`, and any `sig : ℝ` with
`0 ≤ sig ≤ (1 - (3 / 2) * δ) ^ (2 * h) - 2 ^ (2 * h) / 2 ^ n`,
if `3 ^ r * ∑_{t = 0} ^ {2 * h} (1 / 2) ^ ((n - 4 * h) * t) * (3 / 4) ^ (2 * m * (2 * h - t)) < sig ^ (4 * m)`,
then `s_err < matrixRigidity (walshHadamard (ZMod 3) n) r`. -/
theorem lt_walshHadamard_ternary_rigidity_of_even_moment
    {n h m r s_err : ℕ} (hhn : 4 * h ≤ n)
    {δ sig : ℝ}
    (hs_err : (s_err : ℝ) ≤ δ * (2 : ℝ) ^ (2 * n))
    (hθ_nn : 0 ≤ 1 - ((3 : ℝ) / 2) * δ)
    (hsig_nn : 0 ≤ sig)
    (hsig_le :
      sig ≤ (1 - ((3 : ℝ) / 2) * δ) ^ (2 * h) - (2 : ℝ) ^ (2 * h) / (2 : ℝ) ^ n)
    (hstrict :
      ((3 : ℝ) ^ r) *
        (∑ t ∈ Finset.range (2 * h + 1),
          ((1 / 2 : ℝ) ^ ((n - 2 * (2 * h)) * t)) * (((3 : ℝ) / 4) ^ (2 * m * (2 * h - t)))) <
        sig ^ (4 * m)) :
    s_err < matrixRigidity (walshHadamard (ZMod 3) n) r := by
  classical
  rw [lt_matrixRigidity_iff]
  intro L hr
  by_contra hnot_lt
  have hmis_le : matrixMismatchCard (walshHadamard (ZMod 3) n) L ≤ s_err :=
    Nat.le_of_not_lt hnot_lt
  let k := 2 * h
  have h2kn : 2 * k ≤ n := by dsimp [k]; omega
  have hkn : k ≤ n := by omega
  let H := walshHadamard (ZMod 3) n
  let δ_L : ℝ := (matrixMismatchCard H L : ℝ) / ((2 : ℝ) ^ (2 * n))
  have hδ_L_le : δ_L ≤ δ := by
    dsimp [δ_L]
    rw [div_le_iff₀ (by positivity)]
    exact le_trans (by exact_mod_cast hmis_le) hs_err
  have hθ_mono : 1 - ((3 : ℝ) / 2) * δ ≤ 1 - ((3 : ℝ) / 2) * δ_L := by linarith
  have hθ_pow_mono :
      (1 - ((3 : ℝ) / 2) * δ) ^ (2 * h) ≤ (1 - ((3 : ℝ) / 2) * δ_L) ^ (2 * h) :=
    pow_le_pow_left₀ hθ_nn hθ_mono (2 * h)
  have hsig_L_nn :
      0 ≤ (1 - ((3 : ℝ) / 2) * δ_L) ^ (2 * h) - (2 : ℝ) ^ (2 * h) / (2 : ℝ) ^ n := by
    linarith
  let p : (Fin k → BoolCube n) × BoolCube k → (BoolCube n → ℂ) :=
    fun α => phaseEncode (H.mulVec (probeVec α.1 α.2))
  let q : (Fin k → BoolCube n) × BoolCube k → (BoolCube n → ℂ) :=
    fun α => phaseEncode (L.mulVec (probeVec α.1 α.2))
  have hsig_exp :
      sig ≤ (∑ α ∈ probeDomain n k, (cInner (q α) (p α)).re) / ((probeDomain n k).card : ℝ) := by
    have hlem3 := probe_signal_real_expectation_ge (n := n) (h := h) hkn L hsig_L_nn
    exact le_trans (by linarith) hlem3
  have hΩ_ne : (probeDomain n k).Nonempty := probeDomain_nonempty hkn
  have hΩ_pos : (0 : ℝ) < (probeDomain n k).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ_ne)
  have hfew := fewOutputs_even_moment_bound (probeDomain n k) hΩ_ne p q
    (fun α _ => cNormSqVec_phaseEncode _)
    (M := 3 ^ r) (card_image_phaseEncode_probe_le hr)
    m hsig_nn hsig_exp
  have hov_double :
      (∑ α ∈ probeDomain n k, ∑ β ∈ probeDomain n k, (cSq (cInner (p α) (p β))) ^ m) /
          (((probeDomain n k).card : ℝ) ^ (2 : ℕ)) ≤
        ∑ t ∈ Finset.range (k + 1),
          ((1 / 2 : ℝ) ^ ((n - 2 * k) * t)) * (((3 : ℝ) / 4) ^ (2 * m * (k - t))) := by
    let Bsum := ∑ t ∈ Finset.range (k + 1),
      ((1 / 2 : ℝ) ^ ((n - 2 * k) * t)) * (((3 : ℝ) / 4) ^ (2 * m * (k - t)))
    have hper_α : ∀ α ∈ probeDomain n k,
        ∑ β ∈ probeDomain n k, (cSq (cInner (p α) (p β))) ^ m ≤
          Bsum * ((probeDomain n k).card : ℝ) := by
      intro α hα
      have hprop6 := probe_overlap_even_moment_sum_le h2kn m hα
      rwa [div_le_iff₀ hΩ_pos] at hprop6
    rw [div_le_iff₀ (by positivity)]
    calc
      ∑ α ∈ probeDomain n k, ∑ β ∈ probeDomain n k, (cSq (cInner (p α) (p β))) ^ m
        ≤ ∑ _α ∈ probeDomain n k, Bsum * ((probeDomain n k).card : ℝ) :=
          Finset.sum_le_sum hper_α
      _ = Bsum * (((probeDomain n k).card : ℝ) ^ (2 : ℕ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
  have hcomb :
      sig ^ (4 * m) ≤
        ((3 : ℝ) ^ r) *
          (∑ t ∈ Finset.range (k + 1),
            ((1 / 2 : ℝ) ^ ((n - 2 * k) * t)) * (((3 : ℝ) / 4) ^ (2 * m * (k - t)))) := by
    have hcast3 : ((3 ^ r : ℕ) : ℝ) = (3 : ℝ) ^ r := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast3] at hfew
    exact le_trans hfew (mul_le_mul_of_nonneg_left hov_double (by positivity))
  dsimp [k] at hcomb
  linarith

/-! ## Section 4: World-Record Quadratic-Logarithmic Walsh–Hadamard Rigidity Bounds over `𝔽₃` -/

/-- Cleared-denominator integer numerator of the overlap sum
`∑_{t = 0} ^ k (1 / 2) ^ (g * t) * (3 / 4) ^ (2 * m * (k - t))` over denominator
`2 ^ (g * k) * 4 ^ (2 * m * k)`. -/
def clearedOverlapNumer (k g m : ℕ) : ℕ :=
  ((List.range (k + 1)).map
    (fun t => 2 ^ (g * (k - t)) * 3 ^ (2 * m * (k - t)) * 4 ^ (2 * m * t))).sum

private theorem list_sum_map_range_eq_finset_sum (f : ℕ → ℕ) :
    ∀ len : ℕ, ((List.range len).map f).sum = ∑ t ∈ Finset.range len, f t
  | 0 => rfl
  | len + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, list_sum_map_range_eq_finset_sum f len]

theorem clearedOverlapNumer_div_eq (k g m : ℕ) :
    (clearedOverlapNumer k g m : ℝ) /
        (((2 : ℝ) ^ (g * k)) * ((4 : ℝ) ^ (2 * m * k))) =
      ∑ t ∈ Finset.range (k + 1),
        ((1 / 2 : ℝ) ^ (g * t)) * (((3 : ℝ) / 4) ^ (2 * m * (k - t))) := by
  unfold clearedOverlapNumer
  rw [list_sum_map_range_eq_finset_sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro t ht
  have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hg_split : g * k = g * (k - t) + g * t := by
    rw [← mul_add, Nat.sub_add_cancel htk]
  have hm_split : 2 * m * k = 2 * m * (k - t) + 2 * m * t := by
    rw [← mul_add, Nat.sub_add_cancel htk]
  push_cast
  rw [hg_split, hm_split, pow_add (2 : ℝ), pow_add (4 : ℝ), one_div_pow, div_pow]
  have hpos_a : (0 : ℝ) < (2 : ℝ) ^ (g * (k - t)) := by positivity
  have hpos_b : (0 : ℝ) < (2 : ℝ) ^ (g * t) := by positivity
  have hpos_c : (0 : ℝ) < (4 : ℝ) ^ (2 * m * (k - t)) := by positivity
  have hpos_d : (0 : ℝ) < (4 : ℝ) ^ (2 * m * t) := by positivity
  field_simp [ne_of_gt hpos_a, ne_of_gt hpos_b, ne_of_gt hpos_c, ne_of_gt hpos_d]

/-- Pure-kernel Boolean check for a single dimension `n` at rational signal parameter
`θ = thetaNum / thetaDen`, rank `r = n ^ 2 / denom`, probe count `k = 2 * ((n + 2) / 8)`, and
even-moment half-index `m = (5 * (n - 2 * k) + 3) / 4`. -/
def checkEvenMomentAtDim (thetaNum thetaDen denom n : ℕ) : Bool :=
  let h := (n + 2) / 8
  let k := 2 * h
  let g := n - 2 * k
  let m := (5 * g + 3) / 4
  let r := (n ^ 2) / denom
  let sigNum := (2 ^ n) * (thetaNum ^ k) - (2 ^ k) * (thetaDen ^ k)
  let sigDen := (2 ^ n) * (thetaDen ^ k)
  let ovNum := clearedOverlapNumer k g m
  let ovDen := (2 ^ (g * k)) * (4 ^ (2 * m * k))
  decide (4 * h ≤ n) &&
  decide (1 ≤ m) &&
  decide ((3 ^ r) * ovNum * (sigDen ^ (4 * m)) < (sigNum ^ (4 * m)) * ovDen)

/-- Pure-kernel Boolean check across the finite window `n ∈ [lo, lo + cnt)`. -/
def checkEvenMomentWindow (thetaNum thetaDen denom lo cnt : ℕ) : Bool :=
  (List.range cnt).all (fun d => checkEvenMomentAtDim thetaNum thetaDen denom (lo + d))

theorem lt_rigidity_of_checkEvenMomentAtDim
    {thetaNum thetaDen denom n s_err : ℕ}
    (htd_pos : 0 < thetaDen)
    {δ : ℝ}
    (hθ_eq : (thetaNum : ℝ) / (thetaDen : ℝ) = 1 - ((3 : ℝ) / 2) * δ)
    (hs_err : (s_err : ℝ) ≤ δ * (2 : ℝ) ^ (2 * n))
    (hchk : checkEvenMomentAtDim thetaNum thetaDen denom n = true) :
    s_err < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / denom) := by
  unfold checkEvenMomentAtDim at hchk
  dsimp only [] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hhn, hm_pos⟩, hlt_nat⟩
  let h := (n + 2) / 8
  let k := 2 * h
  let g := n - 2 * k
  let m := (5 * g + 3) / 4
  let r := (n ^ 2) / denom
  let sigNum : ℕ := (2 ^ n) * (thetaNum ^ k) - (2 ^ k) * (thetaDen ^ k)
  let sigDen : ℕ := (2 ^ n) * (thetaDen ^ k)
  change (3 ^ r) * clearedOverlapNumer k g m * (sigDen ^ (4 * m)) <
    (sigNum ^ (4 * m)) * ((2 ^ (g * k)) * (4 ^ (2 * m * k))) at hlt_nat
  have hsigNum_pos : 0 < sigNum := by
    by_contra hnot
    have hz : sigNum = 0 := Nat.eq_zero_of_not_pos hnot
    have hfourm_ne : 4 * m ≠ 0 := by omega
    rw [hz, zero_pow hfourm_ne, zero_mul] at hlt_nat
    omega
  have hsub_le : (2 ^ k) * (thetaDen ^ k) ≤ (2 ^ n) * (thetaNum ^ k) := by
    dsimp [sigNum] at hsigNum_pos
    omega
  have hsigDen_pos : (0 : ℝ) < (sigDen : ℝ) := by
    dsimp [sigDen]
    have : (0 : ℝ) < (thetaDen : ℝ) := Nat.cast_pos.mpr htd_pos
    positivity
  have hovDen_pos : (0 : ℝ) < ((2 : ℝ) ^ (g * k)) * ((4 : ℝ) ^ (2 * m * k)) := by positivity
  let sig : ℝ := (sigNum : ℝ) / (sigDen : ℝ)
  have hsig_nn : 0 ≤ sig := div_nonneg (Nat.cast_nonneg _) hsigDen_pos.le
  have hθ_nn : 0 ≤ 1 - ((3 : ℝ) / 2) * δ := by
    rw [← hθ_eq]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsig_eq :
      sig = (1 - ((3 : ℝ) / 2) * δ) ^ (2 * h) - (2 : ℝ) ^ (2 * h) / (2 : ℝ) ^ n := by
    rw [← hθ_eq]
    dsimp [sig, sigNum, sigDen, k]
    rw [Nat.cast_sub hsub_le]
    push_cast
    have htwon_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have htd_ne : ((thetaDen : ℝ) ^ (2 * h)) ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (Nat.cast_pos.mpr htd_pos))
    rw [div_pow]
    field_simp [htwon_ne, htd_ne]
    ring
  have hstrict_real :
      ((3 : ℝ) ^ r) *
        (∑ t ∈ Finset.range (2 * h + 1),
          ((1 / 2 : ℝ) ^ ((n - 2 * (2 * h)) * t)) * (((3 : ℝ) / 4) ^ (2 * m * (2 * h - t)))) <
        sig ^ (4 * m) := by
    change ((3 : ℝ) ^ r) *
      (∑ t ∈ Finset.range (k + 1),
        ((1 / 2 : ℝ) ^ (g * t)) * (((3 : ℝ) / 4) ^ (2 * m * (k - t)))) < sig ^ (4 * m)
    rw [← clearedOverlapNumer_div_eq k g m]
    dsimp [sig]
    rw [div_pow, mul_div_assoc', div_lt_div_iff₀ hovDen_pos (pow_pos hsigDen_pos (4 * m))]
    have hcast_lt :
        (((3 ^ r) * clearedOverlapNumer k g m * (sigDen ^ (4 * m)) : ℕ) : ℝ) <
          (((sigNum ^ (4 * m)) * ((2 ^ (g * k)) * (4 ^ (2 * m * k))) : ℕ) : ℝ) := by
      exact_mod_cast hlt_nat
    push_cast at hcast_lt
    linarith
  exact lt_walshHadamard_ternary_rigidity_of_even_moment hhn hs_err hθ_nn hsig_nn
    (le_of_eq hsig_eq) hstrict_real

theorem lt_rigidity_of_checkEvenMomentWindow
    {thetaNum thetaDen denom lo cnt n s_err : ℕ}
    (htd_pos : 0 < thetaDen)
    {δ : ℝ}
    (hθ_eq : (thetaNum : ℝ) / (thetaDen : ℝ) = 1 - ((3 : ℝ) / 2) * δ)
    (hs_err : (s_err : ℝ) ≤ δ * (2 : ℝ) ^ (2 * n))
    (hwin : checkEvenMomentWindow thetaNum thetaDen denom lo cnt = true)
    (hlo : lo ≤ n) (hhi : n < lo + cnt) :
    s_err < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / denom) := by
  unfold checkEvenMomentWindow at hwin
  rw [List.all_eq_true] at hwin
  have hmem : n - lo ∈ List.range cnt := List.mem_range.mpr (by omega)
  have hitem := hwin (n - lo) hmem
  rw [Nat.add_sub_of_le hlo] at hitem
  exact lt_rigidity_of_checkEvenMomentAtDim htd_pos hθ_eq hs_err hitem

/-- **Master Uniform Asymptotic Rational Certificate Step**:
Given rational/real parameters `(δ, θ, c_sig, ρ, U)` and positive integers
`(p, q, g_min, a, b, Kg, Kk, K_base)` satisfying the base power certificates, for every
`n, h, r, s_err` in the quadratic regime `a * q * r ≤ b * g * k` and
`Kg * g + Kk * k + K_base ≤ g * k` (where `k = 2 * h`, `g = n - 2 * k`),
we have `s_err < matrixRigidity (walshHadamard (ZMod 3) n) r`. -/
theorem lt_rigidity_of_asymptotic_rational_cert
    {δ θ c_sig ρ U : ℝ}
    {p q g_min a b Kg Kk K_base : ℕ}
    (hq_pos : 1 ≤ q) (ha_pos : 1 ≤ a) (hp_pos : 1 ≤ p)
    (hθ_def : θ = 1 - ((3 : ℝ) / 2) * δ)
    (hθ_pos : 0 < θ) (hθ_le_one : θ ≤ 1) (hθ_gt_half : (1 : ℝ) ≤ 2 * θ)
    (hcs_pos : 0 < c_sig) (hcs_le_one : c_sig ≤ 1)
    (hsig_cert : (1 / (2 * θ)) ^ (2 : ℕ) * ((1 / 2 : ℝ) ^ g_min) ≤ 1 - c_sig)
    (hρ_pos : 0 < ρ) (hρ_lt_one : ρ < 1)
    (hov_cert : ((2 : ℝ) ^ q * ((3 : ℝ) / 4) ^ p) ^ g_min ≤ ρ ^ q)
    (hU_ge_one : 1 ≤ U)
    (hbase_cert : (3 : ℝ) ^ b * U ≤ ((2 : ℝ) ^ q * θ ^ (2 * p)) ^ a)
    (hKg_cert : (1 / c_sig) ^ (a * 2 * p) ≤ U ^ Kg)
    (hKk_cert : (1 / θ) ^ (a * 2 * (2 * q - 1)) ≤ U ^ Kk)
    (hKbase_cert : (1 / c_sig) ^ (a * 2 * (2 * q - 1)) * ((1 / (1 - ρ)) ^ (q * a)) < U ^ K_base)
    {n h r s_err : ℕ}
    (hh_pos : 1 ≤ h) (hhn : 4 * h ≤ n) (hg_min : g_min ≤ n - 2 * (2 * h))
    (hr_quad : a * q * r ≤ b * ((n - 2 * (2 * h)) * (2 * h)))
    (hgk_lin : Kg * (n - 2 * (2 * h)) + Kk * (2 * h) + K_base ≤ (n - 2 * (2 * h)) * (2 * h))
    (hs_err : (s_err : ℝ) ≤ δ * (2 : ℝ) ^ (2 * n)) :
    s_err < matrixRigidity (walshHadamard (ZMod 3) n) r := by
  let _ := ha_pos
  let _ := hp_pos
  let k := 2 * h
  let g := n - 2 * k
  let E := 2 * q - 1
  let m := (p * g + E) / (2 * q)
  have hk_ge_two : 2 ≤ k := by dsimp [k]; omega
  have hg_ge : g_min ≤ g := hg_min
  have htwoqm_ge : p * g ≤ 2 * q * m := by
    have hmod_lt : (p * g + E) % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
    have hdm := Nat.mod_add_div (p * g + E) (2 * q)
    dsimp [m, E] at hmod_lt hdm ⊢
    omega
  have htwoqm_le : 2 * q * m ≤ p * g + E := by
    change (2 * q) * ((p * g + E) / (2 * q)) ≤ p * g + E
    rw [mul_comm (2 * q)]
    exact Nat.div_mul_le_self (p * g + E) (2 * q)
  -- Step 1: Signal bound `c_sig * θ ^ k ≤ θ ^ k - 2 ^ k / 2 ^ n`:
  let sig := c_sig * (θ ^ k)
  have hsig_nn : 0 ≤ sig := by dsimp [sig]; positivity
  have hsig_le : sig ≤ (1 - ((3 : ℝ) / 2) * δ) ^ (2 * h) - (2 : ℝ) ^ (2 * h) / (2 : ℝ) ^ n := by
    rw [← hθ_def]
    change c_sig * (θ ^ k) ≤ θ ^ k - (2 : ℝ) ^ k / (2 : ℝ) ^ n
    have hn_split : n = g + 2 * k := by dsimp [g, k]; omega
    have hratio_eq :
        ((2 : ℝ) ^ k / (2 : ℝ) ^ n) / (θ ^ k) =
          ((1 / (2 * θ)) ^ k) * ((1 / 2 : ℝ) ^ g) := by
      rw [hn_split, pow_add (2 : ℝ) g (2 * k), two_mul k, pow_add (2 : ℝ) k k,
        one_div_pow, one_div_pow, mul_pow]
      have htwog : (2 : ℝ) ^ g ≠ 0 := by positivity
      have htwok : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hθk : θ ^ k ≠ 0 := pow_ne_zero _ (ne_of_gt hθ_pos)
      field_simp [htwog, htwok, hθk]
    have hinvθ_le_one : 1 / (2 * θ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hθ_gt_half
    have hinvθ_nn : 0 ≤ 1 / (2 * θ) := by positivity
    have hpow_k_le : (1 / (2 * θ)) ^ k ≤ (1 / (2 * θ)) ^ (2 : ℕ) :=
      pow_le_pow_of_le_one hinvθ_nn hinvθ_le_one hk_ge_two
    have hpow_g_le : ((1 / 2 : ℝ) ^ g) ≤ ((1 / 2 : ℝ) ^ g_min) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hg_ge
    have hprod_le :
        ((2 : ℝ) ^ k / (2 : ℝ) ^ n) / (θ ^ k) ≤ 1 - c_sig := by
      rw [hratio_eq]
      exact le_trans (mul_le_mul hpow_k_le hpow_g_le (by positivity) (by positivity)) hsig_cert
    have hθk_pos : 0 < θ ^ k := pow_pos hθ_pos k
    rw [div_le_iff₀ hθk_pos] at hprod_le
    linarith
  -- Step 2: Geometric-series overlap bound `ov_sum ≤ (1 / (1 - ρ)) * (1 / 2) ^ (g * k)`:
  have hov_le :
      (∑ t ∈ Finset.range (k + 1),
          ((1 / 2 : ℝ) ^ (g * t)) * (((3 : ℝ) / 4) ^ (2 * m * (k - t)))) ≤
        (1 / (1 - ρ)) * ((1 / 2 : ℝ) ^ (g * k)) := by
    let ratio : ℝ := ((2 : ℝ) ^ g) * (((3 : ℝ) / 4) ^ (2 * m))
    have hratio_nn : 0 ≤ ratio := by dsimp [ratio]; positivity
    have hratio_le_ρ : ratio ≤ ρ := by
      have hq_ne : q ≠ 0 := by omega
      have hpow_q : ratio ^ q ≤ ρ ^ q := by
        dsimp [ratio]
        rw [mul_pow, ← pow_mul (2 : ℝ), ← pow_mul ((3 : ℝ) / 4)]
        have hthreefour_mono : ((3 : ℝ) / 4) ^ (2 * m * q) ≤ ((3 : ℝ) / 4) ^ (p * g) := by
          have hexp : p * g ≤ 2 * m * q := by linarith
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
        have hstep_a : ((2 : ℝ) ^ (g * q)) * (((3 : ℝ) / 4) ^ (2 * m * q)) ≤
            ((2 : ℝ) ^ (q * g)) * (((3 : ℝ) / 4) ^ (p * g)) := by
          rw [mul_comm g q]
          exact mul_le_mul_of_nonneg_left hthreefour_mono (by positivity)
        have hstep_b : ((2 : ℝ) ^ (q * g)) * (((3 : ℝ) / 4) ^ (p * g)) =
            (((2 : ℝ) ^ q) * (((3 : ℝ) / 4) ^ p)) ^ g := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
        have hbase_le_one : ((2 : ℝ) ^ q) * (((3 : ℝ) / 4) ^ p) ≤ 1 := by
          by_cases hgz : g_min = 0
          · subst hgz
            have hρq_lt : ρ ^ q < 1 := pow_lt_one₀ hρ_pos.le hρ_lt_one hq_ne
            simp only [pow_zero] at hov_cert
            linarith
          · have hρq_le : ρ ^ q ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt_one.le
            have hpow_le_one : (((2 : ℝ) ^ q) * (((3 : ℝ) / 4) ^ p)) ^ g_min ≤ 1 :=
              le_trans hov_cert hρq_le
            by_contra hgt
            push Not at hgt
            have : (1 : ℝ) < (((2 : ℝ) ^ q) * (((3 : ℝ) / 4) ^ p)) ^ g_min :=
              one_lt_pow₀ hgt hgz
            linarith
        have hstep_c : (((2 : ℝ) ^ q) * (((3 : ℝ) / 4) ^ p)) ^ g ≤
            (((2 : ℝ) ^ q) * (((3 : ℝ) / 4) ^ p)) ^ g_min :=
          pow_le_pow_of_le_one (by positivity) hbase_le_one hg_ge
        exact le_trans hstep_a (by rw [hstep_b]; exact le_trans hstep_c hov_cert)
      by_contra hgt
      push Not at hgt
      have : ρ ^ q < ratio ^ q := pow_lt_pow_left₀ hgt hρ_pos.le hq_ne
      linarith
    have hterm_eq : ∀ t ∈ Finset.range (k + 1),
        ((1 / 2 : ℝ) ^ (g * t)) * (((3 : ℝ) / 4) ^ (2 * m * (k - t))) =
          ((1 / 2 : ℝ) ^ (g * k)) * (ratio ^ (k - t)) := by
      intro t ht
      have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hgk : g * k = g * t + g * (k - t) := by
        rw [← mul_add, Nat.add_sub_of_le htk]
      dsimp [ratio]
      rw [hgk, pow_add (1 / 2 : ℝ), mul_pow, ← pow_mul (2 : ℝ), ← pow_mul ((3 : ℝ) / 4),
        one_div_pow, one_div_pow]
      have htwogt : (2 : ℝ) ^ (g * t) ≠ 0 := by positivity
      have htwogkt : (2 : ℝ) ^ (g * (k - t)) ≠ 0 := by positivity
      field_simp [htwogt, htwogkt]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, mul_comm (1 / (1 - ρ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_le_ρ :
        (∑ t ∈ Finset.range (k + 1), ratio ^ (k - t)) ≤
          ∑ t ∈ Finset.range (k + 1), ρ ^ (k - t) :=
      Finset.sum_le_sum (fun t _ => pow_le_pow_left₀ hratio_nn hratio_le_ρ (k - t))
    have hrev :
        (∑ t ∈ Finset.range (k + 1), ρ ^ (k - t)) =
          ∑ l ∈ Finset.range (k + 1), ρ ^ l :=
      Finset.sum_range_reflect (fun l => ρ ^ l) (k + 1)
    have hgeom_id : ∀ len : ℕ, (1 - ρ) * (∑ l ∈ Finset.range len, ρ ^ l) = 1 - ρ ^ len := by
      intro len
      induction len with
      | zero => simp
      | succ len' ih =>
          rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
          ring
    have hgeom_le : (∑ l ∈ Finset.range (k + 1), ρ ^ l) ≤ 1 / (1 - ρ) := by
      have honemρ : 0 < 1 - ρ := by linarith
      rw [le_div_iff₀ honemρ, mul_comm]
      have hid := hgeom_id (k + 1)
      have hρ_pow_nn : 0 ≤ ρ ^ (k + 1) := pow_nonneg hρ_pos.le _
      linarith
    linarith
  -- Step 3: Prove `(3 ^ r) * ((1 / (1 - ρ)) * (1 / 2) ^ (g * k)) < sig ^ (4 * m)` by raising to `q * a`:
  have hstrict :
      ((3 : ℝ) ^ r) *
        (∑ t ∈ Finset.range (k + 1),
          ((1 / 2 : ℝ) ^ (g * t)) * (((3 : ℝ) / 4) ^ (2 * m * (k - t)))) <
        sig ^ (4 * m) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hov_le (by positivity)) ?_
    have htwogk_pos : (0 : ℝ) < (2 : ℝ) ^ (g * k) := by positivity
    rw [one_div_pow, ← mul_assoc, mul_one_div, div_lt_iff₀ htwogk_pos]
    suffices hpow_qa :
        (((3 : ℝ) ^ r) * (1 / (1 - ρ))) ^ (q * a) <
          (sig ^ (4 * m) * ((2 : ℝ) ^ (g * k))) ^ (q * a) by
      by_contra hnot
      push Not at hnot
      have : (sig ^ (4 * m) * ((2 : ℝ) ^ (g * k))) ^ (q * a) ≤
          (((3 : ℝ) ^ r) * (1 / (1 - ρ))) ^ (q * a) :=
        pow_le_pow_left₀ (by positivity) hnot (q * a)
      linarith
    have hfourqm_le : 4 * q * m ≤ 2 * p * g + 2 * E := by
      calc
        4 * q * m = 2 * (2 * q * m) := by ring
        _ ≤ 2 * (p * g + E) := Nat.mul_le_mul_left 2 htwoqm_le
        _ = 2 * p * g + 2 * E := by ring
    have hfourqmk_le : 4 * q * m * k ≤ 2 * p * (g * k) + 2 * E * k := by
      calc
        4 * q * m * k = (4 * q * m) * k := rfl
        _ ≤ (2 * p * g + 2 * E) * k := Nat.mul_le_mul_right k hfourqm_le
        _ = 2 * p * (g * k) + 2 * E * k := by ring
    have hcs_pow_ge :
        c_sig ^ (a * (2 * p * g + 2 * E)) ≤ c_sig ^ (4 * m * (q * a)) := by
      have hexp : 4 * m * (q * a) ≤ a * (2 * p * g + 2 * E) := by
        have : 4 * m * (q * a) = a * (4 * q * m) := by ring
        rw [this]
        exact Nat.mul_le_mul_left a hfourqm_le
      exact pow_le_pow_of_le_one hcs_pos.le hcs_le_one hexp
    have hθ_pow_ge :
        θ ^ (a * (2 * p * (g * k) + 2 * E * k)) ≤ θ ^ (k * (4 * m * (q * a))) := by
      have hexp : k * (4 * m * (q * a)) ≤ a * (2 * p * (g * k) + 2 * E * k) := by
        have : k * (4 * m * (q * a)) = a * (4 * q * m * k) := by ring
        rw [this]
        exact Nat.mul_le_mul_left a hfourqmk_le
      exact pow_le_pow_of_le_one hθ_pos.le hθ_le_one hexp
    have hrhs_ge :
        (c_sig ^ (a * (2 * p * g + 2 * E))) * (θ ^ (a * 2 * E * k)) *
            ((((2 : ℝ) ^ q * θ ^ (2 * p)) ^ a) ^ (g * k)) ≤
          (sig ^ (4 * m) * ((2 : ℝ) ^ (g * k))) ^ (q * a) := by
      have hrhs_expand :
          (sig ^ (4 * m) * ((2 : ℝ) ^ (g * k))) ^ (q * a) =
            c_sig ^ (4 * m * (q * a)) * θ ^ (k * (4 * m * (q * a))) *
              (2 : ℝ) ^ (g * k * (q * a)) := by
        dsimp [sig]
        rw [mul_pow ((c_sig * θ ^ k) ^ (4 * m)), ← pow_mul (c_sig * θ ^ k),
          mul_pow c_sig (θ ^ k), ← pow_mul θ, ← pow_mul (2 : ℝ)]
      rw [hrhs_expand]
      have hmul_a :
          c_sig ^ (a * (2 * p * g + 2 * E)) * θ ^ (a * (2 * p * (g * k) + 2 * E * k)) ≤
            c_sig ^ (4 * m * (q * a)) * θ ^ (k * (4 * m * (q * a))) :=
        mul_le_mul hcs_pow_ge hθ_pow_ge (by positivity) (by positivity)
      have hmul_b := mul_le_mul_of_nonneg_right hmul_a
        (show (0 : ℝ) ≤ (2 : ℝ) ^ (g * k * (q * a)) by positivity)
      refine le_trans ?_ hmul_b
      have hrew :
          (c_sig ^ (a * (2 * p * g + 2 * E))) * (θ ^ (a * 2 * E * k)) *
              ((((2 : ℝ) ^ q * θ ^ (2 * p)) ^ a) ^ (g * k)) =
            c_sig ^ (a * (2 * p * g + 2 * E)) * θ ^ (a * (2 * p * (g * k) + 2 * E * k)) *
              (2 : ℝ) ^ (g * k * (q * a)) := by
        rw [← pow_mul ((2 : ℝ) ^ q * θ ^ (2 * p)), mul_pow, ← pow_mul (2 : ℝ), ← pow_mul θ]
        have hexp_a : a * (2 * p * (g * k) + 2 * E * k) = a * 2 * E * k + 2 * p * (a * (g * k)) := by ring
        have hexp_b : g * k * (q * a) = q * (a * (g * k)) := by ring
        rw [hexp_a, pow_add θ, hexp_b]
        ring
      rw [hrew]
    have hbase_gk :
        ((3 : ℝ) ^ (q * a * r)) * (U ^ (Kg * g + Kk * k + K_base)) ≤
          (((2 : ℝ) ^ q * θ ^ (2 * p)) ^ a) ^ (g * k) := by
      calc
        ((3 : ℝ) ^ (q * a * r)) * (U ^ (Kg * g + Kk * k + K_base))
          ≤ ((3 : ℝ) ^ (b * (g * k))) * (U ^ (g * k)) := by
              refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
              · have hexp_three : q * a * r ≤ b * (g * k) := by
                  rw [mul_comm q a]
                  exact hr_quad
                exact pow_le_pow_right₀ (by norm_num) hexp_three
              · exact pow_le_pow_right₀ hU_ge_one hgk_lin
        _ = ((3 : ℝ) ^ b * U) ^ (g * k) := by rw [mul_pow, ← pow_mul]
        _ ≤ (((2 : ℝ) ^ q * θ ^ (2 * p)) ^ a) ^ (g * k) :=
              pow_le_pow_left₀ (by positivity) hbase_cert (g * k)
    have hcs_g : (1 : ℝ) ≤ (c_sig ^ (a * 2 * p * g)) * (U ^ (Kg * g)) := by
      have hstep : (1 / c_sig) ^ (a * 2 * p * g) ≤ U ^ (Kg * g) := by
        calc
          (1 / c_sig) ^ (a * 2 * p * g) = ((1 / c_sig) ^ (a * 2 * p)) ^ g := pow_mul _ _ _
          _ ≤ (U ^ Kg) ^ g := pow_le_pow_left₀ (by positivity) hKg_cert g
          _ = U ^ (Kg * g) := (pow_mul _ _ _).symm
      have hpos_cs : 0 < c_sig ^ (a * 2 * p * g) := pow_pos hcs_pos _
      have hmul := mul_le_mul_of_nonneg_left hstep hpos_cs.le
      have hcancel : c_sig ^ (a * 2 * p * g) * (1 / c_sig) ^ (a * 2 * p * g) = 1 := by
        rw [one_div_pow, mul_one_div_cancel (ne_of_gt hpos_cs)]
      linarith
    have hθ_k : (1 : ℝ) ≤ (θ ^ (a * 2 * E * k)) * (U ^ (Kk * k)) := by
      have hstep : (1 / θ) ^ (a * 2 * E * k) ≤ U ^ (Kk * k) := by
        calc
          (1 / θ) ^ (a * 2 * E * k) = ((1 / θ) ^ (a * 2 * E)) ^ k := pow_mul _ _ _
          _ ≤ (U ^ Kk) ^ k := pow_le_pow_left₀ (by positivity) hKk_cert k
          _ = U ^ (Kk * k) := (pow_mul _ _ _).symm
      have hpos_θ : 0 < θ ^ (a * 2 * E * k) := pow_pos hθ_pos _
      have hmul := mul_le_mul_of_nonneg_left hstep hpos_θ.le
      have hcancel : θ ^ (a * 2 * E * k) * (1 / θ) ^ (a * 2 * E * k) = 1 := by
        rw [one_div_pow, mul_one_div_cancel (ne_of_gt hpos_θ)]
      linarith
    have hKbase_strict :
        ((1 / (1 - ρ)) ^ (q * a)) < (c_sig ^ (a * 2 * E)) * (U ^ K_base) := by
      have hpos_csE : 0 < c_sig ^ (a * 2 * E) := pow_pos hcs_pos _
      have hmul := mul_lt_mul_of_pos_left hKbase_cert hpos_csE
      have hcancel :
          c_sig ^ (a * 2 * E) *
            ((1 / c_sig) ^ (a * 2 * E) * ((1 / (1 - ρ)) ^ (q * a))) =
          ((1 / (1 - ρ)) ^ (q * a)) := by
        rw [← mul_assoc, one_div_pow, mul_one_div_cancel (ne_of_gt hpos_csE), one_mul]
      dsimp [E] at hmul hcancel ⊢
      linarith
    have hprod_ge_one :
        (1 : ℝ) ≤ ((c_sig ^ (a * 2 * p * g)) * (U ^ (Kg * g))) *
          ((θ ^ (a * 2 * E * k)) * (U ^ (Kk * k))) :=
      one_le_mul_of_one_le_of_one_le hcs_g hθ_k
    have hcore_strict :
        ((1 / (1 - ρ)) ^ (q * a)) <
          (c_sig ^ (a * (2 * p * g + 2 * E))) * (θ ^ (a * 2 * E * k)) *
            (U ^ (Kg * g + Kk * k + K_base)) := by
      have honemρ_pos : 0 < (1 / (1 - ρ)) ^ (q * a) := by
        have : 0 < 1 - ρ := by linarith
        positivity
      calc
        ((1 / (1 - ρ)) ^ (q * a))
          ≤ ((1 / (1 - ρ)) ^ (q * a)) *
              (((c_sig ^ (a * 2 * p * g)) * (U ^ (Kg * g))) *
                ((θ ^ (a * 2 * E * k)) * (U ^ (Kk * k)))) :=
            le_mul_of_one_le_right honemρ_pos.le hprod_ge_one
        _ < ((c_sig ^ (a * 2 * E)) * (U ^ K_base)) *
              (((c_sig ^ (a * 2 * p * g)) * (U ^ (Kg * g))) *
                ((θ ^ (a * 2 * E * k)) * (U ^ (Kk * k)))) :=
            mul_lt_mul_of_pos_right hKbase_strict (lt_of_lt_of_le zero_lt_one hprod_ge_one)
        _ = (c_sig ^ (a * (2 * p * g + 2 * E))) * (θ ^ (a * 2 * E * k)) *
              (U ^ (Kg * g + Kk * k + K_base)) := by
            have he_cs : a * (2 * p * g + 2 * E) = a * 2 * E + a * 2 * p * g := by ring
            rw [he_cs, pow_add c_sig, pow_add U (Kg * g + Kk * k) K_base, pow_add U (Kg * g) (Kk * k)]
            ring
    have hthree_pos : (0 : ℝ) < (3 : ℝ) ^ (q * a * r) := by positivity
    calc
      (((3 : ℝ) ^ r) * (1 / (1 - ρ))) ^ (q * a)
        = ((3 : ℝ) ^ (q * a * r)) * ((1 / (1 - ρ)) ^ (q * a)) := by
            rw [mul_pow, ← pow_mul, mul_comm r (q * a)]
      _ < ((3 : ℝ) ^ (q * a * r)) *
            ((c_sig ^ (a * (2 * p * g + 2 * E))) * (θ ^ (a * 2 * E * k)) *
              (U ^ (Kg * g + Kk * k + K_base))) :=
            mul_lt_mul_of_pos_left hcore_strict hthree_pos
      _ = (c_sig ^ (a * (2 * p * g + 2 * E))) * (θ ^ (a * 2 * E * k)) *
            (((3 : ℝ) ^ (q * a * r)) * (U ^ (Kg * g + Kk * k + K_base))) := by ring
      _ ≤ (c_sig ^ (a * (2 * p * g + 2 * E))) * (θ ^ (a * 2 * E * k)) *
            ((((2 : ℝ) ^ q * θ ^ (2 * p)) ^ a) ^ (g * k)) :=
            mul_le_mul_of_nonneg_left hbase_gk (by positivity)
      _ ≤ (sig ^ (4 * m) * ((2 : ℝ) ^ (g * k))) ^ (q * a) := hrhs_ge
  exact lt_walshHadamard_ternary_rigidity_of_even_moment hhn hs_err (hθ_def ▸ hθ_pos.le)
    hsig_nn hsig_le hstrict

private theorem nat_div_cast_le_real {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem real_pow_div_le_pow_div_of_nat (a b c d e f : ℕ)
    {x y : ℝ}
    (hx : x = (a : ℝ) / (b : ℝ))
    (hy : y = (c : ℝ) / (d : ℝ))
    (hb : 0 < b) (hd : 0 < d)
    (hnat : (a ^ e) * (d ^ f) ≤ (c ^ f) * (b ^ e)) :
    x ^ e ≤ y ^ f := by
  rw [hx, hy]
  have hbr : (0 : ℝ) < (b : ℝ) ^ e := pow_pos (Nat.cast_pos.mpr hb) e
  have hdr : (0 : ℝ) < (d : ℝ) ^ f := pow_pos (Nat.cast_pos.mpr hd) f
  rw [div_pow, div_pow, div_le_div_iff₀ hbr hdr]
  exact_mod_cast hnat

private theorem real_mul_pow_div_lt_pow_div_of_nat (a b c d u v e f g_exp : ℕ)
    {x y z : ℝ}
    (hx : x = (a : ℝ) / (b : ℝ))
    (hy : y = (c : ℝ) / (d : ℝ))
    (hz : z = (u : ℝ) / (v : ℝ))
    (hb : 0 < b) (hd : 0 < d) (hv : 0 < v)
    (hnat : (a ^ e) * (c ^ f) * (v ^ g_exp) < (u ^ g_exp) * (b ^ e) * (d ^ f)) :
    (x ^ e) * (y ^ f) < z ^ g_exp := by
  rw [hx, hy, hz]
  have hbr : (0 : ℝ) < (b : ℝ) ^ e := pow_pos (Nat.cast_pos.mpr hb) e
  have hdr : (0 : ℝ) < (d : ℝ) ^ f := pow_pos (Nat.cast_pos.mpr hd) f
  have hvr : (0 : ℝ) < (v : ℝ) ^ g_exp := pow_pos (Nat.cast_pos.mpr hv) g_exp
  rw [div_pow, div_pow, div_pow, div_mul_div_comm, div_lt_div_iff₀ (mul_pos hbr hdr) hvr]
  have hcast :
      (((a ^ e) * (c ^ f) * (v ^ g_exp) : ℕ) : ℝ) <
        (((u ^ g_exp) * (b ^ e) * (d ^ f) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  linarith

private theorem window_onePercent_sixteen_cert :
    checkEvenMomentWindow 197 200 16 14 8 = true := by
  decide +kernel

private theorem window_onePercent_fifteen_cert :
    checkEvenMomentWindow 197 200 15 22 41 = true := by
  decide +kernel

private theorem window_fivePercent_thirtyTwo_cert :
    checkEvenMomentWindow 37 40 32 23 140 = true := by
  decide +kernel

/-- **World-Record Quadratic-Logarithmic Rigidity Theorem (`⌊n² / 15⌋` at `1%` Corruption)**:
For **all** `n ≥ 22`, modifying up to `⌊2^{2 n} / 100⌋` entries of `H_n` over `𝔽₃ = ZMod 3`
cannot reduce its rank to `⌊n² / 15⌋`:
`2 ^ (2 * n) / 100 < matrixRigidity (walshHadamard (ZMod 3) n) (n ^ 2 / 15)`.
This improves Alman (`arXiv:2608.06592`, August 2026, Theorem 1: `⌊n² / 80⌋` for `n ≥ 2000`) by
a factor of `5.33×` in rank and `90×` in minimum dimension threshold. -/
theorem walshHadamard_ternary_rigidity_onePercent_div_fifteen {n : ℕ} (hn : 22 ≤ n) :
    2 ^ (2 * n) / 100 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 15) := by
  have hs_err : ((2 ^ (2 * n) / 100 : ℕ) : ℝ) ≤ ((1 : ℝ) / 100) * (2 : ℝ) ^ (2 * n) := by
    have hdiv := nat_div_cast_le_real (a := 2 ^ (2 * n)) (b := 100) (by omega)
    push_cast at hdiv
    linarith
  by_cases hwin_lt : n < 63
  · exact lt_rigidity_of_checkEvenMomentWindow (by norm_num) (δ := (1 : ℝ) / 100)
      (by norm_num) hs_err window_onePercent_fifteen_cert hn (by omega)
  · have hn_ge : 63 ≤ n := by omega
    let h := (n + 2) / 8
    refine lt_rigidity_of_asymptotic_rational_cert
      (δ := (1 : ℝ) / 100) (θ := (197 : ℝ) / 200)
      (c_sig := (511 : ℝ) / 512) (ρ := (7 : ℝ) / 8) (U := (9 : ℝ) / 8)
      (p := 5) (q := 2) (g_min := 8) (a := 9) (b := 10)
      (Kg := 2) (Kk := 7) (K_base := 319)
      (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (real_pow_div_le_pow_div_of_nat 243 256 7 8 8 2 (by norm_num) (by norm_num)
        (by omega) (by omega) (by decide +kernel))
      (by norm_num)
      (by
        have hcert := real_pow_div_le_pow_div_of_nat 531441 8 (4 * 197 ^ 10) (200 ^ 10) 1 9
          (x := (3 : ℝ) ^ 10 * ((9 : ℝ) / 8))
          (y := (2 : ℝ) ^ 2 * ((197 : ℝ) / 200) ^ (2 * 5))
          (by norm_num) (by push_cast; norm_num) (by omega) (by positivity) (by decide +kernel)
        simpa only [pow_one] using hcert)
      (real_pow_div_le_pow_div_of_nat 512 511 9 8 (9 * 2 * 5) 2 (by norm_num) (by norm_num)
        (by omega) (by omega) (by decide +kernel))
      (real_pow_div_le_pow_div_of_nat 200 197 9 8 (9 * 2 * (2 * 2 - 1)) 7 (by norm_num) (by norm_num)
        (by omega) (by omega) (by decide +kernel))
      (real_mul_pow_div_lt_pow_div_of_nat 512 511 8 1 9 8 (9 * 2 * (2 * 2 - 1)) (2 * 9) 319
        (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by decide +kernel))
      (h := h) (by dsimp [h]; omega) (by dsimp [h]; omega) (by dsimp [h]; omega)
      ?_ ?_ hs_err
    · have htwo_hn : 2 * (2 * h) ≤ n := by dsimp [h]; omega
      have hdiv_r : 15 * ((n ^ 2) / 15) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 15
      zify [htwo_hn] at hdiv_r ⊢
      have hz_a : (n : ℤ) - 5 ≤ 8 * (h : ℤ) := by dsimp [h]; omega
      have hz_b : 8 * (h : ℤ) ≤ (n : ℤ) + 2 := by dsimp [h]; omega
      have hz_c : (63 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith only [hdiv_r, hz_a, hz_b, hz_c]
    · have htwo_hn : 2 * (2 * h) ≤ n := by dsimp [h]; omega
      zify [htwo_hn]
      have hz_a : (n : ℤ) - 5 ≤ 8 * (h : ℤ) := by dsimp [h]; omega
      have hz_b : 8 * (h : ℤ) ≤ (n : ℤ) + 2 := by dsimp [h]; omega
      have hz_c : (63 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith only [hz_a, hz_b, hz_c]

/-- **World-Record Quadratic-Logarithmic Rigidity Theorem (`⌊n² / 16⌋` at `1%` Corruption for All `n ≥ 14`)**:
For **all** `n ≥ 14`,
`2 ^ (2 * n) / 100 < matrixRigidity (walshHadamard (ZMod 3) n) (n ^ 2 / 16)`.
This improves Alman (`arXiv:2608.06592`, August 2026: `⌊n² / 80⌋` for `n ≥ 2000`) by `5×` in rank
and `142×` in minimum dimension threshold (`n ≥ 14` vs `n ≥ 2000`). -/
theorem walshHadamard_ternary_rigidity_onePercent_div_sixteen {n : ℕ} (hn : 14 ≤ n) :
    2 ^ (2 * n) / 100 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 16) := by
  by_cases hlt : n < 22
  · have hs_err : ((2 ^ (2 * n) / 100 : ℕ) : ℝ) ≤ ((1 : ℝ) / 100) * (2 : ℝ) ^ (2 * n) := by
      have hdiv := nat_div_cast_le_real (a := 2 ^ (2 * n)) (b := 100) (by omega)
      push_cast at hdiv
      linarith
    exact lt_rigidity_of_checkEvenMomentWindow (by norm_num) (δ := (1 : ℝ) / 100)
      (by norm_num) hs_err window_onePercent_sixteen_cert hn (by omega)
  · have hn_hi : 22 ≤ n := by omega
    have hr_le : (n ^ 2) / 16 ≤ (n ^ 2) / 15 := Nat.div_le_div_left (by norm_num) (by norm_num)
    exact lt_of_lt_of_le (walshHadamard_ternary_rigidity_onePercent_div_fifteen hn_hi)
      (matrixRigidity_anti (walshHadamard (ZMod 3) n) hr_le)

/-- **World-Record Quadratic-Logarithmic Rigidity at `5%` Corruption (`⌊n² / 32⌋` for All `n ≥ 23`)**:
For **all** `n ≥ 23`,
`2 ^ (2 * n) / 20 < matrixRigidity (walshHadamard (ZMod 3) n) (n ^ 2 / 32)`. -/
theorem walshHadamard_ternary_rigidity_fivePercent_div_thirtyTwo {n : ℕ} (hn : 23 ≤ n) :
    2 ^ (2 * n) / 20 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 32) := by
  have hs_err : ((2 ^ (2 * n) / 20 : ℕ) : ℝ) ≤ ((1 : ℝ) / 20) * (2 : ℝ) ^ (2 * n) := by
    have hdiv := nat_div_cast_le_real (a := 2 ^ (2 * n)) (b := 20) (by omega)
    push_cast at hdiv
    linarith
  by_cases hwin_lt : n < 163
  · exact lt_rigidity_of_checkEvenMomentWindow (by norm_num) (δ := (1 : ℝ) / 20)
      (by norm_num) hs_err window_fivePercent_thirtyTwo_cert hn (by omega)
  · have hn_ge : 163 ≤ n := by omega
    let h := (n + 2) / 8
    refine lt_rigidity_of_asymptotic_rational_cert
      (δ := (1 : ℝ) / 20) (θ := (37 : ℝ) / 40)
      (c_sig := (1023 : ℝ) / 1024) (ρ := (4 : ℝ) / 5) (U := (13 : ℝ) / 12)
      (p := 5) (q := 2) (g_min := 10) (a := 11) (b := 6)
      (Kg := 2) (Kk := 65) (K_base := 444)
      (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (real_pow_div_le_pow_div_of_nat 243 256 4 5 10 2 (by norm_num) (by norm_num)
        (by omega) (by omega) (by decide +kernel))
      (by norm_num)
      (by
        have hcert := real_pow_div_le_pow_div_of_nat 3159 4 (4 * 37 ^ 10) (40 ^ 10) 1 11
          (x := (3 : ℝ) ^ 6 * ((13 : ℝ) / 12))
          (y := (2 : ℝ) ^ 2 * ((37 : ℝ) / 40) ^ (2 * 5))
          (by norm_num) (by push_cast; norm_num) (by omega) (by positivity) (by decide +kernel)
        simpa only [pow_one] using hcert)
      (real_pow_div_le_pow_div_of_nat 1024 1023 13 12 (11 * 2 * 5) 2 (by norm_num) (by norm_num)
        (by omega) (by omega) (by decide +kernel))
      (real_pow_div_le_pow_div_of_nat 40 37 13 12 (11 * 2 * (2 * 2 - 1)) 65 (by norm_num) (by norm_num)
        (by omega) (by omega) (by decide +kernel))
      (real_mul_pow_div_lt_pow_div_of_nat 1024 1023 5 1 13 12 (11 * 2 * (2 * 2 - 1)) (2 * 11) 444
        (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by decide +kernel))
      (h := h) (by dsimp [h]; omega) (by dsimp [h]; omega) (by dsimp [h]; omega)
      ?_ ?_ hs_err
    · have htwo_hn : 2 * (2 * h) ≤ n := by dsimp [h]; omega
      have hdiv_r : 32 * ((n ^ 2) / 32) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 32
      zify [htwo_hn] at hdiv_r ⊢
      have hz_a : (n : ℤ) - 5 ≤ 8 * (h : ℤ) := by dsimp [h]; omega
      have hz_b : 8 * (h : ℤ) ≤ (n : ℤ) + 2 := by dsimp [h]; omega
      have hz_c : (163 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith only [hdiv_r, hz_a, hz_b, hz_c]
    · have htwo_hn : 2 * (2 * h) ≤ n := by dsimp [h]; omega
      zify [htwo_hn]
      have hz_a : (n : ℤ) - 5 ≤ 8 * (h : ℤ) := by dsimp [h]; omega
      have hz_b : 8 * (h : ℤ) ≤ (n : ℤ) + 2 := by dsimp [h]; omega
      have hz_c : (163 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith only [hz_a, hz_b, hz_c]

/-- **World-Record Quadratic-Logarithmic Rigidity at `8%` Corruption (`⌊n² / 135⌋` for All `n ≥ 527`)**:
For **all** `n ≥ 527` (at `8% = 2 / 25` corruption, just below the critical phase transition
`(2 - √3) / 3 ≈ 8.93%`),
`(2 * 2 ^ (2 * n)) / 25 < matrixRigidity (walshHadamard (ZMod 3) n) (n ^ 2 / 135)`. -/
theorem walshHadamard_ternary_rigidity_eightPercent_div_hundredThirtyFive {n : ℕ} (hn : 527 ≤ n) :
    (2 * 2 ^ (2 * n)) / 25 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 135) := by
  have hs_err : (((2 * 2 ^ (2 * n)) / 25 : ℕ) : ℝ) ≤ ((2 : ℝ) / 25) * (2 : ℝ) ^ (2 * n) := by
    have hdiv := nat_div_cast_le_real (a := 2 * 2 ^ (2 * n)) (b := 25) (by omega)
    push_cast at hdiv
    linarith
  let h := (n + 2) / 8
  refine lt_rigidity_of_asymptotic_rational_cert
    (δ := (2 : ℝ) / 25) (θ := (22 : ℝ) / 25)
    (c_sig := (4095 : ℝ) / 4096) (ρ := (15 : ℝ) / 16) (U := (9 : ℝ) / 8)
    (p := 29) (q := 12) (g_min := 36) (a := 5) (b := 4)
    (Kg := 1) (Kk := 250) (K_base := 1413)
    (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (real_pow_div_le_pow_div_of_nat (2 ^ 12 * 3 ^ 29) (4 ^ 29) 15 16 36 12
      (by push_cast; norm_num) (by norm_num)
      (Nat.pow_pos (by omega)) (by omega) (by decide +kernel))
    (by norm_num)
    (by
      have hcert := real_pow_div_le_pow_div_of_nat 729 8 (2 ^ 12 * 22 ^ 58) (25 ^ 58) 1 5
        (x := (3 : ℝ) ^ 4 * ((9 : ℝ) / 8))
        (y := (2 : ℝ) ^ 12 * ((22 : ℝ) / 25) ^ (2 * 29))
        (by norm_num)
        (by push_cast; norm_num)
        (by omega) (Nat.pow_pos (by omega)) (by decide +kernel)
      simpa only [pow_one] using hcert)
    (real_pow_div_le_pow_div_of_nat 4096 4095 9 8 (5 * 2 * 29) 1 (by norm_num) (by norm_num)
      (by omega) (by omega) (by decide +kernel))
    (real_pow_div_le_pow_div_of_nat 25 22 9 8 (5 * 2 * (2 * 12 - 1)) 250 (by norm_num) (by norm_num)
      (by omega) (by omega) (by decide +kernel))
    (real_mul_pow_div_lt_pow_div_of_nat 4096 4095 16 1 9 8 (5 * 2 * (2 * 12 - 1)) (12 * 5) 1413
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by decide +kernel))
    (h := h) (by dsimp [h]; omega) (by dsimp [h]; omega) (by dsimp [h]; omega)
    ?_ ?_ hs_err
  · have htwo_hn : 2 * (2 * h) ≤ n := by dsimp [h]; omega
    have hdiv_r : 135 * ((n ^ 2) / 135) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 135
    zify [htwo_hn] at hdiv_r ⊢
    have hz_a : (n : ℤ) - 5 ≤ 8 * (h : ℤ) := by dsimp [h]; omega
    have hz_b : 8 * (h : ℤ) ≤ (n : ℤ) + 2 := by dsimp [h]; omega
    have hz_c : (527 : ℤ) ≤ (n : ℤ) := by omega
    nlinarith only [hdiv_r, hz_a, hz_b, hz_c]
  · by_cases hn_eq : n = 527
    · have hh_val : h = 66 := by
        change (n + 2) / 8 = 66
        rw [hn_eq]
      rw [hn_eq, hh_val]
      decide
    · have hn_ge : 528 ≤ n := by omega
      have htwo_hn : 2 * (2 * h) ≤ n := by dsimp [h]; omega
      zify [htwo_hn]
      have hz_a : (n : ℤ) - 5 ≤ 8 * (h : ℤ) := by dsimp [h]; omega
      have hz_b : 8 * (h : ℤ) ≤ (n : ℤ) + 2 := by dsimp [h]; omega
      have hz_c : (528 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith only [hz_a, hz_b, hz_c]

private theorem bernoulli_archimedean_pow_gt {B M : ℝ} (hB : 1 < B) :
    ∃ e : ℕ, 1 ≤ e ∧ M < B ^ e := by
  have hη : 0 < B - 1 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 ((M - 1) / (B - 1)))
  have hk_ge_one : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
    have : 1 < k := by exact_mod_cast this
    omega
  have hbern : ∀ m : ℕ, 1 + (m : ℝ) * (B - 1) ≤ B ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m' ih =>
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        have hBm_ge : 1 ≤ B ^ m' := one_le_pow₀ hB.le
        nlinarith only [ih, hη, hBm_ge]
  refine ⟨k, hk_ge_one, ?_⟩
  have hdiv_lt : (M - 1) / (B - 1) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  rw [div_lt_iff₀ hη] at hdiv_lt
  linarith [hbern k]

/-- **Quadratic-Logarithmic Rigidity Across the Entire Subcritical Regime `δ ∈ (0, (2 - √3) / 3)`**:
For **every** error fraction `δ ∈ (0, (2 - √3) / 3)`, there exist `c > 0` and `N_min ∈ ℕ` such that
for all `n ≥ N_min`,
`δ * (2 : ℝ) ^ (2 * n) < (matrixRigidity (walshHadamard (ZMod 3) n) ⌊c * (n : ℝ) ^ 2⌋₊ : ℝ)`. -/
theorem walshHadamard_ternary_quadratic_rigidity_below_critical_threshold
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < (2 - Real.sqrt 3) / 3) :
    ∃ (c : ℝ) (N_min : ℕ), 0 < c ∧
      ∀ n : ℕ, N_min ≤ n →
        δ * (2 : ℝ) ^ (2 * n) <
          (matrixRigidity (walshHadamard (ZMod 3) n) (Nat.floor (c * ((n : ℝ) ^ (2 : ℕ)))) : ℝ) := by
  classical
  let θ : ℝ := 1 - ((3 : ℝ) / 2) * δ
  have hsq_three : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt_one : 1 < Real.sqrt 3 := by
    by_contra hle
    push Not at hle
    nlinarith only [hsq_three, hsqrt_pos, hle]
  have hθ_gt_crit : Real.sqrt 3 / 2 < θ := by
    dsimp [θ]
    linarith
  have hθ_pos : 0 < θ := by linarith
  have hθ_lt_one : θ < 1 := by dsimp [θ]; linarith
  have hθ_gt_half : (1 : ℝ) ≤ 2 * θ := by linarith
  have hratio_gt_one : 1 < (4 * (θ ^ (2 : ℕ))) / 3 := by
    have : (3 : ℝ) / 4 < θ ^ (2 : ℕ) := by nlinarith only [hθ_gt_crit, hsq_three, hsqrt_pos]
    linarith
  obtain ⟨p, hp_pos, hp_gt_two⟩ := bernoulli_archimedean_pow_gt hratio_gt_one (M := 2)
  have hfour_three_gt : 2 / (θ ^ (2 * p)) < ((4 : ℝ) / 3) ^ p := by
    have hθp_pos : 0 < θ ^ (2 * p) := pow_pos hθ_pos _
    rw [div_lt_iff₀ hθp_pos]
    have hrew : (((4 * (θ ^ (2 : ℕ))) / 3) ^ p) = (((4 : ℝ) / 3) ^ p) * (θ ^ (2 * p)) := by
      have : (4 * (θ ^ (2 : ℕ))) / 3 = ((4 : ℝ) / 3) * (θ ^ (2 : ℕ)) := by ring
      rw [this, mul_pow, ← pow_mul]
    linarith
  have hfour_three_gt_two : (2 : ℝ) < ((4 : ℝ) / 3) ^ p := by
    have hθp_le : θ ^ (2 * p) ≤ 1 := pow_le_one₀ hθ_pos.le hθ_lt_one.le
    have hθp_pos : 0 < θ ^ (2 * p) := pow_pos hθ_pos _
    have : (2 : ℝ) ≤ 2 / (θ ^ (2 * p)) := by
      rw [le_div_iff₀ hθp_pos]
      linarith
    linarith
  have hex_q : ∃ m : ℕ, (((4 : ℝ) / 3) ^ p) ≤ (2 : ℝ) ^ (m + 1) := by
    obtain ⟨e, _, he⟩ := bernoulli_archimedean_pow_gt (by norm_num : (1 : ℝ) < 2)
      (M := ((4 : ℝ) / 3) ^ p)
    exact ⟨e, le_trans he.le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ e))⟩
  let q : ℕ := Nat.find hex_q
  have hq_upper : (((4 : ℝ) / 3) ^ p) ≤ (2 : ℝ) ^ (q + 1) := Nat.find_spec hex_q
  have hq_pos : 1 ≤ q := by
    by_contra hqz
    have hz : q = 0 := by omega
    rw [hz] at hq_upper
    norm_num at hq_upper
    linarith
  have hq_lower : (2 : ℝ) ^ q < ((4 : ℝ) / 3) ^ p := by
    have hnot := Nat.find_min hex_q (show q - 1 < q by omega)
    have hsub : q - 1 + 1 = q := by omega
    rw [hsub] at hnot
    linarith
  have hov_base_lt_one : (2 : ℝ) ^ q * ((3 : ℝ) / 4) ^ p < 1 := by
    have htf_pos : (0 : ℝ) < ((3 : ℝ) / 4) ^ p := by positivity
    have hmul := mul_lt_mul_of_pos_right hq_lower htf_pos
    have hinv : (((4 : ℝ) / 3) ^ p) * (((3 : ℝ) / 4) ^ p) = 1 := by
      rw [← mul_pow]; norm_num
    linarith
  have hBq_gt_one : 1 < (2 : ℝ) ^ q * (θ ^ (2 * p)) := by
    have hθp_pos : 0 < θ ^ (2 * p) := pow_pos hθ_pos _
    have hlt_q : 2 / (θ ^ (2 * p)) < (2 : ℝ) ^ (q + 1) := lt_of_lt_of_le hfour_three_gt hq_upper
    rw [div_lt_iff₀ hθp_pos, pow_succ'] at hlt_q
    linarith
  have hinv_ov_gt_one : 1 < 1 / ((2 : ℝ) ^ q * ((3 : ℝ) / 4) ^ p) := by
    rw [one_lt_div (by positivity)]
    exact hov_base_lt_one
  obtain ⟨g_ov, _, hg_ov_gt⟩ :=
    bernoulli_archimedean_pow_gt hinv_ov_gt_one (M := (2 : ℝ) ^ q)
  let g_min : ℕ := max 2 g_ov
  have hg_min_ge_two : 2 ≤ g_min := le_max_left _ _
  have hsig_cert_gen : (1 / (2 * θ)) ^ (2 : ℕ) * ((1 / 2 : ℝ) ^ g_min) ≤ 1 - (1 / 2 : ℝ) := by
    have ha_le : (1 / (2 * θ)) ^ (2 : ℕ) ≤ 1 :=
      pow_le_one₀ (by positivity) (by rw [div_le_one (by linarith)]; exact hθ_gt_half)
    have hb_le : ((1 / 2 : ℝ) ^ g_min) ≤ ((1 / 2 : ℝ) ^ (2 : ℕ)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hg_min_ge_two
    have hprod := mul_le_mul ha_le hb_le (by positivity) zero_le_one
    linarith [show (1 : ℝ) * ((1 / 2 : ℝ) ^ (2 : ℕ)) = 1 / 4 by norm_num]
  have hov_cert_gen : ((2 : ℝ) ^ q * ((3 : ℝ) / 4) ^ p) ^ g_min ≤ ((1 / 2 : ℝ) ^ q) := by
    have ha_le : ((2 : ℝ) ^ q * ((3 : ℝ) / 4) ^ p) ^ g_min ≤
        ((2 : ℝ) ^ q * ((3 : ℝ) / 4) ^ p) ^ g_ov :=
      pow_le_pow_of_le_one (by positivity) hov_base_lt_one.le (le_max_right _ _)
    have hb_le : ((2 : ℝ) ^ q * ((3 : ℝ) / 4) ^ p) ^ g_ov ≤ ((1 / 2 : ℝ) ^ q) := by
      rw [one_div_pow] at hg_ov_gt ⊢
      have hpos_l : 0 < ((2 : ℝ) ^ q * ((3 : ℝ) / 4) ^ p) ^ g_ov := by positivity
      have hpos_r : 0 < (2 : ℝ) ^ q := by positivity
      rw [lt_div_iff₀ hpos_l] at hg_ov_gt
      rw [le_div_iff₀ hpos_r]
      linarith
    exact le_trans ha_le hb_le
  obtain ⟨a, ha_pos, ha_gt⟩ := bernoulli_archimedean_pow_gt hBq_gt_one (M := 6)
  have hbase_cert_gen : (3 : ℝ) ^ (1 : ℕ) * (2 : ℝ) ≤ ((2 : ℝ) ^ q * θ ^ (2 * p)) ^ a := by
    linarith
  let Kg : ℕ := a * 2 * p
  have hKg_cert_gen : (1 / (1 / 2 : ℝ)) ^ (a * 2 * p) ≤ (2 : ℝ) ^ Kg := by
    dsimp [Kg]; norm_num
  obtain ⟨Kk, _, hKk_gt⟩ := bernoulli_archimedean_pow_gt (by norm_num : (1 : ℝ) < 2)
    (M := (1 / θ) ^ (a * 2 * (2 * q - 1)))
  obtain ⟨K_base, _, hKbase_gt⟩ := bernoulli_archimedean_pow_gt (by norm_num : (1 : ℝ) < 2)
    (M := (1 / (1 / 2 : ℝ)) ^ (a * 2 * (2 * q - 1)) * ((1 / (1 - (1 / 2 : ℝ))) ^ (q * a)))
  let c : ℝ := 1 / (16 * (a : ℝ) * (q : ℝ))
  have hc_pos : 0 < c := by
    dsimp [c]
    have ha_r : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
    have hq_r : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    positivity
  let N_min : ℕ := 16 * (g_min + Kg + Kk + K_base + 10)
  refine ⟨c, N_min, hc_pos, ?_⟩
  intro n hn
  let h : ℕ := n / 8
  let r : ℕ := Nat.floor (c * ((n : ℝ) ^ (2 : ℕ)))
  let s_err : ℕ := Nat.floor (δ * (2 : ℝ) ^ (2 * n))
  have hs_err_le : (s_err : ℝ) ≤ δ * (2 : ℝ) ^ (2 * n) :=
    Nat.floor_le (by positivity)
  have hs_lt_rig : s_err < matrixRigidity (walshHadamard (ZMod 3) n) r := by
    refine lt_rigidity_of_asymptotic_rational_cert
      (δ := δ) (θ := θ) (c_sig := 1 / 2) (ρ := 1 / 2) (U := 2)
      (p := p) (q := q) (g_min := g_min) (a := a) (b := 1)
      (Kg := Kg) (Kk := Kk) (K_base := K_base)
      hq_pos ha_pos hp_pos rfl hθ_pos hθ_lt_one.le hθ_gt_half
      (by norm_num) (by norm_num) hsig_cert_gen
      (by norm_num) (by norm_num) hov_cert_gen
      (by norm_num) hbase_cert_gen hKg_cert_gen hKk_gt.le hKbase_gt
      (h := h) (by dsimp [h, N_min] at hn ⊢; omega)
      (by dsimp [h]; omega)
      (by dsimp [h, N_min] at hn ⊢; omega)
      ?_ ?_ hs_err_le
    · have hr_le_real : ((a * q * r : ℕ) : ℝ) ≤ ((n : ℝ) ^ (2 : ℕ)) / 16 := by
        have hfl : (r : ℝ) ≤ c * ((n : ℝ) ^ (2 : ℕ)) := Nat.floor_le (by positivity)
        have haq_nn : (0 : ℝ) ≤ (a : ℝ) * (q : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hfl haq_nn
        have ha_ne : (a : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
        have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
        have hrhs_eq :
            ((a : ℝ) * (q : ℝ)) * (c * ((n : ℝ) ^ (2 : ℕ))) = ((n : ℝ) ^ (2 : ℕ)) / 16 := by
          dsimp [c]
          field_simp [ha_ne, hq_ne]
        push_cast
        linarith
      have hgk_ge_real :
          ((n : ℝ) ^ (2 : ℕ)) / 16 ≤ (((n - 2 * (2 * h)) * (2 * h) : ℕ) : ℝ) := by
        have htwo_hn : 2 * (2 * h) ≤ n := by dsimp [h]; omega
        have hh_lo : n - 7 ≤ 8 * h := by dsimp [h]; omega
        have hh_hi : 8 * h ≤ n := by dsimp [h]; omega
        have hn_big : 160 ≤ n := by dsimp [N_min] at hn; omega
        rw [Nat.cast_mul, Nat.cast_sub htwo_hn]
        push_cast
        have hr_lo : (n : ℝ) - 7 ≤ 8 * (h : ℝ) := by
          have : ((n - 7 : ℕ) : ℝ) ≤ ((8 * h : ℕ) : ℝ) := by exact_mod_cast hh_lo
          rw [Nat.cast_sub (by omega)] at this
          push_cast at this
          exact this
        have hr_hi : 8 * (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast hh_hi
        have hr_big : (160 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
        nlinarith only [hr_lo, hr_hi, hr_big]
      rw [one_mul]
      exact_mod_cast le_trans hr_le_real hgk_ge_real
    · let S := Kg + Kk + K_base + 2
      let g_loc := n - 2 * (2 * h)
      let k_loc := 2 * h
      have hk_ge : 2 * S ≤ k_loc := by dsimp [k_loc, S, h, N_min] at hn ⊢; omega
      have hg_ge_S : 2 * S ≤ g_loc := by dsimp [g_loc, S, h, N_min] at hn ⊢; omega
      have hk_pos_loc : 1 ≤ k_loc := by dsimp [S] at hk_ge; omega
      have hpart_a : 2 * (Kg * g_loc) ≤ k_loc * g_loc := by
        have hmul := Nat.mul_le_mul_right g_loc (show 2 * Kg ≤ k_loc by dsimp [S] at hk_ge; omega)
        linarith
      have hpart_b : 2 * (Kk * k_loc + K_base) ≤ g_loc * k_loc := by
        have hkb_le : K_base ≤ K_base * k_loc := Nat.le_mul_of_pos_right K_base hk_pos_loc
        have hsum_k : 2 * (Kk * k_loc + K_base) ≤ (2 * (Kk + K_base)) * k_loc := by linarith
        have hmul := Nat.mul_le_mul_right k_loc
          (show 2 * (Kk + K_base) ≤ g_loc by dsimp [S] at hg_ge_S; omega)
        exact le_trans hsum_k hmul
      have hcomm_gk : k_loc * g_loc = g_loc * k_loc := mul_comm k_loc g_loc
      change Kg * g_loc + Kk * k_loc + K_base ≤ g_loc * k_loc
      omega
  have hlt_succ : δ * (2 : ℝ) ^ (2 * n) < (s_err : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsucc_le : (s_err : ℝ) + 1 ≤ (matrixRigidity (walshHadamard (ZMod 3) n) r : ℝ) := by
    have : s_err + 1 ≤ matrixRigidity (walshHadamard (ZMod 3) n) r := hs_lt_rig
    exact_mod_cast this
  exact lt_of_lt_of_le hlt_succ hsucc_le

/-! ## Section 5: Exact Phase-Transition Obstruction at `δ_* = (2 - √3) / 3` -/

/-- The all-`true` mode `(true, …, true) ∈ BoolCube k`, corresponding to the top-degree
Walsh–Fourier coefficient of `p_{(ys, eps)}` of squared modulus `(3 / 4) ^ k`. -/
def cubeAllTrue (k : ℕ) : BoolCube k :=
  fun _ => true

theorem bernoulliThreeQuartersPMF_cubeAllTrue (k : ℕ) :
    bernoulliThreeQuartersPMF (cubeAllTrue k) = ((3 : ℝ) / 4) ^ k := by
  unfold bernoulliThreeQuartersPMF cubeAllTrue
  simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Sign-alignment character `∏_{j < k} (realBoolSign (eps j) * realBoolSign (eps' j)) ∈ {-1, +1}`
that isolates the top-degree Fourier mode `v = cubeAllTrue k` upon averaging over `eps'`. -/
def topModeSignWeight {k : ℕ} (eps eps' : BoolCube k) : ℝ :=
  ∏ j : Fin k, (realBoolSign (eps j) * realBoolSign (eps' j))

theorem topModeSignWeight_mul_self {k : ℕ} (eps eps' : BoolCube k) :
    topModeSignWeight eps eps' * topModeSignWeight eps eps' = 1 := by
  unfold topModeSignWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one ?_
  intro j _
  have ha := realBoolSign_mul_self (eps j)
  have hb := realBoolSign_mul_self (eps' j)
  nlinarith only [ha, hb]

/-- Sign-orthogonality extraction of the top Walsh–Fourier mode `cubeAllTrue k`:
averaging `topModeSignWeight eps eps' * probeFourierCoeff eps' v` over all `eps' : BoolCube k`
annihilates every `v ≠ cubeAllTrue k` and yields `2 ^ k * probeFourierCoeff eps (cubeAllTrue k)`
at `v = cubeAllTrue k`. -/
theorem sum_topModeSignWeight_probeFourierCoeff {k : ℕ} (eps v : BoolCube k) :
    (∑ eps' : BoolCube k,
        (⟨topModeSignWeight eps eps', 0⟩ : ℂ) * probeFourierCoeff eps' v) =
      if v = cubeAllTrue k then
        (⟨(2 : ℝ) ^ k, 0⟩ : ℂ) * probeFourierCoeff eps (cubeAllTrue k)
      else 0 := by
  have hreal_prod : ∀ (S : Finset (Fin k)) (g : Fin k → ℝ),
      (⟨∏ j ∈ S, g j, 0⟩ : ℂ) = ∏ j ∈ S, (⟨g j, 0⟩ : ℂ) := by
    intro S g
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
        ext <;> simp
  unfold topModeSignWeight probeFourierCoeff
  have hterm : ∀ eps' : BoolCube k,
      (⟨∏ j : Fin k, (realBoolSign (eps j) * realBoolSign (eps' j)), 0⟩ : ℂ) *
        (∏ j : Fin k,
          if v j then ⟨0, realBoolSign (eps' j) * (Real.sqrt 3 / 2)⟩
          else ⟨-(1 : ℝ) / 2, 0⟩) =
      ∏ j : Fin k,
        ((⟨realBoolSign (eps j) * realBoolSign (eps' j), 0⟩ : ℂ) *
          (if v j then ⟨0, realBoolSign (eps' j) * (Real.sqrt 3 / 2)⟩
           else ⟨-(1 : ℝ) / 2, 0⟩)) := by
    intro eps'
    rw [hreal_prod, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  have hps := (Fintype.prod_sum (fun (j : Fin k) (b : Bool) =>
    (⟨realBoolSign (eps j) * realBoolSign b, 0⟩ : ℂ) *
      (if v j then ⟨0, realBoolSign b * (Real.sqrt 3 / 2)⟩
       else ⟨-(1 : ℝ) / 2, 0⟩))).symm
  change (∑ eps' : Fin k → Bool, _) = _
  rw [hps]
  have hcoord : ∀ j : Fin k,
      (∑ b : Bool,
        (⟨realBoolSign (eps j) * realBoolSign b, 0⟩ : ℂ) *
          (if v j then ⟨0, realBoolSign b * (Real.sqrt 3 / 2)⟩
           else ⟨-(1 : ℝ) / 2, 0⟩)) =
      if v j then
        (⟨2, 0⟩ : ℂ) * ⟨0, realBoolSign (eps j) * (Real.sqrt 3 / 2)⟩
      else 0 := by
    intro j
    rw [Fintype.sum_bool]
    cases v j <;> cases eps j
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte, realBoolSign]
      ext <;>
        (simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
           Complex.zero_re, Complex.zero_im]; ring)
  simp_rw [hcoord]
  by_cases hv : v = cubeAllTrue k
  · subst hv
    simp only [↓reduceIte, cubeAllTrue]
    rw [Finset.prod_mul_distrib]
    congr 1
    have htwo_pow : (∏ _j : Fin k, (⟨2, 0⟩ : ℂ)) = ⟨(2 : ℝ) ^ k, 0⟩ := by
      rw [← hreal_prod]
      simp
    exact htwo_pow
  · simp only [hv, ↓reduceIte]
    have hex_false : ∃ j : Fin k, v j = false := by
      by_contra hall
      push Not at hall
      apply hv
      funext j
      cases h : v j
      · exact False.elim (hall j h)
      · rfl
    obtain ⟨j_false, hj_false⟩ := hex_false
    exact Finset.prod_eq_zero (Finset.mem_univ j_false) (by simp [hj_false])

/-- Exact sign-weighted real inner-product sum on any matching top-mode fiber tuple `zs`:
if `ys ∈ indepCubeTuples n k` and `tupleSpanVec zs (cubeAllTrue k) = tupleSpanVec ys (cubeAllTrue k)`,
then `∑_{eps'} topModeSignWeight eps eps' * Re ⟨p_{(ys, eps)}, p_{(zs, eps')}⟩ = 2 ^ k * (3 / 4) ^ k`. -/
theorem sum_topModeSignWeight_cInner_probe_re {n k : ℕ}
    {ys : Fin k → BoolCube n} (hys : ys ∈ indepCubeTuples n k)
    (zs : Fin k → BoolCube n) (eps : BoolCube k)
    (hmatch : tupleSpanVec zs (cubeAllTrue k) = tupleSpanVec ys (cubeAllTrue k)) :
    (∑ eps' : BoolCube k,
      topModeSignWeight eps eps' *
        (cInner
          (phaseEncode ((walshHadamard (ZMod 3) n).mulVec (probeVec ys eps)))
          (phaseEncode ((walshHadamard (ZMod 3) n).mulVec (probeVec zs eps')))).re) =
    ((2 : ℝ) ^ k) * (((3 : ℝ) / 4) ^ k) := by
  have hinj_y : Function.Injective (tupleSpanVec ys) :=
    (mem_indepCubeTuples_iff_injective ys).mp hys
  have hre_mul : ∀ (r : ℝ) (z : ℂ), r * z.re = ((⟨r, 0⟩ : ℂ) * z).re := by
    intro r z
    simp
  simp_rw [hre_mul]
  have hsum_re : ∀ (S : Finset (BoolCube k)) (f : BoolCube k → ℂ),
      (∑ x ∈ S, (f x).re) = (∑ x ∈ S, f x).re := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]
  rw [hsum_re]
  suffices hcomplex :
      (∑ eps' : BoolCube k,
        (⟨topModeSignWeight eps eps', 0⟩ : ℂ) *
          cInner
            (phaseEncode ((walshHadamard (ZMod 3) n).mulVec (probeVec ys eps)))
            (phaseEncode ((walshHadamard (ZMod 3) n).mulVec (probeVec zs eps')))) =
      ⟨((2 : ℝ) ^ k) * (((3 : ℝ) / 4) ^ k), 0⟩ by
    rw [hcomplex]
  simp_rw [cInner_probe_target_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap_inner : ∀ u : BoolCube k,
      (∑ eps' : BoolCube k, ∑ v : BoolCube k,
        (⟨topModeSignWeight eps eps', 0⟩ : ℂ) *
          (if tupleSpanVec ys u = tupleSpanVec zs v then
            cConj (probeFourierCoeff eps u) * probeFourierCoeff eps' v
           else 0)) =
      ∑ v : BoolCube k,
        if tupleSpanVec ys u = tupleSpanVec zs v then
          cConj (probeFourierCoeff eps u) *
            (∑ eps' : BoolCube k,
              (⟨topModeSignWeight eps eps', 0⟩ : ℂ) * probeFourierCoeff eps' v)
        else 0 := by
    intro u
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro v _
    by_cases hEq : tupleSpanVec ys u = tupleSpanVec zs v
    · simp only [hEq, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => by ring)
    · simp [hEq]
  simp_rw [hswap_inner, sum_topModeSignWeight_probeFourierCoeff]
  have hv_collapse : ∀ u : BoolCube k,
      (∑ v : BoolCube k,
        if tupleSpanVec ys u = tupleSpanVec zs v then
          cConj (probeFourierCoeff eps u) *
            (if v = cubeAllTrue k then
              (⟨(2 : ℝ) ^ k, 0⟩ : ℂ) * probeFourierCoeff eps (cubeAllTrue k)
             else 0)
        else 0) =
      if tupleSpanVec ys u = tupleSpanVec zs (cubeAllTrue k) then
        cConj (probeFourierCoeff eps u) *
          ((⟨(2 : ℝ) ^ k, 0⟩ : ℂ) * probeFourierCoeff eps (cubeAllTrue k))
      else 0 := by
    intro u
    rw [Finset.sum_eq_single (cubeAllTrue k)]
    · simp
    · intro v _ hne
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  simp_rw [hv_collapse, hmatch]
  rw [Finset.sum_eq_single (cubeAllTrue k)]
  · simp only [↓reduceIte]
    have hassoc :
        cConj (probeFourierCoeff eps (cubeAllTrue k)) *
            ((⟨(2 : ℝ) ^ k, 0⟩ : ℂ) * probeFourierCoeff eps (cubeAllTrue k)) =
          (⟨(2 : ℝ) ^ k, 0⟩ : ℂ) *
            (cConj (probeFourierCoeff eps (cubeAllTrue k)) *
              probeFourierCoeff eps (cubeAllTrue k)) := by
      ring
    rw [hassoc, cConj_mul_self, cSq_probeFourierCoeff, bernoulliThreeQuartersPMF_cubeAllTrue]
    ext <;> simp
  · intro u _ hne
    have hspan_ne : tupleSpanVec ys u ≠ tupleSpanVec ys (cubeAllTrue k) :=
      fun hEq => hne (hinj_y hEq)
    simp [hspan_ne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- Explicit `𝔽₂`-linear transvection involution on `BoolCube n` mapping any nonzero vector
`w_left` to any nonzero vector `w_right`. -/
private theorem exists_xorLinearInvolution_mapping {n : ℕ}
    {w_left w_right : BoolCube n}
    (hw_left : w_left ≠ cubeZero n) (hw_right : w_right ≠ cubeZero n) :
    ∃ T : BoolCube n → BoolCube n,
      T (cubeZero n) = cubeZero n ∧
      (∀ x y : BoolCube n, T (cubeXor x y) = cubeXor (T x) (T y)) ∧
      (∀ x : BoolCube n, T (T x) = x) ∧
      T w_left = w_right := by
  have hex_l : ∃ i : Fin n, w_left i = true := by
    by_contra hall
    push Not at hall
    apply hw_left
    funext i
    cases h : w_left i
    · rfl
    · exact False.elim (hall i h)
  have hex_r : ∃ i : Fin n, w_right i = true := by
    by_contra hall
    push Not at hall
    apply hw_right
    funext i
    cases h : w_right i
    · rfl
    · exact False.elim (hall i h)
  obtain ⟨i_left, hi_left⟩ := hex_l
  obtain ⟨i_right, hi_right⟩ := hex_r
  have hex_func :
      ∃ ℓ : BoolCube n → Bool,
        ℓ (cubeZero n) = false ∧
        (∀ x y : BoolCube n, ℓ (cubeXor x y) = xor (ℓ x) (ℓ y)) ∧
        ℓ w_left = true ∧
        ℓ w_right = true := by
    cases hr_at_l : w_right i_left
    · cases hl_at_r : w_left i_right
      · refine ⟨fun x => xor (x i_left) (x i_right), rfl, ?_, ?_, ?_⟩
        · intro x y
          unfold cubeXor
          dsimp only []
          cases x i_left <;> cases x i_right <;> cases y i_left <;> cases y i_right <;> rfl
        · simp [hi_left, hl_at_r]
        · simp [hr_at_l, hi_right]
      · exact ⟨fun x => x i_right, rfl, fun _ _ => rfl, hl_at_r, hi_right⟩
    · exact ⟨fun x => x i_left, rfl, fun _ _ => rfl, hi_left, hr_at_l⟩
  obtain ⟨ℓ, hℓ_zero, hℓ_xor, hℓ_left, hℓ_right⟩ := hex_func
  let d : BoolCube n := cubeXor w_left w_right
  have hℓ_d : ℓ d = false := by
    dsimp [d]
    rw [hℓ_xor, hℓ_left, hℓ_right]
    rfl
  let T : BoolCube n → BoolCube n := fun x => if ℓ x then cubeXor x d else x
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · dsimp [T]
    simp [hℓ_zero]
  · intro x y
    dsimp [T]
    rw [hℓ_xor]
    cases hℓx : ℓ x <;> cases hℓy : ℓ y <;>
      (simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
         Bool.false_eq_true, ↓reduceIte]
       try (funext i; unfold cubeXor; cases x i <;> cases y i <;> cases d i <;> rfl))
  · intro x
    dsimp [T]
    cases hℓx : ℓ x
    · simp [hℓx]
    · simp only [↓reduceIte, hℓ_xor, hℓx, hℓ_d, Bool.true_xor, Bool.not_false]
      exact cubeXor_cancel_right x d
  · dsimp [T, d]
    simp only [hℓ_left, ↓reduceIte]
    funext i
    unfold cubeXor
    cases w_left i <;> cases w_right i <;> rfl

private theorem map_tupleSpanVec_of_xorLinear {n : ℕ}
    (T : BoolCube n → BoolCube n)
    (hT_zero : T (cubeZero n) = cubeZero n)
    (hT_xor : ∀ x y : BoolCube n, T (cubeXor x y) = cubeXor (T x) (T y)) :
    ∀ {k : ℕ} (zs : Fin k → BoolCube n) (u : BoolCube k),
      T (tupleSpanVec zs u) = tupleSpanVec (T ∘ zs) u
  | 0, zs, u => by
      have hu : u = cubeZero 0 := Subsingleton.elim _ _
      rw [hu, tupleSpanVec_zero, tupleSpanVec_zero, hT_zero]
  | k + 1, zs, u => by
      have hzs : zs = Fin.snoc (Fin.init zs) (zs (Fin.last k)) := (Fin.snoc_init_self zs).symm
      have hu : u = Fin.snoc (Fin.init u) (u (Fin.last k)) := (Fin.snoc_init_self u).symm
      have hcomp :
          T ∘ Fin.snoc (Fin.init zs) (zs (Fin.last k)) =
            Fin.snoc (T ∘ Fin.init zs) (T (zs (Fin.last k))) := by
        funext j
        refine Fin.lastCases (by simp) (fun i => by simp [Fin.init]) j
      conv_lhs => rw [hzs, hu]
      conv_rhs => rw [hzs, hu, hcomp]
      rw [tupleSpanVec_snoc, tupleSpanVec_snoc]
      cases u (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact map_tupleSpanVec_of_xorLinear T hT_zero hT_xor (Fin.init zs) (Fin.init u)
      · simp only [↓reduceIte, hT_xor]
        rw [map_tupleSpanVec_of_xorLinear T hT_zero hT_xor (Fin.init zs) (Fin.init u)]

/-- Exact equidistribution of total-XOR fibers `zs ↦ tupleSpanVec zs (cubeAllTrue k)` over all
`2 ^ n - 1` nonzero vectors in `BoolCube n` (`1 ≤ k`). -/
theorem card_indepCubeTuples_topModeFiber {n k : ℕ} (hk_pos : 1 ≤ k)
    {w : BoolCube n} (hw_ne : w ≠ cubeZero n) :
    ((indepCubeTuples n k).filter (fun zs => tupleSpanVec zs (cubeAllTrue k) = w)).card *
      (2 ^ n - 1) =
    (indepCubeTuples n k).card := by
  let Fiber : BoolCube n → Finset (Fin k → BoolCube n) :=
    fun v => (indepCubeTuples n k).filter (fun zs => tupleSpanVec zs (cubeAllTrue k) = v)
  let Nonzero : Finset (BoolCube n) :=
    (Finset.univ : Finset (BoolCube n)).erase (cubeZero n)
  have hall_ne_zero : ∀ zs ∈ indepCubeTuples n k, tupleSpanVec zs (cubeAllTrue k) ≠ cubeZero n := by
    intro zs hzs hEq
    have hinj : Function.Injective (tupleSpanVec zs) :=
      (mem_indepCubeTuples_iff_injective zs).mp hzs
    rw [← tupleSpanVec_zero zs] at hEq
    have hall_zero := hinj hEq
    have hat := congrFun hall_zero ⟨0, by omega⟩
    unfold cubeAllTrue cubeZero at hat
    cases hat
  have hpart : indepCubeTuples n k = Nonzero.biUnion Fiber := by
    ext zs
    simp only [Finset.mem_biUnion, Nonzero, Finset.mem_erase, Finset.mem_univ, and_true,
      Fiber, Finset.mem_filter]
    constructor
    · intro hzs
      exact ⟨tupleSpanVec zs (cubeAllTrue k), hall_ne_zero zs hzs, hzs, rfl⟩
    · rintro ⟨_, _, hzs, _⟩
      exact hzs
  have hdisj : (Nonzero : Set (BoolCube n)).PairwiseDisjoint Fiber := by
    intro v_a _ v_b _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro zs ha hb
    exact hne ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have hfiber_eq : ∀ v ∈ Nonzero, (Fiber v).card = (Fiber w).card := by
    intro v hv
    have hv_ne : v ≠ cubeZero n := (Finset.mem_erase.mp hv).1
    obtain ⟨T, hT_zero, hT_xor, hT_inv, hT_vw⟩ :=
      exists_xorLinearInvolution_mapping hv_ne hw_ne
    have hinj_T : Function.Injective T := Function.LeftInverse.injective hT_inv
    have hspan_card : ∀ zs : Fin k → BoolCube n,
        (tupleSpanFinset (T ∘ zs)).card = (tupleSpanFinset zs).card := by
      intro zs
      have himg : tupleSpanFinset (T ∘ zs) = (tupleSpanFinset zs).image T := by
        ext y
        simp only [tupleSpanFinset, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, rfl⟩
          exact ⟨tupleSpanVec zs u, ⟨u, rfl⟩,
            map_tupleSpanVec_of_xorLinear T hT_zero hT_xor zs u⟩
        · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
          exact ⟨u, (map_tupleSpanVec_of_xorLinear T hT_zero hT_xor zs u).symm⟩
      rw [himg, Finset.card_image_of_injective _ hinj_T]
    refine Finset.card_bij (fun zs _ => T ∘ zs) ?hmem ?hinj ?hsurj
    · intro zs hzs
      obtain ⟨hzs_ind, hzs_v⟩ := Finset.mem_filter.mp hzs
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hspan_card, (Finset.mem_filter.mp hzs_ind).2]
      · rw [← map_tupleSpanVec_of_xorLinear T hT_zero hT_xor zs (cubeAllTrue k), hzs_v, hT_vw]
    · intro z_a _ z_b _ hEq
      funext j
      have := congrFun hEq j
      dsimp at this
      have := congrArg T this
      rwa [hT_inv, hT_inv] at this
    · intro zs hzs
      obtain ⟨hzs_ind, hzs_w⟩ := Finset.mem_filter.mp hzs
      refine ⟨T ∘ zs, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hspan_card, (Finset.mem_filter.mp hzs_ind).2]
        · rw [← map_tupleSpanVec_of_xorLinear T hT_zero hT_xor zs (cubeAllTrue k), hzs_w,
            ← hT_vw, hT_inv]
      · funext j
        exact hT_inv (zs j)
  have hNonzero_card : Nonzero.card = 2 ^ n - 1 := by
    dsimp [Nonzero]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_boolCube]
  conv_rhs => rw [hpart]
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfiber_eq, Finset.sum_const,
    smul_eq_mul, hNonzero_card, mul_comm]

/-- **Universal Lower Bound on Unrelaxed Overlap Moments Across All Sparsities and Exponents**:
For **every** dimension `n`, **every** probe sparsity `1 ≤ k ≤ n`, **every** moment exponent
`s : ℕ` (both odd and even!), and **every** `α ∈ probeDomain n k`,
`((3 / 4) ^ (k * s)) / (2 ^ n - 1) ≤ 𝔼_{β ∈ probeDomain n k} [|⟨p_α, p_β⟩| ^ s]`.
This shows that the top-degree diagonal Walsh–Fourier overlap `(3 / 4) ^ (k * s) / (2 ^ n - 1)`
cannot be avoided by changing `k` or switching between odd and even moments `s`. -/
theorem diagonal_fourier_overlap_moment_ge {n k : ℕ}
    (hk_pos : 1 ≤ k) (hkn : k ≤ n) (s : ℕ)
    {α : (Fin k → BoolCube n) × BoolCube k} (hα : α ∈ probeDomain n k) :
    let H := walshHadamard (ZMod 3) n
    let p : (Fin k → BoolCube n) × BoolCube k → (BoolCube n → ℂ) :=
      fun γ => phaseEncode (H.mulVec (probeVec γ.1 γ.2))
    (((3 : ℝ) / 4) ^ (k * s)) / ((2 : ℝ) ^ n - 1) ≤
      (∑ β ∈ probeDomain n k, (Real.sqrt (cSq (cInner (p α) (p β)))) ^ s) /
        ((probeDomain n k).card : ℝ) := by
  intro H p
  classical
  have hn_pos : 1 ≤ n := le_trans hk_pos hkn
  have htwon_gt_one : (1 : ℝ) < (2 : ℝ) ^ n :=
    one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hdenom_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  have hys : α.1 ∈ indepCubeTuples n k := (Finset.mem_product.mp hα).1
  have hwy_ne : tupleSpanVec α.1 (cubeAllTrue k) ≠ cubeZero n := by
    intro hEq
    have hinj : Function.Injective (tupleSpanVec α.1) :=
      (mem_indepCubeTuples_iff_injective α.1).mp hys
    rw [← tupleSpanVec_zero α.1] at hEq
    have hall_zero := hinj hEq
    have hat := congrFun hall_zero ⟨0, by omega⟩
    unfold cubeAllTrue cubeZero at hat
    cases hat
  let MatchFiber : Finset (Fin k → BoolCube n) :=
    (indepCubeTuples n k).filter
      (fun zs => tupleSpanVec zs (cubeAllTrue k) = tupleSpanVec α.1 (cubeAllTrue k))
  have hMatch_card : MatchFiber.card * (2 ^ n - 1) = (indepCubeTuples n k).card :=
    card_indepCubeTuples_topModeFiber hk_pos hwy_ne
  have hper_zs : ∀ zs ∈ MatchFiber,
      ((2 : ℝ) ^ k) * (((3 : ℝ) / 4) ^ (k * s)) ≤
        ∑ eps' : BoolCube k, (Real.sqrt (cSq (cInner (p α) (p (zs, eps'))))) ^ s := by
    intro zs hzs
    have hmatch : tupleSpanVec zs (cubeAllTrue k) = tupleSpanVec α.1 (cubeAllTrue k) :=
      (Finset.mem_filter.mp hzs).2
    have hpt : ∀ eps' : BoolCube k,
        topModeSignWeight α.2 eps' * (cInner (p α) (p (zs, eps'))).re ≤
          Real.sqrt (cSq (cInner (p α) (p (zs, eps')))) := by
      intro eps'
      let w := topModeSignWeight α.2 eps'
      let z := cInner (p α) (p (zs, eps'))
      have hw_sq : w * w = 1 := topModeSignWeight_mul_self α.2 eps'
      have hz_re_sq : z.re ^ (2 : ℕ) ≤ cSq z := re_sq_le_cSq z
      have hsqrt_nn : 0 ≤ Real.sqrt (cSq z) := Real.sqrt_nonneg _
      have hsqrt_sq : (Real.sqrt (cSq z)) ^ (2 : ℕ) = cSq z := Real.sq_sqrt (cSq_nonneg z)
      have hprod_sq : (w * z.re) ^ (2 : ℕ) ≤ (Real.sqrt (cSq z)) ^ (2 : ℕ) := by
        nlinarith only [hw_sq, hz_re_sq, hsqrt_sq]
      by_contra hgt
      push Not at hgt
      nlinarith only [hprod_sq, hsqrt_nn, hgt]
    have hsum_ge :
        ((2 : ℝ) ^ k) * (((3 : ℝ) / 4) ^ k) ≤
          ∑ eps' : BoolCube k, Real.sqrt (cSq (cInner (p α) (p (zs, eps')))) := by
      have hid := sum_topModeSignWeight_cInner_probe_re hys zs α.2 hmatch
      have hα_eta : (α.1, α.2) = α := Prod.eta α
      dsimp [p, H]
      rw [← hid]
      exact Finset.sum_le_sum (fun eps' _ => by simpa [p, H, hα_eta] using hpt eps')
    have hcard_univ : ((Finset.univ : Finset (BoolCube k)).card : ℝ) = (2 : ℝ) ^ k := by
      rw [Finset.card_univ, card_boolCube, Nat.cast_pow, Nat.cast_ofNat]
    have htwok_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmean_one :
        ((3 : ℝ) / 4) ^ k ≤
          (∑ eps' ∈ (Finset.univ : Finset (BoolCube k)),
            Real.sqrt (cSq (cInner (p α) (p (zs, eps'))))) /
            ((Finset.univ : Finset (BoolCube k)).card : ℝ) := by
      rw [hcard_univ, le_div_iff₀ htwok_pos]
      linarith
    have hmean_s :
        (((3 : ℝ) / 4) ^ k) ^ s ≤
          (∑ eps' ∈ (Finset.univ : Finset (BoolCube k)),
            (Real.sqrt (cSq (cInner (p α) (p (zs, eps'))))) ^ s) /
            ((Finset.univ : Finset (BoolCube k)).card : ℝ) :=
      le_trans (pow_le_pow_left₀ (by positivity) hmean_one s)
        (nonneg_pow_mean_le Finset.univ_nonempty (fun _ _ => Real.sqrt_nonneg _) s)
    rw [← pow_mul, hcard_univ, le_div_iff₀ htwok_pos] at hmean_s
    linarith
  have hsub_prod :
      MatchFiber ×ˢ (Finset.univ : Finset (BoolCube k)) ⊆ probeDomain n k := by
    intro β hβ
    rw [Finset.mem_product] at hβ
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hβ.1).1, Finset.mem_univ _⟩
  have hsum_total :
      (MatchFiber.card : ℝ) * (((2 : ℝ) ^ k) * (((3 : ℝ) / 4) ^ (k * s))) ≤
        ∑ β ∈ probeDomain n k, (Real.sqrt (cSq (cInner (p α) (p β)))) ^ s := by
    calc
      (MatchFiber.card : ℝ) * (((2 : ℝ) ^ k) * (((3 : ℝ) / 4) ^ (k * s)))
        = ∑ _zs ∈ MatchFiber, (((2 : ℝ) ^ k) * (((3 : ℝ) / 4) ^ (k * s))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ zs ∈ MatchFiber,
            ∑ eps' : BoolCube k, (Real.sqrt (cSq (cInner (p α) (p (zs, eps'))))) ^ s :=
            Finset.sum_le_sum hper_zs
      _ = ∑ β ∈ MatchFiber ×ˢ (Finset.univ : Finset (BoolCube k)),
            (Real.sqrt (cSq (cInner (p α) (p β)))) ^ s := by
            rw [← Finset.sum_product']
      _ ≤ ∑ β ∈ probeDomain n k, (Real.sqrt (cSq (cInner (p α) (p β)))) ^ s :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_prod
              (fun _ _ _ => pow_nonneg (Real.sqrt_nonneg _) s)
  have hΩ_ne : (probeDomain n k).Nonempty := probeDomain_nonempty hkn
  have hΩ_pos : (0 : ℝ) < (probeDomain n k).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ_ne)
  have hΩ_card : ((probeDomain n k).card : ℝ) = ((indepCubeTuples n k).card : ℝ) * (2 : ℝ) ^ k := by
    exact_mod_cast card_probeDomain n k
  have htwon_ge_one : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  have hMatch_real :
      (MatchFiber.card : ℝ) * ((2 : ℝ) ^ n - 1) = ((indepCubeTuples n k).card : ℝ) := by
    have hcast : ((MatchFiber.card * (2 ^ n - 1) : ℕ) : ℝ) = ((indepCubeTuples n k).card : ℝ) := by
      exact_mod_cast hMatch_card
    rw [Nat.cast_mul, Nat.cast_sub htwon_ge_one] at hcast
    push_cast at hcast
    exact hcast
  rw [le_div_iff₀ hΩ_pos]
  have hident :
      ((((3 : ℝ) / 4) ^ (k * s)) / ((2 : ℝ) ^ n - 1)) * ((probeDomain n k).card : ℝ) =
        (MatchFiber.card : ℝ) * (((2 : ℝ) ^ k) * (((3 : ℝ) / 4) ^ (k * s))) := by
    rw [hΩ_card, ← hMatch_real]
    field_simp [ne_of_gt hdenom_pos]
  linarith

/-- **Exact Phase-Transition Collapse of Alman's Signed-Column Phase Method at `δ_* = (2 - √3) / 3`**:
For **every** dimension `n`, **every** probe sparsity `1 ≤ k ≤ n`, **every** moment exponent
`s : ℕ` (both odd and even), **every** `α ∈ probeDomain n k`, and **every** error fraction
`δ ∈ [(2 - √3) / 3, 2 / 3]`, the unrelaxed Lemma 2 `TT*` upper bound on `3 ^ r` satisfies
`((1 - (3 / 2) * δ) ^ (2 * k * s)) / (𝔼_{β ∈ probeDomain n k} [|⟨p_α, p_β⟩| ^ s]) < 2 ^ n`
(indeed `≤ 2 ^ n - 1`), forcing `3 ^ r < 2 ^ n`, i.e., `r < (log₃ 2) * n = O(log N)`.
Together with `walshHadamard_ternary_quadratic_rigidity_below_critical_threshold`, this locates
the exact phase transition of the ternary signed-column phase method at `δ_* = (2 - √3) / 3`. -/
theorem signed_column_phase_method_collapses_at_critical_threshold
    {n k : ℕ} (hk_pos : 1 ≤ k) (hkn : k ≤ n) (s : ℕ)
    {α : (Fin k → BoolCube n) × BoolCube k} (hα : α ∈ probeDomain n k)
    {δ : ℝ} (hδ_ge : (2 - Real.sqrt 3) / 3 ≤ δ) (hδ_le : δ ≤ 2 / 3) :
    let H := walshHadamard (ZMod 3) n
    let p : (Fin k → BoolCube n) × BoolCube k → (BoolCube n → ℂ) :=
      fun γ => phaseEncode (H.mulVec (probeVec γ.1 γ.2))
    ((1 - ((3 : ℝ) / 2) * δ) ^ (2 * k * s)) /
        ((∑ β ∈ probeDomain n k, (Real.sqrt (cSq (cInner (p α) (p β)))) ^ s) /
          ((probeDomain n k).card : ℝ)) <
      (2 : ℝ) ^ n := by
  intro H p
  have hsq_three : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hθ_nn : 0 ≤ 1 - ((3 : ℝ) / 2) * δ := by linarith
  have hθ_le_crit : 1 - ((3 : ℝ) / 2) * δ ≤ Real.sqrt 3 / 2 := by linarith
  have hθ_sq_le : (1 - ((3 : ℝ) / 2) * δ) ^ (2 : ℕ) ≤ (3 : ℝ) / 4 := by
    nlinarith only [hsq_three, hsqrt_pos, hθ_nn, hθ_le_crit]
  have hnum_le : (1 - ((3 : ℝ) / 2) * δ) ^ (2 * k * s) ≤ ((3 : ℝ) / 4) ^ (k * s) := by
    have hexp : 2 * k * s = 2 * (k * s) := by ring
    rw [hexp, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hθ_sq_le (k * s)
  have hn_pos : 1 ≤ n := le_trans hk_pos hkn
  have htwon_gt_one : (1 : ℝ) < (2 : ℝ) ^ n :=
    one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hdenom_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  have hov_ge := diagonal_fourier_overlap_moment_ge hk_pos hkn s hα
  dsimp only [] at hov_ge
  let E_ov : ℝ :=
    (∑ β ∈ probeDomain n k, (Real.sqrt (cSq (cInner (p α) (p β)))) ^ s) /
      ((probeDomain n k).card : ℝ)
  have hlb_pos : (0 : ℝ) < (((3 : ℝ) / 4) ^ (k * s)) / ((2 : ℝ) ^ n - 1) :=
    div_pos (by positivity) hdenom_pos
  have hE_pos : 0 < E_ov := lt_of_lt_of_le hlb_pos hov_ge
  have hratio_le :
      ((1 - ((3 : ℝ) / 2) * δ) ^ (2 * k * s)) / E_ov ≤ (2 : ℝ) ^ n - 1 := by
    rw [div_le_iff₀ hE_pos]
    have hmul_ov := mul_le_mul_of_nonneg_right hov_ge hdenom_pos.le
    have hcancel_lb :
        ((((3 : ℝ) / 4) ^ (k * s)) / ((2 : ℝ) ^ n - 1)) * ((2 : ℝ) ^ n - 1) =
          ((3 : ℝ) / 4) ^ (k * s) := by
      field_simp [ne_of_gt hdenom_pos]
    linarith only [hnum_le, hmul_ov, hcancel_lb]
  change ((1 - ((3 : ℝ) / 2) * δ) ^ (2 * k * s)) / E_ov < (2 : ℝ) ^ n
  linarith

end TruthMines.ValiantMatrixRigidity
