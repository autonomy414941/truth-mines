import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TruthMines.CasasAlveroConjecture.HasseDerivativesAndAffineReductions

/-!
# Almost-Counterexamples at the Top Four Derivative Levels (`i = d - 1, d - 2, d - 3, d - 4`)

Explicit real monic degree-`d` polynomials `f ∈ ℝ[X]` with `f(0) = 0` that share a root with
every Hasse-Schmidt derivative `hasseDeriv k f` (`1 ≤ k < d`, `k ≠ i`) while remaining
coprime to `hasseDeriv i f`, for each of the top four derivative levels:
- `almostCounterexample_topLevel` (`i = d - 1`, `d ≥ 2`);
- `almostCounterexample_secondTopLevel` (`i = d - 2`, `d ≥ 3`);
- `almostCounterexample_thirdTopLevel` (`i = d - 3`, `d ≥ 4`);
- `almostCounterexample_fourthTopLevel` (`i = d - 4`, `d ≥ 5`).

These witnesses generalize the classical `i ∈ {d - 3, d - 2, d - 1}` construction of Schaub
and Spivakovsky (*J. Commut. Algebra* 17(2), 2025, Theorem 5) to codimension four (`i = d - 4`)
for all degrees `d ≥ 5`.
-/

set_option autoImplicit false

namespace TruthMines.CasasAlveroConjecture

open Polynomial

private theorem isCoprime_X_sub_C_of_eval_ne_zero {K : Type*} [Field K] {g : K[X]} {r : K}
    (hr : g.eval r ≠ 0) : IsCoprime (X - C r) g := by
  refine ⟨-C (g.eval r)⁻¹ * (g /ₘ (X - C r)), C (g.eval r)⁻¹, ?_⟩
  have hdiv := modByMonic_add_div g (X - C r)
  rw [modByMonic_X_sub_C_eq_C_eval] at hdiv
  calc
    -C (g.eval r)⁻¹ * (g /ₘ (X - C r)) * (X - C r) + C (g.eval r)⁻¹ * g
      = C (g.eval r)⁻¹ * (g - (X - C r) * (g /ₘ (X - C r))) := by ring
    _ = C (g.eval r)⁻¹ * C (g.eval r) := by
      congr 1
      linear_combination -hdiv
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hr, C_1]

private theorem isCoprime_X_of_eval_zero_ne_zero {K : Type*} [Field K] {g : K[X]}
    (h0 : g.eval 0 ≠ 0) : IsCoprime X g := by
  simpa using isCoprime_X_sub_C_of_eval_ne_zero h0

private theorem hasseDeriv_C_mul {R : Type*} [CommRing R] (k : ℕ) (a : R) (p : R[X]) :
    hasseDeriv k (C a * p) = C a * hasseDeriv k p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

private theorem hasseDeriv_X_pow_mul_eval_zero {R : Type*} [CommRing R] {m k : ℕ}
    (hk : k < m) (g : R[X]) : (hasseDeriv k (X ^ m * g)).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
  simp [coeff_X_pow_mul', hk]

private theorem hasseDeriv_C_mul_X_pow_eval {R : Type*} [CommRing R] (k n : ℕ) (a r : R) :
    (hasseDeriv k (C a * X ^ n)).eval r = a * ((n.choose k : ℕ) : R) * r ^ (n - k) := by
  rw [hasseDeriv_C_mul, hasseDeriv_X_pow]
  simp [mul_assoc]

private theorem eval_sub_mul_of_mem {R : Type*} [CommRing R] (a b : R[X]) (r : R)
    (ha : a.eval r = 0) : (a * b).eval r = 0 := by
  simp [ha]

private theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 2
  rw [Nat.descFactorial_succ, Nat.descFactorial_one] at h
  simpa [Nat.factorial_two, Nat.mul_comm] using h.symm

private theorem six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at h
  have hfac : Nat.factorial 3 = 6 := by decide
  rw [hfac] at h
  linarith [h]

private theorem twentyFour_mul_choose_four (n : ℕ) :
    24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 4
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_one] at h
  have hfac : Nat.factorial 4 = 24 := by decide
  rw [hfac] at h
  linarith [h]

/-- **Codimension-1 almost-counterexample (`i = d - 1`)**: for every `d ≥ 2`,
`f = X ^ (d - 1) * (X - 1) ∈ ℝ[X]` is monic of degree `d` with `f(0) = 0`, shares a root with
every `hasseDeriv k f` (`1 ≤ k < d`, `k ≠ d - 1`), and is coprime to `hasseDeriv (d - 1) f`. -/
theorem almostCounterexample_topLevel {d : ℕ} (hd : 2 ≤ d) :
    ∃ f : ℝ[X], f.Monic ∧ f.natDegree = d ∧ f.eval 0 = 0 ∧
      (∀ k : ℕ, 1 ≤ k → k < d → k ≠ d - 1 → ¬ IsCoprime f (hasseDeriv k f)) ∧
      IsCoprime f (hasseDeriv (d - 1) f) := by
  let f : ℝ[X] := X ^ (d - 1) * (X - 1)
  have hmon : f.Monic := (monic_X_pow (d - 1)).mul (monic_X_sub_C 1)
  have hdeg : f.natDegree = d := by
    rw [show f = X ^ (d - 1) * (X - C 1) from by simp [f],
      (monic_X_pow (d - 1)).natDegree_mul (monic_X_sub_C 1), natDegree_X_pow (R := ℝ),
      natDegree_X_sub_C]
    omega
  have hf0 : f.eval 0 = 0 := by
    dsimp [f]
    rw [eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
  have hf_exp : f = X ^ d - X ^ (d - 1) := by
    dsimp [f]
    have hpow : X ^ (d - 1) * X = (X : ℝ[X]) ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc
      X ^ (d - 1) * (X - 1) = X ^ (d - 1) * X - X ^ (d - 1) * 1 := mul_sub _ _ _
      _ = X ^ d - X ^ (d - 1) := by rw [hpow, mul_one]
  refine ⟨f, hmon, hdeg, hf0, ?_, ?_⟩
  · intro k hk1 hkd hkne
    have hklt : k < d - 1 := by omega
    exact not_isCoprime_of_common_root hf0 (hasseDeriv_X_pow_mul_eval_zero hklt (X - 1))
  · have hcop0 : IsCoprime X (hasseDeriv (d - 1) f) := by
      refine isCoprime_X_of_eval_zero_ne_zero ?_
      rw [hf_exp, map_sub, hasseDeriv_X_pow, hasseDeriv_X_pow]
      have hch1 : d.choose (d - 1) = d := by
        rw [← Nat.choose_symm (by omega), Nat.sub_sub_self (by omega), Nat.choose_one_right]
      rw [hch1, Nat.choose_self, Nat.sub_sub_self (by omega), Nat.sub_self]
      norm_num
    have hcop1 : IsCoprime (X - 1) (hasseDeriv (d - 1) f) := by
      refine isCoprime_X_sub_C_of_eval_ne_zero ?_
      rw [hf_exp, map_sub, hasseDeriv_X_pow, hasseDeriv_X_pow]
      have hch1 : d.choose (d - 1) = d := by
        rw [← Nat.choose_symm (by omega), Nat.sub_sub_self (by omega), Nat.choose_one_right]
      rw [hch1, Nat.choose_self, Nat.sub_sub_self (by omega), Nat.sub_self]
      simp only [eval_sub, eval_mul, eval_C, eval_X, pow_one,
        pow_zero, mul_one, Nat.cast_one]
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    exact (hcop0.pow_left).mul_left hcop1

/-- **Codimension-2 almost-counterexample (`i = d - 2`)**: for every `d ≥ 3`,
`f = X ^ (d - 2) * (X - C c) * (X - 1)` with `c = 1 / (d - 1)` satisfies `f(0) = 0`, shares
a root with every `hasseDeriv k f` (`1 ≤ k < d`, `k ≠ d - 2`), and is coprime to
`hasseDeriv (d - 2) f`. -/
theorem almostCounterexample_secondTopLevel {d : ℕ} (hd : 3 ≤ d) :
    ∃ f : ℝ[X], f.Monic ∧ f.natDegree = d ∧ f.eval 0 = 0 ∧
      (∀ k : ℕ, 1 ≤ k → k < d → k ≠ d - 2 → ¬ IsCoprime f (hasseDeriv k f)) ∧
      IsCoprime f (hasseDeriv (d - 2) f) := by
  let dR : ℝ := d
  have hd3 : (3 : ℝ) ≤ dR := show (3 : ℝ) ≤ (d : ℝ) from by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < dR - 1 := by linarith
  let c : ℝ := 1 / (dR - 1)
  have hc_pos : 0 < c := by positivity
  let f : ℝ[X] := X ^ (d - 2) * ((X - C c) * (X - 1))
  have hmon : f.Monic :=
    (monic_X_pow (d - 2)).mul ((monic_X_sub_C c).mul (monic_X_sub_C 1))
  have hdeg : f.natDegree = d := by
    rw [show f = X ^ (d - 2) * ((X - C c) * (X - C 1)) from by simp [f],
      (monic_X_pow (d - 2)).natDegree_mul ((monic_X_sub_C c).mul (monic_X_sub_C 1)),
      (monic_X_sub_C c).natDegree_mul (monic_X_sub_C 1),
      natDegree_X_pow (R := ℝ), natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  have hf0 : f.eval 0 = 0 := by
    dsimp [f]
    rw [eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
  have hfc : f.eval c = 0 := by
    dsimp [f]
    simp
  have hf_exp : f = X ^ d - C (c + 1) * X ^ (d - 1) + C c * X ^ (d - 2) := by
    dsimp [f]
    have hp1 : X ^ (d - 2) * X ^ 2 = (X : ℝ[X]) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hp2 : X ^ (d - 2) * X = (X : ℝ[X]) ^ (d - 1) := by
      rw [← pow_succ]
      congr 1
      omega
    have hq : (X - C c) * (X - 1) = X ^ 2 - C (c + 1) * X + C c := by
      simp only [C_add, C_1]
      ring
    rw [hq]
    calc
      X ^ (d - 2) * (X ^ 2 - C (c + 1) * X + C c)
        = X ^ (d - 2) * X ^ 2 - C (c + 1) * (X ^ (d - 2) * X) + C c * X ^ (d - 2) := by ring
      _ = X ^ d - C (c + 1) * X ^ (d - 1) + C c * X ^ (d - 2) := by rw [hp1, hp2]
  refine ⟨f, hmon, hdeg, hf0, ?_, ?_⟩
  · intro k hk1 hkd hkne
    by_cases hklt : k < d - 2
    · exact not_isCoprime_of_common_root hf0
        (hasseDeriv_X_pow_mul_eval_zero hklt ((X - C c) * (X - 1)))
    · have hk_eq : k = d - 1 := by omega
      subst hk_eq
      refine not_isCoprime_of_common_root hfc ?_
      rw [hf_exp, map_add, map_sub, hasseDeriv_X_pow, hasseDeriv_C_mul, hasseDeriv_X_pow,
        hasseDeriv_C_mul, hasseDeriv_X_pow]
      have hch1 : d.choose (d - 1) = d := by
        rw [← Nat.choose_symm (by omega), Nat.sub_sub_self (by omega), Nat.choose_one_right]
      have hch0 : (d - 2).choose (d - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch1, Nat.choose_self, hch0, Nat.sub_sub_self (by omega), Nat.sub_self]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, pow_one, pow_zero, mul_one,
        zero_mul, Nat.cast_zero, Nat.cast_one]
      have hrel : dR * c - (c + 1) = 0 := by
        dsimp [c]
        field_simp [hd1_pos.ne']
        ring
      simpa [dR] using hrel
  · have h_eval : ∀ r : ℝ, 2 * (hasseDeriv (d - 2) f).eval r =
        dR * (dR - 1) * r ^ 2 - 2 * (dR - 1) * (c + 1) * r + 2 * c := by
      intro r
      rw [hf_exp, map_add, map_sub, hasseDeriv_X_pow, hasseDeriv_C_mul, hasseDeriv_X_pow,
        hasseDeriv_C_mul, hasseDeriv_X_pow]
      have hch2 : d.choose (d - 2) = d.choose 2 := by
        rw [← Nat.choose_symm (by omega), Nat.sub_sub_self (by omega)]
      have hch1 : (d - 1).choose (d - 2) = d - 1 := by
        rw [← Nat.choose_symm (by omega), show (d - 1) - (d - 2) = 1 by omega,
          Nat.choose_one_right]
      rw [hch2, hch1, Nat.choose_self, Nat.sub_sub_self (by omega),
        show (d - 1) - (d - 2) = 1 by omega, Nat.sub_self]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, pow_one, pow_zero,
        mul_one, Nat.cast_one]
      have hc2 : (2 : ℝ) * ((d.choose 2 : ℕ) : ℝ) = dR * (dR - 1) := by
        have hnat := two_mul_choose_two d
        have hcast : ((2 * d.choose 2 : ℕ) : ℝ) = ((d * (d - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        have h1 : ((d - 1 : ℕ) : ℝ) = dR - 1 := by
          rw [Nat.cast_sub (by omega)]
          norm_num [dR]
        simpa [dR, h1] using hcast
      have hsub1 : ((d - 1 : ℕ) : ℝ) = dR - 1 := by
        rw [Nat.cast_sub (by omega)]
        norm_num [dR]
      rw [hsub1]
      linear_combination (r ^ 2) * hc2
    have hne0 : (hasseDeriv (d - 2) f).eval 0 ≠ 0 := by
      intro h0
      have h := h_eval 0
      rw [h0] at h
      linarith
    have hnec : (hasseDeriv (d - 2) f).eval c ≠ 0 := by
      intro hc0
      have h := h_eval c
      rw [hc0] at h
      have hrel : (dR - 1) * c = 1 := by
        dsimp [c]
        field_simp [hd1_pos.ne']
      have hquad : dR * (dR - 1) * c ^ 2 - 2 * (dR - 1) * (c + 1) * c + 2 * c =
          -(dR - 2) * c := by
        dsimp [c]
        field_simp [hd1_pos.ne']
        ring
      rw [hquad] at h
      have hneg : -(dR - 2) * c < 0 := by
        have : 0 < dR - 2 := by linarith
        nlinarith
      linarith
    have hne1 : (hasseDeriv (d - 2) f).eval 1 ≠ 0 := by
      intro h10
      have h := h_eval 1
      rw [h10] at h
      have hrel : (dR - 1) * c = 1 := by
        dsimp [c]
        field_simp [hd1_pos.ne']
      have hval : dR * (dR - 1) * 1 ^ 2 - 2 * (dR - 1) * (c + 1) * 1 + 2 * c =
          (dR - 1) * (dR - 2) - 2 + 2 * c := by
        linear_combination -2 * hrel
      rw [hval] at h
      have hpos : 0 < (dR - 1) * (dR - 2) - 2 + 2 * c := by
        have : 2 ≤ dR - 1 := by linarith
        have : 1 ≤ dR - 2 := by linarith
        nlinarith
      linarith
    exact ((isCoprime_X_of_eval_zero_ne_zero hne0).pow_left).mul_left
      ((isCoprime_X_sub_C_of_eval_ne_zero hnec).mul_left
        (isCoprime_X_sub_C_of_eval_ne_zero hne1))

/-- **Codimension-3 almost-counterexample (`i = d - 3`)**: for every `d ≥ 4`, there exists
a monic degree-`d` polynomial `f ∈ ℝ[X]` with `f(0) = 0` that shares a root with every
`hasseDeriv k f` (`1 ≤ k < d`, `k ≠ d - 3`) and is coprime to `hasseDeriv (d - 3) f`. -/
theorem almostCounterexample_thirdTopLevel {d : ℕ} (hd : 4 ≤ d) :
    ∃ f : ℝ[X], f.Monic ∧ f.natDegree = d ∧ f.eval 0 = 0 ∧
      (∀ k : ℕ, 1 ≤ k → k < d → k ≠ d - 3 → ¬ IsCoprime f (hasseDeriv k f)) ∧
      IsCoprime f (hasseDeriv (d - 3) f) := by
  let dR : ℝ := d
  have hd4 : (4 : ℝ) ≤ dR := show (4 : ℝ) ≤ (d : ℝ) from by exact_mod_cast hd
  let E2B : ℝ → ℝ := fun B => -(dR - 2) * (dR + 1) * B ^ 2 + 2 * (dR - 1) ^ 2 * B - 2 * (dR - 1)
  have hE2B_cont : Continuous E2B := by fun_prop
  have hE2B_zero : E2B 0 < 0 := by
    dsimp [E2B]
    linarith
  let hi : ℝ := if d = 4 then 1 / 2 else 1 / 3
  have hhi_pos : 0 ≤ hi := by
    dsimp [hi]
    split_ifs <;> norm_num
  have hE2B_hi : 0 < E2B hi := by
    dsimp [E2B, hi]
    split_ifs with hd_eq
    · have hdR : dR = 4 := by simp [dR, hd_eq]
      rw [hdR]
      norm_num
    · have hd5 : (5 : ℝ) ≤ dR :=
        show (5 : ℝ) ≤ (d : ℝ) from by exact_mod_cast (by omega : 5 ≤ d)
      have hpos : 0 < 5 * (dR - 5) ^ 2 + 21 * (dR - 5) + 6 := by
        have : 0 ≤ dR - 5 := by linarith
        positivity
      linarith
  have hmem0 : (0 : ℝ) ∈ Set.Ioo (E2B 0) (E2B hi) ∨ (0 : ℝ) ∈ Set.Icc (E2B 0) (E2B hi) := by
    right
    exact ⟨le_of_lt hE2B_zero, le_of_lt hE2B_hi⟩
  obtain ⟨B, ⟨hB0_le, hBhi_le⟩, hEB⟩ :=
    intermediate_value_Icc hhi_pos hE2B_cont.continuousOn ⟨le_of_lt hE2B_zero, le_of_lt hE2B_hi⟩
  have hB0 : 0 < B := by
    rcases eq_or_lt_of_le hB0_le with h0 | hpos
    · exfalso
      rw [← h0] at hEB
      linarith
    · exact hpos
  have hBhi : B < hi := by
    rcases eq_or_lt_of_le hBhi_le with hhi | hlt
    · exfalso
      rw [hhi] at hEB
      linarith
    · exact hlt
  have hB_half : B < 1 / 2 := by
    dsimp [hi] at hBhi
    split_ifs at hBhi <;> linarith
  let T : ℝ := dR - 1 - B
  have hT_gt_one : 1 < T := by
    dsimp [T]
    linarith
  have hT_pos : 0 < T := by linarith
  let b : ℝ := B / T
  let c : ℝ := 1 / T
  have hb_pos : 0 < b := div_pos hB0 hT_pos
  have hc_pos : 0 < c := div_pos one_pos hT_pos
  have hbc : b < c := by
    dsimp [b, c]
    exact div_lt_div_of_pos_right (by linarith) hT_pos
  have hc_lt_one : c < 1 := by
    dsimp [c]
    exact (div_lt_one hT_pos).mpr hT_gt_one
  let s1 : ℝ := 1 + b + c
  let s2 : ℝ := b + c + b * c
  let s3 : ℝ := b * c
  have hs1_eq : s1 = dR * c := by
    dsimp [s1, b, c]
    dsimp [T]
    have hTne : dR - 1 - B ≠ 0 := hT_pos.ne'
    field_simp [hTne]
    ring
  have hs2_eq : 2 * s2 = dR * (dR - 1) * b * (2 * c - b) := by
    have hE2_zero : -(dR - 2) * (dR + 1) * B ^ 2 + 2 * (dR - 1) ^ 2 * B - 2 * (dR - 1) = 0 := hEB
    dsimp [s2, b, c]
    have hB_eq : B = b * T := by dsimp [b]; field_simp [hT_pos.ne']
    have h1_eq : (1 : ℝ) = c * T := by dsimp [c]; field_simp [hT_pos.ne']
    have hrel : dR * (dR - 1) * b ^ 2 - 2 * (dR - 1) * dR * c * b + 2 * (b + c + b * c) =
        -E2B B / T ^ 2 := by
      dsimp [E2B, b, c, T]
      field_simp [hT_pos.ne']
      ring
    rw [hEB, neg_zero, zero_div] at hrel
    linarith
  let f : ℝ[X] := X ^ (d - 3) * ((X - C b) * (X - C c) * (X - 1))
  have hmon : f.Monic :=
    (monic_X_pow (d - 3)).mul (((monic_X_sub_C b).mul (monic_X_sub_C c)).mul (monic_X_sub_C 1))
  have hdeg : f.natDegree = d := by
    rw [show f = X ^ (d - 3) * ((X - C b) * (X - C c) * (X - C 1)) from by simp [f],
      (monic_X_pow (d - 3)).natDegree_mul
        (((monic_X_sub_C b).mul (monic_X_sub_C c)).mul (monic_X_sub_C 1)),
      ((monic_X_sub_C b).mul (monic_X_sub_C c)).natDegree_mul (monic_X_sub_C 1),
      (monic_X_sub_C b).natDegree_mul (monic_X_sub_C c),
      natDegree_X_pow (R := ℝ), natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  have hf0 : f.eval 0 = 0 := by
    dsimp [f]
    rw [eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
  have hfb : f.eval b = 0 := by dsimp [f]; simp
  have hfc : f.eval c = 0 := by dsimp [f]; simp
  have hf_exp : f = X ^ d - C s1 * X ^ (d - 1) + C s2 * X ^ (d - 2) - C s3 * X ^ (d - 3) := by
    dsimp [f]
    have hp3 : X ^ (d - 3) * X ^ 3 = (X : ℝ[X]) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hp2 : X ^ (d - 3) * X ^ 2 = (X : ℝ[X]) ^ (d - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hp1 : X ^ (d - 3) * X = (X : ℝ[X]) ^ (d - 2) := by
      rw [← pow_succ]
      congr 1
      omega
    have hq : (X - C b) * (X - C c) * (X - 1) =
        X ^ 3 - C s1 * X ^ 2 + C s2 * X - C s3 := by
      dsimp [s1, s2, s3]
      simp only [C_add, C_mul, C_1]
      ring
    rw [hq]
    calc
      X ^ (d - 3) * (X ^ 3 - C s1 * X ^ 2 + C s2 * X - C s3)
        = X ^ (d - 3) * X ^ 3 - C s1 * (X ^ (d - 3) * X ^ 2) +
          C s2 * (X ^ (d - 3) * X) - C s3 * X ^ (d - 3) := by ring
      _ = X ^ d - C s1 * X ^ (d - 1) + C s2 * X ^ (d - 2) - C s3 * X ^ (d - 3) := by
          rw [hp3, hp2, hp1]
  refine ⟨f, hmon, hdeg, hf0, ?_, ?_⟩
  · intro k hk1 hkd hkne
    by_cases hklt : k < d - 3
    · exact not_isCoprime_of_common_root hf0
        (hasseDeriv_X_pow_mul_eval_zero hklt ((X - C b) * (X - C c) * (X - 1)))
    · have hk_cases : k = d - 2 ∨ k = d - 1 := by omega
      rcases hk_cases with rfl | rfl
      · refine not_isCoprime_of_common_root hfb ?_
        rw [hf_exp, map_sub, map_add, map_sub, hasseDeriv_X_pow, hasseDeriv_C_mul,
          hasseDeriv_X_pow, hasseDeriv_C_mul, hasseDeriv_X_pow, hasseDeriv_C_mul,
          hasseDeriv_X_pow]
        have hch2 : d.choose (d - 2) = d.choose 2 := by
          rw [← Nat.choose_symm (by omega), Nat.sub_sub_self (by omega)]
        have hch1 : (d - 1).choose (d - 2) = d - 1 := by
          rw [← Nat.choose_symm (by omega), show (d - 1) - (d - 2) = 1 by omega,
            Nat.choose_one_right]
        have hch0 : (d - 3).choose (d - 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch2, hch1, Nat.choose_self, hch0, Nat.sub_sub_self (by omega),
          show (d - 1) - (d - 2) = 1 by omega, Nat.sub_self]
        simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, pow_one, pow_zero,
          mul_one, zero_mul, Nat.cast_zero, Nat.cast_one]
        have hc2 : (2 : ℝ) * ((d.choose 2 : ℕ) : ℝ) = dR * (dR - 1) := by
          have hnat := two_mul_choose_two d
          have hcast : ((2 * d.choose 2 : ℕ) : ℝ) = ((d * (d - 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          have h1 : ((d - 1 : ℕ) : ℝ) = dR - 1 := by
            rw [Nat.cast_sub (by omega)]
            norm_num [dR]
          simpa [dR, h1] using hcast
        have hsub1 : ((d - 1 : ℕ) : ℝ) = dR - 1 := by
          rw [Nat.cast_sub (by omega)]
          norm_num [dR]
        rw [hsub1]
        have h2 : 2 * (((d.choose 2 : ℕ) : ℝ) * b ^ 2 - s1 * ((dR - 1) * b) + s2) =
            dR * (dR - 1) * b ^ 2 - 2 * (dR - 1) * s1 * b + 2 * s2 := by
          linear_combination (b ^ 2) * hc2
        have hzero : dR * (dR - 1) * b ^ 2 - 2 * (dR - 1) * s1 * b + 2 * s2 = 0 := by
          rw [hs1_eq, hs2_eq]
          ring
        change ((d.choose 2 : ℕ) : ℝ) * b ^ 2 - s1 * ((dR - 1) * b) + s2 - s3 * 0 = 0
        linarith
      · refine not_isCoprime_of_common_root hfc ?_
        rw [hf_exp, map_sub, map_add, map_sub, hasseDeriv_X_pow, hasseDeriv_C_mul,
          hasseDeriv_X_pow, hasseDeriv_C_mul, hasseDeriv_X_pow, hasseDeriv_C_mul,
          hasseDeriv_X_pow]
        have hch1 : d.choose (d - 1) = d := by
          rw [← Nat.choose_symm (by omega), Nat.sub_sub_self (by omega), Nat.choose_one_right]
        have hch0a : (d - 2).choose (d - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hch0b : (d - 3).choose (d - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch1, Nat.choose_self, hch0a, hch0b, Nat.sub_sub_self (by omega), Nat.sub_self]
        simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, pow_one, pow_zero, mul_one,
          zero_mul, Nat.cast_zero, Nat.cast_one]
        have hrel : dR * c - s1 = 0 := by rw [hs1_eq]; ring
        simpa [dR] using hrel
  · by_cases hd_eq : d = 4
    · subst hd_eq
      have hderiv : hasseDeriv (4 - 3) f = f.derivative := by
        change hasseDeriv 1 f = f.derivative
        rw [hasseDeriv_one]
      rw [hderiv]
      have hne0 : f.derivative.eval 0 ≠ 0 := by
        dsimp [f]
        simp [derivative_mul, hb_pos.ne', hc_pos.ne']
      have hneb : f.derivative.eval b ≠ 0 := by
        dsimp [f]
        simp [derivative_mul, hb_pos.ne', sub_ne_zero.mpr hbc.ne]
        linarith
      have hnec : f.derivative.eval c ≠ 0 := by
        dsimp [f]
        simp [derivative_mul, hc_pos.ne', sub_ne_zero.mpr hbc.ne']
        linarith
      have hne1 : f.derivative.eval 1 ≠ 0 := by
        dsimp [f]
        simp [derivative_mul]
        constructor <;> linarith
      exact ((isCoprime_X_of_eval_zero_ne_zero hne0).pow_left).mul_left
        (((isCoprime_X_sub_C_of_eval_ne_zero hneb).mul_left
          (isCoprime_X_sub_C_of_eval_ne_zero hnec)).mul_left
          (isCoprime_X_sub_C_of_eval_ne_zero hne1))
    · have hd5 : 5 ≤ d := by omega
      have hdR5 : (5 : ℝ) ≤ dR := show (5 : ℝ) ≤ (d : ℝ) from by exact_mod_cast hd5
      have hB_third : B < 1 / 3 := by
        dsimp [hi] at hBhi
        simpa [hd_eq] using hBhi
      have h3bc : 3 * b < c := by
        dsimp [b, c]
        rw [show 3 * (B / T) = (3 * B) / T by ring]
        exact div_lt_div_of_pos_right (by linarith) hT_pos
      have h_eval : ∀ r : ℝ, 6 * (hasseDeriv (d - 3) f).eval r =
          dR * (dR - 1) * (dR - 2) * r ^ 3 - 3 * (dR - 1) * (dR - 2) * s1 * r ^ 2 +
            6 * (dR - 2) * s2 * r - 6 * s3 := by
        intro r
        rw [hf_exp, map_sub, map_add, map_sub, hasseDeriv_X_pow, hasseDeriv_C_mul,
          hasseDeriv_X_pow, hasseDeriv_C_mul, hasseDeriv_X_pow, hasseDeriv_C_mul,
          hasseDeriv_X_pow]
        have hch3 : d.choose (d - 3) = d.choose 3 := by
          rw [← Nat.choose_symm (by omega), Nat.sub_sub_self (by omega)]
        have hch2 : (d - 1).choose (d - 3) = (d - 1).choose 2 := by
          rw [← Nat.choose_symm (by omega), show (d - 1) - (d - 3) = 2 by omega]
        have hch1 : (d - 2).choose (d - 3) = d - 2 := by
          rw [← Nat.choose_symm (by omega), show (d - 2) - (d - 3) = 1 by omega,
            Nat.choose_one_right]
        rw [hch3, hch2, hch1, Nat.choose_self, Nat.sub_sub_self (by omega),
          show (d - 1) - (d - 3) = 2 by omega,
          show (d - 2) - (d - 3) = 1 by omega, Nat.sub_self]
        simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, pow_one, pow_zero,
          mul_one, Nat.cast_one]
        have hc3 : (6 : ℝ) * ((d.choose 3 : ℕ) : ℝ) = dR * (dR - 1) * (dR - 2) := by
          have hnat := six_mul_choose_three d
          have hcast : ((6 * d.choose 3 : ℕ) : ℝ) = ((d * (d - 1) * (d - 2) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          have h1 : ((d - 1 : ℕ) : ℝ) = dR - 1 := by
            rw [Nat.cast_sub (by omega)]; norm_num [dR]
          have h2 : ((d - 2 : ℕ) : ℝ) = dR - 2 := by
            rw [Nat.cast_sub (by omega)]; norm_num [dR]
          simpa [dR, h1, h2] using hcast
        have hc2 : (2 : ℝ) * (((d - 1).choose 2 : ℕ) : ℝ) = (dR - 1) * (dR - 2) := by
          have hnat := two_mul_choose_two (d - 1)
          have hcast : ((2 * (d - 1).choose 2 : ℕ) : ℝ) = (((d - 1) * (d - 2) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          have h1 : ((d - 1 : ℕ) : ℝ) = dR - 1 := by
            rw [Nat.cast_sub (by omega)]; norm_num [dR]
          have h2 : ((d - 2 : ℕ) : ℝ) = dR - 2 := by
            rw [Nat.cast_sub (by omega)]; norm_num [dR]
          simpa [h1, h2] using hcast
        have hsub2 : ((d - 2 : ℕ) : ℝ) = dR - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num [dR]
        rw [hsub2]
        linear_combination (r ^ 3) * hc3 - (3 * s1 * r ^ 2) * hc2
      have hne0 : (hasseDeriv (d - 3) f).eval 0 ≠ 0 := by
        intro h0
        have h := h_eval 0
        rw [h0] at h
        have hs3_pos : 0 < s3 := mul_pos hb_pos hc_pos
        linarith
      have hneb : (hasseDeriv (d - 3) f).eval b ≠ 0 := by
        intro hb0
        have h := h_eval b
        rw [hb0] at h
        have hval : dR * (dR - 1) * (dR - 2) * b ^ 3 -
            3 * (dR - 1) * (dR - 2) * s1 * b ^ 2 + 6 * (dR - 2) * s2 * b - 6 * s3 =
            b ^ 2 * dR * (dR - 1) * (dR - 2) * (3 * c - 2 * b) - 6 * b * c := by
          have h6s2 : 6 * (dR - 2) * s2 * b = 3 * (dR - 2) * (2 * s2) * b := by ring
          rw [hs1_eq, h6s2, hs2_eq]
          dsimp [s3]
          ring
        rw [hval] at h
        have hs2_pos : dR * (dR - 1) * b * (2 * c - b) = 2 * (b * c + b + c) := by
          rw [← hs2_eq]
          ring
        have h_key : 2 * c < dR * (dR - 1) * b * (2 * c - b) := by
          have hbc_pos : 0 < b * c := mul_pos hb_pos hc_pos
          linarith only [hs2_pos, hbc_pos, hb_pos]
        have h2cb_pos : 0 < 2 * c - b := by linarith only [hbc, hb_pos]
        have h3c2b : 2 * c - b < 3 * c - 2 * b := by linarith only [hbc]
        have hd1_pos : 0 < dR - 1 := by linarith only [hdR5]
        have hprod1 : 2 * c < dR * (dR - 1) * b * (3 * c - 2 * b) := by
          have hpref : 0 < dR * (dR - 1) * b := by positivity
          nlinarith only [h_key, h3c2b, hpref]
        have hprod2 : 6 * c < dR * (dR - 1) * (dR - 2) * b * (3 * c - 2 * b) := by
          have hd2_ge3 : 3 ≤ dR - 2 := by linarith only [hdR5]
          have hpos_r : 0 < 3 * c - 2 * b := by linarith only [h2cb_pos, h3c2b]
          have h6c : 6 * c < 3 * (dR * (dR - 1) * b * (3 * c - 2 * b)) := by linarith only [hprod1]
          have hmul : 3 * (dR * (dR - 1) * b * (3 * c - 2 * b)) ≤
              (dR - 2) * (dR * (dR - 1) * b * (3 * c - 2 * b)) :=
            mul_le_mul_of_nonneg_right hd2_ge3 (by positivity)
          linarith only [h6c, hmul]
        have hprod3 : 6 * b * c < b ^ 2 * dR * (dR - 1) * (dR - 2) * (3 * c - 2 * b) := by
          nlinarith only [hprod2, hb_pos]
        linarith only [h, hprod3]
      have hnec : (hasseDeriv (d - 3) f).eval c ≠ 0 := by
        intro hc0
        have h := h_eval c
        rw [hc0] at h
        have hval : dR * (dR - 1) * (dR - 2) * c ^ 3 -
            3 * (dR - 1) * (dR - 2) * s1 * c ^ 2 + 6 * (dR - 2) * s2 * c - 6 * s3 =
            -c * dR * (dR - 1) * (dR - 2) * (2 * c * (c - 3 * b) + 3 * b ^ 2) - 6 * b * c := by
          have h6s2 : 6 * (dR - 2) * s2 * c = 3 * (dR - 2) * (2 * s2) * c := by ring
          rw [hs1_eq, h6s2, hs2_eq]
          dsimp [s3]
          ring
        rw [hval] at h
        have h1 : 0 < dR - 1 := by linarith only [hdR5]
        have h2 : 0 < dR - 2 := by linarith only [hdR5]
        have h3 : 0 < c - 3 * b := by linarith only [h3bc]
        have hpos1 : 0 < c * dR * (dR - 1) * (dR - 2) * (2 * c * (c - 3 * b) + 3 * b ^ 2) := by
          positivity
        have hpos2 : 0 < 6 * b * c := by positivity
        linarith only [h, hpos1, hpos2]
      have hne1 : (hasseDeriv (d - 3) f).eval 1 ≠ 0 := by
        intro h10
        have h := h_eval 1
        rw [h10] at h
        have hval : dR * (dR - 1) * (dR - 2) * 1 ^ 3 -
            3 * (dR - 1) * (dR - 2) * s1 * 1 ^ 2 + 6 * (dR - 2) * s2 * 1 - 6 * s3 =
            dR * (dR - 1) * (dR - 2) * (1 - 3 * c + 3 * b * (2 * c - b)) - 6 * b * c := by
          have h6s2 : 6 * (dR - 2) * s2 * 1 = 3 * (dR - 2) * (2 * s2) * 1 := by ring
          rw [hs1_eq, h6s2, hs2_eq]
          dsimp [s3]
          ring
        rw [hval] at h
        have h4c : 4 * c ≤ 1 + b := by
          have hc_eq : (dR - 1) * c = 1 + b := by
            have h1 : c * T = 1 := by dsimp [c]; field_simp [hT_pos.ne']
            have h2 : b * T = B := by dsimp [b]; field_simp [hT_pos.ne']
            have h3 : ((dR - 1) * c - (1 + b)) * T = 0 := by
              calc
                ((dR - 1) * c - (1 + b)) * T = (dR - 1) * (c * T) - T - b * T := by ring
                _ = (dR - 1) * 1 - (dR - 1 - B) - B := by rw [h1, h2]
                _ = 0 := by ring
            have hzero := (mul_eq_zero.mp h3).resolve_right hT_pos.ne'
            linarith only [hzero]
          nlinarith only [hc_eq, hc_pos, hdR5]
        have h3c_lt : 3 * c < 9 / 11 := by linarith only [h4c, h3bc]
        have h1_3c : 2 / 11 < 1 - 3 * c := by linarith only [h3c_lt]
        have h2cb : 0 < 3 * b * (2 * c - b) := by
          have : 0 < 2 * c - b := by linarith only [hbc, hb_pos]
          positivity
        have hd_prod : 60 ≤ dR * (dR - 1) * (dR - 2) := by
          have hm : 0 ≤ dR - 5 := by linarith only [hdR5]
          have hid : dR * (dR - 1) * (dR - 2) - 60 =
              (dR - 5) ^ 3 + 12 * (dR - 5) ^ 2 + 47 * (dR - 5) := by ring
          have hpos : 0 ≤ (dR - 5) ^ 3 + 12 * (dR - 5) ^ 2 + 47 * (dR - 5) := by positivity
          linarith only [hid, hpos]
        have hbc_lt : 6 * b * c < 2 := by nlinarith only [hb_pos, hc_pos, hc_lt_one, h3bc]
        have hprod_ge : 60 * (2 / 11) < dR * (dR - 1) * (dR - 2) * (1 - 3 * c + 3 * b * (2 * c - b)) := by
          nlinarith only [hd_prod, h1_3c, h2cb]
        linarith only [h, hprod_ge, hbc_lt]
      exact ((isCoprime_X_of_eval_zero_ne_zero hne0).pow_left).mul_left
        (((isCoprime_X_sub_C_of_eval_ne_zero hneb).mul_left
          (isCoprime_X_sub_C_of_eval_ne_zero hnec)).mul_left
          (isCoprime_X_sub_C_of_eval_ne_zero hne1))

/-- **Rescaling helper for `fourthTopLevel_ivt_params`**: converts `E2AB A B = 0` and
`E3AB A B = 0` into the normalized `(a, b, c)` equations without `let`-binding bloat. -/
private theorem fourthTopLevel_ivt_rescale {dR A B T a b c : ℝ}
    (hT_pos : 0 < T) (hT_eq : T = dR - 1 - A - B)
    (ha_mul : a * T = A) (hb_mul : b * T = B) (hc_mul : c * T = 1)
    (hE2 : -((dR - 2) * (dR + 1)) * B ^ 2 + 2 * ((dR - 1) ^ 2 + A) * B -
        (2 * (dR - 1) + 2 * A * (dR - 1) - 2 * A ^ 2) = 0)
    (hE3 : dR * (dR - 1) * (dR - 2) * (A ^ 3 - 3 * A ^ 2 + 3 * B * (2 - B) * A) -
        6 * (A * B + (A * B + A + B) * (dR - 1 - A - B)) = 0) :
    (dR - 1) * c - a - b = 1 ∧
      1 + a + b + c = dR * c ∧
      2 * (a + b + c + a * b + a * c + b * c) = dR * (dR - 1) * b * (2 * c - b) ∧
      6 * (a * b + a * c + b * c + a * b * c) =
        dR * (dR - 1) * (dR - 2) * a * (a ^ 2 - 3 * c * a + 3 * b * (2 * c - b)) := by
  have hone_eq : (dR - 1) * c - a - b = 1 := by
    have hmul : ((dR - 1) * c - a - b - 1) * T = 0 := by
      calc
        ((dR - 1) * c - a - b - 1) * T = (dR - 1) * (c * T) - a * T - b * T - T := by ring
        _ = (dR - 1) * 1 - A - B - (dR - 1 - A - B) := by rw [hc_mul, ha_mul, hb_mul, ← hT_eq]
        _ = 0 := by ring
    have hzero := (mul_eq_zero.mp hmul).resolve_right hT_pos.ne'
    linarith only [hzero]
  have hs1_eq : 1 + a + b + c = dR * c := by
    have hmul : (1 + a + b + c - dR * c) * T = 0 := by
      calc
        (1 + a + b + c - dR * c) * T = T + a * T + b * T + c * T - dR * (c * T) := by ring
        _ = (dR - 1 - A - B) + A + B + 1 - dR * 1 := by rw [← hT_eq, ha_mul, hb_mul, hc_mul]
        _ = 0 := by ring
    have hzero := (mul_eq_zero.mp hmul).resolve_right hT_pos.ne'
    linarith only [hzero]
  have hE2_rescaled : dR * (dR - 1) * b ^ 2 - 2 * (dR - 1) * (1 + a + b + c) * b +
      2 * (a + b + c + a * b + a * c + b * c) = 0 := by
    have hmul : (dR * (dR - 1) * b ^ 2 - 2 * (dR - 1) * (1 + a + b + c) * b +
        2 * (a + b + c + a * b + a * c + b * c)) * T ^ 2 = 0 := by
      calc
        (dR * (dR - 1) * b ^ 2 - 2 * (dR - 1) * (1 + a + b + c) * b +
            2 * (a + b + c + a * b + a * c + b * c)) * T ^ 2
          = dR * (dR - 1) * (b * T) ^ 2 - 2 * (dR - 1) * (T + a * T + b * T + c * T) * (b * T) +
              2 * ((a * T) * T + (b * T) * T + (c * T) * T +
                (a * T) * (b * T) + (a * T) * (c * T) + (b * T) * (c * T)) := by ring
        _ = -(-((dR - 2) * (dR + 1)) * B ^ 2 + 2 * ((dR - 1) ^ 2 + A) * B -
              (2 * (dR - 1) + 2 * A * (dR - 1) - 2 * A ^ 2)) := by
              rw [ha_mul, hb_mul, hc_mul, hT_eq]
              ring
        _ = 0 := by rw [hE2, neg_zero]
    exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hT_pos.ne')
  have hs2_eq : 2 * (a + b + c + a * b + a * c + b * c) = dR * (dR - 1) * b * (2 * c - b) := by
    rw [hs1_eq] at hE2_rescaled
    linarith only [hE2_rescaled]
  have hs3_eq : 6 * (a * b + a * c + b * c + a * b * c) =
      dR * (dR - 1) * (dR - 2) * a * (a ^ 2 - 3 * c * a + 3 * b * (2 * c - b)) := by
    have hmul : (dR * (dR - 1) * (dR - 2) * (a ^ 3 - 3 * c * a ^ 2 + 3 * b * (2 * c - b) * a) -
        6 * (a * b + a * c + b * c + a * b * c)) * T ^ 3 = 0 := by
      calc
        (dR * (dR - 1) * (dR - 2) * (a ^ 3 - 3 * c * a ^ 2 + 3 * b * (2 * c - b) * a) -
            6 * (a * b + a * c + b * c + a * b * c)) * T ^ 3
          = dR * (dR - 1) * (dR - 2) *
              ((a * T) ^ 3 - 3 * (c * T) * (a * T) ^ 2 +
                3 * (b * T) * (2 * (c * T) - b * T) * (a * T)) -
              6 * ((a * T) * (b * T) * (c * T) +
                ((a * T) * (b * T) + (a * T) * (c * T) + (b * T) * (c * T)) * T) := by ring
        _ = dR * (dR - 1) * (dR - 2) * (A ^ 3 - 3 * A ^ 2 + 3 * B * (2 - B) * A) -
              6 * (A * B + (A * B + A + B) * (dR - 1 - A - B)) := by
              rw [ha_mul, hb_mul, hc_mul, hT_eq]
              ring
        _ = 0 := hE3
    have hzero := (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 3 hT_pos.ne')
    linarith only [hzero]
  exact ⟨hone_eq, hs1_eq, hs2_eq, hs3_eq⟩

/-- **IVT parameter solver for codimension-4 (`i = d - 4`, `d ≥ 5`)**: finds
`0 < a < b < c < 1` satisfying the `k = d - 1, d - 2, d - 3` vanishing conditions. -/
private theorem fourthTopLevel_ivt_params {d : ℕ} (hd : 5 ≤ d) :
    ∃ a b c : ℝ, 0 < a ∧ a < b ∧ b < c ∧ c < 1 ∧
      ((d : ℝ) - 1) * c - a - b = 1 ∧
      (1 + a + b + c) = (d : ℝ) * c ∧
      2 * (a + b + c + a * b + a * c + b * c) =
        (d : ℝ) * ((d : ℝ) - 1) * b * (2 * c - b) ∧
      6 * (a * b + a * c + b * c + a * b * c) =
        (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) * a *
          (a ^ 2 - 3 * c * a + 3 * b * (2 * c - b)) := by
  let dR : ℝ := d
  have hd5 : (5 : ℝ) ≤ dR := show (5 : ℝ) ≤ (d : ℝ) from by exact_mod_cast hd
  let P2 : ℝ := (dR - 2) * (dR + 1)
  have hP2_pos : 0 < P2 := by dsimp [P2]; nlinarith
  let P1 : ℝ → ℝ := fun A => (dR - 1) ^ 2 + A
  let P0 : ℝ → ℝ := fun A => 2 * (dR - 1) + 2 * A * (dR - 1) - 2 * A ^ 2
  let E2AB : ℝ → ℝ → ℝ := fun A B => -P2 * B ^ 2 + 2 * P1 A * B - P0 A
  let diagE2 : ℝ → ℝ := fun A => E2AB A A
  have hdiag_cont : Continuous diagE2 := by
    dsimp [diagE2, E2AB, P1, P0]
    fun_prop
  have hdiag_zero : diagE2 0 < 0 := by
    dsimp [diagE2, E2AB, P0]
    linarith
  have hdiag_half : 0 < diagE2 (1 / 2) := by
    dsimp [diagE2, E2AB, P2, P1, P0]
    have hpos : 0 < 3 * (dR - 5) ^ 2 + 11 * (dR - 5) + 2 := by
      have : 0 ≤ dR - 5 := by linarith
      positivity
    linarith
  obtain ⟨B1, ⟨hB1_ge0, hB1_le_half⟩, hdiag_B1⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hdiag_cont.continuousOn
      ⟨le_of_lt hdiag_zero, le_of_lt hdiag_half⟩
  have hB1_pos : 0 < B1 := by
    rcases eq_or_lt_of_le hB1_ge0 with h0 | hpos
    · exfalso; rw [← h0] at hdiag_B1; linarith
    · exact hpos
  have hB1_lt_half : B1 < 1 / 2 := by
    rcases eq_or_lt_of_le hB1_le_half with h1 | hlt
    · exfalso; rw [h1] at hdiag_B1; linarith
    · exact hlt
  have hdiag_fac : ∀ A : ℝ, diagE2 A =
      -((dR - 3) * (dR + 2) * A ^ 2 - 2 * (dR - 1) * (dR - 2) * A + 2 * (dR - 1)) := by
    intro A
    dsimp [diagE2, E2AB, P2, P1, P0]
    ring
  have hdiag_le : ∀ A : ℝ, 0 ≤ A → A ≤ B1 → diagE2 A ≤ 0 := by
    intro A hA0 hAB1
    have hquad_B1 : (dR - 3) * (dR + 2) * B1 ^ 2 -
        2 * (dR - 1) * (dR - 2) * B1 + 2 * (dR - 1) = 0 := by
      have hfac := hdiag_fac B1
      rw [hdiag_B1] at hfac
      linarith
    have hdiff : (dR - 3) * (dR + 2) * A ^ 2 -
        2 * (dR - 1) * (dR - 2) * A + 2 * (dR - 1) =
        (B1 - A) * (2 * (dR - 1) * (dR - 2) - (dR - 3) * (dR + 2) * (A + B1)) := by
      linear_combination hquad_B1
    have hlin : 0 < 2 * (dR - 1) * (dR - 2) - (dR - 3) * (dR + 2) * (A + B1) := by
      have hsum : A + B1 < 1 := by linarith
      have hpos_coeff : 0 < (dR - 3) * (dR + 2) := by nlinarith
      have hlt : (dR - 3) * (dR + 2) * (A + B1) < (dR - 3) * (dR + 2) := by nlinarith
      have hgap : 0 < 2 * (dR - 1) * (dR - 2) - (dR - 3) * (dR + 2) := by nlinarith
      linarith
    have hq_nn : 0 ≤ (dR - 3) * (dR + 2) * A ^ 2 -
        2 * (dR - 1) * (dR - 2) * A + 2 * (dR - 1) := by
      rw [hdiff]
      exact mul_nonneg (by linarith) (le_of_lt hlin)
    rw [hdiag_fac A]
    linarith
  have hE2_half_pos : ∀ A : ℝ, 0 ≤ A → A ≤ 1 / 2 → 0 < E2AB A (1 / 2) := by
    intro A hA0 hAh
    have hderiv : E2AB A (1 / 2) =
        E2AB (1 / 2) (1 / 2) + (1 / 2 - A) * (2 * dR - 3 - 2 * (A + 1 / 2)) := by
      dsimp [E2AB, P2, P1, P0]
      ring
    have hpos1 : 0 < E2AB (1 / 2) (1 / 2) := hdiag_half
    have hpos2 : 0 ≤ (1 / 2 - A) * (2 * dR - 3 - 2 * (A + 1 / 2)) := by
      have : 0 ≤ 1 / 2 - A := by linarith
      have : 0 ≤ 2 * dR - 3 - 2 * (A + 1 / 2) := by linarith
      exact mul_nonneg ‹_› ‹_›
    linarith
  let disc : ℝ → ℝ := fun A => (P1 A) ^ 2 - P2 * P0 A
  have hdisc_id : ∀ A B : ℝ, (P2 * B - P1 A) ^ 2 = disc A - P2 * E2AB A B := by
    intro A B
    dsimp [disc, E2AB]
    ring
  have hdisc_pos : ∀ A : ℝ, 0 ≤ A → A ≤ 1 / 2 → 0 < disc A := by
    intro A hA0 hAh
    have hid := hdisc_id A (1 / 2)
    have hsq : 0 ≤ (P2 * (1 / 2) - P1 A) ^ 2 := sq_nonneg _
    have hpe : 0 < P2 * E2AB A (1 / 2) := mul_pos hP2_pos (hE2_half_pos A hA0 hAh)
    linarith
  let Bfn : ℝ → ℝ := fun A => (P1 A - Real.sqrt (disc A)) / P2
  have hBfn_cont : Continuous Bfn := by
    dsimp [Bfn, disc, P1, P0]
    fun_prop
  have hE2_Bfn : ∀ A : ℝ, 0 ≤ A → A ≤ 1 / 2 → E2AB A (Bfn A) = 0 := by
    intro A hA0 hAh
    have hdnn : 0 ≤ disc A := le_of_lt (hdisc_pos A hA0 hAh)
    have hid := hdisc_id A (Bfn A)
    have h1 : P2 * Bfn A - P1 A = -Real.sqrt (disc A) := by
      dsimp [Bfn]
      field_simp [hP2_pos.ne']
      ring
    rw [h1, neg_sq, Real.sq_sqrt hdnn] at hid
    have : P2 * E2AB A (Bfn A) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hP2_pos.ne'
  have hBfn_lt_half : ∀ A : ℝ, 0 ≤ A → A ≤ 1 / 2 → Bfn A < 1 / 2 := by
    intro A hA0 hAh
    have hpos_num : 0 < P1 A - P2 * (1 / 2) := by
      dsimp [P1, P2]
      have : 0 ≤ (dR - 5) ^ 2 := sq_nonneg _
      nlinarith
    have hsq_lt : (P1 A - P2 * (1 / 2)) ^ 2 < disc A := by
      have hid := hdisc_id A (1 / 2)
      have hpe : 0 < P2 * E2AB A (1 / 2) := mul_pos hP2_pos (hE2_half_pos A hA0 hAh)
      have hsq_eq : (P1 A - P2 * (1 / 2)) ^ 2 = (P2 * (1 / 2) - P1 A) ^ 2 := by ring
      linarith
    have hsqrt_gt : P1 A - P2 * (1 / 2) < Real.sqrt (disc A) :=
      Real.lt_sqrt_of_sq_lt hsq_lt
    dsimp [Bfn]
    rw [div_lt_iff₀ hP2_pos]
    linarith
  have hBfn_ge_A : ∀ A : ℝ, 0 ≤ A → A ≤ B1 → A ≤ Bfn A := by
    intro A hA0 hAB1
    have hAh : A ≤ 1 / 2 := le_trans hAB1 hB1_le_half
    have hpos_num : 0 ≤ P1 A - P2 * A := by
      dsimp [P1, P2]
      have : 0 ≤ (dR - 5) ^ 2 := sq_nonneg _
      nlinarith
    have hsq_ge : disc A ≤ (P1 A - P2 * A) ^ 2 := by
      have hid := hdisc_id A A
      have hde : diagE2 A ≤ 0 := hdiag_le A hA0 hAB1
      have hpe : P2 * diagE2 A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hP2_pos) hde
      have hsq_eq : (P1 A - P2 * A) ^ 2 = (P2 * A - P1 A) ^ 2 := by ring
      linarith
    have hsqrt_le : Real.sqrt (disc A) ≤ P1 A - P2 * A :=
      Real.sqrt_le_iff.mpr ⟨hpos_num, hsq_ge⟩
    dsimp [Bfn]
    rw [le_div_iff₀ hP2_pos]
    linarith
  have hBfn_B1_eq : Bfn B1 = B1 := by
    have hle : Bfn B1 ≤ B1 := by
      have hpos_num : 0 ≤ P1 B1 - P2 * B1 := by
        dsimp [P1, P2]
        have : 0 ≤ (dR - 5) ^ 2 := sq_nonneg _
        nlinarith
      have hid := hdisc_id B1 B1
      change (P2 * B1 - P1 B1) ^ 2 = disc B1 - P2 * diagE2 B1 at hid
      rw [hdiag_B1, mul_zero, sub_zero] at hid
      have hsq_eq : (P1 B1 - P2 * B1) ^ 2 = disc B1 := by linear_combination hid
      have hsqrt_eq : Real.sqrt (disc B1) = P1 B1 - P2 * B1 := by
        rw [← hsq_eq, Real.sqrt_sq hpos_num]
      dsimp [Bfn]
      rw [hsqrt_eq, div_le_iff₀ hP2_pos]
      linarith only []
    exact le_antisymm hle (hBfn_ge_A B1 hB1_ge0 le_rfl)
  let E3AB : ℝ → ℝ → ℝ := fun A B =>
    dR * (dR - 1) * (dR - 2) * (A ^ 3 - 3 * A ^ 2 + 3 * B * (2 - B) * A) -
      6 * (A * B + (A * B + A + B) * (dR - 1 - A - B))
  let gfn : ℝ → ℝ := fun A => E3AB A (Bfn A)
  have hg_cont : Continuous gfn := by
    dsimp [gfn, E3AB]
    exact Continuous.sub
      (Continuous.mul continuous_const
        (Continuous.add
          (Continuous.sub (continuous_pow 3) (Continuous.mul continuous_const (continuous_pow 2)))
          (Continuous.mul (Continuous.mul (Continuous.mul continuous_const hBfn_cont)
            (Continuous.sub continuous_const hBfn_cont)) continuous_id)))
      (Continuous.mul continuous_const
        (Continuous.add (Continuous.mul continuous_id hBfn_cont)
          (Continuous.mul
            (Continuous.add (Continuous.add (Continuous.mul continuous_id hBfn_cont) continuous_id)
              hBfn_cont)
            (Continuous.sub (Continuous.sub continuous_const continuous_id) hBfn_cont))))
  have hg_zero : gfn 0 < 0 := by
    dsimp [gfn, E3AB]
    have hT0 : 0 < dR - 1 - Bfn 0 := by
      have := hBfn_lt_half 0 le_rfl (by norm_num)
      linarith
    have hB0_pos : 0 < Bfn 0 := by
      have h0 := hE2_Bfn 0 le_rfl (by norm_num)
      have hge := hBfn_ge_A 0 le_rfl hB1_ge0
      rcases eq_or_lt_of_le hge with h_eq | h_lt
      · exfalso; rw [← h_eq] at h0; exact hdiag_zero.ne h0
      · exact h_lt
    have hprod : 0 < 6 * (Bfn 0 * (dR - 1 - Bfn 0)) := by positivity
    linarith
  have hg_B1 : 0 < gfn B1 := by
    dsimp [gfn]
    rw [hBfn_B1_eq]
    have hid : E3AB B1 B1 - 6 * B1 * diagE2 B1 =
        B1 ^ 2 * (dR - 4) * (dR - 3) * (3 * dR - 2 * (dR + 1) * B1) := by
      dsimp [E3AB, diagE2, E2AB, P2, P1, P0]
      ring
    rw [hdiag_B1, mul_zero, sub_zero] at hid
    rw [hid]
    have hlin : 0 < 3 * dR - 2 * (dR + 1) * B1 := by nlinarith
    have h4 : 0 < dR - 4 := by linarith
    have h3 : 0 < dR - 3 := by linarith
    positivity
  obtain ⟨A, ⟨hA_ge0, hA_le_B1⟩, hE3_zero⟩ :=
    intermediate_value_Icc hB1_ge0 hg_cont.continuousOn ⟨le_of_lt hg_zero, le_of_lt hg_B1⟩
  have hA_pos : 0 < A := by
    rcases eq_or_lt_of_le hA_ge0 with h0 | hpos
    · exfalso; rw [← h0] at hE3_zero; exact hg_zero.ne hE3_zero
    · exact hpos
  have hA_lt_B1 : A < B1 := by
    rcases eq_or_lt_of_le hA_le_B1 with h1 | hlt
    · exfalso; rw [h1] at hE3_zero; exact hg_B1.ne' hE3_zero
    · exact hlt
  let B : ℝ := Bfn A
  have hB_lt_half : B < 1 / 2 := hBfn_lt_half A hA_ge0 (le_trans hA_le_B1 hB1_le_half)
  have hA_lt_B : A < B := by
    have hle := hBfn_ge_A A hA_ge0 hA_le_B1
    rcases eq_or_lt_of_le hle with h_eq | h_lt
    · exfalso
      have hE2 := hE2_Bfn A hA_ge0 (le_trans hA_le_B1 hB1_le_half)
      have hdiagA : diagE2 A = 0 := by dsimp [diagE2]; rw [← h_eq] at hE2; exact hE2
      have hquad_A : (dR - 3) * (dR + 2) * A ^ 2 -
          2 * (dR - 1) * (dR - 2) * A + 2 * (dR - 1) = 0 := by
        have hfacA := hdiag_fac A
        rw [hdiagA] at hfacA
        linarith only [hfacA]
      have hquad_B1 : (dR - 3) * (dR + 2) * B1 ^ 2 -
          2 * (dR - 1) * (dR - 2) * B1 + 2 * (dR - 1) = 0 := by
        have hfac := hdiag_fac B1
        rw [hdiag_B1] at hfac
        linarith only [hfac]
      have hdiff : (dR - 3) * (dR + 2) * (B1 ^ 2 - A ^ 2) -
          2 * (dR - 1) * (dR - 2) * (B1 - A) = 0 := by linarith only [hquad_A, hquad_B1]
      have hfac2 : (B1 - A) * ((dR - 3) * (dR + 2) * (B1 + A) -
          2 * (dR - 1) * (dR - 2)) = 0 := by
        linear_combination hdiff
      have hne1 : B1 - A ≠ 0 := by linarith only [hA_lt_B1]
      have hsum : B1 + A < 1 := by linarith only [hA_lt_B1, hB1_lt_half]
      have hpos_coeff : 0 < (dR - 3) * (dR + 2) := by nlinarith only [hd5]
      have hlt : (dR - 3) * (dR + 2) * (B1 + A) < (dR - 3) * (dR + 2) := by
        nlinarith only [hpos_coeff, hsum]
      have hgap_id : 2 * (dR - 1) * (dR - 2) - (dR - 3) * (dR + 2) = dR ^ 2 - 5 * dR + 10 := by ring
      have hsq_pos : 0 < (dR - 5) * dR + 10 := by nlinarith only [hd5]
      have hgap : (dR - 3) * (dR + 2) < 2 * (dR - 1) * (dR - 2) := by linarith only [hgap_id, hsq_pos]
      have hne2 : (dR - 3) * (dR + 2) * (B1 + A) - 2 * (dR - 1) * (dR - 2) < 0 := by
        linarith only [hlt, hgap]
      exact hne1 ((mul_eq_zero.mp hfac2).resolve_right hne2.ne)
    · exact h_lt
  let T : ℝ := dR - 1 - A - B
  have hT_gt_one : 1 < T := by dsimp [T]; linarith
  have hT_pos : 0 < T := by linarith
  let a : ℝ := A / T
  let b : ℝ := B / T
  let c : ℝ := 1 / T
  have ha_pos : 0 < a := div_pos hA_pos hT_pos
  have hb_pos : 0 < b := div_pos (lt_trans hA_pos hA_lt_B) hT_pos
  have hc_pos : 0 < c := div_pos one_pos hT_pos
  have hab : a < b := div_lt_div_of_pos_right hA_lt_B hT_pos
  have hbc : b < c := div_lt_div_of_pos_right (by linarith) hT_pos
  have hc_lt_one : c < 1 := (div_lt_one hT_pos).mpr hT_gt_one
  have ha_mul : a * T = A := by dsimp [a]; field_simp [hT_pos.ne']
  have hb_mul : b * T = B := by dsimp [b]; field_simp [hT_pos.ne']
  have hc_mul : c * T = 1 := by dsimp [c]; field_simp [hT_pos.ne']
  have hT_eq : T = dR - 1 - A - B := rfl
  have hE2 : E2AB A B = 0 := hE2_Bfn A hA_ge0 (le_trans hA_le_B1 hB1_le_half)
  have hE2' : -((dR - 2) * (dR + 1)) * B ^ 2 + 2 * ((dR - 1) ^ 2 + A) * B -
      (2 * (dR - 1) + 2 * A * (dR - 1) - 2 * A ^ 2) = 0 := by
    simpa [E2AB, P2, P1, P0] using hE2
  have hE3' : dR * (dR - 1) * (dR - 2) * (A ^ 3 - 3 * A ^ 2 + 3 * B * (2 - B) * A) -
      6 * (A * B + (A * B + A + B) * (dR - 1 - A - B)) = 0 := by
    simpa [E3AB] using hE3_zero
  obtain ⟨hone_eq, hs1_eq, hs2_eq, hs3_eq⟩ :=
    fourthTopLevel_ivt_rescale hT_pos hT_eq ha_mul hb_mul hc_mul hE2' hE3'
  exact ⟨a, b, c, ha_pos, hab, hbc, hc_lt_one, hone_eq, hs1_eq, hs2_eq, hs3_eq⟩

/-- **Three-step root-ratio bootstrap (`d ≥ 6`)**: proves `3 * b < c`, `5 * a < 2 * b`, and
`7 * b < 2 * c` via zero-negative-coefficient polynomial identities in `(d - 6, ...)`. -/
private theorem fourthTopLevel_root_ratios {d : ℕ} (hd6 : 6 ≤ d) {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hone_eq : ((d : ℝ) - 1) * c - a - b = 1)
    (hs2_eq : 2 * (a + b + c + a * b + a * c + b * c) =
      (d : ℝ) * ((d : ℝ) - 1) * b * (2 * c - b))
    (hs3_eq : 6 * (a * b + a * c + b * c + a * b * c) =
      (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) * a *
        (a ^ 2 - 3 * c * a + 3 * b * (2 * c - b))) :
    3 * b < c ∧ 5 * a < 2 * b ∧ 7 * b < 2 * c := by
  let dR : ℝ := d
  have hdR6 : (6 : ℝ) ≤ dR := show (6 : ℝ) ≤ (d : ℝ) from by exact_mod_cast hd6
  let m : ℝ := dR - 6
  have hm_nn : 0 ≤ m := by dsimp [m]; linarith
  have hE2_zero : dR * (dR - 1) * b ^ 2 - 2 * (dR - 1) * (dR * c) * b +
      2 * (a * b + a * c + b * c + (a + b + c) * ((dR - 1) * c - a - b)) = 0 := by
    rw [hone_eq]
    have h2 : 2 * (a + b + c + a * b + a * c + b * c) = dR * (dR - 1) * b * (2 * c - b) := hs2_eq
    linarith
  have hE3_zero : dR * (dR - 1) * (dR - 2) * (a ^ 3 - 3 * c * a ^ 2 + 3 * b * (2 * c - b) * a) -
      6 * (a * b * c + (a * b + a * c + b * c) * ((dR - 1) * c - a - b)) = 0 := by
    rw [hone_eq]
    have h3 : 6 * (a * b + a * c + b * c + a * b * c) =
        dR * (dR - 1) * (dR - 2) * a * (a ^ 2 - 3 * c * a + 3 * b * (2 * c - b)) := hs3_eq
    linarith
  have h3bc : 3 * b < c := by
    by_contra hle
    push Not at hle
    let u : ℝ := c - b
    let v : ℝ := 3 * b - c
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hv_nn : 0 ≤ v := by dsimp [v]; linarith
    have hrel : -4 * (dR * (dR - 1) * b ^ 2 - 2 * (dR - 1) * (dR * c) * b +
          2 * (a * b + a * c + b * c + (a + b + c) * ((dR - 1) * c - a - b))) -
        8 * (b - a) * (((dR - 1) * c - a - b) - b) =
        5 * u ^ 2 * m ^ 2 + 25 * u ^ 2 * m + 6 * u ^ 2 + 6 * u * v * m ^ 2 +
          38 * u * v * m + 52 * u * v + v ^ 2 * m ^ 2 + 5 * v ^ 2 * m + 6 * v ^ 2 := by
      dsimp [u, v, m]; ring
    have hlhs : -4 * (dR * (dR - 1) * b ^ 2 - 2 * (dR - 1) * (dR * c) * b +
          2 * (a * b + a * c + b * c + (a + b + c) * ((dR - 1) * c - a - b))) -
        8 * (b - a) * (((dR - 1) * c - a - b) - b) = -8 * (b - a) * (1 - b) := by
      rw [hE2_zero, hone_eq]; ring
    have hpos_rhs : 0 < 5 * u ^ 2 * m ^ 2 + 25 * u ^ 2 * m + 6 * u ^ 2 +
        6 * u * v * m ^ 2 + 38 * u * v * m + 52 * u * v +
        v ^ 2 * m ^ 2 + 5 * v ^ 2 * m + 6 * v ^ 2 := by positivity
    have h1b_pos : 0 < 1 - b := by
      have h5c : 5 * c ≤ (dR - 1) * c := by
        have hc0 : 0 < c := lt_trans (lt_trans ha hab) hbc
        nlinarith only [hdR6, hc0]
      linarith only [hone_eq, h5c, ha, hab, hbc]
    have hneg_lhs : -8 * (b - a) * (1 - b) < 0 := by
      have hba : 0 < b - a := by linarith only [hab]
      have : 0 < 8 * (b - a) * (1 - b) := by positivity
      linarith only [this]
    linarith
  have h5a2b : 5 * a < 2 * b := by
    by_contra hle
    push Not at hle
    let u : ℝ := 5 * a - 2 * b
    let v : ℝ := b - a
    let z : ℝ := c - 3 * b
    have hu_nn : 0 ≤ u := by dsimp [u]; linarith
    have hv_pos : 0 < v := by dsimp [v]; linarith
    have hz_pos : 0 < z := by dsimp [z]; linarith
    have hrel : 27 * ((dR * (dR - 1) * (dR - 2) * (a ^ 3 - 3 * c * a ^ 2 +
          3 * b * (2 * c - b) * a) -
          6 * (a * b * c + (a * b + a * c + b * c) * ((dR - 1) * c - a - b))) +
        3 * (a + b) * (dR * (dR - 1) * b ^ 2 - 2 * (dR - 1) * (dR * c) * b +
          2 * (a * b + a * c + b * c + (a + b + c) * ((dR - 1) * c - a - b)))) =
        7 * u ^ 3 * m ^ 3 + 75 * u ^ 3 * m ^ 2 + 242 * u ^ 3 * m + 240 * u ^ 3 +
          105 * u ^ 2 * v * m ^ 3 + 1170 * u ^ 2 * v * m ^ 2 + 3963 * u ^ 2 * v * m +
          4086 * u ^ 2 * v + 9 * u ^ 2 * z * m ^ 3 + 99 * u ^ 2 * z * m ^ 2 +
          324 * u ^ 2 * z * m + 324 * u ^ 2 * z + 471 * u * v ^ 2 * m ^ 3 +
          5265 * u * v ^ 2 * m ^ 2 + 17646 * u * v ^ 2 * m + 17136 * u * v ^ 2 +
          90 * u * v * z * m ^ 3 + 1044 * u * v * z * m ^ 2 + 3672 * u * v * z * m +
          3888 * u * v * z + 578 * v ^ 3 * m ^ 3 + 6045 * v ^ 3 * m ^ 2 +
          17407 * v ^ 3 * m + 10452 * v ^ 3 + 144 * v ^ 2 * z * m ^ 3 +
          1530 * v ^ 2 * z * m ^ 2 + 4428 * v ^ 2 * z * m + 2592 * v ^ 2 * z := by
      dsimp [u, v, z, m]; ring
    have hlhs : 27 * ((dR * (dR - 1) * (dR - 2) * (a ^ 3 - 3 * c * a ^ 2 +
          3 * b * (2 * c - b) * a) -
          6 * (a * b * c + (a * b + a * c + b * c) * ((dR - 1) * c - a - b))) +
        3 * (a + b) * (dR * (dR - 1) * b ^ 2 - 2 * (dR - 1) * (dR * c) * b +
          2 * (a * b + a * c + b * c + (a + b + c) * ((dR - 1) * c - a - b)))) = 0 := by
      rw [hE3_zero, hE2_zero]; ring
    have hpos_rhs : 0 < 7 * u ^ 3 * m ^ 3 + 75 * u ^ 3 * m ^ 2 + 242 * u ^ 3 * m +
        240 * u ^ 3 + 105 * u ^ 2 * v * m ^ 3 + 1170 * u ^ 2 * v * m ^ 2 +
        3963 * u ^ 2 * v * m + 4086 * u ^ 2 * v + 9 * u ^ 2 * z * m ^ 3 +
        99 * u ^ 2 * z * m ^ 2 + 324 * u ^ 2 * z * m + 324 * u ^ 2 * z +
        471 * u * v ^ 2 * m ^ 3 + 5265 * u * v ^ 2 * m ^ 2 + 17646 * u * v ^ 2 * m +
        17136 * u * v ^ 2 + 90 * u * v * z * m ^ 3 + 1044 * u * v * z * m ^ 2 +
        3672 * u * v * z * m + 3888 * u * v * z + 578 * v ^ 3 * m ^ 3 +
        6045 * v ^ 3 * m ^ 2 + 17407 * v ^ 3 * m + 10452 * v ^ 3 +
        144 * v ^ 2 * z * m ^ 3 + 1530 * v ^ 2 * z * m ^ 2 + 4428 * v ^ 2 * z * m +
        2592 * v ^ 2 * z := by positivity
    linarith
  have h7b2c : 7 * b < 2 * c := by
    by_contra hle
    push Not at hle
    let z : ℝ := c - 3 * b
    let v : ℝ := 7 * b - 2 * c
    have hz_pos : 0 < z := by dsimp [z]; linarith
    have hv_nn : 0 ≤ v := by dsimp [v]; linarith
    have hrel : -25 * (dR * (dR - 1) * b ^ 2 - 2 * (dR - 1) * (dR * c) * b +
          2 * (a * b + a * c + b * c + (a + b + c) * ((dR - 1) * c - a - b))) -
        2 * (2 * b - 5 * a) * (5 * ((dR - 1) * c - a - b) - 2 * b) =
        600 * z ^ 2 * m ^ 2 + 3170 * z ^ 2 * m + 1162 * z ^ 2 +
          550 * z * v * m ^ 2 + 3040 * z * v * m + 1762 * z * v +
          125 * v ^ 2 * m ^ 2 + 715 * v ^ 2 * m + 528 * v ^ 2 := by
      dsimp [z, v, m]; ring
    have hlhs : -25 * (dR * (dR - 1) * b ^ 2 - 2 * (dR - 1) * (dR * c) * b +
          2 * (a * b + a * c + b * c + (a + b + c) * ((dR - 1) * c - a - b))) -
        2 * (2 * b - 5 * a) * (5 * ((dR - 1) * c - a - b) - 2 * b) =
        -2 * (2 * b - 5 * a) * (5 - 2 * b) := by
      rw [hE2_zero, hone_eq]; ring
    have hpos_rhs : 0 < 600 * z ^ 2 * m ^ 2 + 3170 * z ^ 2 * m + 1162 * z ^ 2 +
        550 * z * v * m ^ 2 + 3040 * z * v * m + 1762 * z * v +
        125 * v ^ 2 * m ^ 2 + 715 * v ^ 2 * m + 528 * v ^ 2 := by positivity
    have h52b_pos : 0 < 5 - 2 * b := by
      have h5c : 5 * c ≤ (dR - 1) * c := by
        have hc0 : 0 < c := lt_trans (lt_trans ha hab) hbc
        nlinarith only [hdR6, hc0]
      linarith only [hone_eq, h5c, ha, hab, hbc]
    have hneg_lhs : -2 * (2 * b - 5 * a) * (5 - 2 * b) < 0 := by
      have h2b5a : 0 < 2 * b - 5 * a := by linarith only [h5a2b]
      have : 0 < 2 * (2 * b - 5 * a) * (5 - 2 * b) := by positivity
      linarith only [this]
    linarith
  exact ⟨h3bc, h5a2b, h7b2c⟩

private theorem fourthTopLevel_hnec_pos {x u v m : ℝ}
    (hx : 0 < x) (hu : 0 < u) (hv : 0 < v) (hm : 0 ≤ m) :
    let a : ℝ := x
    let b : ℝ := (5 * x + u) / 2
    let c : ℝ := (35 * x + 7 * u + 2 * v) / 4
    let dR : ℝ := 6 + m
    let fc : ℝ := 3 * c ^ 3 - 12 * b * c ^ 2 + 6 * b ^ 2 * c + 24 * a * b * c -
      12 * a * b ^ 2 - 12 * a ^ 2 * c + 4 * a ^ 3
    0 < dR * (dR - 1) * (dR - 2) * (dR - 3) * fc - 24 * a * b * ((dR - 1) * c - a - b) := by
  intro a b c dR fc
  have hid : 16 * (dR * (dR - 1) * (dR - 2) * (dR - 3) * fc -
        24 * a * b * ((dR - 1) * c - a - b)) =
        (24961 / 4 : ℝ) * x ^ 3 * m ^ 4 +
          (224649 / 2 : ℝ) * x ^ 3 * m ^ 3 +
          (2970359 / 4 : ℝ) * x ^ 3 * m ^ 2 +
          (4251531 / 2 : ℝ) * x ^ 3 * m +
          2207850 * x ^ 3 +
          (11751 / 4 : ℝ) * x ^ 2 * u * m ^ 4 +
          (105759 / 2 : ℝ) * x ^ 2 * u * m ^ 3 +
          (1398369 / 4 : ℝ) * x ^ 2 * u * m ^ 2 +
          (2002701 / 2 : ℝ) * x ^ 2 * u * m +
          1041942 * x ^ 2 * u +
          (3993 / 2 : ℝ) * x ^ 2 * v * m ^ 4 +
          35937 * x ^ 2 * v * m ^ 3 +
          (475167 / 2 : ℝ) * x ^ 2 * v * m ^ 2 +
          682323 * x ^ 2 * v * m +
          716340 * x ^ 2 * v +
          (1467 / 4 : ℝ) * x * u ^ 2 * m ^ 4 +
          (13203 / 2 : ℝ) * x * u ^ 2 * m ^ 3 +
          (174573 / 4 : ℝ) * x * u ^ 2 * m ^ 2 +
          (250185 / 2 : ℝ) * x * u ^ 2 * m +
          130446 * x * u ^ 2 +
          741 * x * u * v * m ^ 4 +
          13338 * x * u * v * m ^ 3 +
          88179 * x * u * v * m ^ 2 +
          253326 * x * u * v * m +
          266280 * x * u * v +
          195 * x * v ^ 2 * m ^ 4 +
          3510 * x * v ^ 2 * m ^ 3 +
          23205 * x * v ^ 2 * m ^ 2 +
          66690 * x * v ^ 2 * m +
          70200 * x * v ^ 2 +
          (21 / 4 : ℝ) * u ^ 3 * m ^ 4 +
          (189 / 2 : ℝ) * u ^ 3 * m ^ 3 +
          (2499 / 4 : ℝ) * u ^ 3 * m ^ 2 +
          (3591 / 2 : ℝ) * u ^ 3 * m +
          1890 * u ^ 3 +
          (129 / 2 : ℝ) * u ^ 2 * v * m ^ 4 +
          1161 * u ^ 2 * v * m ^ 3 +
          (15351 / 2 : ℝ) * u ^ 2 * v * m ^ 2 +
          22059 * u ^ 2 * v * m +
          23220 * u ^ 2 * v +
          39 * u * v ^ 2 * m ^ 4 +
          702 * u * v ^ 2 * m ^ 3 +
          4641 * u * v ^ 2 * m ^ 2 +
          13338 * u * v ^ 2 * m +
          14040 * u * v ^ 2 +
          6 * v ^ 3 * m ^ 4 +
          108 * v ^ 3 * m ^ 3 +
          714 * v ^ 3 * m ^ 2 +
          2052 * v ^ 3 * m +
          2160 * v ^ 3 := by
    dsimp [a, b, c, dR, fc]; ring
  have hpos : 0 < (24961 / 4 : ℝ) * x ^ 3 * m ^ 4 +
          (224649 / 2 : ℝ) * x ^ 3 * m ^ 3 +
          (2970359 / 4 : ℝ) * x ^ 3 * m ^ 2 +
          (4251531 / 2 : ℝ) * x ^ 3 * m +
          2207850 * x ^ 3 +
          (11751 / 4 : ℝ) * x ^ 2 * u * m ^ 4 +
          (105759 / 2 : ℝ) * x ^ 2 * u * m ^ 3 +
          (1398369 / 4 : ℝ) * x ^ 2 * u * m ^ 2 +
          (2002701 / 2 : ℝ) * x ^ 2 * u * m +
          1041942 * x ^ 2 * u +
          (3993 / 2 : ℝ) * x ^ 2 * v * m ^ 4 +
          35937 * x ^ 2 * v * m ^ 3 +
          (475167 / 2 : ℝ) * x ^ 2 * v * m ^ 2 +
          682323 * x ^ 2 * v * m +
          716340 * x ^ 2 * v +
          (1467 / 4 : ℝ) * x * u ^ 2 * m ^ 4 +
          (13203 / 2 : ℝ) * x * u ^ 2 * m ^ 3 +
          (174573 / 4 : ℝ) * x * u ^ 2 * m ^ 2 +
          (250185 / 2 : ℝ) * x * u ^ 2 * m +
          130446 * x * u ^ 2 +
          741 * x * u * v * m ^ 4 +
          13338 * x * u * v * m ^ 3 +
          88179 * x * u * v * m ^ 2 +
          253326 * x * u * v * m +
          266280 * x * u * v +
          195 * x * v ^ 2 * m ^ 4 +
          3510 * x * v ^ 2 * m ^ 3 +
          23205 * x * v ^ 2 * m ^ 2 +
          66690 * x * v ^ 2 * m +
          70200 * x * v ^ 2 +
          (21 / 4 : ℝ) * u ^ 3 * m ^ 4 +
          (189 / 2 : ℝ) * u ^ 3 * m ^ 3 +
          (2499 / 4 : ℝ) * u ^ 3 * m ^ 2 +
          (3591 / 2 : ℝ) * u ^ 3 * m +
          1890 * u ^ 3 +
          (129 / 2 : ℝ) * u ^ 2 * v * m ^ 4 +
          1161 * u ^ 2 * v * m ^ 3 +
          (15351 / 2 : ℝ) * u ^ 2 * v * m ^ 2 +
          22059 * u ^ 2 * v * m +
          23220 * u ^ 2 * v +
          39 * u * v ^ 2 * m ^ 4 +
          702 * u * v ^ 2 * m ^ 3 +
          4641 * u * v ^ 2 * m ^ 2 +
          13338 * u * v ^ 2 * m +
          14040 * u * v ^ 2 +
          6 * v ^ 3 * m ^ 4 +
          108 * v ^ 3 * m ^ 3 +
          714 * v ^ 3 * m ^ 2 +
          2052 * v ^ 3 * m +
          2160 * v ^ 3 := by positivity
  linarith only [hid, hpos]

/-- **Root-evaluation non-vanishing helper (`d ≥ 6`)**: proves `p.eval r ≠ 0` for
`r ∈ {0, a, b, c, 1}` without `let`-binding bloat in `fourthTopLevel_coprime_d_ge_six`. -/
private theorem fourthTopLevel_coprime_d_ge_six_eval_ne
    {dR a b c s1 s2 s3 s4 : ℝ} {p : ℝ[X]}
    (hdR6 : 6 ≤ dR)
    (ha_pos : 0 < a) (hab : a < b) (hbc : b < c)
    (hone_eq : (dR - 1) * c - a - b = 1)
    (hs1' : s1 = dR * c)
    (hs2' : 2 * s2 = dR * (dR - 1) * b * (2 * c - b))
    (hs3' : 6 * s3 = dR * (dR - 1) * (dR - 2) * a *
      (a ^ 2 - 3 * c * a + 3 * b * (2 * c - b)))
    (hs3_def : s3 = a * b + a * c + b * c + a * b * c)
    (hs4_def : s4 = a * b * c)
    (h5a2b : 5 * a < 2 * b) (h7b2c : 7 * b < 2 * c)
    (h_eval : ∀ r : ℝ, 24 * p.eval r =
      dR * (dR - 1) * (dR - 2) * (dR - 3) * r ^ 4 -
        4 * (dR - 1) * (dR - 2) * (dR - 3) * s1 * r ^ 3 +
        12 * (dR - 2) * (dR - 3) * s2 * r ^ 2 -
        24 * (dR - 3) * s3 * r + 24 * s4) :
    p.eval 0 ≠ 0 ∧ p.eval a ≠ 0 ∧ p.eval b ≠ 0 ∧ p.eval c ≠ 0 ∧ p.eval 1 ≠ 0 := by
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hc_pos : 0 < c := lt_trans hb_pos hbc
  let m : ℝ := dR - 6
  let x : ℝ := a
  let u : ℝ := 2 * b - 5 * a
  let v : ℝ := 2 * c - 7 * b
  have hm_nn : 0 ≤ m := by dsimp [m]; linarith
  have hx_pos : 0 < x := ha_pos
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hv_pos : 0 < v := by dsimp [v]; linarith
  have hne0 : p.eval 0 ≠ 0 := by
    intro h0
    have h := h_eval 0
    rw [h0] at h
    have hs4_pos : 0 < s4 := by rw [hs4_def]; positivity
    linarith
  have hnea : p.eval a ≠ 0 := by
    intro ha0
    have h := h_eval a
    rw [ha0] at h
    have h_main : dR * (dR - 1) * (dR - 2) * (dR - 3) * a ^ 4 -
        4 * (dR - 1) * (dR - 2) * (dR - 3) * s1 * a ^ 3 +
        12 * (dR - 2) * (dR - 3) * s2 * a ^ 2 - 24 * (dR - 3) * s3 * a =
        -a ^ 2 * dR * (dR - 1) * (dR - 2) * (dR - 3) *
          (3 * a ^ 2 - 8 * a * c - 6 * b ^ 2 + 12 * b * c) := by
      have h12s2 : 12 * (dR - 2) * (dR - 3) * s2 * a ^ 2 =
          6 * (dR - 2) * (dR - 3) * (2 * s2) * a ^ 2 := by ring
      have h24s3 : 24 * (dR - 3) * s3 * a = 4 * (dR - 3) * (6 * s3) * a := by ring
      rw [h12s2, h24s3, hs1', hs2', hs3']
      ring
    have h_s4_lt : 24 * s4 < 4 * a * (6 * s3) := by
      have hid : 4 * a * (6 * s3) - 24 * s4 = 24 * a ^ 2 * (b + c + b * c) := by
        rw [hs3_def, hs4_def]; ring
      have hpos : 0 < 24 * a ^ 2 * (b + c + b * c) := by positivity
      linarith only [hid, hpos]
    have h_inner : 4 * ((dR - 3) * (3 * a ^ 2 - 8 * a * c - 6 * b ^ 2 + 12 * b * c) -
        4 * (a ^ 2 - 3 * c * a + 6 * b * c - 3 * b ^ 2)) =
        632 * x ^ 2 * m + 500 * x ^ 2 + 304 * x * u * m + 276 * x * u +
          44 * x * v * m + 36 * x * v + 36 * u ^ 2 * m + 36 * u ^ 2 +
          12 * u * v * m + 12 * u * v := by
      dsimp [x, u, v, m]; ring
    have h_inner_pos : 0 < (dR - 3) * (3 * a ^ 2 - 8 * a * c - 6 * b ^ 2 + 12 * b * c) -
        4 * (a ^ 2 - 3 * c * a + 6 * b * c - 3 * b ^ 2) := by
      have hpos : 0 < 632 * x ^ 2 * m + 500 * x ^ 2 + 304 * x * u * m + 276 * x * u +
          44 * x * v * m + 36 * x * v + 36 * u ^ 2 * m + 36 * u ^ 2 +
          12 * u * v * m + 12 * u * v := by positivity
      linarith
    have h_outer : 4 * a * (6 * s3) < a ^ 2 * dR * (dR - 1) * (dR - 2) * (dR - 3) *
        (3 * a ^ 2 - 8 * a * c - 6 * b ^ 2 + 12 * b * c) := by
      rw [hs3']
      have hd1 : 0 < dR - 1 := by linarith only [hdR6]
      have hd2 : 0 < dR - 2 := by linarith only [hdR6]
      have hpref : 0 < a ^ 2 * dR * (dR - 1) * (dR - 2) := by positivity
      nlinarith only [hpref, h_inner_pos]
    linarith
  have hneb : p.eval b ≠ 0 := by
    intro hb0
    have h := h_eval b
    rw [hb0] at h
    have h_main : dR * (dR - 1) * (dR - 2) * (dR - 3) * b ^ 4 -
        4 * (dR - 1) * (dR - 2) * (dR - 3) * s1 * b ^ 3 +
        12 * (dR - 2) * (dR - 3) * s2 * b ^ 2 - 24 * (dR - 3) * s3 * b =
        b * dR * (dR - 1) * (dR - 2) * (dR - 3) *
          (-(5 * b ^ 3 - 8 * b ^ 2 * c + 24 * a * b * c - 12 * a * b ^ 2 -
            12 * a ^ 2 * c + 4 * a ^ 3)) := by
      have h12s2 : 12 * (dR - 2) * (dR - 3) * s2 * b ^ 2 =
          6 * (dR - 2) * (dR - 3) * (2 * s2) * b ^ 2 := by ring
      have h24s3 : 24 * (dR - 3) * s3 * b = 4 * (dR - 3) * (6 * s3) * b := by ring
      rw [h12s2, h24s3, hs1', hs2', hs3']
      ring
    have hfb_pos : 0 < -(5 * b ^ 3 - 8 * b ^ 2 * c + 24 * a * b * c - 12 * a * b ^ 2 -
        12 * a ^ 2 * c + 4 * a ^ 3) := by
      have hid : -8 * (5 * b ^ 3 - 8 * b ^ 2 * c + 24 * a * b * c - 12 * a * b ^ 2 -
          12 * a ^ 2 * c + 4 * a ^ 3) =
          83 * x ^ 3 + 453 * x ^ 2 * u + 8 * x ^ 2 * v + 201 * x * u ^ 2 +
            32 * x * u * v + 23 * u ^ 3 + 8 * u ^ 2 * v := by
        dsimp [x, u, v]; ring
      have hpos : 0 < 83 * x ^ 3 + 453 * x ^ 2 * u + 8 * x ^ 2 * v + 201 * x * u ^ 2 +
          32 * x * u * v + 23 * u ^ 3 + 8 * u ^ 2 * v := by positivity
      linarith
    have hd1 : 0 < dR - 1 := by linarith only [hdR6]
    have hd2 : 0 < dR - 2 := by linarith only [hdR6]
    have hd3 : 0 < dR - 3 := by linarith only [hdR6]
    have hprod_pos : 0 < b * dR * (dR - 1) * (dR - 2) * (dR - 3) *
        (-(5 * b ^ 3 - 8 * b ^ 2 * c + 24 * a * b * c - 12 * a * b ^ 2 -
          12 * a ^ 2 * c + 4 * a ^ 3)) := by positivity
    have hs4_pos : 0 < 24 * s4 := by rw [hs4_def]; positivity
    linarith
  have hnec : p.eval c ≠ 0 := by
    intro hc0
    have h := h_eval c
    rw [hc0] at h
    let fc : ℝ := 3 * c ^ 3 - 12 * b * c ^ 2 + 6 * b ^ 2 * c + 24 * a * b * c -
        12 * a * b ^ 2 - 12 * a ^ 2 * c + 4 * a ^ 3
    have h_main : dR * (dR - 1) * (dR - 2) * (dR - 3) * c ^ 4 -
        4 * (dR - 1) * (dR - 2) * (dR - 3) * s1 * c ^ 3 +
        12 * (dR - 2) * (dR - 3) * s2 * c ^ 2 - 24 * (dR - 3) * s3 * c =
        -c * dR * (dR - 1) * (dR - 2) * (dR - 3) * fc := by
      have h12s2 : 12 * (dR - 2) * (dR - 3) * s2 * c ^ 2 =
          6 * (dR - 2) * (dR - 3) * (2 * s2) * c ^ 2 := by ring
      have h24s3 : 24 * (dR - 3) * s3 * c = 4 * (dR - 3) * (6 * s3) * c := by ring
      rw [h12s2, h24s3, hs1', hs2', hs3']
      dsimp [fc]
      ring
    have hfc_pos : 0 < fc := by
      have hid : 16 * fc =
          (24961 / 4 : ℝ) * x ^ 3 + (11751 / 4 : ℝ) * x ^ 2 * u +
            (3993 / 2 : ℝ) * x ^ 2 * v + (1467 / 4 : ℝ) * x * u ^ 2 +
            741 * x * u * v + 195 * x * v ^ 2 + (21 / 4 : ℝ) * u ^ 3 +
            (129 / 2 : ℝ) * u ^ 2 * v + 39 * u * v ^ 2 + 6 * v ^ 3 := by
        dsimp [fc, x, u, v]; ring
      have hpos : 0 < (24961 / 4 : ℝ) * x ^ 3 + (11751 / 4 : ℝ) * x ^ 2 * u +
          (3993 / 2 : ℝ) * x ^ 2 * v + (1467 / 4 : ℝ) * x * u ^ 2 +
          741 * x * u * v + 195 * x * v ^ 2 + (21 / 4 : ℝ) * u ^ 3 +
          (129 / 2 : ℝ) * u ^ 2 * v + 39 * u * v ^ 2 + 6 * v ^ 3 := by positivity
      linarith
    have hdiff_pos : 0 < dR * (dR - 1) * (dR - 2) * (dR - 3) * fc -
        24 * a * b * ((dR - 1) * c - a - b) := by
      have h_b : b = (5 * x + u) / 2 := by dsimp [x, u]; ring
      have h_c : c = (35 * x + 7 * u + 2 * v) / 4 := by dsimp [x, u, v]; ring
      have h_dR : dR = 6 + m := by dsimp [m]; ring
      have hsub := fourthTopLevel_hnec_pos hx_pos hu_pos hv_pos hm_nn
      dsimp only at hsub
      rwa [← h_b, ← h_c, ← h_dR] at hsub
    rw [hone_eq, mul_one] at hdiff_pos
    have h_lt : 24 * a * b * c < c * dR * (dR - 1) * (dR - 2) * (dR - 3) * fc := by
      nlinarith only [hdiff_pos, hc_pos]
    rw [hs4_def] at h
    linarith only [h, h_main, h_lt]
  have hne1 : p.eval 1 ≠ 0 := by
    intro h10
    have h := h_eval 1
    rw [h10] at h
    have h_main : dR * (dR - 1) * (dR - 2) * (dR - 3) * 1 ^ 4 -
        4 * (dR - 1) * (dR - 2) * (dR - 3) * s1 * 1 ^ 3 +
        12 * (dR - 2) * (dR - 3) * s2 * 1 ^ 2 - 24 * (dR - 3) * s3 * 1 =
        dR * (dR - 1) * (dR - 2) * (dR - 3) *
          (1 - 4 * c + 6 * b * (1 - 2 * a) * (2 * c - b) + 4 * a ^ 2 * (3 * c - a)) := by
      have h12s2 : 12 * (dR - 2) * (dR - 3) * s2 * 1 ^ 2 =
          6 * (dR - 2) * (dR - 3) * (2 * s2) * 1 ^ 2 := by ring
      have h24s3 : 24 * (dR - 3) * s3 * 1 = 4 * (dR - 3) * (6 * s3) * 1 := by ring
      rw [h12s2, h24s3, hs1', hs2', hs3']
      ring
    have h1_4c : 0 < 1 - 4 * c := by
      have h5c : 5 * c ≤ 1 + a + b := by
        have h1 : 5 * c ≤ (dR - 1) * c := by nlinarith only [hdR6, hc_pos]
        linarith only [hone_eq, h1]
      linarith only [h5c, ha_pos, h5a2b, h7b2c]
    have h1_2a : 0 < 1 - 2 * a := by linarith
    have h2cb : 0 < 2 * c - b := by linarith
    have h3ca : 0 < 3 * c - a := by linarith
    have hinner_pos : 0 < 1 - 4 * c + 6 * b * (1 - 2 * a) * (2 * c - b) +
        4 * a ^ 2 * (3 * c - a) := by positivity
    have hd1 : 0 < dR - 1 := by linarith only [hdR6]
    have hd2 : 0 < dR - 2 := by linarith only [hdR6]
    have hd3 : 0 < dR - 3 := by linarith only [hdR6]
    have hprod_pos : 0 < dR * (dR - 1) * (dR - 2) * (dR - 3) *
        (1 - 4 * c + 6 * b * (1 - 2 * a) * (2 * c - b) + 4 * a ^ 2 * (3 * c - a)) := by
      positivity
    have hs4_pos : 0 < 24 * s4 := by rw [hs4_def]; positivity
    linarith
  exact ⟨hne0, hnea, hneb, hnec, hne1⟩

/-- **Evaluation formula helper (`d ≥ 6`)**: expresses `24 * (hasseDeriv (d - 4) f).eval r`
as a degree-4 polynomial in `r` without `let`-binding bloat. -/
private theorem fourthTopLevel_coprime_d_ge_six_eval
    {d : ℕ} (hd6 : 6 ≤ d) {a b c : ℝ} {f : ℝ[X]}
    (hf_exp : f = X ^ d - C (1 + a + b + c) * X ^ (d - 1) +
      C (a + b + c + a * b + a * c + b * c) * X ^ (d - 2) -
      C (a * b + a * c + b * c + a * b * c) * X ^ (d - 3) +
      C (a * b * c) * X ^ (d - 4)) (r : ℝ) :
    24 * (hasseDeriv (d - 4) f).eval r =
      (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) - 3) * r ^ 4 -
        4 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) - 3) * (1 + a + b + c) * r ^ 3 +
        12 * ((d : ℝ) - 2) * ((d : ℝ) - 3) * (a + b + c + a * b + a * c + b * c) * r ^ 2 -
        24 * ((d : ℝ) - 3) * (a * b + a * c + b * c + a * b * c) * r +
        24 * (a * b * c) := by
  rw [hf_exp, map_add, map_sub, map_add, map_sub, hasseDeriv_X_pow, hasseDeriv_C_mul,
    hasseDeriv_X_pow, hasseDeriv_C_mul, hasseDeriv_X_pow, hasseDeriv_C_mul,
    hasseDeriv_X_pow, hasseDeriv_C_mul, hasseDeriv_X_pow]
  have hch4 : d.choose (d - 4) = d.choose 4 := by
    rw [← Nat.choose_symm (by omega), show d - (d - 4) = 4 by omega]
  have hch3 : (d - 1).choose (d - 4) = (d - 1).choose 3 := by
    rw [← Nat.choose_symm (by omega), show (d - 1) - (d - 4) = 3 by omega]
  have hch2 : (d - 2).choose (d - 4) = (d - 2).choose 2 := by
    rw [← Nat.choose_symm (by omega), show (d - 2) - (d - 4) = 2 by omega]
  have hch1 : (d - 3).choose (d - 4) = d - 3 := by
    rw [← Nat.choose_symm (by omega), show (d - 3) - (d - 4) = 1 by omega, Nat.choose_one_right]
  rw [hch4, hch3, hch2, hch1, Nat.choose_self, show d - (d - 4) = 4 by omega,
    show (d - 1) - (d - 4) = 3 by omega,
    show (d - 2) - (d - 4) = 2 by omega,
    show (d - 3) - (d - 4) = 1 by omega, Nat.sub_self]
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, pow_one, pow_zero,
    mul_one, Nat.cast_one]
  have hc4 : (24 : ℝ) * ((d.choose 4 : ℕ) : ℝ) =
      (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) - 3) := by
    have hnat := twentyFour_mul_choose_four d
    have hcast : ((24 * d.choose 4 : ℕ) : ℝ) =
        ((d * (d - 1) * (d - 2) * (d - 3) : ℕ) : ℝ) := by exact_mod_cast hnat
    have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have h2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have h3 : ((d - 3 : ℕ) : ℝ) = (d : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    simpa [h1, h2, h3] using hcast
  have hc3 : (6 : ℝ) * (((d - 1).choose 3 : ℕ) : ℝ) =
      ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) - 3) := by
    have hnat := six_mul_choose_three (d - 1)
    have hcast : ((6 * (d - 1).choose 3 : ℕ) : ℝ) =
        (((d - 1) * (d - 2) * (d - 3) : ℕ) : ℝ) := by exact_mod_cast hnat
    have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have h2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have h3 : ((d - 3 : ℕ) : ℝ) = (d : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    simpa [h1, h2, h3] using hcast
  have hc2 : (2 : ℝ) * (((d - 2).choose 2 : ℕ) : ℝ) = ((d : ℝ) - 2) * ((d : ℝ) - 3) := by
    have hnat := two_mul_choose_two (d - 2)
    have hcast : ((2 * (d - 2).choose 2 : ℕ) : ℝ) = (((d - 2) * (d - 3) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have h2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have h3 : ((d - 3 : ℕ) : ℝ) = (d : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    simpa [h2, h3] using hcast
  have hsub3 : ((d - 3 : ℕ) : ℝ) = (d : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hsub3]
  have hmul_lhs : 24 * (↑(d.choose 4) * r ^ 4 -
      (1 + a + b + c) * (↑((d - 1).choose 3) * r ^ 3) +
      (a + b + c + a * b + a * c + b * c) * (↑((d - 2).choose 2) * r ^ 2) -
      (a * b + a * c + b * c + a * b * c) * (((d : ℝ) - 3) * r) + a * b * c) =
      ((24 : ℝ) * ↑(d.choose 4)) * r ^ 4 -
        4 * ((6 : ℝ) * ↑((d - 1).choose 3)) * (1 + a + b + c) * r ^ 3 +
        12 * ((2 : ℝ) * ↑((d - 2).choose 2)) * (a + b + c + a * b + a * c + b * c) * r ^ 2 -
        24 * ((d : ℝ) - 3) * (a * b + a * c + b * c + a * b * c) * r + 24 * (a * b * c) := by
    ring
  rw [hmul_lhs, hc4, hc3, hc2]; ring

/-- **Sign alternation of `hasseDeriv (d - 4) f` on `{0, a, b, c, 1}` (`d ≥ 6`)**: proves
`IsCoprime f (hasseDeriv (d - 4) f)`. -/
private theorem fourthTopLevel_coprime_d_ge_six {d : ℕ} (hd6 : 6 ≤ d) {a b c : ℝ}
    (ha_pos : 0 < a) (hab : a < b) (hbc : b < c) (_hc_lt_one : c < 1)
    (hone_eq : ((d : ℝ) - 1) * c - a - b = 1)
    (hs1_eq : 1 + a + b + c = (d : ℝ) * c)
    (hs2_eq : 2 * (a + b + c + a * b + a * c + b * c) =
      (d : ℝ) * ((d : ℝ) - 1) * b * (2 * c - b))
    (hs3_eq : 6 * (a * b + a * c + b * c + a * b * c) =
      (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) * a *
        (a ^ 2 - 3 * c * a + 3 * b * (2 * c - b)))
    (h_ratios : 3 * b < c ∧ 5 * a < 2 * b ∧ 7 * b < 2 * c)
    (f : ℝ[X])
    (hf_exp : f = X ^ d - C (1 + a + b + c) * X ^ (d - 1) +
      C (a + b + c + a * b + a * c + b * c) * X ^ (d - 2) -
      C (a * b + a * c + b * c + a * b * c) * X ^ (d - 3) +
      C (a * b * c) * X ^ (d - 4))
    (hf_fac : f = X ^ (d - 4) * ((X - C a) * (X - C b) * (X - C c) * (X - 1))) :
    IsCoprime f (hasseDeriv (d - 4) f) := by
  rcases h_ratios with ⟨_h3bc, h5a2b, h7b2c⟩
  have hdR6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd6
  have h_eval : ∀ r : ℝ, 24 * (hasseDeriv (d - 4) f).eval r =
      (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) - 3) * r ^ 4 -
        4 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) - 3) * (1 + a + b + c) * r ^ 3 +
        12 * ((d : ℝ) - 2) * ((d : ℝ) - 3) * (a + b + c + a * b + a * c + b * c) * r ^ 2 -
        24 * ((d : ℝ) - 3) * (a * b + a * c + b * c + a * b * c) * r + 24 * (a * b * c) :=
    fourthTopLevel_coprime_d_ge_six_eval hd6 hf_exp
  obtain ⟨hne0, hnea, hneb, hnec, hne1⟩ :=
    @fourthTopLevel_coprime_d_ge_six_eval_ne (d : ℝ) a b c
      (1 + a + b + c) (a + b + c + a * b + a * c + b * c)
      (a * b + a * c + b * c + a * b * c) (a * b * c) (hasseDeriv (d - 4) f)
      hdR6 ha_pos hab hbc hone_eq
      hs1_eq hs2_eq hs3_eq rfl rfl h5a2b h7b2c h_eval
  conv_lhs => rw [hf_fac, ← C_1]
  exact ((isCoprime_X_of_eval_zero_ne_zero hne0).pow_left).mul_left
    ((((isCoprime_X_sub_C_of_eval_ne_zero hnea).mul_left
      (isCoprime_X_sub_C_of_eval_ne_zero hneb)).mul_left
      (isCoprime_X_sub_C_of_eval_ne_zero hnec)).mul_left
      (isCoprime_X_sub_C_of_eval_ne_zero hne1))

/-- **Codimension-4 almost-counterexample (`i = d - 4`)**: for every `d ≥ 5`, there exists
a monic degree-`d` polynomial `f ∈ ℝ[X]` with `f(0) = 0` that shares a root with every
`hasseDeriv k f` (`1 ≤ k < d`, `k ≠ d - 4`) and is coprime to `hasseDeriv (d - 4) f`. -/
theorem almostCounterexample_fourthTopLevel {d : ℕ} (hd : 5 ≤ d) :
    ∃ f : ℝ[X], f.Monic ∧ f.natDegree = d ∧ f.eval 0 = 0 ∧
      (∀ k : ℕ, 1 ≤ k → k < d → k ≠ d - 4 → ¬ IsCoprime f (hasseDeriv k f)) ∧
      IsCoprime f (hasseDeriv (d - 4) f) := by
  obtain ⟨a, b, c, ha_pos, hab, hbc, hc_lt_one, hone_eq, hs1_eq, hs2_eq, hs3_eq⟩ :=
    fourthTopLevel_ivt_params hd
  let dR : ℝ := d
  let s1 : ℝ := 1 + a + b + c
  let s2 : ℝ := a + b + c + a * b + a * c + b * c
  let s3 : ℝ := a * b + a * c + b * c + a * b * c
  let s4 : ℝ := a * b * c
  have hs1' : s1 = dR * c := hs1_eq
  have hs2' : 2 * s2 = dR * (dR - 1) * b * (2 * c - b) := hs2_eq
  have hs3' : 6 * s3 = dR * (dR - 1) * (dR - 2) * a *
      (a ^ 2 - 3 * c * a + 3 * b * (2 * c - b)) := hs3_eq
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hc_pos : 0 < c := lt_trans hb_pos hbc
  let f : ℝ[X] := X ^ (d - 4) * ((X - C a) * (X - C b) * (X - C c) * (X - 1))
  have hmon : f.Monic :=
    (monic_X_pow (d - 4)).mul
      ((((monic_X_sub_C a).mul (monic_X_sub_C b)).mul (monic_X_sub_C c)).mul (monic_X_sub_C 1))
  have hdeg : f.natDegree = d := by
    rw [show f = X ^ (d - 4) * ((X - C a) * (X - C b) * (X - C c) * (X - C 1)) from by simp [f],
      (monic_X_pow (d - 4)).natDegree_mul
        ((((monic_X_sub_C a).mul (monic_X_sub_C b)).mul (monic_X_sub_C c)).mul (monic_X_sub_C 1)),
      (((monic_X_sub_C a).mul (monic_X_sub_C b)).mul (monic_X_sub_C c)).natDegree_mul
        (monic_X_sub_C 1),
      ((monic_X_sub_C a).mul (monic_X_sub_C b)).natDegree_mul (monic_X_sub_C c),
      (monic_X_sub_C a).natDegree_mul (monic_X_sub_C b),
      natDegree_X_pow (R := ℝ), natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C,
      natDegree_X_sub_C]
    omega
  have hf0 : f.eval 0 = 0 := by
    dsimp [f]
    rw [eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
  have hfa : f.eval a = 0 := by dsimp [f]; simp
  have hfb : f.eval b = 0 := by dsimp [f]; simp
  have hfc : f.eval c = 0 := by dsimp [f]; simp
  have hf_exp : f = X ^ d - C s1 * X ^ (d - 1) + C s2 * X ^ (d - 2) -
      C s3 * X ^ (d - 3) + C s4 * X ^ (d - 4) := by
    dsimp [f]
    have hp4 : X ^ (d - 4) * X ^ 4 = (X : ℝ[X]) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hp3 : X ^ (d - 4) * X ^ 3 = (X : ℝ[X]) ^ (d - 1) := by
      rw [← pow_add]; congr 1; omega
    have hp2 : X ^ (d - 4) * X ^ 2 = (X : ℝ[X]) ^ (d - 2) := by
      rw [← pow_add]; congr 1; omega
    have hp1 : X ^ (d - 4) * X = (X : ℝ[X]) ^ (d - 3) := by
      rw [← pow_succ]; congr 1; omega
    have hq : (X - C a) * (X - C b) * (X - C c) * (X - 1) =
        X ^ 4 - C s1 * X ^ 3 + C s2 * X ^ 2 - C s3 * X + C s4 := by
      dsimp [s1, s2, s3, s4]
      simp only [C_add, C_mul, C_1]
      ring
    rw [hq]
    calc
      X ^ (d - 4) * (X ^ 4 - C s1 * X ^ 3 + C s2 * X ^ 2 - C s3 * X + C s4)
        = X ^ (d - 4) * X ^ 4 - C s1 * (X ^ (d - 4) * X ^ 3) +
          C s2 * (X ^ (d - 4) * X ^ 2) - C s3 * (X ^ (d - 4) * X) +
          C s4 * X ^ (d - 4) := by ring
      _ = X ^ d - C s1 * X ^ (d - 1) + C s2 * X ^ (d - 2) -
          C s3 * X ^ (d - 3) + C s4 * X ^ (d - 4) := by rw [hp4, hp3, hp2, hp1]
  refine ⟨f, hmon, hdeg, hf0, ?_, ?_⟩
  · intro k hk1 hkd hkne
    by_cases hklt : k < d - 4
    · exact not_isCoprime_of_common_root hf0
        (hasseDeriv_X_pow_mul_eval_zero hklt ((X - C a) * (X - C b) * (X - C c) * (X - 1)))
    · have hk_cases : k = d - 3 ∨ k = d - 2 ∨ k = d - 1 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · refine not_isCoprime_of_common_root hfa ?_
        rw [hf_exp, map_add, map_sub, map_add, map_sub, hasseDeriv_X_pow, hasseDeriv_C_mul,
          hasseDeriv_X_pow, hasseDeriv_C_mul, hasseDeriv_X_pow, hasseDeriv_C_mul,
          hasseDeriv_X_pow, hasseDeriv_C_mul, hasseDeriv_X_pow]
        have hch3 : d.choose (d - 3) = d.choose 3 := by
          rw [← Nat.choose_symm (by omega), show d - (d - 3) = 3 by omega]
        have hch2 : (d - 1).choose (d - 3) = (d - 1).choose 2 := by
          rw [← Nat.choose_symm (by omega), show (d - 1) - (d - 3) = 2 by omega]
        have hch1 : (d - 2).choose (d - 3) = d - 2 := by
          rw [← Nat.choose_symm (by omega), show (d - 2) - (d - 3) = 1 by omega,
            Nat.choose_one_right]
        have hch0 : (d - 4).choose (d - 3) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch3, hch2, hch1, Nat.choose_self, hch0, show d - (d - 3) = 3 by omega,
          show (d - 1) - (d - 3) = 2 by omega,
          show (d - 2) - (d - 3) = 1 by omega, Nat.sub_self]
        simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, pow_one, pow_zero,
          mul_one, Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.cast_one]
        have hc3 : (6 : ℝ) * ((d.choose 3 : ℕ) : ℝ) = dR * (dR - 1) * (dR - 2) := by
          have hnat := six_mul_choose_three d
          have hcast : ((6 * d.choose 3 : ℕ) : ℝ) = ((d * (d - 1) * (d - 2) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          have h1 : ((d - 1 : ℕ) : ℝ) = dR - 1 := by rw [Nat.cast_sub (by omega)]; norm_num [dR]
          have h2 : ((d - 2 : ℕ) : ℝ) = dR - 2 := by rw [Nat.cast_sub (by omega)]; norm_num [dR]
          simpa [dR, h1, h2] using hcast
        have hc2 : (2 : ℝ) * (((d - 1).choose 2 : ℕ) : ℝ) = (dR - 1) * (dR - 2) := by
          have hnat := two_mul_choose_two (d - 1)
          have hcast : ((2 * (d - 1).choose 2 : ℕ) : ℝ) = (((d - 1) * (d - 2) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          have h1 : ((d - 1 : ℕ) : ℝ) = dR - 1 := by rw [Nat.cast_sub (by omega)]; norm_num [dR]
          have h2 : ((d - 2 : ℕ) : ℝ) = dR - 2 := by rw [Nat.cast_sub (by omega)]; norm_num [dR]
          simpa [h1, h2] using hcast
        have hsub2 : ((d - 2 : ℕ) : ℝ) = dR - 2 := by rw [Nat.cast_sub (by omega)]; norm_num [dR]
        rw [hsub2]
        have hE3 : dR * (dR - 1) * (dR - 2) * a ^ 3 -
            3 * (dR - 1) * (dR - 2) * s1 * a ^ 2 +
            6 * (dR - 2) * s2 * a - 6 * s3 = 0 := by
          have h6s2 : 6 * (dR - 2) * s2 * a = 3 * (dR - 2) * (2 * s2) * a := by ring
          dsimp [s1, s2, s3] at h6s2 ⊢
          rw [h6s2, hs1_eq, hs2_eq, hs3_eq]
          ring
        have h6 : 6 * (((d.choose 3 : ℕ) : ℝ) * a ^ 3 -
            s1 * (((d - 1).choose 2 : ℕ) : ℝ) * a ^ 2 +
            s2 * ((dR - 2) * a) - s3) = 0 := by
          linear_combination (a ^ 3) * hc3 - (3 * s1 * a ^ 2) * hc2 + hE3
        linarith
      · refine not_isCoprime_of_common_root hfb ?_
        rw [hf_exp, map_add, map_sub, map_add, map_sub, hasseDeriv_X_pow, hasseDeriv_C_mul,
          hasseDeriv_X_pow, hasseDeriv_C_mul, hasseDeriv_X_pow, hasseDeriv_C_mul,
          hasseDeriv_X_pow, hasseDeriv_C_mul, hasseDeriv_X_pow]
        have hch2 : d.choose (d - 2) = d.choose 2 := by
          rw [← Nat.choose_symm (by omega), show d - (d - 2) = 2 by omega]
        have hch1 : (d - 1).choose (d - 2) = d - 1 := by
          rw [← Nat.choose_symm (by omega), show (d - 1) - (d - 2) = 1 by omega,
            Nat.choose_one_right]
        have hch0a : (d - 3).choose (d - 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hch0b : (d - 4).choose (d - 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch2, hch1, Nat.choose_self, hch0a, hch0b, show d - (d - 2) = 2 by omega,
          show (d - 1) - (d - 2) = 1 by omega, Nat.sub_self]
        simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, pow_one, pow_zero,
          mul_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero, add_zero, Nat.cast_one]
        have hc2 : (2 : ℝ) * ((d.choose 2 : ℕ) : ℝ) = dR * (dR - 1) := by
          have hnat := two_mul_choose_two d
          have hcast : ((2 * d.choose 2 : ℕ) : ℝ) = ((d * (d - 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          have h1 : ((d - 1 : ℕ) : ℝ) = dR - 1 := by rw [Nat.cast_sub (by omega)]; norm_num [dR]
          simpa [dR, h1] using hcast
        have hsub1 : ((d - 1 : ℕ) : ℝ) = dR - 1 := by rw [Nat.cast_sub (by omega)]; norm_num [dR]
        rw [hsub1]
        have hE2 : dR * (dR - 1) * b ^ 2 - 2 * (dR - 1) * s1 * b + 2 * s2 = 0 := by
          dsimp [s1, s2]
          rw [hs1_eq, hs2_eq]
          ring
        have h2 : 2 * (((d.choose 2 : ℕ) : ℝ) * b ^ 2 - s1 * ((dR - 1) * b) + s2) = 0 := by
          linear_combination (b ^ 2) * hc2 + hE2
        linarith
      · refine not_isCoprime_of_common_root hfc ?_
        rw [hf_exp, map_add, map_sub, map_add, map_sub, hasseDeriv_X_pow, hasseDeriv_C_mul,
          hasseDeriv_X_pow, hasseDeriv_C_mul, hasseDeriv_X_pow, hasseDeriv_C_mul,
          hasseDeriv_X_pow, hasseDeriv_C_mul, hasseDeriv_X_pow]
        have hch1 : d.choose (d - 1) = d := by
          rw [← Nat.choose_symm (by omega), show d - (d - 1) = 1 by omega, Nat.choose_one_right]
        have hch0a : (d - 2).choose (d - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hch0b : (d - 3).choose (d - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hch0c : (d - 4).choose (d - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch1, Nat.choose_self, hch0a, hch0b, hch0c, show d - (d - 1) = 1 by omega, Nat.sub_self]
        simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, pow_one, pow_zero,
          mul_one, Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_zero, Nat.cast_one]
        dsimp [s1]
        rw [hs1_eq]
        ring
  · by_cases hd_eq : d = 5
    · subst hd_eq
      have hderiv : hasseDeriv (5 - 4) f = f.derivative := by
        change hasseDeriv 1 f = f.derivative
        rw [hasseDeriv_one]
      rw [hderiv]
      have hne0 : f.derivative.eval 0 ≠ 0 := by
        dsimp [f]; simp [derivative_mul, ha_pos.ne', hb_pos.ne', hc_pos.ne']
      have hnea : f.derivative.eval a ≠ 0 := by
        dsimp [f]
        simp [derivative_mul, ha_pos.ne', sub_ne_zero.mpr hab.ne,
          sub_ne_zero.mpr (lt_trans hab hbc).ne]
        linarith
      have hneb : f.derivative.eval b ≠ 0 := by
        dsimp [f]
        simp [derivative_mul, hb_pos.ne', sub_ne_zero.mpr hab.ne',
          sub_ne_zero.mpr hbc.ne]
        linarith
      have hnec : f.derivative.eval c ≠ 0 := by
        dsimp [f]
        simp [derivative_mul, hc_pos.ne', sub_ne_zero.mpr (lt_trans hab hbc).ne',
          sub_ne_zero.mpr hbc.ne']
        linarith
      have hne1 : f.derivative.eval 1 ≠ 0 := by
        dsimp [f]
        simp [derivative_mul]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
      exact ((isCoprime_X_of_eval_zero_ne_zero hne0).pow_left).mul_left
        ((((isCoprime_X_sub_C_of_eval_ne_zero hnea).mul_left
          (isCoprime_X_sub_C_of_eval_ne_zero hneb)).mul_left
          (isCoprime_X_sub_C_of_eval_ne_zero hnec)).mul_left
          (isCoprime_X_sub_C_of_eval_ne_zero hne1))
    · have hd6 : 6 ≤ d := by omega
      have h_ratios := fourthTopLevel_root_ratios hd6 ha_pos hab hbc hone_eq hs2_eq hs3_eq
      exact fourthTopLevel_coprime_d_ge_six hd6 ha_pos hab hbc hc_lt_one hone_eq hs1_eq hs2_eq
        hs3_eq h_ratios f hf_exp rfl

end TruthMines.CasasAlveroConjecture
