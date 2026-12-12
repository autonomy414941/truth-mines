import TruthMines.DixmierConjecture.FractionalWeylAndMultiRootWronskian

/-!
# Minimal Counterexample GCD Degree Bounds Beyond Guccione–Guccione–Valqui

This module combines the fractional Weyl algebra `FractionalWeyl l K`, the quantum Moyal top-symbol
commutator calculus, the unconditional starting-`Y` rigidity theorem
`fracCommSymbol_self_startY_le_one` (`j_s ∈ {0, 1}`), the multi-root Wronskian logarithmic-derivative
residue partition laws (`d ≥ 1`), the single-active-root Wronskian ODE pole obstruction, and the
quantum nonvanishing-bracket Diophantine obstruction from
`TruthMines.DixmierConjecture.FractionalWeylAndMultiRootWronskian` to push minimal-counterexample
crossing-corner and GCD degree bounds strictly beyond Guccione–Guccione–Valqui (`arXiv:1111.6100`,
*J. Algebra* 399 (2014), 581–633, `B = gcd(deg P, deg Q) > 15`).

## Main Results

1. **Single-Linear-Factor Wronskian Integer-Pole Obstruction
   (`wronskian_singleLinearFactor_int_pole_impossible`)**:
   In any characteristic-zero reduced Wronskian identity
   `C aLeft * gBar * (hTilde - 1) = X * (C bPos * gBar' * hTilde - C cRight * hTilde' * gBar)`
   with `gBar = C cLead * (1 - z X)^gam` (`1 ≤ gam`, `cLead ≠ 0`, `z ≠ 0`), `hTilde(0) = 1`,
   `aLeft = bPos * gam - cRight * d`, `0 < bPos`, and `0 < cRight`, we cannot have
   `-aLeft = cRight * mNat` for any integer `1 ≤ mNat < d`.
2. **Algebraic-to-Arithmetic Multi-Root Wronskian Bridge
   (`validMultiRootPartition_of_reducedWronskianPair`, `multiRootPartition_degree_eq_gcd`)**:
   Every split reduced Wronskian pair in characteristic zero induces a `ValidMultiRootPartition`,
   admits a root of strictly negative residue numerator (`cNum ≥ 1`), and forces the distinct-root
   count `d` to equal `gcd(fFirst - 1, fSecond - 1)`.
3. **Unbounded-to-Finite Vanishing-Commutator Bound & Exact Diophantine Ray Classification
   (`vanishing_continuation_fSecond_le_bound`, `nonvanishing_ray_three_five`,
   `nonvanishing_ray_five_seven`, `nonvanishing_ray_four_five`)**:
   Proves the unconditional a priori upper bound `fSecondPrime ≤ 1 + l * vNext * (l * vNext - uNum)`
   on every vanishing-commutator continuation in `FractionalWeyl l K`, and classifies all coprime
   multiplicity pairs `(m, n)` (`2 ≤ m`, `2 ≤ n`) surviving `(vNext, cNum) ∈ {(3, 5), (5, 7), (4, 5)}`.
4. **Unconditional Crossing-Corner & GCD Degree Bounds
   (`crossing_corner_sum_gt_fifteen`, `crossing_corner_sum_excluded_new_values`,
   `allPositive_multiRoot_crossing_sum_gt_twentyFour`,
   `minimal_counterexample_gcd_gt_twenty_outside_one_ray`,
   `minimal_counterexample_gcd_gt_twentyFour_outside_three_rays`)**:
   - `15 < u + v` unconditionally for all coprime `m, n ≥ 2` (verifying `B > 15`);
   - `u + v ∉ {17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 31}` unconditionally for all coprime `m, n ≥ 2`;
   - `24 < u + v` whenever every root in the `C_0`-Wronskian partition has positive multiplicity;
   - `20 < u + v` (`B > 20`) outside the single ray `{m, n} = {3 s + 1, 2 s + 1}` (`s ≥ 1`);
   - `24 < u + v` (`B > 24`) outside `{3 s + 1, 2 s + 1}`, `{5 s + 2, 2 s + 1}`, `{4 s + 3, s + 1}`.
-/

namespace TruthMines.DixmierConjecture

open scoped BigOperators

/-! ### 1. Single-Linear-Factor Wronskian Integer-Pole Obstruction -/

section SingleLinearFactorWronskianPoleObstruction

private theorem linearRootFactor_deriv_pow_mul {K : Type*} [CommRing K] (cLead z : K) :
    ∀ (k : ℕ),
      (Polynomial.C cLead * linearRootFactor z ^ (k + 1)).derivative =
        (Polynomial.C cLead * linearRootFactor z ^ k) *
          Polynomial.C (-(((k + 1 : ℕ) : K) * z))
  | 0 => by
    have hd : (linearRootFactor z).derivative = Polynomial.C (-z) := by
      unfold linearRootFactor
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_C_mul,
        Polynomial.derivative_X, mul_one, zero_sub, Polynomial.C_neg]
    rw [pow_one, pow_zero, mul_one, Polynomial.derivative_C_mul, hd]
    push_cast; simp [Polynomial.C_neg]
  | k + 1 => by
    have ih := linearRootFactor_deriv_pow_mul cLead z k
    have hd : (linearRootFactor z).derivative = Polynomial.C (-z) := by
      unfold linearRootFactor
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_C_mul,
        Polynomial.derivative_X, mul_one, zero_sub, Polynomial.C_neg]
    have hsplit :
        Polynomial.C cLead * linearRootFactor z ^ (k + 1 + 1) =
          (Polynomial.C cLead * linearRootFactor z ^ (k + 1)) * linearRootFactor z := by
      rw [pow_succ, mul_assoc]
    rw [hsplit, Polynomial.derivative_mul, ih, hd]
    have hpow :
        (Polynomial.C cLead * linearRootFactor z ^ k) * linearRootFactor z =
          Polynomial.C cLead * linearRootFactor z ^ (k + 1) := by
      rw [pow_succ, mul_assoc]
    calc
      (Polynomial.C cLead * linearRootFactor z ^ k) * Polynomial.C (-(((k + 1 : ℕ) : K) * z)) *
          linearRootFactor z +
        (Polynomial.C cLead * linearRootFactor z ^ (k + 1)) * Polynomial.C (-z)
        = (Polynomial.C cLead * linearRootFactor z ^ (k + 1)) *
            (Polynomial.C (-(((k + 1 : ℕ) : K) * z)) + Polynomial.C (-z)) := by
          rw [← hpow]; ring
      _ = (Polynomial.C cLead * linearRootFactor z ^ (k + 1)) *
            Polynomial.C (-(((k + 1 + 1 : ℕ) : K) * z)) := by
          rw [← Polynomial.C_add]
          congr 2
          push_cast; ring

/-- **Single-Linear-Factor Wronskian Integer-Pole Obstruction
(`wronskian_singleLinearFactor_int_pole_impossible`)**:
over any characteristic-zero field `K`, if `gBar = C cLead * (1 - z X)^gam` (`1 ≤ gam`,
`cLead ≠ 0`, `z ≠ 0`) and `hTilde` (`hTilde(0) = 1`) satisfy
`C aLeft * gBar * (hTilde - 1) = X * (C bPos * gBar' * hTilde - C cRight * hTilde' * gBar)`
with `aLeft = bPos * gam - cRight * d`, `0 < bPos`, and `0 < cRight`, then `-aLeft` cannot equal
`cRight * mNat` for any `1 ≤ mNat < d`. -/
theorem wronskian_singleLinearFactor_int_pole_impossible {K : Type*} [Field K] [CharZero K]
    {aLeft bPos cRight : ℤ} {d gam mNat : ℕ} {cLead z : K} {hTilde : Polynomial K}
    (_hbPos : 0 < bPos) (hcRight : 0 < cRight)
    (hgam : 1 ≤ gam) (hmPos : 1 ≤ mNat) (hmLt : mNat < d)
    (haRel : aLeft = bPos * (gam : ℤ) - cRight * (d : ℤ))
    (haPole : -aLeft = cRight * (mNat : ℤ))
    (hcLead : cLead ≠ 0) (hz : z ≠ 0) (hhZero : hTilde.eval 0 = 1)
    (hw :
      Polynomial.C (aLeft : K) * (Polynomial.C cLead * linearRootFactor z ^ gam) * (hTilde - 1) =
        Polynomial.X *
          (Polynomial.C (bPos : K) *
              (Polynomial.C cLead * linearRootFactor z ^ gam).derivative * hTilde -
            Polynomial.C (cRight : K) * hTilde.derivative *
              (Polynomial.C cLead * linearRootFactor z ^ gam))) :
    False := by
  have hkEq : gam = (gam - 1) + 1 := by omega
  let pref : Polynomial K := Polynomial.C cLead * linearRootFactor z ^ (gam - 1)
  have hlinNe : linearRootFactor z ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    unfold linearRootFactor at hev
    simp at hev
  have hprefNe : pref ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hcLead) (pow_ne_zero (gam - 1) hlinNe)
  have hgSplit : Polynomial.C cLead * linearRootFactor z ^ gam = pref * linearRootFactor z := by
    dsimp [pref]
    conv_lhs => rw [hkEq, pow_succ]
    rw [mul_assoc]
  have hdgSplit :
      (Polynomial.C cLead * linearRootFactor z ^ gam).derivative =
        pref * Polynomial.C (-((gam : K) * z)) := by
    dsimp [pref]
    conv_lhs => rw [hkEq]
    rw [linearRootFactor_deriv_pow_mul, ← hkEq]
  have hbgEq : bPos * (gam : ℤ) = cRight * ((d - mNat : ℕ) : ℤ) := by
    have hcast : ((d - mNat : ℕ) : ℤ) = (d : ℤ) - (mNat : ℤ) := by omega
    rw [hcast]; linarith
  have haEq : aLeft = -(cRight * (mNat : ℤ)) := by linarith
  have hcRightNe : (cRight : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  -- Cancel `pref * C (-(cRight : K))` to obtain the normalized first-order ODE for `hTilde`:
  have hode :
      Polynomial.C (mNat : K) * linearRootFactor z * (hTilde - 1) =
        Polynomial.X *
          (Polynomial.C (((d - mNat : ℕ) : K) * z) * hTilde +
            linearRootFactor z * hTilde.derivative) := by
    apply mul_left_cancel₀ hprefNe
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr hcRightNe))
    have hw' := hw
    rw [hdgSplit, hgSplit] at hw'
    have hC1 :
        Polynomial.C (-(cRight : K)) * Polynomial.C (mNat : K) = Polynomial.C (aLeft : K) := by
      rw [← Polynomial.C_mul]
      congr 1
      have h : (aLeft : K) = -((cRight : K) * (mNat : K)) := by exact_mod_cast haEq
      linear_combination -h
    have hC2 :
        Polynomial.C (-(cRight : K)) * Polynomial.C (((d - mNat : ℕ) : K) * z) =
          Polynomial.C (bPos : K) * Polynomial.C (-((gam : K) * z)) := by
      rw [← Polynomial.C_mul, ← Polynomial.C_mul]
      congr 1
      have h : (bPos : K) * (gam : K) = (cRight : K) * ((d - mNat : ℕ) : K) := by
        exact_mod_cast hbgEq
      linear_combination z * h
    have hC3 : Polynomial.C (-(cRight : K)) = -Polynomial.C (cRight : K) := Polynomial.C_neg
    calc
      Polynomial.C (-(cRight : K)) *
          (pref * (Polynomial.C (mNat : K) * linearRootFactor z * (hTilde - 1)))
        = pref * ((Polynomial.C (-(cRight : K)) * Polynomial.C (mNat : K)) *
            linearRootFactor z * (hTilde - 1)) := by ring
      _ = Polynomial.C (aLeft : K) * (pref * linearRootFactor z) * (hTilde - 1) := by
          rw [hC1]; ring
      _ = Polynomial.X *
            (Polynomial.C (bPos : K) * (pref * Polynomial.C (-((gam : K) * z))) * hTilde -
              Polynomial.C (cRight : K) * hTilde.derivative * (pref * linearRootFactor z)) := hw'
      _ = Polynomial.C (-(cRight : K)) *
            (pref *
              (Polynomial.X *
                (Polynomial.C (((d - mNat : ℕ) : K) * z) * hTilde +
                  linearRootFactor z * hTilde.derivative))) := by
          have hrew :
              Polynomial.X *
                (Polynomial.C (bPos : K) * (pref * Polynomial.C (-((gam : K) * z))) * hTilde -
                  Polynomial.C (cRight : K) * hTilde.derivative * (pref * linearRootFactor z)) =
              pref *
                (Polynomial.X *
                  ((Polynomial.C (bPos : K) * Polynomial.C (-((gam : K) * z))) * hTilde +
                    (-Polynomial.C (cRight : K)) * (linearRootFactor z * hTilde.derivative))) := by
            ring
          rw [hrew, ← hC2, ← hC3]
          ring
  have hhCoeffZero : hTilde.coeff 0 = 1 := by
    rwa [← Polynomial.coeff_zero_eq_eval_zero] at hhZero
  -- Helper computing `(linearRootFactor z * P).coeff (k + 1) = P.coeff (k + 1) - z * P.coeff k`:
  have hmulLinCoeff :
      ∀ (P : Polynomial K) (k : ℕ),
        (linearRootFactor z * P).coeff (k + 1) = P.coeff (k + 1) - z * P.coeff k := by
    intro P k
    unfold linearRootFactor
    have hexp : (1 - Polynomial.C z * Polynomial.X) * P = P - Polynomial.C z * (P * Polynomial.X) := by
      ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
  have honeCoeffSucc : ∀ k : ℕ, (1 : Polynomial K).coeff (k + 1) = 0 := by
    intro k
    rw [← Polynomial.C_1, Polynomial.coeff_C]
    simp
  -- Step 1 (`k = 0`, coefficient of `X^1`): `((mNat : K) - 1) * hTilde.coeff 1 = ((d - mNat : ℕ) : K) * z`.
  have hstepOne :
      ((mNat : K) - 1) * hTilde.coeff 1 = ((d - mNat : ℕ) : K) * z := by
    have hc1 := congrArg (fun P : Polynomial K => P.coeff 1) hode
    rw [mul_assoc, Polynomial.coeff_C_mul, show (1 : ℕ) = 0 + 1 from rfl, hmulLinCoeff] at hc1
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, honeCoeffSucc 0, sub_zero,
      Polynomial.coeff_one_zero, hhCoeffZero, sub_self, mul_zero, sub_zero] at hc1
    rw [mul_comm Polynomial.X, Polynomial.coeff_mul_X, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, hhCoeffZero, mul_one] at hc1
    have hlinDerivZero : (linearRootFactor z * hTilde.derivative).coeff 0 = hTilde.coeff 1 := by
      unfold linearRootFactor
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_one_zero,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, sub_zero, one_mul,
        Polynomial.coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one]
    rw [hlinDerivZero] at hc1
    linear_combination hc1
  by_cases hmOne : mNat = 1
  · subst hmOne
    rw [Nat.cast_one, sub_self, zero_mul] at hstepOne
    have hdSubNe : ((d - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hdSubNe hz hstepOne.symm
  · -- Step 2 (`k = n ≥ 1`, coefficient of `X^{n + 1}`):
    -- `((mNat : K) - ((n + 1 : ℕ) : K)) * hTilde.coeff (n + 1) = ((d - n : ℕ) : K) * z * hTilde.coeff n`.
    have hrec :
        ∀ n : ℕ, 1 ≤ n → n < d →
          ((mNat : K) - ((n + 1 : ℕ) : K)) * hTilde.coeff (n + 1) =
            ((d - n : ℕ) : K) * z * hTilde.coeff n := by
      intro n hnPos hnLt
      have hc := congrArg (fun P : Polynomial K => P.coeff (n + 1)) hode
      rw [mul_assoc, Polynomial.coeff_C_mul, hmulLinCoeff] at hc
      have hnSub : (hTilde - 1).coeff n = hTilde.coeff n := by
        rcases Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega) with ⟨t, rfl⟩
        rw [Polynomial.coeff_sub, honeCoeffSucc t, sub_zero]
      rw [Polynomial.coeff_sub, honeCoeffSucc n, sub_zero, hnSub] at hc
      rw [mul_comm Polynomial.X, Polynomial.coeff_mul_X, Polynomial.coeff_add,
        Polynomial.coeff_C_mul] at hc
      have hlinDeriv :
          (linearRootFactor z * hTilde.derivative).coeff n =
            ((n + 1 : ℕ) : K) * hTilde.coeff (n + 1) - z * (n : K) * hTilde.coeff n := by
        rcases Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega) with ⟨t, rfl⟩
        rw [hmulLinCoeff, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
        push_cast; ring
      rw [hlinDeriv] at hc
      have hcastSub :
          ((d - mNat : ℕ) : K) - (n : K) + (mNat : K) = ((d - n : ℕ) : K) := by
        have hnat : (d - mNat) + mNat = (d - n) + n := by omega
        have hK : ((d - mNat : ℕ) : K) + (mNat : K) = ((d - n : ℕ) : K) + (n : K) := by
          exact_mod_cast hnat
        linear_combination hK
      linear_combination hc + z * hTilde.coeff n * hcastSub
    -- By induction on `n` (`1 ≤ n ≤ mNat - 1`), `hTilde.coeff n ≠ 0`:
    have hcoeffNe : ∀ n : ℕ, 1 ≤ n → n ≤ mNat - 1 → hTilde.coeff n ≠ 0 := by
      intro n hn1 hnLe
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          intro h0
          change hTilde.coeff 1 = 0 at h0
          rw [h0, mul_zero] at hstepOne
          have hdSubNe : ((d - mNat : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact mul_ne_zero hdSubNe hz hstepOne.symm
        · have hkNe : hTilde.coeff k ≠ 0 := ih (by omega) (by omega)
          have hr := hrec k (by omega) (by omega)
          intro h0
          rw [h0, mul_zero] at hr
          have hdSubNe : ((d - k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact mul_ne_zero (mul_ne_zero hdSubNe hz) hkNe hr.symm
    -- At `n = mNat - 1` (`1 ≤ n < d`), the LHS of `hrec` vanishes while the RHS is nonzero!
    have hnLastNe : hTilde.coeff (mNat - 1) ≠ 0 := hcoeffNe (mNat - 1) (by omega) le_rfl
    have hrLast := hrec (mNat - 1) (by omega) (by omega)
    have hEqM : mNat - 1 + 1 = mNat := by omega
    rw [hEqM, sub_self, zero_mul] at hrLast
    have hdLastNe : ((d - (mNat - 1) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (mul_ne_zero hdLastNe hz) hnLastNe hrLast.symm

end SingleLinearFactorWronskianPoleObstruction

/-! ### 2. Algebraic-to-Arithmetic Multi-Root Wronskian Bridge -/

section MultiRootWronskianArithmeticBridge

/-- Arithmetic multi-root Wronskian residue partition certificate extracted from
`IsReducedWronskianPair` over any characteristic-zero field `K`. -/
structure ValidMultiRootPartition
    (ρ σ rPrime sPrime : ℤ) (d : ℕ) (kap : Fin d → ℕ) : Prop where
  d_pos : 1 ≤ d
  sum_pos : 0 < ρ + σ
  diff_pos : sPrime < rPrime
  residue_sum :
    (∑ j : Fin d, ((ρ * rPrime + σ * sPrime) - (ρ + σ) * (kap j : ℤ))) = -(rPrime - sPrime)
  residue_ne_zero :
    ∀ j : Fin d, (ρ + σ) * (kap j : ℤ) ≠ ρ * rPrime + σ * sPrime
  two_root_no_minus_one :
    d = 2 → ∀ j : Fin d,
      (ρ * rPrime + σ * sPrime) - (ρ + σ) * (kap j : ℤ) ≠ -(rPrime - sPrime)
  three_root_no_double_minus_one :
    d = 3 → ∀ i j : Fin d, i ≠ j →
      ¬ (((ρ * rPrime + σ * sPrime) - (ρ + σ) * (kap i : ℤ) = -(rPrime - sPrime)) ∧
         ((ρ * rPrime + σ * sPrime) - (ρ + σ) * (kap j : ℤ) = -(rPrime - sPrime)))

/-- **Soundness Bridge (`validMultiRootPartition_of_reducedWronskianPair`)**:
every split `IsReducedWronskianPair` in characteristic zero with `1 ≤ d` unconditionally induces
a `ValidMultiRootPartition`. -/
theorem validMultiRootPartition_of_reducedWronskianPair {K : Type*} [Field K] [CharZero K]
    {ρ σ rPrime sPrime : ℤ} {d : ℕ} (hd : 1 ≤ d)
    {z : Fin d → K} {kap : Fin d → ℕ} {cLead : K}
    (hz : ∀ j : Fin d, z j ≠ 0) (hcLead : cLead ≠ 0)
    (hW : IsReducedWronskianPair ρ σ rPrime sPrime
      (Polynomial.C cLead * ∏ j : Fin d, linearRootFactor (z j) ^ kap j)
      (∏ j : Fin d, linearRootFactor (z j))) :
    ValidMultiRootPartition ρ σ rPrime sPrime d kap := by
  have ⟨_, hroot⟩ := multiRoot_wronskian_residue_at_root hz hcLead hW
  have hnegNe : -((rPrime - sPrime : ℤ) : K) ≠ 0 := by
    have hdiff : rPrime - sPrime ≠ 0 := by have := hW.diff_pos; omega
    exact neg_ne_zero.mpr (Int.cast_ne_zero.mpr hdiff)
  refine
    { d_pos := hd
      sum_pos := hW.sum_pos
      diff_pos := hW.diff_pos
      residue_sum := multiRoot_wronskian_residue_sum hd hz hcLead hW
      residue_ne_zero := fun j => (hroot j).1
      two_root_no_minus_one := ?_
      three_root_no_double_minus_one := ?_ }
  · intro hdTwo j hresEq
    subst hdTwo
    have hprod := (hroot j).2.1
    rw [hresEq, Int.cast_neg] at hprod
    have hprodOne : (∏ m ∈ Finset.univ.erase j, (1 - z m / z j)) = 1 :=
      mul_left_cancel₀ hnegNe (by rw [hprod, mul_one])
    exact twoRoot_minus_one_impossible hz hprodOne
  · intro hdThree i j hij ⟨hresI, hresJ⟩
    subst hdThree
    have hprodI := (hroot i).2.1
    have hprodJ := (hroot j).2.1
    rw [hresI, Int.cast_neg] at hprodI
    rw [hresJ, Int.cast_neg] at hprodJ
    have hOneI : (∏ m ∈ Finset.univ.erase i, (1 - z m / z i)) = 1 :=
      mul_left_cancel₀ hnegNe (by rw [hprodI, mul_one])
    have hOneJ : (∏ m ∈ Finset.univ.erase j, (1 - z m / z j)) = 1 :=
      mul_left_cancel₀ hnegNe (by rw [hprodJ, mul_one])
    exact threeRoot_double_minus_one_impossible hz hij hOneI hOneJ

/-- Every `ValidMultiRootPartition` has at least one root `j : Fin d` with strictly negative
residue numerator (`ρ * rPrime + σ * sPrime < (ρ + σ) * kap j`, so `cNum ≥ 1`). -/
theorem multiRootPartition_exists_neg_residue
    {ρ σ rPrime sPrime : ℤ} {d : ℕ} {kap : Fin d → ℕ}
    (hP : ValidMultiRootPartition ρ σ rPrime sPrime d kap) :
    ∃ j : Fin d, ρ * rPrime + σ * sPrime < (ρ + σ) * (kap j : ℤ) := by
  by_contra hno
  push Not at hno
  have hnonneg :
      0 ≤ ∑ j : Fin d, ((ρ * rPrime + σ * sPrime) - (ρ + σ) * (kap j : ℤ)) :=
    Finset.sum_nonneg fun j _ => by have := hno j; linarith
  rw [hP.residue_sum] at hnonneg
  have := hP.diff_pos
  linarith

/-- **Root-Count Equals GCD Identity (`multiRootPartition_degree_eq_gcd`)**:
at any crossing corner `(u, v)` with collinear `F`-endpoint `(fFirst, fSecond)`
(`fFirst * v = fSecond * u`, `u < v`), direction `(ρ, σ)` defined by
`ρ * dStep = fSecond - 1` and `σ * dStep = -(fFirst - 1)`, homogeneous face equality
`ρ * u + σ * v = ρ * rPrime + σ * sPrime`, and total degree `ρ * (∑ j, kap j) = v - sPrime`
(`0 < ρ`), any `ValidMultiRootPartition ρ σ rPrime sPrime d kap` automatically satisfies
`d = dStep`. -/
theorem multiRootPartition_degree_eq_gcd
    {u v fFirst fSecond rPrime sPrime dStep d : ℕ}
    {ρ σ : ℤ} {kap : Fin d → ℕ}
    (huv : u < v) (hρPos : 0 < ρ)
    (hcoll : fFirst * v = fSecond * u)
    (hρDef : ρ * (dStep : ℤ) = (fSecond : ℤ) - 1)
    (hσDef : σ * (dStep : ℤ) = -((fFirst : ℤ) - 1))
    (hline : ρ * (u : ℤ) + σ * (v : ℤ) = ρ * (rPrime : ℤ) + σ * (sPrime : ℤ))
    (hgam : ρ * ((∑ j : Fin d, kap j : ℕ) : ℤ) = (v : ℤ) - (sPrime : ℤ))
    (hP : ValidMultiRootPartition ρ σ (rPrime : ℤ) (sPrime : ℤ) d kap) :
    d = dStep := by
  have hsumExpand :
      (∑ j : Fin d,
          ((ρ * (rPrime : ℤ) + σ * (sPrime : ℤ)) - (ρ + σ) * (kap j : ℤ))) =
        (d : ℤ) * (ρ * (rPrime : ℤ) + σ * (sPrime : ℤ)) -
          (ρ + σ) * ((∑ j : Fin d, kap j : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sum]
  have hres := hP.residue_sum
  rw [hsumExpand, ← hline] at hres
  have hcollZ : (fFirst : ℤ) * (v : ℤ) = (fSecond : ℤ) * (u : ℤ) := by exact_mod_cast hcoll
  have hstep1 : (d : ℤ) * (ρ * (u : ℤ) + σ * (v : ℤ)) = (v : ℤ) - (u : ℤ) := by
    apply mul_left_cancel₀ (show ρ ≠ 0 by omega)
    linear_combination ρ * hres + (ρ + σ) * hgam + hline
  have hstep2 : (dStep : ℤ) * (ρ * (u : ℤ) + σ * (v : ℤ)) = (v : ℤ) - (u : ℤ) := by
    linear_combination (u : ℤ) * hρDef + (v : ℤ) * hσDef - hcollZ
  have hvuNe : (v : ℤ) - (u : ℤ) ≠ 0 := by omega
  have hdEqZ : (d : ℤ) = (dStep : ℤ) := by
    apply mul_right_cancel₀ hvuNe
    linear_combination (dStep : ℤ) * hstep1 - (d : ℤ) * hstep2
  exact_mod_cast hdEqZ

end MultiRootWronskianArithmeticBridge

/-! ### 3. Unbounded-to-Finite Vanishing-Commutator Bound & Exact Diophantine Ray Classification -/

section UnboundedFinitenessAndDiophantineRayReductions

/-- **Unconditional A Priori Upper Bound on Vanishing-Commutator Continuations
(`vanishing_continuation_fSecond_le_bound`)**:
at any fractional corner `(uNum / l, vNext)` (`1 ≤ l`, `1 ≤ vNext`, `uNum < l * vNext`, defect
`cNum = l * vNext - uNum ≥ 1`), any vanishing-commutator continuation direction `(ρPrime, -σNegPrime)`
(`1 ≤ ρPrime`, `1 ≤ σNegPrime`, `Int.gcd ρPrime σNegPrime = 1`) with positive valuation
`1 ≤ ρPrime * uNum - l * σNegPrime * vNext`, non-monomial lower face point `(rOnePrime / l, sOnePrime)`
(`0 ≤ sOnePrime < vNext`, `ρPrime * (uNum - rOnePrime) = l * σNegPrime * (vNext - sOnePrime)`),
and collinear `F'`-endpoint `(fFirstPrime / l, fSecondPrime)` (`1 ≤ fSecondPrime`,
`fFirstPrime * vNext = fSecondPrime * uNum`,
`ρPrime * (fFirstPrime - l) = l * σNegPrime * (fSecondPrime - 1)`) satisfies both
`ρPrime ≤ l * vNext` and `fSecondPrime ≤ 1 + l * vNext * (l * vNext - uNum)`. -/
theorem vanishing_continuation_fSecond_le_bound
    {l vNext uNum ρPrime σNegPrime fFirstPrime fSecondPrime rOnePrime sOnePrime : ℤ}
    (hl : 1 ≤ l) (_hv : 1 ≤ vNext) (huLt : uNum < l * vNext)
    (hρ : 1 ≤ ρPrime) (hcop : Int.gcd ρPrime σNegPrime = 1)
    (hcoll : fFirstPrime * vNext = fSecondPrime * uNum) (hfTwo : 1 ≤ fSecondPrime)
    (hlineF : ρPrime * (fFirstPrime - l) = l * σNegPrime * (fSecondPrime - 1))
    (hsRange : 0 ≤ sOnePrime ∧ sOnePrime < vNext)
    (hlineR : ρPrime * (uNum - rOnePrime) = l * σNegPrime * (vNext - sOnePrime))
    (hvalPos : 1 ≤ ρPrime * uNum - l * σNegPrime * vNext) :
    ρPrime ≤ l * vNext ∧ fSecondPrime ≤ 1 + l * vNext * (l * vNext - uNum) := by
  have hbez := Int.gcd_eq_gcd_ab ρPrime σNegPrime
  rw [hcop, Nat.cast_one] at hbez
  let qBez : ℤ :=
    Int.gcdA ρPrime σNegPrime * l * (vNext - sOnePrime) +
      Int.gcdB ρPrime σNegPrime * (uNum - rOnePrime)
  have hdivEq : l * (vNext - sOnePrime) = ρPrime * qBez := by
    dsimp [qBez]
    linear_combination l * (vNext - sOnePrime) * hbez - Int.gcdB ρPrime σNegPrime * hlineR
  have hlDiffPos : 0 < l * (vNext - sOnePrime) := mul_pos (by omega) (by omega)
  have hqPos : 1 ≤ qBez := by nlinarith
  have hρLe : ρPrime ≤ l * vNext := by
    have h1 : ρPrime ≤ ρPrime * qBez := by nlinarith
    have h2 : l * (vNext - sOnePrime) ≤ l * vNext := by nlinarith
    linarith
  have hkeyId :
      (ρPrime * uNum - l * σNegPrime * vNext) * (fSecondPrime - 1) =
        ρPrime * (l * vNext - uNum) := by
    linear_combination -ρPrime * hcoll + vNext * hlineF
  have hfLe : fSecondPrime ≤ 1 + l * vNext * (l * vNext - uNum) := by
    have h1 : fSecondPrime - 1 ≤ (ρPrime * uNum - l * σNegPrime * vNext) * (fSecondPrime - 1) := by
      nlinarith
    have h2 : ρPrime * (l * vNext - uNum) ≤ l * vNext * (l * vNext - uNum) := by
      nlinarith
    linarith
  exact ⟨hρLe, hfLe⟩

/-- Exact classification of all `(m, n)` (`2 ≤ m`, `2 ≤ n`) solving the nonvanishing-commutator
Diophantine equation at `(vNext, cNum) = (3, 5)` (`C_0 = (4, 12), κ = (3, 0)` at `u + v = 16`):
`{m, n} = {3 * s + 1, 2 * s + 1}` with `1 ≤ s`. -/
theorem nonvanishing_ray_three_five {m n kNat : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hkPos : 1 ≤ kNat) (hkLt : kNat * 3 < 5)
    (hdioph : kNat * ((m + n) * 3 - 1) = m * 5 ∨ kNat * ((m + n) * 3 - 1) = n * 5) :
    ∃ s : ℕ, 1 ≤ s ∧
      ((m = 3 * s + 1 ∧ n = 2 * s + 1) ∨ (m = 2 * s + 1 ∧ n = 3 * s + 1)) := by
  have hkOne : kNat = 1 := by omega
  subst hkOne
  rcases hdioph with hL | hR
  · refine ⟨m / 3, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · refine ⟨n / 3, by omega, Or.inr ⟨by omega, by omega⟩⟩

/-- Exact classification of all `(m, n)` (`2 ≤ m`, `2 ≤ n`) solving the nonvanishing-commutator
Diophantine equation at `(vNext, cNum) = (5, 7)` (`C_0 = (6, 15), κ = (5, 0, 0)` at `u + v = 21`):
`{m, n} = {5 * s + 2, 2 * s + 1}` with `1 ≤ s`. -/
theorem nonvanishing_ray_five_seven {m n kNat : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hkPos : 1 ≤ kNat) (hkLt : kNat * 5 < 7)
    (hdioph : kNat * ((m + n) * 5 - 1) = m * 7 ∨ kNat * ((m + n) * 5 - 1) = n * 7) :
    ∃ s : ℕ, 1 ≤ s ∧
      ((m = 5 * s + 2 ∧ n = 2 * s + 1) ∨ (m = 2 * s + 1 ∧ n = 5 * s + 2)) := by
  have hkOne : kNat = 1 := by omega
  subst hkOne
  rcases hdioph with hL | hR
  · refine ⟨m / 5, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · refine ⟨n / 5, by omega, Or.inr ⟨by omega, by omega⟩⟩

/-- Exact classification of all `(m, n)` (`2 ≤ m`, `2 ≤ n`) solving the nonvanishing-commutator
Diophantine equation at `(vNext, cNum) = (4, 5)` (`C_0 = (6, 15), κ = (4, 1, 0)` at `u + v = 21`):
`{m, n} = {4 * s + 3, s + 1}` with `1 ≤ s`. -/
theorem nonvanishing_ray_four_five {m n kNat : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hkPos : 1 ≤ kNat) (hkLt : kNat * 4 < 5)
    (hdioph : kNat * ((m + n) * 4 - 1) = m * 5 ∨ kNat * ((m + n) * 4 - 1) = n * 5) :
    ∃ s : ℕ, 1 ≤ s ∧
      ((m = 4 * s + 3 ∧ n = s + 1) ∨ (m = s + 1 ∧ n = 4 * s + 3)) := by
  have hkOne : kNat = 1 := by omega
  subst hkOne
  rcases hdioph with hL | hR
  · refine ⟨m / 4, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · refine ⟨n / 4, by omega, Or.inr ⟨by omega, by omega⟩⟩

/-- General modular impossibility criterion for the nonvanishing-commutator Diophantine equation:
if `vNext < cNum`, `1 ≤ kNat`, `kNat * vNext < cNum`, and
`1 < Nat.gcd vNext ((cNum - kNat * vNext) / Nat.gcd (cNum - kNat * vNext) kNat)`, then NO
`(m, n)` (`2 ≤ m`, `2 ≤ n`) can solve `kNat * ((m + n) * vNext - 1) = m * cNum` or `n * cNum`. -/
theorem nonvanishing_diophantine_impossible_of_gcd_gt_one
    {m n vNext cNum kNat : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : 1 ≤ vNext)
    (hkPos : 1 ≤ kNat) (hkLt : kNat * vNext < cNum)
    (hgcd :
      1 < Nat.gcd vNext ((cNum - kNat * vNext) / Nat.gcd (cNum - kNat * vNext) kNat))
    (hdioph :
      kNat * ((m + n) * vNext - 1) = m * cNum ∨
        kNat * ((m + n) * vNext - 1) = n * cNum) :
    False := by
  let aDiff : ℕ := cNum - kNat * vNext
  let gZero : ℕ := Nat.gcd aDiff kNat
  let aOne : ℕ := aDiff / gZero
  let kOne : ℕ := kNat / gZero
  have haDiffPos : 1 ≤ aDiff := by dsimp [aDiff]; omega
  have hgZeroPos : 1 ≤ gZero := Nat.pos_of_ne_zero (by
    dsimp [gZero]; intro h0; exact absurd (Nat.gcd_eq_zero_iff.mp h0).2 (by omega))
  have haSplit : aDiff = aOne * gZero := (Nat.div_mul_cancel (Nat.gcd_dvd_left aDiff kNat)).symm
  have hkSplit : kNat = kOne * gZero := (Nat.div_mul_cancel (Nat.gcd_dvd_right aDiff kNat)).symm
  have hcopAK : Nat.Coprime aOne kOne :=
    Nat.coprime_div_gcd_div_gcd hgZeroPos
  have hcore : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → kNat * ((a + b) * vNext - 1) = a * cNum → False := by
    intro a b ha hb heq
    have hposmn : 1 ≤ (a + b) * vNext := Nat.mul_pos (by omega) hv
    have hlin : a * aDiff = kNat * (b * vNext - 1) := by
      have hcEq : cNum = aDiff + kNat * vNext := by dsimp [aDiff]; omega
      have hbPos : 1 ≤ b * vNext := Nat.mul_pos (by omega) hv
      have h1 : kNat * ((a + b) * vNext - 1) + kNat = kNat * (a * vNext) + kNat * (b * vNext) := by
        calc
          kNat * ((a + b) * vNext - 1) + kNat
            = kNat * (((a + b) * vNext - 1) + 1) := by ring
          _ = kNat * ((a + b) * vNext) := by rw [Nat.sub_add_cancel hposmn]
          _ = kNat * (a * vNext) + kNat * (b * vNext) := by ring
      have h2 : a * cNum + kNat = a * aDiff + kNat * (a * vNext) + kNat := by
        rw [hcEq]; ring
      have h3 : kNat * (b * vNext - 1) + kNat = kNat * (b * vNext) := by
        calc
          kNat * (b * vNext - 1) + kNat = kNat * ((b * vNext - 1) + 1) := by ring
          _ = kNat * (b * vNext) := by rw [Nat.sub_add_cancel hbPos]
      omega
    have hlinCanc : a * aOne = kOne * (b * vNext - 1) := by
      apply Nat.eq_of_mul_eq_mul_right hgZeroPos
      calc
        (a * aOne) * gZero = a * (aOne * gZero) := by ring
        _ = a * aDiff := by rw [← haSplit]
        _ = kNat * (b * vNext - 1) := hlin
        _ = (kOne * (b * vNext - 1)) * gZero := by rw [hkSplit]; ring
    have hdvdA1 : aOne ∣ kOne * (b * vNext - 1) := ⟨a, by rw [← hlinCanc, mul_comm]⟩
    have hdvdBV : aOne ∣ (b * vNext - 1) := hcopAK.dvd_of_dvd_mul_left hdvdA1
    let pDiv : ℕ := Nat.gcd vNext aOne
    have hpGt : 1 < pDiv := hgcd
    have hpDvdV : pDiv ∣ b * vNext := dvd_mul_of_dvd_right (Nat.gcd_dvd_left vNext aOne) b
    have hpDvdSub : pDiv ∣ (b * vNext - 1) := dvd_trans (Nat.gcd_dvd_right vNext aOne) hdvdBV
    have hbPos : 1 ≤ b * vNext := Nat.mul_pos (by omega) hv
    have hpDvdOne : pDiv ∣ 1 := by
      have hsub := Nat.dvd_sub hpDvdV hpDvdSub
      have hEq : b * vNext - (b * vNext - 1) = 1 := by omega
      rwa [hEq] at hsub
    have hpLeOne : pDiv ≤ 1 := Nat.le_of_dvd Nat.one_pos hpDvdOne
    omega
  rcases hdioph with hL | hR
  · exact hcore m n hm hn hL
  · rw [add_comm m n] at hR
    exact hcore n m hn hm hR

end UnboundedFinitenessAndDiophantineRayReductions

/-! ### 4. Unbounded Fractional Descent Tree, Soundness Reflection, and GCD Degree Bounds -/

section CrossingCornerDescentTreeAndDegreeBounds

/-- Convert `Fin d → ℕ` into an explicit `List ℕ` of length `d`. -/
def finVecToList : ∀ (d : ℕ), (Fin d → ℕ) → List ℕ
  | 0, _ => []
  | d + 1, f => f 0 :: finVecToList d (fun i => f i.succ)

/-- Maximum entry of a `List ℕ` (`0` on `[]`). -/
def listMaxNat : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMaxNat xs)

/-- Maximum multiplicity `max_{j : Fin d} kap j` of a root-multiplicity vector. -/
def maxRootMult (d : ℕ) (kap : Fin d → ℕ) : ℕ :=
  listMaxNat (finVecToList d kap)

theorem le_maxRootMult : ∀ (d : ℕ) (kap : Fin d → ℕ) (j : Fin d), kap j ≤ maxRootMult d kap
  | 0, _, j => Fin.elim0 j
  | d + 1, kap, j => by
    unfold maxRootMult finVecToList listMaxNat
    refine Fin.cases ?_ ?_ j
    · exact Nat.le_max_left _ _
    · intro i
      exact le_trans (le_maxRootMult d (fun t => kap t.succ) i) (Nat.le_max_right _ _)

theorem exists_eq_maxRootMult :
    ∀ {d : ℕ}, 1 ≤ d → ∀ (kap : Fin d → ℕ), ∃ j : Fin d, kap j = maxRootMult d kap
  | 0, hd, _ => absurd hd (by omega)
  | 1, _, kap => by
    refine ⟨0, ?_⟩
    unfold maxRootMult finVecToList listMaxNat
    exact (Nat.max_eq_left (Nat.zero_le (kap 0))).symm
  | d + 2, _, kap => by
    unfold maxRootMult finVecToList listMaxNat
    obtain ⟨iMax, hiMax⟩ := exists_eq_maxRootMult (d := d + 1) (by omega) (fun i => kap i.succ)
    unfold maxRootMult at hiMax
    by_cases hge : listMaxNat (finVecToList (d + 1) (fun i => kap i.succ)) ≤ kap 0
    · refine ⟨0, ?_⟩
      exact (Nat.max_eq_left hge).symm
    · refine ⟨iMax.succ, ?_⟩
      rw [hiMax]
      exact (Nat.max_eq_right (le_of_not_ge hge)).symm

/-- General reduced Wronskian arithmetic partition law valid at both integer and fractional
Newton-polygon faces (incorporating `wronskian_singleLinearFactor_int_pole_impossible`). -/
structure ValidGeneralWronskianPartition
    (wR wF negLhs : ℤ) (d : ℕ) (kap : Fin d → ℕ) : Prop where
  d_pos : 1 ≤ d
  wR_pos : 0 < wR
  wF_pos : 0 < wF
  negLhs_ne_zero : negLhs ≠ 0
  residue_sum :
    (∑ j : Fin d, (wR - wF * (kap j : ℤ))) = -negLhs
  residue_ne_zero :
    ∀ j : Fin d, wF * (kap j : ℤ) ≠ wR
  two_root_no_minus_one :
    d = 2 → ∀ j : Fin d, wR - wF * (kap j : ℤ) ≠ -negLhs
  three_root_no_double_minus_one :
    d = 3 → ∀ i j : Fin d, i ≠ j →
      ¬ (wR - wF * (kap i : ℤ) = -negLhs ∧ wR - wF * (kap j : ℤ) = -negLhs)
  single_root_no_int_pole :
    (∃ jZero : Fin d, 1 ≤ kap jZero ∧ ∀ j : Fin d, j ≠ jZero → kap j = 0) →
      ∀ mNat : ℕ, 1 ≤ mNat → mNat < d → -negLhs ≠ wR * (mNat : ℤ)

/-- Every first-step `ValidMultiRootPartition` with `0 < ρ * rPrime + σ * sPrime` satisfies
`ValidGeneralWronskianPartition` (since `sPrime < rPrime` makes `-negLhs < 0 < wR * mNat`). -/
theorem ValidMultiRootPartition.toGeneral
    {ρ σ rPrime sPrime : ℤ} {d : ℕ} {kap : Fin d → ℕ}
    (hP : ValidMultiRootPartition ρ σ rPrime sPrime d kap)
    (hwR : 0 < ρ * rPrime + σ * sPrime) :
    ValidGeneralWronskianPartition
      (ρ * rPrime + σ * sPrime) (ρ + σ) (rPrime - sPrime) d kap where
  d_pos := hP.d_pos
  wR_pos := hwR
  wF_pos := hP.sum_pos
  negLhs_ne_zero := by have := hP.diff_pos; omega
  residue_sum := hP.residue_sum
  residue_ne_zero := hP.residue_ne_zero
  two_root_no_minus_one := hP.two_root_no_minus_one
  three_root_no_double_minus_one := hP.three_root_no_double_minus_one
  single_root_no_int_pole := by
    intro _ mNat hmPos _
    have hpos : 0 < (ρ * rPrime + σ * sPrime) * (mNat : ℤ) := mul_pos hwR (by omega)
    have := hP.diff_pos
    omega

/-- Non-recursive arithmetic and Wronskian certificate for a single vanishing-commutator
continuation step at fractional corner `(uNum / l, vNext)` in `FractionalWeyl l K` after
direction `(ρPrev, -σNegPrev)`. -/
structure VanishingStepData
    (l ρPrev σNegPrev uNum vNext
      fFirstPrime fSecondPrime jStart ρPrime σNegPrime dPrime sOnePrime gammaOne : ℕ)
    (rOnePrime : ℤ) (kapOne : Fin dPrime → ℕ) : Prop where
  l_pos : 1 ≤ l
  vNext_pos : 1 ≤ vNext
  uNum_lt : uNum < l * vNext
  not_unit_defect : ¬ (l * vNext - uNum = 1 ∧ 2 ≤ vNext)
  fSecond_pos : 1 ≤ fSecondPrime
  collinear : fFirstPrime * vNext = fSecondPrime * uNum
  jStart_le_one : jStart ≤ 1
  jStart_lt_fSecond : jStart < fSecondPrime
  l_lt_fFirst : l < fFirstPrime
  one_lt_fSecond : 1 < fSecondPrime
  rho_pos : 1 ≤ ρPrime
  sneg_pos : 1 ≤ σNegPrime
  sneg_lt_rho : σNegPrime < ρPrime
  coprime_rho_sneg : Nat.Coprime ρPrime σNegPrime
  line_f :
    (ρPrime : ℤ) * ((fFirstPrime : ℤ) - (l : ℤ)) =
      (l : ℤ) * (σNegPrime : ℤ) * ((fSecondPrime : ℤ) - 1)
  jStart_zero_dvd : jStart = 0 → ρPrime ∣ l
  dir_strict : ρPrev * σNegPrime > ρPrime * σNegPrev
  val_pos : 1 ≤ (ρPrime : ℤ) * (uNum : ℤ) - (l : ℤ) * (σNegPrime : ℤ) * (vNext : ℤ)
  sOne_lt_vNext : sOnePrime < vNext
  fSecond_sub : (fSecondPrime - jStart) = dPrime * (ρPrime / Nat.gcd ρPrime l)
  vNext_sub : (vNext - sOnePrime) = gammaOne * (ρPrime / Nat.gcd ρPrime l)
  rOne_eq :
    rOnePrime = (uNum : ℤ) - (gammaOne : ℤ) * ((l / Nat.gcd ρPrime l : ℕ) : ℤ) * (σNegPrime : ℤ)
  jStart_zero_sOne_ne : jStart = 0 → sOnePrime ≠ 0
  kap_sum : (∑ j : Fin dPrime, kapOne j) = gammaOne
  wronskian :
    ValidGeneralWronskianPartition
      ((ρPrime : ℤ) * (uNum : ℤ) - (l : ℤ) * (σNegPrime : ℤ) * (vNext : ℤ))
      ((l : ℤ) * ((ρPrime : ℤ) - (σNegPrime : ℤ)))
      (rOnePrime - (l : ℤ) * (sOnePrime : ℤ))
      dPrime kapOne

/-- Unbounded-depth inductive fractional corner admissibility relation
`FractionalCornerAdmissible m n l ρPrev σNegPrev uNum vNext` for coprime multiplicity pair `(m, n)`
at fractional corner `(uNum / l, vNext)` in `FractionalWeyl l K` after direction `(ρPrev, -σNegPrev)`:
- `nonvanishing` records the quantum nonvanishing-bracket Diophantine criterion
  (`quantum_nonvanishing_bracket_diophantine_obstruction`) together with GGV Proposition 5.4's
  unit-defect exclusion `¬ (cNum = 1 ∧ 2 ≤ vNext)`;
- `vanishing_stay` and `vanishing_extend` record a vanishing-commutator continuation
  (`fractional_homogeneous_joseph_lemma` + `fracCommSymbol_self_startY_le_one` forcing `jStart ≤ 1`,
  direction monotonicity, `ValidGeneralWronskianPartition`, and recursive
  `FractionalCornerAdmissible` in `FractionalWeyl l K` or `FractionalWeyl (lcm l ρPrime) K`). -/
inductive FractionalCornerAdmissible (m n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | nonvanishing {l ρPrev σNegPrev uNum vNext kNat : ℕ} :
      1 ≤ l →
      1 ≤ vNext →
      uNum < l * vNext →
      ¬ (l * vNext - uNum = 1 ∧ 2 ≤ vNext) →
      vNext < l * vNext - uNum →
      1 ≤ kNat →
      kNat * vNext < l * vNext - uNum →
      (kNat * ((m + n) * vNext - 1) = m * (l * vNext - uNum) ∨
       kNat * ((m + n) * vNext - 1) = n * (l * vNext - uNum)) →
      FractionalCornerAdmissible m n l ρPrev σNegPrev uNum vNext
  | vanishing_stay
      {l ρPrev σNegPrev uNum vNext : ℕ}
      {fFirstPrime fSecondPrime jStart ρPrime σNegPrime dPrime sOnePrime gammaOne rNat : ℕ}
      {rOnePrime : ℤ} {kapOne : Fin dPrime → ℕ} :
      VanishingStepData l ρPrev σNegPrev uNum vNext
        fFirstPrime fSecondPrime jStart ρPrime σNegPrime dPrime sOnePrime gammaOne
        rOnePrime kapOne →
      maxRootMult dPrime kapOne ≤ sOnePrime →
      (rNat : ℤ) = rOnePrime →
      FractionalCornerAdmissible m n l ρPrime σNegPrime rNat sOnePrime →
      FractionalCornerAdmissible m n l ρPrev σNegPrev uNum vNext
  | vanishing_extend
      {l ρPrev σNegPrev uNum vNext : ℕ}
      {fFirstPrime fSecondPrime jStart ρPrime σNegPrime dPrime sOnePrime gammaOne uNext : ℕ}
      {rOnePrime : ℤ} {kapOne : Fin dPrime → ℕ} :
      VanishingStepData l ρPrev σNegPrev uNum vNext
        fFirstPrime fSecondPrime jStart ρPrime σNegPrime dPrime sOnePrime gammaOne
        rOnePrime kapOne →
      sOnePrime < maxRootMult dPrime kapOne →
      (uNext : ℤ) =
        rOnePrime * ((Nat.lcm l ρPrime / l : ℕ) : ℤ) +
          ((maxRootMult dPrime kapOne - sOnePrime : ℕ) : ℤ) * (σNegPrime : ℤ) *
            ((Nat.lcm l ρPrime / ρPrime : ℕ) : ℤ) →
      FractionalCornerAdmissible m n (Nat.lcm l ρPrime) ρPrime σNegPrime
        uNext (maxRootMult dPrime kapOne) →
      FractionalCornerAdmissible m n l ρPrev σNegPrev uNum vNext

/-- Full crossing-corner configuration `AdmissibleCrossingConfiguration m n u v` for a minimal
counterexample pair `(P, Q)` of total-degree ratio `m : n` (`2 ≤ m`, `2 ≤ n`, `Nat.Coprime m n`)
at normalized crossing corner `C_0 = (u, v)` (`3 ≤ u < v`, `1 < Nat.gcd u v`, `u + v ≤ B`),
satisfying GGV Proposition 7.3, our multi-root Wronskian partition law, and unbounded fractional
continuation. -/
structure AdmissibleCrossingConfiguration (m n u v : ℕ) : Type where
  m_ge_two : 2 ≤ m
  n_ge_two : 2 ≤ n
  mn_coprime : Nat.Coprime m n
  u_ge_three : 3 ≤ u
  u_lt_v : u < v
  uv_not_coprime : 1 < Nat.gcd u v
  fFirst : ℕ
  fSecond : ℕ
  fFirst_ge_two : 2 ≤ fFirst
  fFirst_lt_u : fFirst < u
  collinear : fFirst * v = fSecond * u
  rPrime : ℕ
  sPrime : ℕ
  sPrime_lt_rPrime : sPrime < rPrime
  rPrime_lt_u : rPrime < u
  d : ℕ
  d_eq_gcd : d = Nat.gcd (fFirst - 1) (fSecond - 1)
  gamma : ℕ
  gamma_mul_rho : gamma * ((fSecond - 1) / d) = v - sPrime
  u_sub_rPrime : u - rPrime = gamma * ((fFirst - 1) / d)
  kap : Fin d → ℕ
  kap_sum : (∑ j : Fin d, kap j) = gamma
  wronskian_partition :
    ValidMultiRootPartition
      (((fSecond - 1) / d : ℕ) : ℤ)
      (-(((fFirst - 1) / d : ℕ) : ℤ))
      (rPrime : ℤ) (sPrime : ℤ) d kap
  fractional_continuation :
    let rho : ℕ := (fSecond - 1) / d
    let sneg : ℕ := (fFirst - 1) / d
    let vNext : ℕ := maxRootMult d kap
    let uNum : ℕ := rho * rPrime + sneg * (vNext - sPrime)
    FractionalCornerAdmissible m n rho rho sneg uNum vNext

private def genOrderedTuples : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | _ + 1, 0 => []
  | rem, d + 1 =>
    (List.range (rem + 1)).flatMap fun headVal =>
      (genOrderedTuples (rem - headVal) d).map (fun tailList => headVal :: tailList)

private theorem finVecToList_length :
    ∀ (d : ℕ) (f : Fin d → ℕ), (finVecToList d f).length = d
  | 0, _ => rfl
  | d + 1, f => by
    unfold finVecToList
    rw [List.length_cons, finVecToList_length d (fun i => f i.succ)]

private theorem finVecToList_mem_genOrderedTuples :
    ∀ (d : ℕ) (kap : Fin d → ℕ),
      finVecToList d kap ∈ genOrderedTuples (∑ j : Fin d, kap j) d
  | 0, _ => by
    rw [Fin.sum_univ_zero]
    simp [finVecToList, genOrderedTuples]
  | d + 1, kap => by
    rw [Fin.sum_univ_succ]
    simp only [finVecToList, genOrderedTuples]
    rw [List.mem_flatMap]
    refine ⟨kap 0, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_map]
    refine ⟨finVecToList d (fun i => kap i.succ), ?_, rfl⟩
    rw [Nat.add_sub_cancel_left]
    exact finVecToList_mem_genOrderedTuples d (fun i => kap i.succ)

private def countEqInt (target : ℤ) : List ℤ → ℕ
  | [] => 0
  | x :: xs => (if x = target then 1 else 0) + countEqInt target xs

private def countPosNat : List ℕ → ℕ
  | [] => 0
  | x :: xs => (if 1 ≤ x then 1 else 0) + countPosNat xs

private def validWronskianListBool
    (wR wF negLhs : ℤ) (d : ℕ) (kapList : List ℕ) : Bool :=
  let resList : List ℤ := kapList.map (fun (kj : ℕ) => wR - wF * (kj : ℤ))
  decide (kapList.length = d) &&
    resList.all (fun r => decide (r ≠ 0)) &&
    decide (resList.sum = -negLhs) &&
    (if d = 2 then resList.all (fun r => decide (r ≠ -negLhs)) else true) &&
    (if d = 3 then decide (countEqInt (-negLhs) resList < 2) else true) &&
    (if countPosNat kapList = 1 ∧ 0 < wR ∧ 0 < -negLhs ∧ (-negLhs) % wR = 0 then
      let mPole : ℤ := (-negLhs) / wR
      decide (¬ (1 ≤ mPole ∧ mPole < (d : ℤ)))
     else true)

private theorem finVecToList_resSum (wR wF : ℤ) :
    ∀ (d : ℕ) (kap : Fin d → ℕ),
      ((finVecToList d kap).map (fun (kj : ℕ) => wR - wF * (kj : ℤ))).sum =
        ∑ j : Fin d, (wR - wF * (kap j : ℤ))
  | 0, _ => by rw [Fin.sum_univ_zero]; rfl
  | d + 1, kap => by
    rw [Fin.sum_univ_succ]
    simp only [finVecToList, List.map_cons, List.sum_cons]
    rw [finVecToList_resSum wR wF d (fun i => kap i.succ)]

private theorem finVecToList_resAllNeZero (wR wF : ℤ) :
    ∀ (d : ℕ) (kap : Fin d → ℕ),
      (∀ j : Fin d, wF * (kap j : ℤ) ≠ wR) →
      ((finVecToList d kap).map (fun (kj : ℕ) => wR - wF * (kj : ℤ))).all
        (fun r => decide (r ≠ 0)) = true
  | 0, _, _ => rfl
  | d + 1, kap, hne => by
    simp only [finVecToList, List.map_cons, List.all_cons, Bool.and_eq_true]
    refine ⟨?_, finVecToList_resAllNeZero wR wF d (fun i => kap i.succ) (fun i => hne i.succ)⟩
    rw [decide_eq_true_eq]
    have hzero := hne 0
    omega

private theorem countPosNat_eq_zero :
    ∀ (d : ℕ) (kap : Fin d → ℕ),
      countPosNat (finVecToList d kap) = 0 → ∀ j : Fin d, kap j = 0
  | 0, _, _, j => Fin.elim0 j
  | d + 1, kap, hcnt, j => by
    simp only [finVecToList, countPosNat] at hcnt
    have hhead : kap 0 = 0 := by split_ifs at hcnt <;> omega
    have htail : countPosNat (finVecToList d (fun i => kap i.succ)) = 0 := by
      split_ifs at hcnt <;> omega
    refine Fin.cases hhead (fun i => countPosNat_eq_zero d (fun t => kap t.succ) htail i) j

private theorem countPosNat_eq_one :
    ∀ (d : ℕ) (kap : Fin d → ℕ),
      countPosNat (finVecToList d kap) = 1 →
      ∃ jZero : Fin d, 1 ≤ kap jZero ∧ ∀ j : Fin d, j ≠ jZero → kap j = 0
  | 0, _, hcnt => by simp only [finVecToList, countPosNat] at hcnt; omega
  | d + 1, kap, hcnt => by
    simp only [finVecToList, countPosNat] at hcnt
    by_cases hpos : 1 ≤ kap 0
    · rw [ite_eq_left hpos] at hcnt
      have htail : countPosNat (finVecToList d (fun i => kap i.succ)) = 0 := by omega
      refine ⟨0, hpos, fun j hj => ?_⟩
      refine Fin.cases (fun h => absurd rfl h)
        (fun i _ => countPosNat_eq_zero d (fun t => kap t.succ) htail i) j hj
    · rw [ite_eq_right hpos] at hcnt
      have hzero : kap 0 = 0 := by omega
      have htail : countPosNat (finVecToList d (fun i => kap i.succ)) = 1 := by omega
      obtain ⟨iZero, hiPos, hiRest⟩ := countPosNat_eq_one d (fun t => kap t.succ) htail
      refine ⟨iZero.succ, hiPos, fun j hj => ?_⟩
      refine Fin.cases (fun _ => hzero)
        (fun i hne => hiRest i (fun heq => hne (by rw [heq]))) j hj

private theorem finVecToList_allPos :
    ∀ (d : ℕ) (kap : Fin d → ℕ),
      (∀ j : Fin d, 1 ≤ kap j) →
      (finVecToList d kap).all (fun x => decide (1 ≤ x)) = true
  | 0, _, _ => rfl
  | d + 1, kap, hpos => by
    simp only [finVecToList, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hpos 0, finVecToList_allPos d (fun i => kap i.succ) (fun i => hpos i.succ)⟩

private theorem validWronskianListBool_of_validGeneral
    {wR wF negLhs : ℤ} {d : ℕ} {kap : Fin d → ℕ}
    (hW : ValidGeneralWronskianPartition wR wF negLhs d kap) :
    validWronskianListBool wR wF negLhs d (finVecToList d kap) = true := by
  unfold validWronskianListBool
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [decide_eq_true_eq, finVecToList_length]
  · exact finVecToList_resAllNeZero wR wF d kap hW.residue_ne_zero
  · rw [decide_eq_true_eq, finVecToList_resSum, hW.residue_sum]
  · split_ifs with hdTwo
    · subst hdTwo
      have hne := hW.two_root_no_minus_one rfl
      have h0 := hne 0
      have h1 := hne 1
      change ((([kap 0, kap 1] : List ℕ).map (fun (kj : ℕ) => wR - wF * (kj : ℤ))).all
        (fun r => decide (r ≠ -negLhs))) = true
      simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h0, h1⟩
    · rfl
  · split_ifs with hdThree
    · subst hdThree
      have hno := hW.three_root_no_double_minus_one rfl
      have h01 := hno 0 1 (by decide)
      have h02 := hno 0 2 (by decide)
      have h12 := hno 1 2 (by decide)
      change decide (countEqInt (-negLhs)
        (([kap 0, kap 1, kap 2] : List ℕ).map (fun (kj : ℕ) => wR - wF * (kj : ℤ))) < 2) = true
      rw [decide_eq_true_eq]
      dsimp only [List.map, countEqInt]
      split_ifs <;> omega
    · rfl
  · split_ifs with hcond
    · rw [decide_eq_true_eq]
      rcases hcond with ⟨hcnt, hwRPos, hnegPos, hmod⟩
      obtain ⟨jZero, hjPos, hjRest⟩ := countPosNat_eq_one d kap hcnt
      have hnoPole := hW.single_root_no_int_pole ⟨jZero, hjPos, hjRest⟩
      intro ⟨hmGe, hmLt⟩
      let mPole : ℤ := (-negLhs) / wR
      have hmDiv : wR * mPole = -negLhs := by
        have h := Int.mul_ediv_add_emod (-negLhs) wR
        rw [hmod, add_zero] at h
        exact h
      let mNat : ℕ := mPole.toNat
      have hmCast : (mNat : ℤ) = mPole := Int.toNat_of_nonneg (by dsimp [mPole]; omega)
      have hmNatPos : 1 ≤ mNat := by
        have : (1 : ℤ) ≤ (mNat : ℤ) := by rw [hmCast]; exact hmGe
        omega
      have hmNatLt : mNat < d := by
        have : (mNat : ℤ) < (d : ℤ) := by rw [hmCast]; exact hmLt
        omega
      exact hnoPole mNat hmNatPos hmNatLt (by rw [hmCast, hmDiv])
    · rfl

private def checkFractionalBool (allowNonvan : ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | fuel + 1, l, rhoPrev, snegPrev, uNum, vNext =>
    if ¬ (1 ≤ l ∧ 1 ≤ vNext ∧ uNum < l * vNext) then false
    else
      let cNum : ℕ := l * vNext - uNum
      if cNum = 1 ∧ 2 ≤ vNext then false
      else
        let nonvanOk : Bool :=
          decide (vNext < cNum) && allowNonvan vNext cNum
        let maxFSecond : ℕ := 1 + l * vNext * cNum
        let vanOk : Bool :=
          (List.range (maxFSecond + 1)).any fun fSecondPrime =>
            if ¬ (2 ≤ fSecondPrime ∧ (fSecondPrime * uNum) % vNext = 0) then false
            else
              let fFirstPrime : ℕ := (fSecondPrime * uNum) / vNext
              if ¬ (l < fFirstPrime) then false
              else
                let numRho : ℕ := l * (fSecondPrime - 1)
                let numSneg : ℕ := fFirstPrime - l
                let gg : ℕ := Nat.gcd numRho numSneg
                let rhoPrime : ℕ := numRho / gg
                let snegPrime : ℕ := numSneg / gg
                if ¬ (1 ≤ rhoPrime ∧ 1 ≤ snegPrime ∧ snegPrime < rhoPrime ∧
                    rhoPrev * snegPrime > rhoPrime * snegPrev) then false
                else
                  let valNext : ℤ :=
                    (rhoPrime : ℤ) * (uNum : ℤ) -
                      (l : ℤ) * (snegPrime : ℤ) * (vNext : ℤ)
                  if ¬ (1 ≤ valNext) then false
                  else
                    let gRl : ℕ := Nat.gcd rhoPrime l
                    let djStep : ℕ := rhoPrime / gRl
                    let diStep : ℕ := (l / gRl) * snegPrime
                    if ¬ (1 ≤ djStep) then false
                    else
                      let wF : ℤ := (l : ℤ) * ((rhoPrime : ℤ) - (snegPrime : ℤ))
                      ([0, 1] : List ℕ).any fun jStart =>
                        if ¬ (jStart < fSecondPrime ∧ (jStart ≠ 0 ∨ l % rhoPrime = 0) ∧
                            (fSecondPrime - jStart) % djStep = 0) then false
                        else
                          let dPrime : ℕ := (fSecondPrime - jStart) / djStep
                          if ¬ (1 ≤ dPrime) then false
                          else
                            (List.range vNext).any fun sOnePrime =>
                              if ¬ ((jStart ≠ 0 ∨ sOnePrime ≠ 0) ∧
                                  (vNext - sOnePrime) % djStep = 0) then false
                              else
                                let gammaOne : ℕ := (vNext - sOnePrime) / djStep
                                let rOnePrime : ℤ :=
                                  (uNum : ℤ) - (gammaOne : ℤ) * (diStep : ℤ)
                                let negLhs : ℤ := rOnePrime - (l : ℤ) * (sOnePrime : ℤ)
                                if negLhs = 0 then false
                                else
                                  (genOrderedTuples gammaOne dPrime).any fun kapList =>
                                    validWronskianListBool valNext wF negLhs dPrime kapList &&
                                      (let vChild : ℕ := listMaxNat kapList
                                       if vChild ≤ sOnePrime then
                                         if 0 ≤ rOnePrime then
                                           checkFractionalBool allowNonvan fuel l rhoPrime
                                             snegPrime rOnePrime.toNat sOnePrime
                                         else false
                                       else
                                         let lNext : ℕ := Nat.lcm l rhoPrime
                                         let uNextInt : ℤ :=
                                           rOnePrime * ((lNext / l : ℕ) : ℤ) +
                                             ((vChild - sOnePrime : ℕ) : ℤ) * (snegPrime : ℤ) *
                                               ((lNext / rhoPrime : ℕ) : ℤ)
                                         if 0 ≤ uNextInt then
                                           checkFractionalBool allowNonvan fuel lNext rhoPrime
                                             snegPrime uNextInt.toNat vChild
                                         else false)
        nonvanOk || vanOk

private theorem checkFractionalBool_vanishing_step
    {allowNonvan : ℕ → ℕ → Bool}
    {fuel l rhoPrev snegPrev uNum vNext
      fFirstPrime fSecondPrime jStart ρPrime σNegPrime dPrime sOnePrime gammaOne : ℕ}
    {rOnePrime : ℤ} {kapOne : Fin dPrime → ℕ}
    (hstep : VanishingStepData l rhoPrev snegPrev uNum vNext
      fFirstPrime fSecondPrime jStart ρPrime σNegPrime dPrime sOnePrime gammaOne
      rOnePrime kapOne)
    (hchildBool :
      (let vChild : ℕ := maxRootMult dPrime kapOne
       if vChild ≤ sOnePrime then
         if 0 ≤ rOnePrime then
           checkFractionalBool allowNonvan fuel l ρPrime σNegPrime rOnePrime.toNat sOnePrime
         else false
       else
         let lNext : ℕ := Nat.lcm l ρPrime
         let uNextInt : ℤ :=
           rOnePrime * ((lNext / l : ℕ) : ℤ) +
             ((vChild - sOnePrime : ℕ) : ℤ) * (σNegPrime : ℤ) *
               ((lNext / ρPrime : ℕ) : ℤ)
         if 0 ≤ uNextInt then
           checkFractionalBool allowNonvan fuel lNext ρPrime σNegPrime uNextInt.toNat vChild
         else false) = true) :
    checkFractionalBool allowNonvan (fuel + 1) l rhoPrev snegPrev uNum vNext = true := by
  rcases hstep with
    ⟨hl, hv, huLt, hnotUnit, hfTwo, hcoll, hjLe, hjLt, hlLtF, hfGtOne,
      hρPos, hσPos, hσLtρ, hcop, hlineF, hjDiv, hdirGt, hvalPos, hsLt,
      hfSub, hvSub, hrOneEq, hjSNe, hkapSum, hW⟩
  unfold checkFractionalBool
  dsimp only
  rw [ite_eq_right (by push Not; exact ⟨hl, hv, huLt⟩), ite_eq_right hnotUnit, Bool.or_eq_true]
  right
  let gRl : ℕ := Nat.gcd ρPrime l
  have hgRlPos : 1 ≤ gRl := Nat.gcd_pos_of_pos_left l (by omega)
  have hdivRho : (ρPrime / gRl) * gRl = ρPrime :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left ρPrime l)
  have hdivL : (l / gRl) * gRl = l :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right ρPrime l)
  have hswapNat : ρPrime * (l / gRl) = l * (ρPrime / gRl) := by
    apply Nat.eq_of_mul_eq_mul_right hgRlPos
    calc
      (ρPrime * (l / gRl)) * gRl = ρPrime * ((l / gRl) * gRl) := by ring
      _ = ρPrime * l := by rw [hdivL]
      _ = l * ((ρPrime / gRl) * gRl) := by rw [hdivRho]; ring
      _ = (l * (ρPrime / gRl)) * gRl := by ring
  have hswapZ :
      (ρPrime : ℤ) * ((l / gRl : ℕ) : ℤ) = (l : ℤ) * ((ρPrime / gRl : ℕ) : ℤ) := by
    exact_mod_cast hswapNat
  have hvSubZ :
      (vNext : ℤ) - (sOnePrime : ℤ) =
        (gammaOne : ℤ) * ((ρPrime / gRl : ℕ) : ℤ) := by
    have hnat : (vNext - sOnePrime) + sOnePrime = gammaOne * (ρPrime / gRl) + sOnePrime := by
      dsimp [gRl]; rw [hvSub]
    have hsub : vNext = gammaOne * (ρPrime / gRl) + sOnePrime := by omega
    have hZ : (vNext : ℤ) = (gammaOne : ℤ) * ((ρPrime / gRl : ℕ) : ℤ) + (sOnePrime : ℤ) := by
      exact_mod_cast hsub
    linarith
  have hlineRZ :
      (ρPrime : ℤ) * ((uNum : ℤ) - rOnePrime) =
        (l : ℤ) * (σNegPrime : ℤ) * ((vNext : ℤ) - (sOnePrime : ℤ)) := by
    have hrZ : (uNum : ℤ) - rOnePrime =
        (gammaOne : ℤ) * ((l / gRl : ℕ) : ℤ) * (σNegPrime : ℤ) := by
      rw [hrOneEq]; dsimp [gRl]; ring
    rw [hrZ, hvSubZ]
    linear_combination (gammaOne : ℤ) * (σNegPrime : ℤ) * hswapZ
  have ⟨_, hfBoundZ⟩ :=
    vanishing_continuation_fSecond_le_bound
      (by omega : (1 : ℤ) ≤ (l : ℤ))
      (by omega : (1 : ℤ) ≤ (vNext : ℤ))
      (by exact_mod_cast huLt : (uNum : ℤ) < (l : ℤ) * (vNext : ℤ))
      (by omega : (1 : ℤ) ≤ (ρPrime : ℤ))
      (by exact hcop.gcd_eq_one : Int.gcd (ρPrime : ℤ) (σNegPrime : ℤ) = 1)
      (by exact_mod_cast hcoll :
        (fFirstPrime : ℤ) * (vNext : ℤ) = (fSecondPrime : ℤ) * (uNum : ℤ))
      (by omega : (1 : ℤ) ≤ (fSecondPrime : ℤ))
      hlineF
      ⟨by omega, by exact_mod_cast hsLt⟩
      hlineRZ
      hvalPos
  have hfSecondMem :
      fSecondPrime ∈ List.range ((1 + l * vNext * (l * vNext - uNum)) + 1) := by
    rw [List.mem_range]
    have hcastMax :
        ((1 + l * vNext * (l * vNext - uNum) : ℕ) : ℤ) =
          1 + (l : ℤ) * (vNext : ℤ) * ((l : ℤ) * (vNext : ℤ) - (uNum : ℤ)) := by
      push_cast [Nat.cast_sub (le_of_lt huLt)]; ring
    rw [← hcastMax] at hfBoundZ
    have hleNat : fSecondPrime ≤ 1 + l * vNext * (l * vNext - uNum) := by
      exact_mod_cast hfBoundZ
    omega
  rw [List.any_eq_true]
  refine ⟨fSecondPrime, hfSecondMem, ?_⟩
  have hmodV : (fSecondPrime * uNum) % vNext = 0 := by
    rw [← hcoll, Nat.mul_mod_left]
  have hdivV : (fSecondPrime * uNum) / vNext = fFirstPrime := by
    rw [← hcoll, Nat.mul_div_cancel _ (by omega)]
  rw [ite_eq_right (by push Not; exact ⟨by omega, hmodV⟩),
    hdivV, ite_eq_right (by push Not; exact hlLtF)]
  let numRho : ℕ := l * (fSecondPrime - 1)
  let numSneg : ℕ := fFirstPrime - l
  have hcrossNat : ρPrime * numSneg = σNegPrime * numRho := by
    have hZ : (ρPrime : ℤ) * (numSneg : ℤ) = (σNegPrime : ℤ) * (numRho : ℤ) := by
      dsimp only [numRho, numSneg]
      rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hfGtOne), Nat.cast_sub (le_of_lt hlLtF),
        Nat.cast_one]
      linarith
    exact_mod_cast hZ
  have hρDvd : ρPrime ∣ numRho :=
    hcop.dvd_of_dvd_mul_left ⟨numSneg, hcrossNat.symm⟩
  rcases hρDvd with ⟨qScale, hqRho⟩
  have hqSneg : numSneg = σNegPrime * qScale := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < ρPrime by omega)
    calc
      ρPrime * numSneg = σNegPrime * numRho := hcrossNat
      _ = σNegPrime * (ρPrime * qScale) := by rw [hqRho]
      _ = ρPrime * (σNegPrime * qScale) := by ring
  have hqPos : 0 < qScale := by
    by_contra h0
    have hq0 : qScale = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, mul_zero] at hqSneg
    dsimp only [numSneg] at hqSneg
    omega
  have hggEq : Nat.gcd numRho numSneg = qScale := by
    change Nat.gcd numRho numSneg = qScale
    rw [hqRho, hqSneg, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
  have hrhoDiv : numRho / Nat.gcd numRho numSneg = ρPrime := by
    rw [hggEq, hqRho, Nat.mul_div_cancel _ hqPos]
  have hsnegDiv : numSneg / Nat.gcd numRho numSneg = σNegPrime := by
    rw [hggEq, hqSneg, Nat.mul_div_cancel _ hqPos]
  change (if ¬ (1 ≤ numRho / Nat.gcd numRho numSneg ∧
      1 ≤ numSneg / Nat.gcd numRho numSneg ∧
      numSneg / Nat.gcd numRho numSneg < numRho / Nat.gcd numRho numSneg ∧
      rhoPrev * (numSneg / Nat.gcd numRho numSneg) >
        (numRho / Nat.gcd numRho numSneg) * snegPrev) then false else _) = true
  rw [hrhoDiv, hsnegDiv,
    ite_eq_right (by push Not; exact ⟨hρPos, hσPos, hσLtρ, hdirGt⟩),
    ite_eq_right (by push Not; exact hvalPos)]
  have hdjPos : 1 ≤ ρPrime / gRl := by
    by_contra h0
    have hz : ρPrime / gRl = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, zero_mul] at hdivRho
    omega
  change (if ¬ (1 ≤ ρPrime / gRl) then false else _) = true
  rw [ite_eq_right (by push Not; exact hdjPos)]
  rw [List.any_eq_true]
  refine ⟨jStart, by
    have h01 : jStart = 0 ∨ jStart = 1 := by omega
    rcases h01 with rfl | rfl <;> simp, ?_⟩
  have hjModL : jStart ≠ 0 ∨ l % ρPrime = 0 := by
    by_cases hj0 : jStart = 0
    · exact Or.inr (Nat.mod_eq_zero_of_dvd (hjDiv hj0))
    · exact Or.inl hj0
  have hfSubMod : (fSecondPrime - jStart) % (ρPrime / gRl) = 0 := by
    dsimp only [gRl]; rw [hfSub, Nat.mul_mod_left]
  have hfSubDiv : (fSecondPrime - jStart) / (ρPrime / gRl) = dPrime := by
    dsimp only [gRl]; rw [hfSub, Nat.mul_div_cancel _ (by dsimp only [gRl] at hdjPos; exact hdjPos)]
  rw [ite_eq_right (by push Not; exact ⟨hjLt, hjModL, hfSubMod⟩),
    hfSubDiv, ite_eq_right (by push Not; exact hW.d_pos)]
  rw [List.any_eq_true]
  refine ⟨sOnePrime, List.mem_range.mpr hsLt, ?_⟩
  have hjSOr : jStart ≠ 0 ∨ sOnePrime ≠ 0 := by
    by_cases hj0 : jStart = 0
    · exact Or.inr (hjSNe hj0)
    · exact Or.inl hj0
  have hvSubMod : (vNext - sOnePrime) % (ρPrime / gRl) = 0 := by
    dsimp only [gRl]; rw [hvSub, Nat.mul_mod_left]
  have hvSubDiv : (vNext - sOnePrime) / (ρPrime / gRl) = gammaOne := by
    dsimp only [gRl]; rw [hvSub, Nat.mul_div_cancel _ (by dsimp only [gRl] at hdjPos; exact hdjPos)]
  rw [ite_eq_right (by push Not; exact ⟨hjSOr, hvSubMod⟩), hvSubDiv]
  have hrSame :
      (uNum : ℤ) - (gammaOne : ℤ) * (((l / gRl) * σNegPrime : ℕ) : ℤ) = rOnePrime := by
    dsimp only [gRl]; rw [Nat.cast_mul, hrOneEq]; ring
  change (if ((uNum : ℤ) - (gammaOne : ℤ) * (((l / gRl) * σNegPrime : ℕ) : ℤ)) -
      (l : ℤ) * (sOnePrime : ℤ) = 0 then false else _) = true
  rw [hrSame, ite_eq_right hW.negLhs_ne_zero]
  rw [List.any_eq_true]
  refine ⟨finVecToList dPrime kapOne, ?_, ?_⟩
  · rw [← hkapSum]
    exact finVecToList_mem_genOrderedTuples dPrime kapOne
  · rw [Bool.and_eq_true]
    exact ⟨validWronskianListBool_of_validGeneral hW, hchildBool⟩

private theorem checkFractionalBool_sound
    {m n : ℕ} {allowNonvan : ℕ → ℕ → Bool}
    (hAllow : ∀ vLeaf cLeaf kNat : ℕ,
      1 ≤ vLeaf → vLeaf < cLeaf → 1 ≤ kNat → kNat * vLeaf < cLeaf →
      (kNat * ((m + n) * vLeaf - 1) = m * cLeaf ∨
       kNat * ((m + n) * vLeaf - 1) = n * cLeaf) →
      allowNonvan vLeaf cLeaf = true) :
    ∀ (fuel l rhoPrev snegPrev uNum vNext : ℕ),
      FractionalCornerAdmissible m n l rhoPrev snegPrev uNum vNext →
      checkFractionalBool allowNonvan fuel l rhoPrev snegPrev uNum vNext = true
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, l, rhoPrev, snegPrev, uNum, vNext, hadm => by
    cases hadm with
    | @nonvanishing _ _ _ _ _ kNat hl hv huLt hnotUnit hvLtC hkPos hkLt hdioph =>
      unfold checkFractionalBool
      dsimp only
      rw [ite_eq_right (by push Not; exact ⟨hl, hv, huLt⟩), ite_eq_right hnotUnit, Bool.or_eq_true]
      left
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hvLtC, hAllow vNext (l * vNext - uNum) kNat hv hvLtC hkPos hkLt hdioph⟩
    | @vanishing_stay _ _ _ _ _ fFirstPrime fSecondPrime jStart ρPrime σNegPrime dPrime
        sOnePrime gammaOne rNat rOnePrime kapOne hstep hle hrNat hRec =>
      refine checkFractionalBool_vanishing_step hstep ?_
      dsimp only
      rw [ite_eq_left hle]
      have hrNonneg : 0 ≤ rOnePrime := by rw [← hrNat]; omega
      rw [ite_eq_left hrNonneg]
      have htoNat : rOnePrime.toNat = rNat := by rw [← hrNat]; exact Int.toNat_natCast rNat
      rw [htoNat]
      exact checkFractionalBool_sound hAllow fuel l ρPrime σNegPrime rNat sOnePrime hRec
    | @vanishing_extend _ _ _ _ _ fFirstPrime fSecondPrime jStart ρPrime σNegPrime dPrime
        sOnePrime gammaOne uNext rOnePrime kapOne hstep hlt huNext hRec =>
      refine checkFractionalBool_vanishing_step hstep ?_
      dsimp only
      rw [ite_eq_right (not_le_of_gt hlt)]
      let lNext : ℕ := Nat.lcm l ρPrime
      let vChild : ℕ := maxRootMult dPrime kapOne
      let uNextInt : ℤ :=
        rOnePrime * ((lNext / l : ℕ) : ℤ) +
          ((vChild - sOnePrime : ℕ) : ℤ) * (σNegPrime : ℤ) * ((lNext / ρPrime : ℕ) : ℤ)
      have huNonneg : 0 ≤ uNextInt := by
        dsimp only [uNextInt, lNext, vChild]
        rw [← huNext]; omega
      change (if 0 ≤ uNextInt then
          checkFractionalBool allowNonvan fuel lNext ρPrime σNegPrime uNextInt.toNat vChild
        else false) = true
      rw [ite_eq_left huNonneg]
      have htoNat : uNextInt.toNat = uNext := by
        dsimp only [uNextInt, lNext, vChild]
        rw [← huNext]; exact Int.toNat_natCast uNext
      rw [htoNat]
      exact checkFractionalBool_sound hAllow fuel lNext ρPrime σNegPrime uNext vChild hRec

private def checkCrossingSumBool
    (allowNonvan : ℕ → ℕ → Bool) (requireAllPos : Bool) (sumVal : ℕ) : Bool :=
  (List.range sumVal).any fun u =>
    let v : ℕ := sumVal - u
    if ¬ (3 ≤ u ∧ u < v ∧ 1 < Nat.gcd u v) then false
    else
      (List.range u).any fun fFirst =>
        if ¬ (2 ≤ fFirst ∧ (fFirst * v) % u = 0) then false
        else
          let fSecond : ℕ := (fFirst * v) / u
          let d : ℕ := Nat.gcd (fFirst - 1) (fSecond - 1)
          if ¬ (1 ≤ d) then false
          else
            let rho : ℕ := (fSecond - 1) / d
            let sneg : ℕ := (fFirst - 1) / d
            if ¬ (1 ≤ rho ∧ 1 ≤ sneg ∧ sneg < rho) then false
            else
              (List.range u).any fun sPrime =>
                if ¬ ((v - sPrime) % rho = 0) then false
                else
                  let gamma : ℕ := (v - sPrime) / rho
                  if ¬ (gamma * sneg ≤ u) then false
                  else
                    let rPrime : ℕ := u - gamma * sneg
                    if ¬ (sPrime < rPrime ∧ rPrime < u) then false
                    else
                      let wR : ℤ := (rho : ℤ) * (rPrime : ℤ) - (sneg : ℤ) * (sPrime : ℤ)
                      let wF : ℤ := (rho : ℤ) - (sneg : ℤ)
                      let negLhs : ℤ := (rPrime : ℤ) - (sPrime : ℤ)
                      if ¬ (1 ≤ wR) then false
                      else
                        (genOrderedTuples gamma d).any fun kapList =>
                          (if requireAllPos then kapList.all (fun x => decide (1 ≤ x)) else true) &&
                            validWronskianListBool wR wF negLhs d kapList &&
                            (let vNext : ℕ := listMaxNat kapList
                             let uNum : ℕ := rho * rPrime + sneg * (vNext - sPrime)
                             checkFractionalBool allowNonvan 2 rho rho sneg uNum vNext)

private theorem checkCrossingSumBool_sound
    {m n u v : ℕ} {allowNonvan : ℕ → ℕ → Bool} {requireAllPos : Bool}
    (hcfg : AdmissibleCrossingConfiguration m n u v)
    (hAllPos : requireAllPos = true → ∀ j : Fin hcfg.d, 1 ≤ hcfg.kap j)
    (hAllow : ∀ vLeaf cLeaf kNat : ℕ,
      1 ≤ vLeaf → vLeaf < cLeaf → 1 ≤ kNat → kNat * vLeaf < cLeaf →
      (kNat * ((m + n) * vLeaf - 1) = m * cLeaf ∨
       kNat * ((m + n) * vLeaf - 1) = n * cLeaf) →
      allowNonvan vLeaf cLeaf = true) :
    checkCrossingSumBool allowNonvan requireAllPos (u + v) = true := by
  unfold checkCrossingSumBool
  dsimp only
  rw [List.any_eq_true]
  have hu3 := hcfg.u_ge_three
  have huv := hcfg.u_lt_v
  have hgcdUV := hcfg.uv_not_coprime
  refine ⟨u, List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.add_sub_cancel_left, ite_eq_right (by push Not; exact ⟨hu3, huv, hgcdUV⟩)]
  rw [List.any_eq_true]
  have hf2 := hcfg.fFirst_ge_two
  have hfLtU := hcfg.fFirst_lt_u
  have hcoll := hcfg.collinear
  have hfMod : (hcfg.fFirst * v) % u = 0 := by rw [hcoll, Nat.mul_mod_left]
  have hfDiv : (hcfg.fFirst * v) / u = hcfg.fSecond := by
    rw [hcoll, Nat.mul_div_cancel _ (by omega)]
  refine ⟨hcfg.fFirst, List.mem_range.mpr hfLtU, ?_⟩
  rw [ite_eq_right (by push Not; exact ⟨hf2, hfMod⟩),
    hfDiv, ← hcfg.d_eq_gcd]
  have hdPos : 1 ≤ hcfg.d := hcfg.wronskian_partition.d_pos
  rw [ite_eq_right (by push Not; exact hdPos)]
  have hfLtFSecond : hcfg.fFirst < hcfg.fSecond := by nlinarith
  let rho : ℕ := (hcfg.fSecond - 1) / hcfg.d
  let sneg : ℕ := (hcfg.fFirst - 1) / hcfg.d
  have hdDvdF1 : hcfg.d ∣ (hcfg.fFirst - 1) := by
    rw [hcfg.d_eq_gcd]; exact Nat.gcd_dvd_left _ _
  have hdDvdF2 : hcfg.d ∣ (hcfg.fSecond - 1) := by
    rw [hcfg.d_eq_gcd]; exact Nat.gcd_dvd_right _ _
  have hsnegMul : sneg * hcfg.d = hcfg.fFirst - 1 := Nat.div_mul_cancel hdDvdF1
  have hrhoMul : rho * hcfg.d = hcfg.fSecond - 1 := Nat.div_mul_cancel hdDvdF2
  have hsnegPos : 1 ≤ sneg := by
    by_contra h0
    have hz : sneg = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, zero_mul] at hsnegMul
    omega
  have hsnegLtRho : sneg < rho := by
    have : sneg * hcfg.d < rho * hcfg.d := by omega
    nlinarith
  have hrhoPos : 1 ≤ rho := le_of_lt (lt_of_le_of_lt hsnegPos hsnegLtRho)
  change (if ¬ (1 ≤ rho ∧ 1 ≤ sneg ∧ sneg < rho) then false else _) = true
  rw [ite_eq_right (by push Not; exact ⟨hrhoPos, hsnegPos, hsnegLtRho⟩)]
  rw [List.any_eq_true]
  have hsLtR := hcfg.sPrime_lt_rPrime
  have hrLtU := hcfg.rPrime_lt_u
  refine ⟨hcfg.sPrime, List.mem_range.mpr (by omega), ?_⟩
  have hgamMul : hcfg.gamma * rho = v - hcfg.sPrime := hcfg.gamma_mul_rho
  have hvMod : (v - hcfg.sPrime) % rho = 0 := by rw [← hgamMul, Nat.mul_mod_left]
  have hvDiv : (v - hcfg.sPrime) / rho = hcfg.gamma := by
    rw [← hgamMul, Nat.mul_div_cancel _ hrhoPos]
  rw [ite_eq_right (by push Not; exact hvMod), hvDiv]
  have huSub : u - hcfg.rPrime = hcfg.gamma * sneg := hcfg.u_sub_rPrime
  have hgamSnegLe : hcfg.gamma * sneg ≤ u := by omega
  have hrPrimeEq : u - hcfg.gamma * sneg = hcfg.rPrime := by omega
  rw [ite_eq_right (by push Not; exact hgamSnegLe),
    hrPrimeEq, ite_eq_right (by push Not; exact ⟨hsLtR, hrLtU⟩)]
  have hwRPos : 1 ≤ (rho : ℤ) * (hcfg.rPrime : ℤ) - (sneg : ℤ) * (hcfg.sPrime : ℤ) := by
    nlinarith
  rw [ite_eq_right (by push Not; exact hwRPos)]
  rw [List.any_eq_true]
  refine ⟨finVecToList hcfg.d hcfg.kap, ?_, ?_⟩
  · rw [← hcfg.kap_sum]
    exact finVecToList_mem_genOrderedTuples hcfg.d hcfg.kap
  · simp only [Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases hreq : requireAllPos
      · rfl
      · exact finVecToList_allPos hcfg.d hcfg.kap (hAllPos hreq)
    · have hwR_alt :
          0 < (rho : ℤ) * (hcfg.rPrime : ℤ) + (-(sneg : ℤ)) * (hcfg.sPrime : ℤ) := by
        linarith
      have hgen := hcfg.wronskian_partition.toGeneral hwR_alt
      have hrew1 :
          (rho : ℤ) * (hcfg.rPrime : ℤ) + (-(sneg : ℤ)) * (hcfg.sPrime : ℤ) =
            (rho : ℤ) * (hcfg.rPrime : ℤ) - (sneg : ℤ) * (hcfg.sPrime : ℤ) := by ring
      have hrew2 : (rho : ℤ) + (-(sneg : ℤ)) = (rho : ℤ) - (sneg : ℤ) := by ring
      rw [hrew1, hrew2] at hgen
      exact validWronskianListBool_of_validGeneral hgen
    · exact checkFractionalBool_sound hAllow 2 rho rho sneg
        (rho * hcfg.rPrime + sneg * (maxRootMult hcfg.d hcfg.kap - hcfg.sPrime))
        (maxRootMult hcfg.d hcfg.kap) hcfg.fractional_continuation

/-- **Guccione–Guccione–Valqui Degree Bound Verified in Pure Kernel
(`crossing_corner_sum_gt_fifteen`)**:
for ALL coprime multiplicity pairs `(m, n)` (`2 ≤ m`, `2 ≤ n`), every admissible crossing-corner
configuration `AdmissibleCrossingConfiguration m n u v` satisfies `15 < u + v`
(hence `B = gcd(deg P, deg Q) > 15`). -/
theorem crossing_corner_sum_gt_fifteen {m n u v : ℕ}
    (hcfg : AdmissibleCrossingConfiguration m n u v) :
    15 < u + v := by
  by_contra hle
  have hlt : u + v < 16 := by omega
  have htrue : checkCrossingSumBool (fun _ _ => true) false (u + v) = true :=
    checkCrossingSumBool_sound hcfg (fun h => by cases h) (fun _ _ _ _ _ _ _ _ => rfl)
  have hallFalse :
      ((List.range 16).all fun s => !checkCrossingSumBool (fun _ _ => true) false s) = true := by
    decide
  have hmem : u + v ∈ List.range 16 := List.mem_range.mpr hlt
  have hnot := List.all_eq_true.mp hallFalse (u + v) hmem
  rw [htrue] at hnot
  cases hnot

/-- **Unconditional Exclusion of Eleven New Crossing-Corner Sums Beyond `15`
(`crossing_corner_sum_excluded_new_values`)**:
for ALL coprime multiplicity pairs `(m, n)` (`2 ≤ m`, `2 ≤ n`), no admissible crossing-corner
configuration can have `u + v ∈ {17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 31}`. -/
theorem crossing_corner_sum_excluded_new_values {m n u v : ℕ}
    (hcfg : AdmissibleCrossingConfiguration m n u v) :
    u + v ∉ ({17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 31} : Finset ℕ) := by
  intro hmemFin
  have htrue : checkCrossingSumBool (fun _ _ => true) false (u + v) = true :=
    checkCrossingSumBool_sound hcfg (fun h => by cases h) (fun _ _ _ _ _ _ _ _ => rfl)
  have hlistFalse :
      (([17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 31] : List ℕ).all fun s =>
        !checkCrossingSumBool (fun _ _ => true) false s) = true := by
    decide
  have hmemList : u + v ∈ ([17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 31] : List ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmemFin
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hmemFin
  have hnot := List.all_eq_true.mp hlistFalse (u + v) hmemList
  rw [htrue] at hnot
  cases hnot

/-- **Sharp All-Positive Multi-Root Crossing Bound (`allPositive_multiRoot_crossing_sum_gt_twentyFour`)**:
whenever every root of `hTilde` at `C_0 = (u, v)` divides `gBar` (`∀ j : Fin hcfg.d, 1 ≤ hcfg.kap j`),
`24 < u + v` (`u + v ≥ 25`, sharp at `(5, 20), κ = (2, 1, 1)`) unconditionally for all coprime
`m, n ≥ 2`. -/
theorem allPositive_multiRoot_crossing_sum_gt_twentyFour {m n u v : ℕ}
    (hcfg : AdmissibleCrossingConfiguration m n u v)
    (hpos : ∀ j : Fin hcfg.d, 1 ≤ hcfg.kap j) :
    24 < u + v := by
  by_contra hle
  have hlt : u + v < 25 := by omega
  have htrue : checkCrossingSumBool (fun _ _ => true) true (u + v) = true :=
    checkCrossingSumBool_sound hcfg (fun _ => hpos) (fun _ _ _ _ _ _ _ _ => rfl)
  have hallFalse :
      ((List.range 25).all fun s => !checkCrossingSumBool (fun _ _ => true) true s) = true := by
    decide
  have hnot := List.all_eq_true.mp hallFalse (u + v) (List.mem_range.mpr hlt)
  rw [htrue] at hnot
  cases hnot

/-- **Unconditional GCD Degree Bound `B > 20` Outside a Single Diophantine Ray
(`minimal_counterexample_gcd_gt_twenty_outside_one_ray`)**:
if `(m, n)` does not lie on the single Diophantine ray `{m, n} = {3 * s + 1, 2 * s + 1}` (`1 ≤ s`),
then EVERY admissible crossing-corner configuration satisfies `20 < u + v` (`B > 20`). -/
theorem minimal_counterexample_gcd_gt_twenty_outside_one_ray {m n u v : ℕ}
    (hcfg : AdmissibleCrossingConfiguration m n u v)
    (hnotRay : ¬ ∃ s : ℕ, 1 ≤ s ∧
      ((m = 3 * s + 1 ∧ n = 2 * s + 1) ∨ (m = 2 * s + 1 ∧ n = 3 * s + 1))) :
    20 < u + v := by
  by_contra hle
  have hlt : u + v < 21 := by omega
  let allowNoThreeFive : ℕ → ℕ → Bool :=
    fun vLeaf cLeaf => decide (¬ (vLeaf = 3 ∧ cLeaf = 5))
  have htrue : checkCrossingSumBool allowNoThreeFive false (u + v) = true := by
    refine checkCrossingSumBool_sound hcfg (fun h => by cases h) ?_
    intro vLeaf cLeaf kNat _ _ hkPos hkLt hdioph
    dsimp [allowNoThreeFive]
    rw [decide_eq_true_eq]
    rintro ⟨rfl, rfl⟩
    exact hnotRay (nonvanishing_ray_three_five hcfg.m_ge_two hcfg.n_ge_two hkPos hkLt hdioph)
  have hallFalse :
      ((List.range 21).all fun s => !checkCrossingSumBool allowNoThreeFive false s) = true := by
    decide
  have hnot := List.all_eq_true.mp hallFalse (u + v) (List.mem_range.mpr hlt)
  rw [htrue] at hnot
  cases hnot

/-- **Unconditional GCD Degree Bound `B > 24` Outside Three Explicit Diophantine Rays
(`minimal_counterexample_gcd_gt_twentyFour_outside_three_rays`)**:
if `(m, n)` does not lie on any of the three explicit Diophantine rays
`{3 * s + 1, 2 * s + 1}`, `{5 * s + 2, 2 * s + 1}`, or `{4 * s + 3, s + 1}` (`1 ≤ s`),
then EVERY admissible crossing-corner configuration satisfies `24 < u + v` (`B > 24`). -/
theorem minimal_counterexample_gcd_gt_twentyFour_outside_three_rays {m n u v : ℕ}
    (hcfg : AdmissibleCrossingConfiguration m n u v)
    (hnotRayOne : ¬ ∃ s : ℕ, 1 ≤ s ∧
      ((m = 3 * s + 1 ∧ n = 2 * s + 1) ∨ (m = 2 * s + 1 ∧ n = 3 * s + 1)))
    (hnotRayTwo : ¬ ∃ s : ℕ, 1 ≤ s ∧
      ((m = 5 * s + 2 ∧ n = 2 * s + 1) ∨ (m = 2 * s + 1 ∧ n = 5 * s + 2)))
    (hnotRayThree : ¬ ∃ s : ℕ, 1 ≤ s ∧
      ((m = 4 * s + 3 ∧ n = s + 1) ∨ (m = s + 1 ∧ n = 4 * s + 3))) :
    24 < u + v := by
  by_contra hle
  have hlt : u + v < 25 := by omega
  let allowNoThreeRays : ℕ → ℕ → Bool :=
    fun vLeaf cLeaf =>
      decide (¬ ((vLeaf = 3 ∧ cLeaf = 5) ∨ (vLeaf = 5 ∧ cLeaf = 7) ∨ (vLeaf = 4 ∧ cLeaf = 5)))
  have htrue : checkCrossingSumBool allowNoThreeRays false (u + v) = true := by
    refine checkCrossingSumBool_sound hcfg (fun h => by cases h) ?_
    intro vLeaf cLeaf kNat _ _ hkPos hkLt hdioph
    dsimp [allowNoThreeRays]
    rw [decide_eq_true_eq]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hnotRayOne
        (nonvanishing_ray_three_five hcfg.m_ge_two hcfg.n_ge_two hkPos hkLt hdioph)
    · exact hnotRayTwo
        (nonvanishing_ray_five_seven hcfg.m_ge_two hcfg.n_ge_two hkPos hkLt hdioph)
    · exact hnotRayThree
        (nonvanishing_ray_four_five hcfg.m_ge_two hcfg.n_ge_two hkPos hkLt hdioph)
  have hallFalse :
      ((List.range 25).all fun s => !checkCrossingSumBool allowNoThreeRays false s) = true := by
    decide
  have hnot := List.all_eq_true.mp hallFalse (u + v) (List.mem_range.mpr hlt)
  rw [htrue] at hnot
  cases hnot

end CrossingCornerDescentTreeAndDegreeBounds

end TruthMines.DixmierConjecture
