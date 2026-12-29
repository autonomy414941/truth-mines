module

import TruthMines.Core.Analysis.PolynomialExponentialDecay
public import TruthMines.Results.VandermondeSums.Statement
import TruthMines.Results.VandermondeSums.Rates
import TruthMines.Results.VandermondeSums.Asymptotic
import TruthMines.Core.InformationTheory.DyadicLog

/-!
# Proofs for multi-band Vandermonde suffix kernels on binary subset-sum designs
-/

noncomputable section

namespace TruthMines.Results.VandermondeSums

open Finset Function Real Filter
open scoped Classical
open TruthMines.Core.InformationTheory.SubsetSum
open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.Grid

/-- Multi-band Vandermonde rate upper bound for even-order subset-sum designs (`2s ≥ 4`). -/
public theorem even_vandermonde_rate : Claim.even_vandermonde_rate := by
  intro s m r hs hm hr
  let R := vandermondeEvenBound s m
  let K : ℝ := 2 * labels s * base (s + m) +
    (base (s + m) / base m) * ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hK : 0 < K := by
    have := labels_nonneg s
    have := base_pos (s + m)
    have := base_pos m
    dsimp [K]
    positivity
  apply eventually_atTop.1
  filter_upwards [TruthMines.Core.Analysis.eventually_pow_add_one_mul_exp_neg_le 0 (mul_pos hs0 (sub_pos.mpr hr))
    (inv_pos.mpr hK)] with n hn
  intro A _ f hf
  by_cases hsmall : (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * R)
  · exact hsmall.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg n)))
  have hMgt : exp ((n : ℝ) * R) < Fintype.card A := lt_of_not_ge hsmall
  have hMpos : (0 : ℝ) < Fintype.card A := (exp_pos _).trans hMgt
  simp only [pow_zero, one_mul] at hn
  rw [neg_mul, exp_neg] at hn
  have hK_le0 : K ≤ exp ((n : ℝ) * ((s : ℝ) * (r - R))) :=
    (inv_le_inv₀ (exp_pos _) hK).mp hn
  obtain ⟨a, b, hnab, hsplit1, hsplit2⟩ :=
    vandermonde_split (s := s) (m := m) (t := 2 * s) (by omega) hm (by omega) n
  have hR_eq : max (log (base s) * log (base m) /
        ((((2 * s : ℕ) : ℝ) - s) * (log (base s) - (log (base (s + m)) - log (base m))) +
          (s : ℝ) * log (base m)))
      ((log (base (s + m)) - log (base m)) / (s : ℝ)) = R := by
    dsimp [R, vandermondeEvenBound]
    congr 2
    push_cast
    ring
  rw [hR_eq] at hsplit1 hsplit2
  subst n
  let fp (x : A) (i : Fin a) : Bool := f x (Fin.castAdd b i)
  let gp (x : A) (k : Fin b) : Bool := f x (Fin.natAdd a k)
  have hblk : Blocks s fp gp := Design.blocks hf
  have hlow := VQ_lower s m fp gp
  have hup := VQ_even_upper (m := m) (by omega : 1 ≤ s) hblk
  have hcomb := hlow.trans (mul_le_mul_of_nonneg_left hup
    (mul_nonneg (pow_nonneg (base_pos s).le a) (pow_nonneg (base_pos (s + m)).le b)))
  have hdiv : (Fintype.card A : ℝ) ^ (2 * s) ≤
      2 * labels s * (base s ^ a * base (s + m) ^ b) +
        (base s ^ a * (base (s + m) / base m) ^ b) *
          ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) * (Fintype.card A : ℝ) ^ s := by
    have hbm_pos : 0 < base m ^ b := pow_pos (base_pos m) b
    apply le_of_mul_le_mul_right _ hbm_pos
    refine hcomb.trans_eq ?_
    rw [div_pow, mul_pow (2 * ((2 * s : ℕ) : ℝ) ^ 2) (Fintype.card A : ℝ) s]
    have hne : base m ^ b ≠ 0 := hbm_pos.ne'
    field_simp [hne]
  have hexp2s : exp (((2 * s : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) ≤
      exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
    have hMs : exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) ≤ (Fintype.card A : ℝ) ^ s := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le hMgt.le s
    have h2 : exp (((2 * s : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) =
        exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by
      rw [← exp_add]
      push_cast
      ring_nf
    rw [h2]
    exact mul_le_mul_of_nonneg_left hMs (exp_pos _).le
  have hMs_bound : (Fintype.card A : ℝ) ^ s ≤
      K * exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by
    apply le_of_mul_le_mul_right _ (pow_pos hMpos s)
    rw [← pow_add, ← two_mul]
    refine hdiv.trans ?_
    have ht1 : 2 * labels s * (base s ^ a * base (s + m) ^ b) ≤
        2 * labels s * base (s + m) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
      have := labels_nonneg s
      have := base_pos (s + m)
      calc
        2 * labels s * (base s ^ a * base (s + m) ^ b)
          ≤ 2 * labels s * (base (s + m) *
              exp (((2 * s : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R))) :=
            mul_le_mul_of_nonneg_left hsplit1 (by positivity)
        _ = 2 * labels s * base (s + m) *
              exp (((2 * s : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by ring
        _ ≤ 2 * labels s * base (s + m) *
              (exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left hexp2s (by positivity)
        _ = _ := by ring
    have ht2 : (base s ^ a * (base (s + m) / base m) ^ b) *
          ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) * (Fintype.card A : ℝ) ^ s ≤
        (base (s + m) / base m) * ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsplit2 (by positivity))
        (pow_nonneg hMpos.le s)).trans_eq ?_
      ring
    refine (add_le_add ht1 ht2).trans_eq ?_
    dsimp [K]
    ring
  apply le_of_pow_le_pow_left₀ (show s ≠ 0 by omega) (by positivity)
  refine (hMs_bound.trans (mul_le_mul_of_nonneg_right hK_le0 (exp_pos _).le)).trans_eq ?_
  rw [← exp_add, ← exp_nat_mul]
  congr 1
  ring


public theorem even_tests_vandermonde_rate : Claim.even_tests_vandermonde_rate := by
  intro s m r hs hm hr
  obtain ⟨N, hN⟩ := even_vandermonde_rate hs hm hr
  exact ⟨N, fun n hn A _ f hf ↦ hN n hn A f (tests_to_design hf)⟩

/-- Multi-band Vandermonde rate upper bound for odd-order subset-sum designs (`2s - 1 ≥ 3`). -/
public theorem odd_vandermonde_rate : Claim.odd_vandermonde_rate := by
  intro s m r hs hm hr
  let R := vandermondeOddBound s m
  let K : ℝ := 2 * labels s * base (s + m) +
    (base (s + m) / base m) * ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hK : 0 < K := by
    have := labels_nonneg s
    have := base_pos (s + m)
    have := base_pos m
    dsimp [K]
    positivity
  apply eventually_atTop.1
  filter_upwards [TruthMines.Core.Analysis.eventually_pow_add_one_mul_exp_neg_le 0 (mul_pos hs0 (sub_pos.mpr hr))
    (inv_pos.mpr hK)] with n hn
  intro A _ f hf
  by_cases hsmall : (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * R)
  · exact hsmall.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg n)))
  have hMgt : exp ((n : ℝ) * R) < Fintype.card A := lt_of_not_ge hsmall
  have hMpos : (0 : ℝ) < Fintype.card A := (exp_pos _).trans hMgt
  simp only [pow_zero, one_mul] at hn
  rw [neg_mul, exp_neg] at hn
  have hK_le0 : K ≤ exp ((n : ℝ) * ((s : ℝ) * (r - R))) :=
    (inv_le_inv₀ (exp_pos _) hK).mp hn
  obtain ⟨a, b, hnab, hsplit1, hsplit2⟩ :=
    vandermonde_split (s := s) (m := m) (t := 2 * s - 1) (by omega) hm (by omega) n
  have hR_eq : max (log (base s) * log (base m) /
        ((((2 * s - 1 : ℕ) : ℝ) - s) * (log (base s) - (log (base (s + m)) - log (base m))) +
          (s : ℝ) * log (base m)))
      ((log (base (s + m)) - log (base m)) / (s : ℝ)) = R := by
    dsimp [R, vandermondeOddBound]
    congr 2
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * s)]
    push_cast
    ring
  rw [hR_eq] at hsplit1 hsplit2
  subst n
  let fp (x : A) (i : Fin a) : Bool := f x (Fin.castAdd b i)
  let gp (x : A) (k : Fin b) : Bool := f x (Fin.natAdd a k)
  have hsh : Shared s fp gp := Tests.shared (s := s) hf
  have hlow := VQ_lower s m fp gp
  have hup := VQ_odd_upper (m := m) (by omega : 1 ≤ s) hsh
  have hcomb := hlow.trans (mul_le_mul_of_nonneg_left hup
    (mul_nonneg (pow_nonneg (base_pos s).le a) (pow_nonneg (base_pos (s + m)).le b)))
  have hdiv : (Fintype.card A : ℝ) ^ (2 * s) ≤
      2 * labels s * (Fintype.card A : ℝ) * (base s ^ a * base (s + m) ^ b) +
        (base s ^ a * (base (s + m) / base m) ^ b) *
          ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) * (Fintype.card A : ℝ) ^ s := by
    have hbm_pos : 0 < base m ^ b := pow_pos (base_pos m) b
    apply le_of_mul_le_mul_right _ hbm_pos
    refine hcomb.trans_eq ?_
    rw [div_pow, mul_pow (2 * ((2 * s : ℕ) : ℝ) ^ 2) (Fintype.card A : ℝ) s]
    have hne : base m ^ b ≠ 0 := hbm_pos.ne'
    field_simp [hne]
  have hexp_odd : (Fintype.card A : ℝ) *
      exp (((2 * s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) ≤
      exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
    have hMs1 : exp (((s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) ≤
        (Fintype.card A : ℝ) ^ (s - 1) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le hMgt.le (s - 1)
    have h2 : exp (((2 * s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) =
        exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
          exp (((s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by
      rw [← exp_add, Nat.cast_sub (by omega : 1 ≤ 2 * s), Nat.cast_sub (by omega : 1 ≤ s)]
      push_cast
      ring_nf
    rw [h2]
    calc
      (Fintype.card A : ℝ) * (exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
          exp (((s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)))
        ≤ (Fintype.card A : ℝ) * (exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
            (Fintype.card A : ℝ) ^ (s - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hMs1 (exp_pos _).le) hMpos.le
      _ = exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
            ((Fintype.card A : ℝ) * (Fintype.card A : ℝ) ^ (s - 1)) := by ring
      _ = exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hMs_bound : (Fintype.card A : ℝ) ^ s ≤
      K * exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by
    apply le_of_mul_le_mul_right _ (pow_pos hMpos s)
    rw [← pow_add, ← two_mul]
    refine hdiv.trans ?_
    have ht1 : 2 * labels s * (Fintype.card A : ℝ) * (base s ^ a * base (s + m) ^ b) ≤
        2 * labels s * base (s + m) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
      have := labels_nonneg s
      have := base_pos (s + m)
      calc
        2 * labels s * (Fintype.card A : ℝ) * (base s ^ a * base (s + m) ^ b)
          ≤ 2 * labels s * (Fintype.card A : ℝ) *
              (base (s + m) * exp (((2 * s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R))) :=
            mul_le_mul_of_nonneg_left hsplit1 (by positivity)
        _ = 2 * labels s * base (s + m) *
              ((Fintype.card A : ℝ) *
                exp (((2 * s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R))) := by ring
        _ ≤ 2 * labels s * base (s + m) *
              (exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left hexp_odd (by positivity)
        _ = _ := by ring
    have ht2 : (base s ^ a * (base (s + m) / base m) ^ b) *
          ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) * (Fintype.card A : ℝ) ^ s ≤
        (base (s + m) / base m) * ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsplit2 (by positivity))
        (pow_nonneg hMpos.le s)).trans_eq ?_
      ring
    refine (add_le_add ht1 ht2).trans_eq ?_
    dsimp [K]
    ring
  apply le_of_pow_le_pow_left₀ (show s ≠ 0 by omega) (by positivity)
  refine (hMs_bound.trans (mul_le_mul_of_nonneg_right hK_le0 (exp_pos _).le)).trans_eq ?_
  rw [← exp_add, ← exp_nat_mul]
  congr 1
  ring


private theorem base_vals :
    base 2 = 8 / 3 ∧ base 3 = 16 / 5 ∧ base 4 = 128 / 35 ∧
      base 5 = 256 / 63 ∧ base 7 = 2048 / 429 ∧
      base 8 = 32768 / 6435 ∧ base 10 = 262144 / 46189 := by
  have h1 := base_one
  have h2 := base_succ 1; rw [h1] at h2; norm_num at h2
  have h3 := base_succ 2; rw [h2] at h3; norm_num at h3
  have h4 := base_succ 3; rw [h3] at h4; norm_num at h4
  have h5 := base_succ 4; rw [h4] at h5; norm_num at h5
  have h6 := base_succ 5; rw [h5] at h6; norm_num at h6
  have h7 := base_succ 6; rw [h6] at h7; norm_num at h7
  have h8 := base_succ 7; rw [h7] at h8; norm_num at h8
  have h9 := base_succ 8; rw [h8] at h9; norm_num at h9
  have h10 := base_succ 9; rw [h9] at h10; norm_num at h10
  exact ⟨h2, h3, h4, h5, h7, h8, h10⟩

private theorem six_slack : vandermondeEvenBound 3 1 < 0.30949 * log 2 := by
  rcases base_vals with ⟨_, hb3, hb4, _, _, _, _⟩
  have hu16 := log_upper (n := 16) (d := 5) (x := 1163150810) (by decide +kernel)
  have hl7 := log_lower (n := 7) (d := 2) (x := 1252762968) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at hu16 hl7
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hden_eq : log (16 / 5 : ℝ) + 2 * log 2 - log (128 / 35 : ℝ) = log (7 / 2 : ℝ) := by
    symm
    have hmul : (7 / 2 : ℝ) = (16 / 5 : ℝ) * 2 ^ 2 / (128 / 35 : ℝ) := by norm_num
    rw [hmul, log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_pow]
    push_cast
    ring
  have hsub_eq : log (128 / 35 : ℝ) - log 2 = log (64 / 35 : ℝ) := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  have hu64 : log (64 / 35 : ℝ) < 3 * (0.30949 * log 2) := by
    have hl2 := log_lower (n := 2) (d := 1) (x := 693147180) (by decide +kernel)
    have h64 : log (64 / 35 : ℝ) ≤ 64 / 35 - 1 := log_le_sub_one_of_pos (by norm_num)
    norm_num [Grid.val, Grid.scale] at hl2
    linarith
  unfold vandermondeEvenBound
  rw [hb3, base_one, hb4, hden_eq, hsub_eq]
  apply max_lt
  · rw [div_lt_iff₀ (by push_cast; linarith)]
    push_cast
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    push_cast
    linarith

/-- Binary 6-subset-sum designs have asymptotic rate at most `0.30949` bits per coordinate. -/
public theorem six_design_rate : Claim.six_design_rate :=
  even_vandermonde_rate (by decide : 2 ≤ 3) (by decide : 1 ≤ 1) six_slack

private theorem eight_slack : vandermondeEvenBound 4 1 < 0.255681 * log 2 := by
  rcases base_vals with ⟨_, _, hb4, hb5, _, _, _⟩
  have hu128_63 := log_upper (n := 128) (d := 63) (x := 708895538) (by decide +kernel)
  have hl2 := log_lower (n := 2) (d := 1) (x := 693147180) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at hu128_63 hl2
  have hden_eq : log (128 / 35 : ℝ) + 2 * log 2 - log (256 / 63 : ℝ) = log (18 / 5 : ℝ) := by
    symm
    have hmul : (18 / 5 : ℝ) = (128 / 35 : ℝ) * 2 ^ 2 / (256 / 63 : ℝ) := by norm_num
    rw [hmul, log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_pow]
    push_cast
    ring
  have hsub_eq : log (256 / 63 : ℝ) - log 2 = log (128 / 63 : ℝ) := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  have hSb_lt_Pb : log 2 < log (128 / 63 : ℝ) := log_lt_log (by norm_num) (by norm_num)
  have hPb_lt_P : log (128 / 63 : ℝ) < log (128 / 35 : ℝ) :=
    log_lt_log (by norm_num) (by norm_num)
  have hlg18 : 0 < log (18 / 5 : ℝ) := log_pos (by norm_num)
  have hbranch :
      log (128 / 35 : ℝ) * log 2 / ((4 : ℕ) * log (18 / 5 : ℝ)) ≤
        log (128 / 63 : ℝ) / (4 : ℕ) := by
    have hden_pos : (0 : ℝ) < (4 : ℕ) * log (18 / 5 : ℝ) := by positivity
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have hid : log (128 / 63 : ℝ) * ((4 : ℕ) * log (18 / 5 : ℝ)) -
        log (128 / 35 : ℝ) * log 2 * (4 : ℕ) =
        4 * (log (128 / 35 : ℝ) - log (128 / 63 : ℝ)) *
          (log (128 / 63 : ℝ) - log 2) := by
      rw [← hden_eq, ← hsub_eq]
      push_cast
      ring
    nlinarith
  have hcorner : log (128 / 63 : ℝ) / (4 : ℕ) < 0.255681 * log 2 := by
    rw [div_lt_iff₀ (by norm_num)]
    push_cast
    linarith
  unfold vandermondeEvenBound
  rw [hb4, base_one, hb5, hden_eq, hsub_eq]
  exact max_lt (hbranch.trans_lt hcorner) hcorner

/-- Binary 8-subset-sum designs have asymptotic rate at most `0.255681` bits per coordinate. -/
public theorem eight_design_rate : Claim.eight_design_rate :=
  even_vandermonde_rate (by decide : 2 ≤ 4) (by decide : 1 ≤ 1) eight_slack

private theorem ten_slack : vandermondeEvenBound 5 2 < 0.220373 * log 2 := by
  rcases base_vals with ⟨hb2, _, _, hb5, hb7, _, _⟩
  have hu256 := log_upper (n := 256) (d := 63) (x := 1402042719) (by decide +kernel)
  have hu8 := log_upper (n := 8) (d := 3) (x := 980829254) (by decide +kernel)
  have hl1144 := log_lower (n := 1144) (d := 189) (x := 1800539156) (by decide +kernel)
  have hl2 := log_lower (n := 2) (d := 1) (x := 693147180) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at hu256 hu8 hl1144 hl2
  have hden_eq : log (256 / 63 : ℝ) + 2 * log (8 / 3 : ℝ) - log (2048 / 429 : ℝ) =
      log (1144 / 189 : ℝ) := by
    symm
    have hmul : (1144 / 189 : ℝ) = (256 / 63 : ℝ) * (8 / 3 : ℝ) ^ 2 / (2048 / 429 : ℝ) := by
      norm_num
    rw [hmul, log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_pow]
    push_cast
    ring
  have hsub_eq : log (2048 / 429 : ℝ) - log (8 / 3 : ℝ) = log (256 / 143 : ℝ) := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  have h256_143 : log (256 / 143 : ℝ) ≤ 256 / 143 - 1 := log_le_sub_one_of_pos (by norm_num)
  have hlog256_0 : 0 ≤ log (256 / 63 : ℝ) := log_nonneg (by norm_num)
  have hlog8_0 : 0 ≤ log (8 / 3 : ℝ) := log_nonneg (by norm_num)
  unfold vandermondeEvenBound
  rw [hb5, hb2, hb7, hden_eq, hsub_eq]
  apply max_lt
  · rw [div_lt_iff₀ (by push_cast; linarith)]
    push_cast
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    push_cast
    linarith

/-- Binary 10-subset-sum designs have asymptotic rate at most `0.220373` bits per coordinate. -/
public theorem ten_design_rate : Claim.ten_design_rate :=
  even_vandermonde_rate (by decide : 2 ≤ 5) (by decide : 1 ≤ 2) ten_slack

private theorem fifteen_slack : vandermondeOddBound 8 2 < 0.16507 * log 2 := by
  rcases base_vals with ⟨hb2, _, _, _, _, hb8, hb10⟩
  have huB8 := log_upper (n := 32768) (d := 6435) (x := 1627700589) (by decide +kernel)
  have hu8 := log_upper (n := 8) (d := 3) (x := 980829254) (by decide +kernel)
  have hl8 := log_lower (n := 8) (d := 3) (x := 980829252) (by decide +kernel)
  have hu360 := log_upper (n := 360) (d := 323) (x := 108451709) (by decide +kernel)
  have hl2 := log_lower (n := 2) (d := 1) (x := 693147180) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at huB8 hu8 hl8 hu360 hl2
  have hrat : log (262144 / 46189 : ℝ) - log (32768 / 6435 : ℝ) = log (360 / 323 : ℝ) := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  have hden_eq : ((8 : ℕ) - 1 : ℝ) * log (32768 / 6435 : ℝ) +
      (2 * (8 : ℕ) - 1 : ℝ) * log (8 / 3 : ℝ) -
      ((8 : ℕ) - 1 : ℝ) * log (262144 / 46189 : ℝ) =
      15 * log (8 / 3 : ℝ) - 7 * log (360 / 323 : ℝ) := by
    push_cast
    linarith [hrat]
  have hsub_eq : log (262144 / 46189 : ℝ) - log (8 / 3 : ℝ) =
      log (32768 / 6435 : ℝ) + log (360 / 323 : ℝ) - log (8 / 3 : ℝ) := by
    linarith [hrat]
  have hlogB8_0 : 0 ≤ log (32768 / 6435 : ℝ) := log_nonneg (by norm_num)
  have hlog8_0 : 0 ≤ log (8 / 3 : ℝ) := log_nonneg (by norm_num)
  unfold vandermondeOddBound
  rw [hb8, hb2, hb10, hden_eq, hsub_eq]
  apply max_lt
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    push_cast
    linarith

/-- Binary 15-subset-sum designs have asymptotic rate at most `0.16507` bits per coordinate. -/
public theorem fifteen_tests_rate : Claim.fifteen_tests_rate :=
  odd_vandermonde_rate (s := 8) (m := 2) (by decide) (by decide) fifteen_slack


/-- Unified all-order asymptotic rate upper bound for binary `h`-subset-sum designs (`h ≥ 3`),
eliminating the `+1` constant of the classical binomial Shannon-entropy bound. -/
public theorem tests_asymptotic_rate : Claim.tests_asymptotic_rate := by
  intro h r hh hr
  rcases Nat.even_or_odd' h with ⟨k, rfl | rfl⟩
  · have hk2 : 2 ≤ k := by omega
    have hle := even_bound_asymptotic_le hk2
    have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    rw [hcast] at hr
    exact even_tests_vandermonde_rate hk2 (by omega : 1 ≤ Nat.sqrt k + 1) (hle.trans_lt hr)
  · let s : ℕ := k + 1
    have hs2 : 2 ≤ s := by dsimp [s]; omega
    have hh_eq : 2 * k + 1 = 2 * s - 1 := by dsimp [s]; omega
    have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (s : ℝ) - 1 := by
      dsimp [s]
      push_cast
      ring
    rw [hcast] at hr
    obtain ⟨N, hN⟩ := odd_vandermonde_rate hs2 (by omega : 1 ≤ Nat.sqrt s + 1)
      ((odd_bound_asymptotic_le hs2).trans_lt hr)
    exact ⟨N, fun n hn A _ f hf ↦ hN n hn A f (hh_eq ▸ hf)⟩

end TruthMines.Results.VandermondeSums
