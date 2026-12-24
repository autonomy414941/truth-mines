module

public import TruthMines.Results.Green52AffineConverse.CubeIsoperimetry
public import TruthMines.Results.Green52AffineConverse.SixBitMap

/-!
# Dyadic Step-Table Existence and Uniform Fresh-Suffix Estimate

Defines the dyadic parameter schedule `(m, b, n, L, h, K_dim, N_inv, S_max)` for any codimension
`d : ℕ` and proves via finite uniform probability `uprob` that there exists a step table
`T : Fin n → AuxSpace m b` simultaneously satisfying:
1. `d`-universality of both half step sets `U₀` and `U₁`;
2. exclusion of nonzero vectors of Hamming weight at most `L` from `ker (stepOffsetMap T)`
   (`0 < wt(v) ≤ L → stepOffsetMap T v ≠ 0`);
3. for every length-`L` path of pairwise distinct formal parities starting at `0`, at least
   `112 * m` (`= 7L / 8`) vertices have fresh `b`-bit suffixes in at least `m / 2` blocks.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Results.Green52AffineConverse

/-- Large-rank threshold `R = 4096` separating the large-rank and small-rank fresh-suffix regimes. -/
@[irreducible] def rankCap : ℕ := 4096

/-- Half-threshold `R / 2 = 2048` used in the dyadic exponent schedule. -/
@[irreducible] def halfCap : ℕ := 2048

private lemma rankCap_eq : rankCap = 4096 := by unfold rankCap; rfl

private lemma halfCap_eq : halfCap = 2048 := by unfold halfCap; rfl

/-- Dyadic scale exponent `q = 4200 + d`. -/
def dyadicQ (d : ℕ) : ℕ := rankCap + 104 + d

/-- Dyadic log-factor `u = 2^q`. -/
def dyadicU (d : ℕ) : ℕ := 2 ^ dyadicQ d

/-- Block-count exponent `e_m = 2 u^2 + 7`. -/
def dyadicEm (d : ℕ) : ℕ := 2 * (dyadicU d) ^ 2 + 7

/-- Number of blocks `m = 2^{e_m} = 128 · 4^{u^2}`. -/
def dyadicM (d : ℕ) : ℕ := 2 ^ dyadicEm d

/-- Suffix bit-width `b = 8 e_m` (`2^b = m^8`). -/
def dyadicB (d : ℕ) : ℕ := 8 * dyadicEm d

/-- Total number of sampled steps `n = m · u^4`. -/
def dyadicN (d : ℕ) : ℕ := dyadicM d * (dyadicU d) ^ 4

/-- Path length `L = 128 m = 2^{2 u^2 + 14}`. -/
def dyadicL (d : ℕ) : ℕ := 128 * dyadicM d

/-- Checkpoint stride `h = 2^{e_m - q} = m / u`. -/
def dyadicH (d : ℕ) : ℕ := 2 ^ (dyadicEm d - dyadicQ d)

/-- Popularity threshold `M = 2^{2 u^2 - 4087} = L / (32 · 2^{4096})`. -/
def dyadicPopThresh (d : ℕ) : ℕ := 2 ^ (2 * (dyadicU d) ^ 2 - (rankCap - 9))

/-- Popular-span dimension cap `K_dim = 2^{4102} (2 u^2 + 14)`. -/
def dyadicKdim (d : ℕ) : ℕ := 2 ^ (rankCap + 6) * (2 * (dyadicU d) ^ 2 + 14)

/-- Inverse vertex-sampling probability `N_inv = 2^{u^2 - 2053 - q}`. -/
def dyadicNinv (d : ℕ) : ℕ := 2 ^ ((dyadicU d) ^ 2 - (halfCap + 5) - dyadicQ d)

/-- Sampled-set cardinality cap `S_max = 2^{u^2 + 2070 + q}`. -/
def dyadicSmax (d : ℕ) : ℕ := 2 ^ ((dyadicU d) ^ 2 + (halfCap + 22) + dyadicQ d)

lemma dyadicQ_le_pow (d : ℕ) : dyadicQ d ≤ 2 ^ (dyadicQ d - (rankCap + 84)) := by
  induction d with
  | zero =>
      have hsub : dyadicQ 0 - (rankCap + 84) = 20 := by
        unfold dyadicQ; have := rankCap_eq; omega
      have h0 : dyadicQ 0 = 4200 := by
        unfold dyadicQ; have := rankCap_eq; omega
      rw [hsub, h0]
      norm_num
  | succ d ih =>
      have hsub : dyadicQ (d + 1) - (rankCap + 84) = (dyadicQ d - (rankCap + 84)) + 1 := by
        unfold dyadicQ; have := rankCap_eq; omega
      rw [hsub, pow_succ']
      have hq : dyadicQ (d + 1) ≤ 2 * dyadicQ d := by
        unfold dyadicQ; have := rankCap_eq; omega
      omega

lemma dyadicQ_mul_le_U (d : ℕ) : 2 ^ (rankCap + 64) * dyadicQ d ≤ dyadicU d := by
  calc 2 ^ (rankCap + 64) * dyadicQ d
      ≤ 2 ^ (rankCap + 64) * 2 ^ (dyadicQ d - (rankCap + 84)) :=
        Nat.mul_le_mul_left _ (dyadicQ_le_pow d)
    _ = 2 ^ ((rankCap + 64) + (dyadicQ d - (rankCap + 84))) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ dyadicQ d :=
        Nat.pow_le_pow_right (by omega) (by unfold dyadicQ; have := rankCap_eq; omega)

private lemma mul_dyadicQ_le_U_pow {k : ℕ} (d : ℕ) (hk : k ≤ rankCap + 64) :
    2 ^ k * dyadicQ d ≤ dyadicU d :=
  (Nat.mul_le_mul_right (dyadicQ d) (Nat.pow_le_pow_right (by omega) hk)).trans
    (dyadicQ_mul_le_U d)

lemma dyadicU_ge_pow20 (d : ℕ) : 1048576 ≤ dyadicU d := by
  have h20 : (1048576 : ℕ) = 2 ^ 20 := by norm_num
  rw [h20]
  exact Nat.pow_le_pow_right (by omega) (by unfold dyadicQ; have := rankCap_eq; omega)

lemma dyadicU_sq_gt (d : ℕ) : 8192 + 4 * dyadicQ d < (dyadicU d) ^ 2 := by
  have hq : dyadicQ d ≤ dyadicU d := by
    have h := mul_dyadicQ_le_U_pow (k := 0) d (by omega)
    rwa [pow_zero, one_mul] at h
  have hu := dyadicU_ge_pow20 d
  nlinarith

lemma dyadic_dim_gt (d : ℕ) : d < dyadicM d * (dyadicB d + 3) := by
  have hq : d < dyadicQ d := by unfold dyadicQ; have := rankCap_eq; omega
  have hqu : dyadicQ d ≤ dyadicU d := by
    have h := mul_dyadicQ_le_U_pow (k := 0) d (by omega)
    rwa [pow_zero, one_mul] at h
  have hum : dyadicU d ≤ dyadicM d := by
    unfold dyadicU dyadicM dyadicEm
    apply Nat.pow_le_pow_right (by omega)
    have := dyadicU_sq_gt d
    omega
  have hb : 1 ≤ dyadicB d + 3 := by omega
  nlinarith

lemma dyadicM_pos (d : ℕ) : 1 ≤ dyadicM d := Nat.one_le_two_pow

lemma dyadicL_def (d : ℕ) : dyadicL d = 128 * dyadicM d := rfl

lemma dyadicL_pos (d : ℕ) : 1 ≤ dyadicL d := by
  rw [dyadicL_def]; have := dyadicM_pos d; omega

lemma dyadicH_pos (d : ℕ) : 0 < dyadicH d := Nat.one_le_two_pow

lemma dyadicU_pos (d : ℕ) : 1 ≤ dyadicU d := Nat.one_le_two_pow

lemma dyadicNinv_pos (d : ℕ) : 1 ≤ dyadicNinv d := Nat.one_le_two_pow

lemma dyadicSmax_pos (d : ℕ) : 1 ≤ dyadicSmax d := Nat.one_le_two_pow

lemma dyadicH_mul_U (d : ℕ) : dyadicH d * dyadicU d = dyadicM d := by
  unfold dyadicH dyadicU dyadicM
  rw [← pow_add]
  congr 1
  have := dyadicU_sq_gt d
  unfold dyadicEm
  omega

lemma dyadicL_eq_pow (d : ℕ) : dyadicL d = 2 ^ (2 * (dyadicU d) ^ 2 + 14) := by
  unfold dyadicL dyadicM dyadicEm
  have h128 : (128 : ℕ) = 2 ^ 7 := by norm_num
  rw [h128, ← pow_add]
  congr 1
  omega

lemma dyadicL_eq_em_pow (d : ℕ) : dyadicL d = 2 ^ (dyadicEm d + 7) := by
  unfold dyadicL dyadicM
  have h128 : (128 : ℕ) = 2 ^ 7 := by norm_num
  rw [h128, ← pow_add]
  congr 1
  omega

lemma dyadicL_le_N (d : ℕ) : dyadicL d ≤ dyadicN d := by
  unfold dyadicL dyadicN
  have hu := dyadicU_ge_pow20 d
  have hu1 : 128 ≤ dyadicU d := by omega
  have hu4 : 128 ≤ (dyadicU d) ^ 4 := hu1.trans (Nat.le_self_pow (by omega) _)
  calc 128 * dyadicM d ≤ (dyadicU d) ^ 4 * dyadicM d := Nat.mul_le_mul_right _ hu4
    _ = dyadicM d * (dyadicU d) ^ 4 := Nat.mul_comm _ _

lemma dyadic_two_H_le_N (d : ℕ) : 2 * dyadicH d ≤ dyadicN d := by
  have hhu := dyadicH_mul_U d
  have hu := dyadicU_ge_pow20 d
  have hu1 : 2 ≤ dyadicU d := by omega
  have hu5 : 2 ≤ (dyadicU d) ^ 5 := hu1.trans (Nat.le_self_pow (by omega) _)
  unfold dyadicN
  calc 2 * dyadicH d = dyadicH d * 2 := Nat.mul_comm _ _
    _ ≤ dyadicH d * (dyadicU d) ^ 5 := Nat.mul_le_mul_left _ hu5
    _ = (dyadicH d * dyadicU d) * (dyadicU d) ^ 4 := by ring
    _ = dyadicM d * (dyadicU d) ^ 4 := by rw [hhu]

lemma dyadicL_eq_checkpoints_mul_H (d : ℕ) : (128 * dyadicU d) * dyadicH d = dyadicL d := by
  calc (128 * dyadicU d) * dyadicH d = 128 * (dyadicH d * dyadicU d) := by ring
    _ = dyadicL d := by rw [dyadicH_mul_U]; rfl

lemma dyadicPopThresh_ge_two (d : ℕ) : 2 ≤ dyadicPopThresh d := by
  unfold dyadicPopThresh
  have hu := dyadicU_sq_gt d
  have hr := rankCap_eq
  have h1 : 1 ≤ 2 * (dyadicU d) ^ 2 - (rankCap - 9) := by omega
  exact le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) h1)

lemma dyadicPopThresh_mul_rankCap (d : ℕ) :
    2 ^ rankCap * dyadicPopThresh d = 4 * dyadicM d := by
  unfold dyadicPopThresh dyadicM dyadicEm
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, ← pow_add, ← pow_add]
  congr 1
  have := dyadicU_sq_gt d
  have := rankCap_eq
  omega

lemma dyadicKdim_mul_PopThresh (d : ℕ) :
    dyadicKdim d * dyadicPopThresh d = 2 * (2 * (dyadicU d) ^ 2 + 14) * dyadicL d := by
  rw [dyadicL_eq_pow]
  unfold dyadicKdim dyadicPopThresh
  calc (2 ^ (rankCap + 6) * (2 * (dyadicU d) ^ 2 + 14)) *
          2 ^ (2 * (dyadicU d) ^ 2 - (rankCap - 9))
      = (2 * (dyadicU d) ^ 2 + 14) *
          (2 ^ (rankCap + 6) * 2 ^ (2 * (dyadicU d) ^ 2 - (rankCap - 9))) := by
        rw [Nat.mul_comm (2 ^ (rankCap + 6)), Nat.mul_assoc]
    _ = (2 * (dyadicU d) ^ 2 + 14) *
          2 ^ ((rankCap + 6) + (2 * (dyadicU d) ^ 2 - (rankCap - 9))) := by
        rw [← pow_add]
    _ = (2 * (dyadicU d) ^ 2 + 14) * (2 ^ ((2 * (dyadicU d) ^ 2 + 14) + 1)) := by
        congr 2
        have := dyadicU_sq_gt d
        have := rankCap_eq
        omega
    _ = 2 * (2 * (dyadicU d) ^ 2 + 14) * 2 ^ (2 * (dyadicU d) ^ 2 + 14) := by
        rw [pow_succ' 2, ← Nat.mul_assoc, Nat.mul_comm (2 * (dyadicU d) ^ 2 + 14) 2]

lemma dyadicHit_exp (d : ℕ) :
    (dyadicNinv d) ^ 2 * (8 * (dyadicU d) ^ 2) ≤ dyadicPopThresh d / 2 := by
  have hu := dyadicU_sq_gt d
  have hr := rankCap_eq
  have hh := halfCap_eq
  have hlhs :
      (dyadicNinv d) ^ 2 * (8 * (dyadicU d) ^ 2) =
        2 ^ (2 * (dyadicU d) ^ 2 - (rankCap + 7)) := by
    have h8 : 8 * (dyadicU d) ^ 2 = 2 ^ (3 + 2 * dyadicQ d) := by
      unfold dyadicU
      have : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [this, ← pow_mul, ← pow_add, Nat.mul_comm 2]
    unfold dyadicNinv
    rw [h8, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hrhs : dyadicPopThresh d / 2 = 2 ^ (2 * (dyadicU d) ^ 2 - (rankCap - 8)) := by
    unfold dyadicPopThresh
    have hsplit : 2 * (dyadicU d) ^ 2 - (rankCap - 9) =
        (2 * (dyadicU d) ^ 2 - (rankCap - 8)) + 1 := by omega
    rw [hsplit, pow_succ, Nat.mul_div_cancel _ (by omega)]
  rw [hlhs, hrhs]
  exact Nat.pow_le_pow_right (by omega) (by omega)

lemma dyadicPairs_exp (d : ℕ) :
    2 * (2 * (dyadicU d) ^ 2 + 14) + 3 ≤ 8 * (dyadicU d) ^ 2 := by
  have := dyadicU_sq_gt d
  omega

lemma dyadicSmax_mul_Ninv (d : ℕ) : dyadicSmax d * dyadicNinv d = 8 * dyadicL d := by
  rw [dyadicL_eq_pow]
  unfold dyadicSmax dyadicNinv
  have h8 : 8 * 2 ^ (2 * (dyadicU d) ^ 2 + 14) = 2 ^ (2 * (dyadicU d) ^ 2 + 17) := by
    have : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [this, ← pow_add]
    congr 1; omega
  rw [h8, ← pow_add]
  exact congrArg (2 ^ ·) (by
    have := dyadicU_sq_gt d
    have := halfCap_eq
    omega)

lemma dyadicM_div64_mul (d : ℕ) : (dyadicM d / 64) * 64 = dyadicM d := by
  unfold dyadicM
  have hge : 6 ≤ dyadicEm d := by unfold dyadicEm; omega
  have hsplit : dyadicEm d = (dyadicEm d - 6) + 6 := by omega
  rw [hsplit, pow_add]
  have h64 : (2 : ℕ) ^ 6 = 64 := by norm_num
  rw [h64, Nat.mul_div_cancel _ (by omega)]

lemma dyadicM_div64_pos (d : ℕ) : 1 ≤ dyadicM d / 64 := by
  have hm64 := dyadicM_div64_mul d
  have hm : 64 ≤ dyadicM d := by
    unfold dyadicM
    have hge : 6 ≤ dyadicEm d := by unfold dyadicEm; omega
    exact le_trans (by norm_num : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by omega) hge)
  omega

lemma dyadicM_even (d : ℕ) : (dyadicM d / 2) * 2 = dyadicM d := by
  have h := dyadicM_div64_mul d
  omega

lemma dyadicN_even (d : ℕ) : (dyadicN d / 2) * 2 = dyadicN d := by
  unfold dyadicN
  have h := dyadicM_even d
  calc (dyadicM d * (dyadicU d) ^ 4 / 2) * 2
      = (((dyadicM d / 2) * (dyadicU d) ^ 4 * 2) / 2) * 2 := by
          congr 2
          calc dyadicM d * (dyadicU d) ^ 4
              = ((dyadicM d / 2) * 2) * (dyadicU d) ^ 4 := by rw [h]
            _ = (dyadicM d / 2) * (dyadicU d) ^ 4 * 2 := by ring
    _ = ((dyadicM d / 2) * (dyadicU d) ^ 4) * 2 := by
          rw [Nat.mul_div_cancel _ (by omega)]
    _ = dyadicM d * (dyadicU d) ^ 4 := by
          calc ((dyadicM d / 2) * (dyadicU d) ^ 4) * 2
              = ((dyadicM d / 2) * 2) * (dyadicU d) ^ 4 := by ring
            _ = dyadicM d * (dyadicU d) ^ 4 := by rw [h]

lemma dyadic_univHalf_exp (d : ℕ) :
    2 ^ d * (d * (dyadicM d * (dyadicB d + 3) + 1) + 4) ≤ dyadicN d / 2 := by
  have hneven := dyadicN_even d
  have hpow_d : 2 ^ d ≤ dyadicU d :=
    Nat.pow_le_pow_right (by omega) (by unfold dyadicQ; omega)
  have hd_lt_q : d + 4 ≤ dyadicQ d := by unfold dyadicQ; have := rankCap_eq; omega
  have h64q : 64 * dyadicQ d ≤ dyadicU d := by
    have h := mul_dyadicQ_le_U_pow (k := 6) d (by have := rankCap_eq; omega)
    have h64 : (2 : ℕ) ^ 6 = 64 := by norm_num
    rwa [h64] at h
  have hu_sq := dyadicU_sq_gt d
  have hm1 := dyadicM_pos d
  have hb3_le : dyadicB d + 4 ≤ 32 * (dyadicU d) ^ 2 := by
    unfold dyadicB dyadicEm; omega
  have hdim1_le : dyadicM d * (dyadicB d + 3) + 1 ≤ dyadicM d * (32 * (dyadicU d) ^ 2) := by
    nlinarith
  have hrHit_le :
      d * (dyadicM d * (dyadicB d + 3) + 1) + 4 ≤
        dyadicQ d * (dyadicM d * (32 * (dyadicU d) ^ 2)) := by
    have hpos : 1 ≤ dyadicM d * (32 * (dyadicU d) ^ 2) := by nlinarith
    calc d * (dyadicM d * (dyadicB d + 3) + 1) + 4
        ≤ d * (dyadicM d * (32 * (dyadicU d) ^ 2)) +
            4 * (dyadicM d * (32 * (dyadicU d) ^ 2)) := by nlinarith
      _ = (d + 4) * (dyadicM d * (32 * (dyadicU d) ^ 2)) := by ring
      _ ≤ dyadicQ d * (dyadicM d * (32 * (dyadicU d) ^ 2)) := Nat.mul_le_mul_right _ hd_lt_q
  have h2 : 2 * (2 ^ d * (d * (dyadicM d * (dyadicB d + 3) + 1) + 4)) ≤ dyadicN d := by
    calc 2 * (2 ^ d * (d * (dyadicM d * (dyadicB d + 3) + 1) + 4))
        ≤ 2 * (dyadicU d * (dyadicQ d * (dyadicM d * (32 * (dyadicU d) ^ 2)))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hpow_d hrHit_le)
      _ = dyadicM d * (dyadicU d) ^ 3 * (64 * dyadicQ d) := by ring
      _ ≤ dyadicM d * (dyadicU d) ^ 3 * dyadicU d := Nat.mul_le_mul_left _ h64q
      _ = dyadicN d := by unfold dyadicN; ring
  omega

lemma dyadic_kernel_ratio (d : ℕ) :
    4 * dyadicN d ≤ 2 ^ (4 * dyadicQ d) * dyadicL d := by
  have hu4 : (dyadicU d) ^ 4 = 2 ^ (4 * dyadicQ d) := by
    unfold dyadicU; rw [← pow_mul, Nat.mul_comm]
  unfold dyadicN dyadicL
  rw [hu4]
  set P := 2 ^ (4 * dyadicQ d)
  have h1 : 4 * (dyadicM d * P) ≤ P * (128 * dyadicM d) := by nlinarith [dyadicM_pos d]
  exact h1

lemma dyadic_kernel_margin (d : ℕ) :
    512 * dyadicQ d * dyadicM d + 4 ≤ dyadicM d * (dyadicB d + 3) := by
  have hu_sq := dyadicU_sq_gt d
  have hm1 := dyadicM_pos d
  have h32q : 32 * dyadicQ d ≤ (dyadicU d) ^ 2 := by
    have h1 : 32 * dyadicQ d ≤ dyadicU d := by
      have h := mul_dyadicQ_le_U_pow (k := 5) d (by have := rankCap_eq; omega)
      have h32 : (2 : ℕ) ^ 5 = 32 := by norm_num
      rwa [h32] at h
    exact h1.trans (Nat.le_self_pow (by omega) _)
  have h512 : 512 * dyadicQ d + 4 ≤ dyadicB d + 3 := by
    unfold dyadicB dyadicEm; omega
  nlinarith

lemma dyadic_largeRank_exp (d : ℕ) :
    2 * rankCap * (dyadicEm d + 7) + 5 * rankCap * dyadicEm d ≤ rankCap * dyadicB d := by
  have hem : 15 ≤ dyadicEm d := by
    have := dyadicU_sq_gt d; unfold dyadicEm; omega
  have hr : 0 < rankCap := by have := rankCap_eq; omega
  unfold dyadicB
  nlinarith

lemma dyadic_largeRank_prod_exp (d : ℕ) :
    (5 * rankCap * dyadicEm d) * (dyadicM d / 64) = 320 * dyadicEm d * dyadicM d := by
  have hm64 := dyadicM_div64_mul d
  have hr64 : rankCap = 64 * 64 := by rw [rankCap_eq]
  calc (5 * rankCap * dyadicEm d) * (dyadicM d / 64)
      = (5 * (64 * 64) * dyadicEm d) * (dyadicM d / 64) := by rw [hr64]
    _ = 320 * dyadicEm d * ((dyadicM d / 64) * 64) := by ring
    _ = 320 * dyadicEm d * dyadicM d := by rw [hm64]

lemma dyadicN_eq_pow (d : ℕ) : dyadicN d = 2 ^ (dyadicEm d + 4 * dyadicQ d) := by
  unfold dyadicN dyadicM dyadicU
  rw [← pow_mul, ← pow_add, Nat.mul_comm 4]

lemma dyadicN_le_two_em (d : ℕ) : dyadicN d ≤ 2 ^ (2 * dyadicEm d) := by
  rw [dyadicN_eq_pow]
  apply Nat.pow_le_pow_right (by omega)
  have := dyadicU_sq_gt d
  unfold dyadicEm
  omega

lemma dyadic_largeRank_margin (d : ℕ) :
    (256 * dyadicEm d * dyadicM d + dyadicM d) + 4 ≤ 320 * dyadicEm d * dyadicM d := by
  have hm1 := dyadicM_pos d
  have hem7 : 7 ≤ dyadicEm d := by unfold dyadicEm; omega
  nlinarith

lemma dyadicSmax_sq (d : ℕ) :
    (dyadicSmax d) ^ 2 = 2 ^ (2 * (dyadicU d) ^ 2 + (rankCap + 44) + 2 * dyadicQ d) := by
  unfold dyadicSmax
  rw [← pow_mul]
  congr 1
  have := rankCap_eq
  have := halfCap_eq
  omega

lemma dyadic_smallRank_block_exp (d : ℕ) :
    (2 * (dyadicU d) ^ 2 + (rankCap + 44) + 2 * dyadicQ d) + 13 * (dyadicU d) ^ 2 ≤
      dyadicB d := by
  have := dyadicU_sq_gt d
  have := rankCap_eq
  unfold dyadicB dyadicEm
  omega

lemma dyadic_listCode_fac1_exp (d : ℕ) :
    (512 * dyadicQ d * dyadicM d) * (128 * dyadicU d) ≤ (dyadicM d / 64) * (dyadicU d) ^ 2 := by
  have hm64 := dyadicM_div64_mul d
  have hpow : (65536 * 64) * dyadicQ d ≤ dyadicU d := by
    have h := mul_dyadicQ_le_U_pow (k := 22) d (by have := rankCap_eq; omega)
    have h1 : (2 : ℕ) ^ 22 = 65536 * 64 := by norm_num
    rwa [h1] at h
  calc (512 * dyadicQ d * dyadicM d) * (128 * dyadicU d)
      = 512 * dyadicQ d * ((dyadicM d / 64) * 64) * (128 * dyadicU d) := by
          conv_lhs => rw [← hm64]
    _ = (dyadicM d / 64) * dyadicU d * ((65536 * 64) * dyadicQ d) := by ring
    _ ≤ (dyadicM d / 64) * dyadicU d * dyadicU d := Nat.mul_le_mul_left _ hpow
    _ = (dyadicM d / 64) * (dyadicU d) ^ 2 := by ring

lemma dyadic_listCode_fac2_ratio (d : ℕ) :
    4 * dyadicN d ≤ 2 ^ (6 * dyadicQ d) * (2 * dyadicH d) := by
  have hhu := dyadicH_mul_U d
  have hu5 : 2 * (dyadicU d) ^ 5 ≤ 2 ^ (6 * dyadicQ d) := by
    have h2 : 2 ≤ dyadicU d := by have := dyadicU_ge_pow20 d; omega
    calc 2 * (dyadicU d) ^ 5 ≤ dyadicU d * (dyadicU d) ^ 5 := Nat.mul_le_mul h2 (le_refl _)
      _ = 2 ^ (6 * dyadicQ d) := by
          unfold dyadicU; rw [← pow_mul, ← pow_add]; congr 1; omega
  calc 4 * dyadicN d
      = 2 * dyadicH d * (2 * (dyadicU d) ^ 5) := by
          unfold dyadicN; rw [← hhu]; ring
    _ ≤ 2 * dyadicH d * 2 ^ (6 * dyadicQ d) := Nat.mul_le_mul_left _ hu5
    _ = 2 ^ (6 * dyadicQ d) * (2 * dyadicH d) := Nat.mul_comm _ _

lemma dyadic_128U_le_pow2Q (d : ℕ) : 128 * dyadicU d ≤ 2 ^ (2 * dyadicQ d) := by
  have h128 : 128 ≤ dyadicU d := le_trans (by norm_num) (dyadicU_ge_pow20 d)
  calc 128 * dyadicU d ≤ dyadicU d * dyadicU d := Nat.mul_le_mul_right _ h128
    _ = 2 ^ (2 * dyadicQ d) := by unfold dyadicU; rw [← pow_add]; congr 1; omega

private lemma dyadicKdim_le_mul_sq (d : ℕ) :
    dyadicKdim d ≤ 2 ^ (rankCap + 8) * (dyadicU d) ^ 2 := by
  have hu_sq := dyadicU_sq_gt d
  have h1 : 2 * (dyadicU d) ^ 2 + 14 ≤ 4 * (dyadicU d) ^ 2 := by omega
  unfold dyadicKdim
  calc 2 ^ (rankCap + 6) * (2 * (dyadicU d) ^ 2 + 14)
      ≤ 2 ^ (rankCap + 6) * (4 * (dyadicU d) ^ 2) := Nat.mul_le_mul_left _ h1
    _ = (2 ^ (rankCap + 6) * 2 ^ 2) * (dyadicU d) ^ 2 := by
        have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
        rw [h4, Nat.mul_assoc]
    _ = 2 ^ (rankCap + 8) * (dyadicU d) ^ 2 := by
        rw [← pow_add]

lemma dyadic_listCode_fac2_exp (d : ℕ) :
    (16 * dyadicQ d * dyadicH d) * dyadicKdim d ≤ (dyadicM d / 64) * (dyadicU d) ^ 2 := by
  have hm64 := dyadicM_div64_mul d
  have hhu := dyadicH_mul_U d
  have hK_le := dyadicKdim_le_mul_sq d
  have hpow_q : 2 ^ (rankCap + 18) * dyadicQ d ≤ dyadicU d :=
    mul_dyadicQ_le_U_pow (k := rankCap + 18) d (by omega)
  have h16 : 64 * (16 * 2 ^ (rankCap + 8)) = 2 ^ (rankCap + 18) := by
    have h1024 : (64 * 16 : ℕ) = 2 ^ 10 := by norm_num
    rw [← Nat.mul_assoc, h1024, ← pow_add]
    congr 1; omega
  set P := 2 ^ (rankCap + 8)
  calc (16 * dyadicQ d * dyadicH d) * dyadicKdim d
      ≤ (16 * dyadicQ d * dyadicH d) * (P * (dyadicU d) ^ 2) :=
        Nat.mul_le_mul_left _ hK_le
    _ = (dyadicH d * dyadicU d) * dyadicU d * (16 * P * dyadicQ d) := by ring
    _ = dyadicM d * dyadicU d * (16 * P * dyadicQ d) := by rw [hhu]
    _ = (dyadicM d / 64) * dyadicU d * ((64 * (16 * P)) * dyadicQ d) := by
        conv_lhs => rw [← hm64]
        ring
    _ = (dyadicM d / 64) * dyadicU d * (2 ^ (rankCap + 18) * dyadicQ d) := by dsimp [P]; rw [h16]
    _ ≤ (dyadicM d / 64) * dyadicU d * dyadicU d := Nat.mul_le_mul_left _ hpow_q
    _ = (dyadicM d / 64) * (dyadicU d) ^ 2 := by ring

lemma dyadic_listCode_fac3_exp (d : ℕ) : dyadicSmax d * dyadicKdim d ≤ dyadicM d := by
  have hu_sq := dyadicU_sq_gt d
  have hK_pow : dyadicKdim d ≤ 2 ^ ((rankCap + 8) + 2 * dyadicQ d) := by
    have h1 := dyadicKdim_le_mul_sq d
    have hu2 : (dyadicU d) ^ 2 = 2 ^ (2 * dyadicQ d) := by
      unfold dyadicU; rw [← pow_mul, Nat.mul_comm]
    rwa [hu2, ← pow_add] at h1
  unfold dyadicSmax dyadicM dyadicEm
  calc 2 ^ ((dyadicU d) ^ 2 + (halfCap + 22) + dyadicQ d) * dyadicKdim d
      ≤ 2 ^ ((dyadicU d) ^ 2 + (halfCap + 22) + dyadicQ d) *
          2 ^ ((rankCap + 8) + 2 * dyadicQ d) :=
        Nat.mul_le_mul_left _ hK_pow
    _ = 2 ^ (((dyadicU d) ^ 2 + (halfCap + 22) + dyadicQ d) +
          ((rankCap + 8) + 2 * dyadicQ d)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (2 * (dyadicU d) ^ 2 + 7) :=
        Nat.pow_le_pow_right (by omega)
          (by have := rankCap_eq; have := halfCap_eq; omega)

lemma dyadic_smallRank_margin (d : ℕ) :
    ((dyadicM d / 32) * (dyadicU d) ^ 2 + 2 * dyadicM d) + 4 ≤
      (dyadicM d / 8) * (dyadicU d) ^ 2 := by
  have hm64 := dyadicM_div64_mul d
  have hmpos := dyadicM_div64_pos d
  have hu_sq := dyadicU_sq_gt d
  set k64 := dyadicM d / 64
  have hm32 : dyadicM d / 32 = 2 * k64 := by omega
  have hm8 : dyadicM d / 8 = 8 * k64 := by omega
  have hm_eq : dyadicM d = 64 * k64 := by omega
  rw [hm32, hm8, hm_eq]
  nlinarith

lemma dyadic_central_num (d : ℕ) : 2 * (18 * d) + 1 ≤ 2 ^ dyadicQ d := by
  have hdq : 2 * (18 * d) + 1 ≤ 36 * dyadicQ d := by
    unfold dyadicQ; have := rankCap_eq; omega
  have hqu : 36 * dyadicQ d ≤ dyadicU d := by
    have h := mul_dyadicQ_le_U_pow (k := 6) d (by have := rankCap_eq; omega)
    have h64 : (2 : ℕ) ^ 6 = 64 := by norm_num
    rw [h64] at h
    have : 36 * dyadicQ d ≤ 64 * dyadicQ d := Nat.mul_le_mul_right _ (by omega)
    exact this.trans h
  exact hdq.trans hqu

lemma dyadicM_div2_eq_pow (d : ℕ) : dyadicM d / 2 = 2 ^ (dyadicEm d - 1) := by
  have hsplit : dyadicEm d = (dyadicEm d - 1) + 1 := by unfold dyadicEm; omega
  have hm_eq : dyadicM d = 2 ^ ((dyadicEm d - 1) + 1) := by
    unfold dyadicM; exact congrArg (2 ^ ·) hsplit
  rw [hm_eq, pow_succ, Nat.mul_div_cancel _ (by omega)]

lemma dyadic_two_Q_le_em_sub1 (d : ℕ) : 2 * dyadicQ d ≤ dyadicEm d - 1 := by
  have := dyadicU_sq_gt d
  unfold dyadicEm
  omega

lemma dyadic_central_union_exp (d : ℕ) :
    dyadicM d * (dyadicB d + 3) + (dyadicEm d + 4 * dyadicQ d) * dyadicL d =
      (136 * dyadicEm d + 512 * dyadicQ d + 3) * dyadicM d := by
  unfold dyadicB dyadicL
  ring

lemma dyadic_central_margin (d : ℕ) :
    (136 * dyadicEm d + 512 * dyadicQ d + 3) * dyadicM d + 4 ≤
      168 * (dyadicEm d - 1 - 2 * dyadicQ d) * dyadicM d := by
  have hm1 := dyadicM_pos d
  have hu_sq := dyadicU_sq_gt d
  have h32q : 32 * dyadicQ d ≤ (dyadicU d) ^ 2 := by
    have h1 : 32 * dyadicQ d ≤ dyadicU d := by
      have h := mul_dyadicQ_le_U_pow (k := 5) d (by have := rankCap_eq; omega)
      have h32 : (2 : ℕ) ^ 5 = 32 := by norm_num
      rwa [h32] at h
    exact h1.trans (Nat.le_self_pow (by omega) _)
  have hcoef : (136 * dyadicEm d + 512 * dyadicQ d + 3) + 4 ≤
      168 * (dyadicEm d - 1 - 2 * dyadicQ d) := by
    unfold dyadicEm; omega
  calc (136 * dyadicEm d + 512 * dyadicQ d + 3) * dyadicM d + 4
      ≤ (136 * dyadicEm d + 512 * dyadicQ d + 3) * dyadicM d + 4 * dyadicM d := by nlinarith
    _ = ((136 * dyadicEm d + 512 * dyadicQ d + 3) + 4) * dyadicM d := by ring
    _ ≤ (168 * (dyadicEm d - 1 - 2 * dyadicQ d)) * dyadicM d := Nat.mul_le_mul_right _ hcoef

attribute [irreducible]
  dyadicQ dyadicU dyadicEm dyadicM dyadicB dyadicN dyadicL dyadicH
  dyadicPopThresh dyadicKdim dyadicNinv dyadicSmax

/-- Half step sets `U₀` (indices `< n / 2`) and `U₁` (indices `≥ n / 2`) of a step table `T`. -/
def stepSetHalf {n m b : ℕ} (T : Fin n → AuxSpace m b) (idx : Fin 2) : Set (AuxSpace m b) :=
  if idx.1 = 0 then
    {w | ∃ k : Fin n, k.1 < n / 2 ∧ T k = w}
  else
    {w | ∃ k : Fin n, n / 2 ≤ k.1 ∧ T k = w}

/-- Prescribed edge parity bit `0` on the first `n / 2` step indices and `1` on the rest. -/
def edgeParityBit (n : ℕ) (k : Fin n) : ZMod 2 :=
  if k.1 < n / 2 then 0 else 1

/-- Linear map sending a formal parity `v ∈ 𝔽₂^n` to its actual offset `∑ k, v_k · T_k ∈ W`. -/
def stepOffsetMap {n m b : ℕ} (T : Fin n → AuxSpace m b) :
    BinaryCube n →ₗ[ZMod 2] AuxSpace m b where
  toFun v := ∑ k : Fin n, v k • T k
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

lemma stepOffsetMap_single {n m b : ℕ} (T : Fin n → AuxSpace m b) (k : Fin n) :
    stepOffsetMap T (Pi.single k 1) = T k := by
  change ∑ j : Fin n, (Pi.single k (1 : ZMod 2) : BinaryCube n) j • T j = T k
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [Pi.single_eq_of_ne hjk]
  · simp

/-- Linear map sending a formal parity `v ∈ 𝔽₂^n` to its `b`-bit suffix in block `i : Fin m`. -/
def blockSuffixLinear {n m b : ℕ} (T : Fin n → AuxSpace m b) (i : Fin m) :
    BinaryCube n →ₗ[ZMod 2] BinaryCube b where
  toFun v := ∑ k : Fin n, v k • (T k i).2
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

lemma stepOffsetMap_snd_eq_blockSuffix {n m b : ℕ} (T : Fin n → AuxSpace m b)
    (v : BinaryCube n) (i : Fin m) :
    (stepOffsetMap T v i).2 = blockSuffixLinear T i v := by
  change ((∑ k : Fin n, v k • T k) i).2 = ∑ k : Fin n, v k • (T k i).2
  rw [Finset.sum_apply, Prod.snd_sum]
  rfl

/-- Formal parity in `𝔽₂^n` at step time `t : ℕ` along a step-index word `w : Fin K → Fin n`. -/
def formalParityNat {n K : ℕ} (w : Fin K → Fin n) : ℕ → BinaryCube n
  | 0 => 0
  | t + 1 =>
      if ht : t < K then
        formalParityNat w t + Pi.single (w ⟨t, ht⟩) (1 : ZMod 2)
      else
        formalParityNat w t

/-- The `t`-th path vertex (`t : Fin L`) in `𝔽₂^n` of a length-`L` step word `w : Fin L → Fin n`. -/
def pathVertex {n L : ℕ} (w : Fin L → Fin n) (t : Fin L) : BinaryCube n :=
  formalParityNat w t.1

lemma hammingWeight_add_le {n : ℕ} (u v : BinaryCube n) :
    hammingWeight (u + v) ≤ hammingWeight u + hammingWeight v := by
  unfold hammingWeight
  have hsub : Finset.univ.filter (fun i : Fin n => (u + v) i ≠ 0) ⊆
      Finset.univ.filter (fun i : Fin n => u i ≠ 0) ∪
        Finset.univ.filter (fun i : Fin n => v i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hi ⊢
    by_contra! hboth
    rw [hboth.1, hboth.2, add_zero] at hi
    exact hi rfl
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma hammingWeight_single_le_one {n : ℕ} (k : Fin n) :
    hammingWeight (Pi.single k (1 : ZMod 2) : BinaryCube n) ≤ 1 := by
  unfold hammingWeight
  have hsub : Finset.univ.filter (fun i : Fin n =>
      (Pi.single k (1 : ZMod 2) : BinaryCube n) i ≠ 0) ⊆ {k} := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
    by_contra hik
    exact hi (Pi.single_eq_of_ne hik _)
  exact (Finset.card_le_card hsub).trans (by simp)

lemma hammingWeight_formalParityNat_diff_le {n K : ℕ} (w : Fin K → Fin n) (t : ℕ) :
    ∀ s : ℕ, hammingWeight (formalParityNat w (t + s) + formalParityNat w t) ≤ s
  | 0 => by
      simp only [Nat.add_zero, vec_add_self, hammingWeight]
      simp
  | s + 1 => by
      rw [← Nat.add_assoc, formalParityNat]
      split_ifs with hts
      · have hrew : (formalParityNat w (t + s) + Pi.single (w ⟨t + s, hts⟩) 1) +
            formalParityNat w t =
            (formalParityNat w (t + s) + formalParityNat w t) +
              Pi.single (w ⟨t + s, hts⟩) 1 := by abel
        rw [hrew]
        exact (hammingWeight_add_le _ _).trans
          (Nat.add_le_add (hammingWeight_formalParityNat_diff_le w t s)
            (hammingWeight_single_le_one _))
      · exact (hammingWeight_formalParityNat_diff_le w t s).trans (Nat.le_succ s)

lemma hammingWeight_formalParityNat_le {n K : ℕ} (w : Fin K → Fin n) (s : ℕ) :
    hammingWeight (formalParityNat w s) ≤ s := by
  have h := hammingWeight_formalParityNat_diff_le w 0 s
  simpa [formalParityNat] using h

/-- Suffix freshness of `(t, i)` under `T` along `w`: block `i`'s suffix at time `t` differs from
its suffixes at all earlier times `s < t`. -/
def isFreshAt {n m b L : ℕ} (T : Fin n → AuxSpace m b) (w : Fin L → Fin n)
    (t : Fin L) (i : Fin m) : Prop :=
  ∀ s : Fin L, s.1 < t.1 →
    blockSuffixLinear T i (pathVertex w t) ≠ blockSuffixLinear T i (pathVertex w s)

instance instDecidableIsFreshAt {n m b L : ℕ} (T : Fin n → AuxSpace m b)
    (w : Fin L → Fin n) (t : Fin L) (i : Fin m) : Decidable (isFreshAt T w t i) := by
  unfold isFreshAt
  infer_instance

/-- Vertex `t` is `m / 2`-block-fresh if at least `m / 2` blocks are fresh at time `t`. -/
def isFreshVertex {n m b L : ℕ} (T : Fin n → AuxSpace m b) (w : Fin L → Fin n) (t : Fin L) : Prop :=
  m / 2 ≤ (Finset.univ.filter (fun i : Fin m => isFreshAt T w t i)).card

instance instDecidableIsFreshVertex {n m b L : ℕ} (T : Fin n → AuxSpace m b)
    (w : Fin L → Fin n) (t : Fin L) : Decidable (isFreshVertex T w t) := by
  unfold isFreshVertex
  infer_instance

/-- Fast congruence bridging any two `DecidablePred` instances on `Finset.filter`. -/
lemma card_filter_congr_inst {α : Type*} (s : Finset α) (p : α → Prop)
    (inst₁ inst₂ : DecidablePred p) :
    (@Finset.filter α p inst₁ s).card = (@Finset.filter α p inst₂ s).card :=
  congrArg Finset.card (@Finset.filter_congr α p p inst₁ inst₂ s (fun _ _ => Iff.rfl))

/-- Deterministic goodness properties required of the sampled step table `T`. -/
def GoodStepTable (d : ℕ) (T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d)) : Prop :=
  (∀ idx : Fin 2, IsUniversalOn d (stepSetHalf T idx)) ∧
  (∀ v : BinaryCube (dyadicN d), v ≠ 0 → hammingWeight v ≤ dyadicL d → stepOffsetMap T v ≠ 0) ∧
  (∀ w : Fin (dyadicL d) → Fin (dyadicN d),
    Function.Injective (pathVertex w) →
    112 * dyadicM d ≤
      (Finset.univ.filter (fun t : Fin (dyadicL d) => isFreshVertex T w t)).card)

private lemma two_pow_mul_half_pow_add_four (A : ℕ) :
    (2 : ℝ) ^ A * (1 / 2 : ℝ) ^ (A + 4) = 1 / 16 := by
  rw [pow_add (1 / 2 : ℝ) A 4, ← mul_assoc, ← mul_pow]
  norm_num

private lemma two_pow_mul_half_pow_add (A B : ℕ) :
    (2 : ℝ) ^ A * (1 / 2 : ℝ) ^ (A + B) = (1 / 2 : ℝ) ^ B := by
  rw [pow_add (1 / 2 : ℝ) A B, ← mul_assoc, ← mul_pow]
  norm_num

private lemma two_pow_div_two_pow_add (A B : ℕ) :
    (2 : ℝ) ^ A / (2 : ℝ) ^ (A + B) = (1 / 2 : ℝ) ^ B := by
  rw [pow_add (2 : ℝ) A B, div_mul_eq_div_div, div_self (by positivity), one_div_pow]

private lemma finset_prod_le_pow {ι : Type*} [DecidableEq ι] (B : Finset ι)
    (f : ι → ℝ) {p : ℝ} (hp : 0 ≤ p) (hf0 : ∀ i ∈ B, 0 ≤ f i) (hf : ∀ i ∈ B, f i ≤ p) :
    ∏ i ∈ B, f i ≤ p ^ B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      have ha_le : f a ≤ p := hf a (Finset.mem_insert_self a s)
      have hs_le : ∏ i ∈ s, f i ≤ p ^ s.card :=
        ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
           (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul ha_le hs_le hs_nn hp

private lemma uprob_fst_prod {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (Q : A → Prop) :
    uprob (fun p : A × B => Q p.1) = uprob Q := by
  classical
  rw [uprob_eq_subtype_div, uprob_eq_subtype_div, Fintype.card_prod]
  have e : {p : A × B // Q p.1} ≃ {a : A // Q a} × B :=
    { toFun := fun ⟨⟨a, b⟩, h⟩ => (⟨a, h⟩, b)
      invFun := fun (⟨a, h⟩, b) => ⟨(a, b), h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun (⟨_, _⟩, _) => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod]
  have hB : (Fintype.card B : ℝ) ≠ 0 := by positivity
  push_cast
  exact mul_div_mul_right _ _ hB

private lemma uprob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    uprob (fun _ : Ω => True) = 1 := by
  classical
  rw [uprob_eq_filter_div, Finset.filter_true, Finset.card_univ]
  exact div_self (by positivity)

private lemma uprob_sub_prod_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (B : Finset ι) (Q : (i : ι) → α i → Prop) {p : ℝ} (hp : 0 ≤ p)
    (hQ : ∀ i ∈ B, uprob (Q i) ≤ p) :
    uprob (fun f : (i : ι) → α i => ∀ i ∈ B, Q i (f i)) ≤ p ^ B.card := by
  let P : (i : ι) → α i → Prop := fun i a => if i ∈ B then Q i a else True
  have heq : (fun f : (i : ι) → α i => ∀ i ∈ B, Q i (f i)) =
      (fun f : (i : ι) → α i => ∀ i, P i (f i)) := by
    ext f
    constructor
    · intro hf i
      by_cases hi : i ∈ B
      · simp only [P, hi, ↓reduceIte]; exact hf i hi
      · simp only [P, hi, ↓reduceIte]
    · intro hf i hi
      have hfi := hf i
      simpa [P, hi] using hfi
  have hfactor : ∀ i : ι, uprob (P i) = if i ∈ B then uprob (Q i) else 1 := by
    intro i
    by_cases hi : i ∈ B
    · have hPi : P i = Q i := by funext a; simp [P, hi]
      simp only [hi, ↓reduceIte, hPi]
    · have hPi : P i = (fun _ => True) := by funext a; simp [P, hi]
      simp only [hi, ↓reduceIte, hPi, uprob_true]
  rw [heq, uprob_forall_pi]
  simp_rw [hfactor]
  rw [Finset.prod_ite_mem, Finset.univ_inter]
  exact finset_prod_le_pow B (fun i => uprob (Q i)) hp (fun i _ => uprob_nonneg (Q i)) hQ

private lemma evalBits_surjective {n R : ℕ} (g : Fin R → BinaryCube n)
    (hg : LinearIndependent (ZMod 2) g) :
    let evalBits : BinaryCube n →ₗ[ZMod 2] BinaryCube R :=
      { toFun := fun z j => ∑ k : Fin n, g j k * z k
        map_add' := fun u v => by
          ext j; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u => by
          ext j; simp [Finset.mul_sum, mul_left_comm] }
    Function.Surjective evalBits := by
  classical
  intro evalBits
  by_contra hnot
  unfold Function.Surjective at hnot
  push Not at hnot
  rcases hnot with ⟨y₀, hy₀⟩
  let S : Submodule (ZMod 2) (BinaryCube R) := LinearMap.range evalBits
  have hy₀_not : y₀ ∉ S := fun hmem => by
    rcases LinearMap.mem_range.mp hmem with ⟨z, hz⟩
    exact hy₀ z hz
  have hmkQ_ne : S.mkQ y₀ ≠ 0 := fun h0 =>
    hy₀_not ((Submodule.Quotient.mk_eq_zero S).mp h0)
  let BQ := Module.finBasis (ZMod 2) (BinaryCube R ⧸ S)
  have hex_idx : ∃ idx, BQ.repr (S.mkQ y₀) idx ≠ 0 := by
    by_contra! hall
    have hsum := BQ.sum_repr (S.mkQ y₀)
    have hzero : (∑ idx, BQ.repr (S.mkQ y₀) idx • BQ idx) = 0 := by
      apply Finset.sum_eq_zero
      intro idx _
      rw [hall idx, zero_smul]
    exact hmkQ_ne (hsum.symm.trans hzero)
  rcases hex_idx with ⟨idx₀, hidx₀⟩
  let ψ : BinaryCube R →ₗ[ZMod 2] ZMod 2 :=
    (Finsupp.lapply idx₀).comp (BQ.repr.toLinearMap.comp S.mkQ)
  have hψ_y₀ : ψ y₀ ≠ 0 := hidx₀
  have hψ_kill : ∀ z : BinaryCube n, ψ (evalBits z) = 0 := by
    intro z
    have hmem : evalBits z ∈ S := LinearMap.mem_range_self evalBits z
    have hq0 : S.mkQ (evalBits z) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hmem
    change BQ.repr (S.mkQ (evalBits z)) idx₀ = 0
    rw [hq0, map_zero]
    rfl
  let a : Fin R → ZMod 2 := fun j => ψ (Pi.single j 1)
  have ha_ne : ∃ j : Fin R, a j ≠ 0 := by
    by_contra! ha0
    have hy₀_decomp : y₀ = ∑ j : Fin R, y₀ j • (Pi.single j (1 : ZMod 2) : BinaryCube R) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro j' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · simp
    have h0 : ψ y₀ = 0 := by
      rw [hy₀_decomp, map_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [map_smul, show ψ (Pi.single j 1) = a j from rfl, ha0 j, smul_zero]
    exact hψ_y₀ h0
  have hlin_zero : ∑ j : Fin R, a j • g j = 0 := by
    ext k
    rw [Finset.sum_apply, Pi.zero_apply]
    have heval_single : evalBits (Pi.single k (1 : ZMod 2)) =
        ∑ j : Fin R, g j k • (Pi.single j (1 : ZMod 2) : BinaryCube R) := by
      ext j
      dsimp [evalBits]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro j' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · simp
      · intro k' _ hne; simp [Pi.single_eq_of_ne hne]
      · simp
    have h0 := hψ_kill (Pi.single k 1)
    rw [heval_single, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    change a j * g j k = g j k * a j
    ring
  rcases ha_ne with ⟨j₀, hj₀⟩
  exact hj₀ (Fintype.linearIndependent_iff.mp hg a hlin_zero j₀)

private lemma evalBlocks_surjective {n R b : ℕ} (g : Fin R → BinaryCube n)
    (hg : LinearIndependent (ZMod 2) g) :
    let Φ : (Fin n → BinaryCube b) →+ (Fin R → BinaryCube b) :=
      { toFun := fun Z j => ∑ k : Fin n, g j k • Z k
        map_zero' := by ext j l; simp
        map_add' := fun Z₁ Z₂ => by
          ext j l; simp [Finset.sum_apply, Finset.sum_add_distrib] }
    Function.Surjective Φ := by
  intro Φ Y
  have hbits := evalBits_surjective g hg
  dsimp only at hbits
  have hex : ∀ l : Fin b, ∃ z : BinaryCube n, ∀ j : Fin R, (∑ k : Fin n, g j k * z k) = Y j l := by
    intro l
    obtain ⟨z, hz⟩ := hbits (fun j => Y j l)
    exact ⟨z, fun j => congrFun hz j⟩
  choose z hz using hex
  refine ⟨fun k l => z l k, ?_⟩
  ext j l
  dsimp [Φ]
  rw [Finset.sum_apply]
  simpa using hz l j

private lemma uprob_not_universalHalf_le (d : ℕ) (idx : Fin 2) :
    uprob (fun T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d) =>
      ¬ IsUniversalOn d (stepSetHalf T idx)) ≤ 1 / 16 := by
  classical
  let dim := dyadicM d * (dyadicB d + 3)
  have hfinrank : Module.finrank (ZMod 2) (AuxSpace (dyadicM d) (dyadicB d)) = dim := by
    simp [AuxSpace, AuxBlock, BinaryCube, dim, Module.finrank_pi_fintype,
      Module.finrank_prod, Nat.add_comm]
  let eAux : AuxSpace (dyadicM d) (dyadicB d) ≃ₗ[ZMod 2] BinaryCube dim :=
    (Module.finBasisOfFinrankEq (ZMod 2) (AuxSpace (dyadicM d) (dyadicB d)) hfinrank).equivFun
  let matLin (mat : Fin dim → BinaryCube d) :
      AuxSpace (dyadicM d) (dyadicB d) →ₗ[ZMod 2] BinaryCube d :=
    { toFun := fun z => ∑ j : Fin dim, eAux z j • mat j
      map_add' := fun z₁ z₂ => by
        simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  let IdxType := (Fin dim → BinaryCube d) × BinaryCube d
  let MissPair (p : IdxType) (T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d)) : Prop :=
    (∃ x : AuxSpace (dyadicM d) (dyadicB d), matLin p.1 x = p.2) ∧
      ∀ u ∈ stepSetHalf T idx, matLin p.1 u ≠ p.2
  have hsub_event : ∀ T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d),
      ¬ IsUniversalOn d (stepSetHalf T idx) → ∃ p : IdxType, MissPair p T := by
    intro T hnot
    unfold IsUniversalOn at hnot
    push Not at hnot
    rcases hnot with ⟨L, x, hmiss⟩
    let mat : Fin dim → BinaryCube d := fun j => L (eAux.symm (Pi.single j 1))
    have hmat_eq : ∀ z : AuxSpace (dyadicM d) (dyadicB d), matLin mat z = L z := by
      intro z
      have hz : eAux z = ∑ j : Fin dim, eAux z j • (Pi.single j (1 : ZMod 2) : BinaryCube dim) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro j' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · simp
      have hz' : z = ∑ j : Fin dim, eAux z j • eAux.symm (Pi.single j 1) := by
        calc z = eAux.symm (eAux z) := (eAux.symm_apply_apply z).symm
          _ = eAux.symm (∑ j : Fin dim, eAux z j • Pi.single j 1) := congrArg eAux.symm hz
          _ = ∑ j : Fin dim, eAux z j • eAux.symm (Pi.single j 1) := by
              rw [map_sum]; simp [map_smul]
      conv_rhs => rw [hz']
      rw [map_sum]
      simp [matLin, mat, map_smul]
    refine ⟨(mat, L x), ⟨x, hmat_eq x⟩, ?_⟩
    intro u hu
    rw [hmat_eq u]
    exact hmiss u hu
  let rHit := d * (dim + 1) + 4
  have hexp_half : 2 ^ d * rHit ≤ dyadicN d / 2 := dyadic_univHalf_exp d
  have hHalf_prob : ∀ p : IdxType, uprob (MissPair p) ≤ (1 / 2 : ℝ) ^ rHit := by
    intro p
    by_cases hex : ∃ x : AuxSpace (dyadicM d) (dyadicB d), matLin p.1 x = p.2
    · rcases hex with ⟨x₀, hx₀⟩
      let Bidx : Finset (Fin (dyadicN d)) :=
        if idx.1 = 0 then
          Finset.univ.filter (fun k : Fin (dyadicN d) => k.1 < dyadicN d / 2)
        else
          Finset.univ.filter (fun k : Fin (dyadicN d) => dyadicN d / 2 ≤ k.1)
      have hBidx_card : Bidx.card = dyadicN d / 2 := by
        have hneven := dyadicN_even d
        have hn_half_le : dyadicN d / 2 ≤ dyadicN d := by omega
        dsimp [Bidx]
        split_ifs with h0
        · let emb0 : Fin (dyadicN d / 2) ↪ Fin (dyadicN d) := Fin.castLEEmb hn_half_le
          have hset : Finset.univ.filter (fun k : Fin (dyadicN d) => k.1 < dyadicN d / 2) =
              Finset.univ.map emb0 := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb0]
            constructor
            · intro hk; exact ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
            · rintro ⟨j, rfl⟩; exact j.2
          rw [hset, Finset.card_map, Finset.card_fin]
        · have hinj1 : Function.Injective
              (fun j : Fin (dyadicN d / 2) =>
                (⟨dyadicN d / 2 + j.1, by have := j.2; omega⟩ : Fin (dyadicN d))) := by
            intro j₁ j₂ h
            apply Fin.ext
            have hv := congrArg Fin.val h
            dsimp at hv
            omega
          let emb1 : Fin (dyadicN d / 2) ↪ Fin (dyadicN d) := ⟨_, hinj1⟩
          have hset : Finset.univ.filter (fun k : Fin (dyadicN d) => dyadicN d / 2 ≤ k.1) =
              Finset.univ.map emb1 := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb1]
            constructor
            · intro hk
              refine ⟨⟨k.1 - dyadicN d / 2, by have := k.2; omega⟩, ?_⟩
              apply Fin.ext
              change dyadicN d / 2 + (k.1 - dyadicN d / 2) = k.1
              omega
            · rintro ⟨j, rfl⟩
              change dyadicN d / 2 ≤ dyadicN d / 2 + j.1
              omega
          rw [hset, Finset.card_map, Finset.card_fin]
      have hsub_miss : ∀ T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d),
          MissPair p T → ∀ k ∈ Bidx, matLin p.1 (T k) ≠ matLin p.1 x₀ := by
        intro T hT k hk
        rw [hx₀]
        apply hT.2 (T k)
        dsimp [stepSetHalf, Bidx] at hk ⊢
        split_ifs at hk ⊢ with h0
        · exact ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩
        · exact ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩
      have hbase_nn : 0 ≤ 1 - 1 / (2 : ℝ) ^ d := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        have : 1 / (2 : ℝ) ^ d ≤ 1 := (div_le_one (by positivity)).mpr h1
        linarith
      have hbase_le1 : 1 - 1 / (2 : ℝ) ^ d ≤ 1 := by
        have : 0 ≤ 1 / (2 : ℝ) ^ d := by positivity
        linarith
      have hprod := uprob_sub_prod_le Bidx
        (fun _ (u : AuxSpace (dyadicM d) (dyadicB d)) => matLin p.1 u ≠ matLin p.1 x₀)
        hbase_nn (fun _ _ => uprob_linearMap_ne_le (matLin p.1) x₀)
      rw [hBidx_card] at hprod
      have h2d_cast : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by norm_num
      calc uprob (MissPair p)
          ≤ uprob (fun T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d) =>
              ∀ k ∈ Bidx, matLin p.1 (T k) ≠ matLin p.1 x₀) := uprob_mono hsub_miss
        _ ≤ (1 - 1 / (2 : ℝ) ^ d) ^ (dyadicN d / 2) := hprod
        _ ≤ (1 - 1 / (2 : ℝ) ^ d) ^ (2 ^ d * rHit) :=
            pow_le_pow_of_le_one hbase_nn hbase_le1 hexp_half
        _ = (1 - 1 / ((2 ^ d : ℕ) : ℝ)) ^ (2 ^ d * rHit) := by rw [h2d_cast]
        _ ≤ (1 / 2 : ℝ) ^ rHit :=
            one_sub_inv_pow_le_half_pow (2 ^ d) Nat.one_le_two_pow rHit
    · have h0 : uprob (MissPair p) = 0 := by
        rw [uprob_eq_filter_div]
        have hempty : Finset.univ.filter (MissPair p) = ∅ := by
          ext T; simp [MissPair, hex]
        simp [hempty]
      rw [h0]
      positivity
  have hcard_Idx : Fintype.card IdxType = 2 ^ (d * (dim + 1)) := by
    simp only [IdxType, BinaryCube, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      ZMod.card]
    rw [← pow_mul, ← pow_add]
    ring_nf
  calc uprob (fun T => ¬ IsUniversalOn d (stepSetHalf T idx))
      ≤ uprob (fun T => ∃ p : IdxType, MissPair p T) := uprob_mono hsub_event
    _ ≤ ∑ p : IdxType, uprob (MissPair p) := uprob_exists_le MissPair
    _ ≤ ∑ _p : IdxType, (1 / 2 : ℝ) ^ rHit := Finset.sum_le_sum fun p _ => hHalf_prob p
    _ = (Fintype.card IdxType : ℝ) * (1 / 2 : ℝ) ^ rHit := by simp
    _ = (2 : ℝ) ^ (d * (dim + 1)) * (1 / 2 : ℝ) ^ (d * (dim + 1) + 4) := by
        rw [hcard_Idx, Nat.cast_pow, Nat.cast_ofNat]
    _ = 1 / 16 := two_pow_mul_half_pow_add_four _

private lemma uprob_badKernel_le (d : ℕ) :
    uprob (fun T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d) =>
      ∃ v : BinaryCube (dyadicN d),
        v ≠ 0 ∧ hammingWeight v ≤ dyadicL d ∧ stepOffsetMap T v = 0) ≤ 1 / 16 := by
  classical
  let Small := Finset.univ.filter
    (fun v : BinaryCube (dyadicN d) => v ≠ 0 ∧ hammingWeight v ≤ dyadicL d)
  have hsingle : ∀ v ∈ Small,
      uprob (fun T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d) =>
        stepOffsetMap T v = 0) ≤ 1 / (2 : ℝ) ^ (dyadicM d * (dyadicB d + 3)) := by
    intro v hv
    have hv_ne : v ≠ 0 := (Finset.mem_filter.mp hv).2.1
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (dyadicN d), v k₀ ≠ 0 := by
      by_contra! hall
      exact hv_ne (funext hall)
    have hvk1 : v k₀ = 1 := (zmod2_zero_or_one (v k₀)).resolve_left hk₀
    let Φ : (Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d)) →+
        AuxSpace (dyadicM d) (dyadicB d) :=
      { toFun := fun T => stepOffsetMap T v
        map_zero' := by ext i : 1; simp [stepOffsetMap]
        map_add' := fun T₁ T₂ => by
          change (∑ k : Fin (dyadicN d), v k • (T₁ k + T₂ k)) =
            (∑ k : Fin (dyadicN d), v k • T₁ k) + (∑ k : Fin (dyadicN d), v k • T₂ k)
          simp [smul_add, Finset.sum_add_distrib] }
    have hsurj : Function.Surjective Φ := by
      intro w
      refine ⟨fun k => if k = k₀ then w else 0, ?_⟩
      change ∑ k : Fin (dyadicN d), v k • (if k = k₀ then w else 0) = w
      rw [Finset.sum_eq_single k₀]
      · simp [hvk1]
      · intro k _ hne; simp [hne]
      · simp
    have hcardW :
        (Fintype.card (AuxSpace (dyadicM d) (dyadicB d)) : ℝ) =
          (2 : ℝ) ^ (dyadicM d * (dyadicB d + 3)) := by
      have hnat : Fintype.card (AuxSpace (dyadicM d) (dyadicB d)) =
          2 ^ (dyadicM d * (dyadicB d + 3)) := by
        simp only [AuxSpace, AuxBlock, BinaryCube, Fintype.card_fun, Fintype.card_prod,
          Fintype.card_fin, ZMod.card]
        rw [← pow_add, ← pow_mul]
        ring_nf
      rw [hnat]; norm_num
    rw [← hcardW]
    exact uprob_addHom_eq_le Φ hsurj 0
  have hSmall_card : (Small.card : ℝ) ≤ (2 : ℝ) ^ (512 * dyadicQ d * dyadicM d) := by
    have h1 : (Small.card : ℝ) ≤
        ((Finset.univ.filter (fun v : BinaryCube (dyadicN d) =>
          hammingWeight v ≤ dyadicL d)).card : ℝ) := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.2⟩
    have h2 := card_hammingBall_le (dyadicL_pos d) (dyadicL_le_N d)
    have hratio : 4 * (dyadicN d : ℝ) / (dyadicL d : ℝ) ≤ (2 : ℝ) ^ (4 * dyadicQ d) := by
      have hL_pos : (0 : ℝ) < (dyadicL d : ℝ) := by exact_mod_cast dyadicL_pos d
      rw [div_le_iff₀ hL_pos]
      exact_mod_cast dyadic_kernel_ratio d
    have h3 : (4 * (dyadicN d : ℝ) / (dyadicL d : ℝ)) ^ dyadicL d ≤
        ((2 : ℝ) ^ (4 * dyadicQ d)) ^ dyadicL d :=
      pow_le_pow_left₀ (by positivity) hratio (dyadicL d)
    have h4 : ((2 : ℝ) ^ (4 * dyadicQ d)) ^ dyadicL d =
        (2 : ℝ) ^ (512 * dyadicQ d * dyadicM d) := by
      rw [← pow_mul, dyadicL_def]
      congr 1; ring
    exact h1.trans (h2.trans (h3.trans_eq h4))
  have hexp_margin := dyadic_kernel_margin d
  have hequiv : (fun T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d) =>
      ∃ v : BinaryCube (dyadicN d),
        v ≠ 0 ∧ hammingWeight v ≤ dyadicL d ∧ stepOffsetMap T v = 0) =
      (fun T => ∃ v ∈ Small, stepOffsetMap T v = 0) := by
    ext T
    simp only [Small, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hequiv]
  calc uprob (fun T => ∃ v ∈ Small, stepOffsetMap T v = 0)
      ≤ ∑ v ∈ Small, uprob (fun T => stepOffsetMap T v = 0) := uprob_exists_finset_le Small _
    _ ≤ ∑ _v ∈ Small, (1 / (2 : ℝ) ^ (dyadicM d * (dyadicB d + 3))) :=
        Finset.sum_le_sum hsingle
    _ = (Small.card : ℝ) / (2 : ℝ) ^ (dyadicM d * (dyadicB d + 3)) := by
        simp [div_eq_mul_inv]
    _ ≤ (2 : ℝ) ^ (512 * dyadicQ d * dyadicM d) /
          (2 : ℝ) ^ (512 * dyadicQ d * dyadicM d + 4) := by
        calc (Small.card : ℝ) / (2 : ℝ) ^ (dyadicM d * (dyadicB d + 3))
            ≤ (2 : ℝ) ^ (512 * dyadicQ d * dyadicM d) /
                (2 : ℝ) ^ (dyadicM d * (dyadicB d + 3)) :=
              div_le_div_of_nonneg_right hSmall_card (by positivity)
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_right₀ (by norm_num) hexp_margin)
    _ = (1 / 2 : ℝ) ^ 4 := two_pow_div_two_pow_add _ 4
    _ = 1 / 16 := by norm_num

/-- Subtype of binary vectors in `𝔽₂^n` of Hamming weight at most `K`. -/
abbrev HammingSub (n K : ℕ) : Type :=
  {v : BinaryCube n // hammingWeight v ≤ K}

private lemma card_hammingSub_le {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n) :
    (Fintype.card (HammingSub n K) : ℝ) ≤ (4 * (n : ℝ) / (K : ℝ)) ^ K := by
  have hcard : Fintype.card (HammingSub n K) =
      (Finset.univ.filter (fun v : BinaryCube n => hammingWeight v ≤ K)).card :=
    Fintype.card_ofFinset (Finset.univ.filter (fun v : BinaryCube n => hammingWeight v ≤ K))
      (fun v => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ v))
  rw [hcard]
  exact card_hammingBall_le hK1 hKn

/-- Compact finite code parameterizing all candidate popular-difference cover lists across all
length-`L` paths. -/
abbrev ListCode (d : ℕ) : Type :=
  (Fin (128 * dyadicU d) → HammingSub (dyadicN d) (dyadicL d)) ×
  (Fin (dyadicKdim d) →
    Fin (128 * dyadicU d) × Fin (128 * dyadicU d) × HammingSub (dyadicN d) (2 * dyadicH d)) ×
  (Fin (dyadicSmax d) → BinaryCube (dyadicKdim d))

/-- Decode a `ListCode d` into at most `S_max^2` nonzero pair-difference vectors in `𝔽₂^n`. -/
def decodeDiffs {d : ℕ} (code : ListCode d) : Finset (BinaryCube (dyadicN d)) :=
  let bVec (i : Fin (dyadicKdim d)) : BinaryCube (dyadicN d) :=
    (code.1 (code.2.1 i).1).1 + (code.1 (code.2.1 i).2.1).1 + (code.2.1 i).2.2.1
  let pt (s : Fin (dyadicSmax d)) : BinaryCube (dyadicN d) :=
    ∑ i : Fin (dyadicKdim d), code.2.2 s i • bVec i
  ((Finset.univ : Finset (Fin (dyadicSmax d) × Fin (dyadicSmax d))).image
    (fun p => pt p.1 + pt p.2)).erase 0

private lemma decodeDiffs_ne_zero {d : ℕ} (code : ListCode d) {g : BinaryCube (dyadicN d)}
    (hg : g ∈ decodeDiffs code) : g ≠ 0 :=
  Finset.ne_of_mem_erase hg

private lemma decodeDiffs_card_le {d : ℕ} (code : ListCode d) :
    (decodeDiffs code).card ≤ (dyadicSmax d) ^ 2 := by
  unfold decodeDiffs
  exact Finset.card_erase_le.trans (Finset.card_image_le.trans (by simp [sq]))

private lemma exists_listCode_covering_popularDiffs {d : ℕ}
    (w : Fin (dyadicL d) → Fin (dyadicN d)) :
    ∃ code : ListCode d,
      popularDiffs (Finset.univ.image (pathVertex w)) (dyadicPopThresh d) ⊆
        (decodeDiffs code : Set (BinaryCube (dyadicN d))) := by
  classical
  let r := 2 * (dyadicU d) ^ 2 + 14
  let P : Finset (BinaryCube (dyadicN d)) := Finset.univ.image (pathVertex w)
  have hP_le_L : P.card ≤ dyadicL d := Finset.card_image_le.trans (by simp)
  have hP_card : P.card ≤ 2 ^ r := (dyadicL_eq_pow d) ▸ hP_le_L
  have hK_dim_bound : 2 * r * P.card ≤ dyadicKdim d * dyadicPopThresh d := by
    rw [dyadicKdim_mul_PopThresh d]
    exact Nat.mul_le_mul_left (2 * r) hP_le_L
  have hPairs_exp : 4 * (P.card : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (8 * (dyadicU d) ^ 2) < 1 := by
    have hP_real : (P.card : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hP_card
    have h4P2 : 4 * (P.card : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * r + 2) := by
      calc 4 * (P.card : ℝ) ^ 2
          ≤ 4 * ((2 : ℝ) ^ r) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact pow_le_pow_left₀ (by positivity) hP_real 2
        _ = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (r * 2) := by rw [← pow_mul]; norm_num
        _ = (2 : ℝ) ^ (2 * r + 2) := by rw [← pow_add]; congr 1; ring
    have hexp_lt : (2 * r + 2) + 1 ≤ 8 * (dyadicU d) ^ 2 := by
      have hp := dyadicPairs_exp d
      dsimp [r]; omega
    have hsplit : 8 * (dyadicU d) ^ 2 = (2 * r + 2) + (8 * (dyadicU d) ^ 2 - (2 * r + 2)) := by
      omega
    calc 4 * (P.card : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (8 * (dyadicU d) ^ 2)
        ≤ (2 : ℝ) ^ (2 * r + 2) * (1 / 2 : ℝ) ^ (8 * (dyadicU d) ^ 2) :=
          mul_le_mul_of_nonneg_right h4P2 (by positivity)
      _ = (2 : ℝ) ^ (2 * r + 2) *
            (1 / 2 : ℝ) ^ ((2 * r + 2) + (8 * (dyadicU d) ^ 2 - (2 * r + 2))) := by
          rw [← hsplit]
      _ = (1 / 2 : ℝ) ^ (8 * (dyadicU d) ^ 2 - (2 * r + 2)) :=
          two_pow_mul_half_pow_add _ _
      _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      _ < 1 := by norm_num
  have hMarkov : 4 * P.card ≤ dyadicSmax d * dyadicNinv d := by
    rw [dyadicSmax_mul_Ninv d]
    omega
  obtain ⟨bVec, sampleCoords, hbVec_src, hcover⟩ :=
    exists_popular_basis_and_translated_sample P hP_card (dyadicPopThresh_ge_two d)
      hK_dim_bound (dyadicNinv_pos d) (dyadicHit_exp d) hPairs_exp (dyadicSmax_pos d) hMarkov
  have h128u_pos : 0 < 128 * dyadicU d := by have := dyadicU_pos d; omega
  have hh_pos : 0 < dyadicH d := dyadicH_pos d
  let chk (c : Fin (128 * dyadicU d)) : HammingSub (dyadicN d) (dyadicL d) :=
    ⟨formalParityNat w (c.1 * dyadicH d), by
      have hle : c.1 * dyadicH d ≤ dyadicL d := by
        have hmul := dyadicL_eq_checkpoints_mul_H d
        have hc : c.1 ≤ 128 * dyadicU d := Nat.le_of_lt c.2
        exact (Nat.mul_le_mul_right (dyadicH d) hc).trans_eq hmul
      exact (hammingWeight_formalParityNat_le w (c.1 * dyadicH d)).trans hle⟩
  have hex_code : ∀ i : Fin (dyadicKdim d),
      ∃ code_i : Fin (128 * dyadicU d) × Fin (128 * dyadicU d) ×
          HammingSub (dyadicN d) (2 * dyadicH d),
        (chk code_i.1).1 + (chk code_i.2.1).1 + code_i.2.2.1 = bVec i := by
    intro i
    rcases hbVec_src i with hb0 | ⟨x, hxP, y, hyP, hxy⟩
    · refine ⟨(⟨0, h128u_pos⟩, ⟨0, h128u_pos⟩, ⟨0, by simp [hammingWeight]⟩), ?_⟩
      simp [chk, formalParityNat, hb0]
    · rcases Finset.mem_image.mp hxP with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp hyP with ⟨t₂, _, rfl⟩
      have hdiv_lt : ∀ t : Fin (dyadicL d), t.1 / dyadicH d < 128 * dyadicU d := by
        intro t
        by_contra! hge
        have h1 : (128 * dyadicU d) * dyadicH d ≤ (t.1 / dyadicH d) * dyadicH d :=
          Nat.mul_le_mul_right (dyadicH d) hge
        rw [dyadicL_eq_checkpoints_mul_H d] at h1
        have h2 : (t.1 / dyadicH d) * dyadicH d ≤ t.1 := Nat.div_mul_le_self t.1 (dyadicH d)
        have ht := t.2
        omega
      let c₁ : Fin (128 * dyadicU d) := ⟨t₁.1 / dyadicH d, hdiv_lt t₁⟩
      let c₂ : Fin (128 * dyadicU d) := ⟨t₂.1 / dyadicH d, hdiv_lt t₂⟩
      let δ : BinaryCube (dyadicN d) :=
        (pathVertex w t₁ + (chk c₁).1) + (pathVertex w t₂ + (chk c₂).1)
      have hwt_part : ∀ t : Fin (dyadicL d),
          hammingWeight (pathVertex w t + formalParityNat w ((t.1 / dyadicH d) * dyadicH d)) ≤
            dyadicH d := by
        intro t
        have hdecomp : t.1 = (t.1 / dyadicH d) * dyadicH d + t.1 % dyadicH d :=
          (Nat.div_add_mod' t.1 (dyadicH d)).symm
        have hpv : pathVertex w t =
            formalParityNat w ((t.1 / dyadicH d) * dyadicH d + t.1 % dyadicH d) :=
          congrArg (formalParityNat w) hdecomp
        rw [hpv]
        exact (hammingWeight_formalParityNat_diff_le w
          ((t.1 / dyadicH d) * dyadicH d) (t.1 % dyadicH d)).trans
          (Nat.le_of_lt (Nat.mod_lt t.1 hh_pos))
      have hwt_δ : hammingWeight δ ≤ 2 * dyadicH d := by
        calc hammingWeight δ
            ≤ hammingWeight (pathVertex w t₁ + (chk c₁).1) +
                hammingWeight (pathVertex w t₂ + (chk c₂).1) := hammingWeight_add_le _ _
          _ ≤ dyadicH d + dyadicH d := Nat.add_le_add (hwt_part t₁) (hwt_part t₂)
          _ = 2 * dyadicH d := by omega
      refine ⟨(c₁, c₂, ⟨δ, hwt_δ⟩), ?_⟩
      dsimp [δ]
      calc (chk c₁).1 + (chk c₂).1 +
            ((pathVertex w t₁ + (chk c₁).1) + (pathVertex w t₂ + (chk c₂).1))
          = (pathVertex w t₁ + pathVertex w t₂) +
              ((chk c₁).1 + (chk c₁).1) + ((chk c₂).1 + (chk c₂).1) := by abel
        _ = bVec i := by rw [vec_add_self, vec_add_self, add_zero, add_zero, hxy]
  choose bCodes hbCodes using hex_code
  let code : ListCode d := (chk, bCodes, sampleCoords)
  refine ⟨code, ?_⟩
  intro g hg
  obtain ⟨s₁, s₂, hs₁₂⟩ := hcover g hg
  refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hg.1, ?_⟩)
  refine Finset.mem_image.mpr ⟨(s₁, s₂), Finset.mem_univ _, ?_⟩
  dsimp [code]
  simp_rw [hbCodes]
  exact hs₁₂

private def LargeRankBlock {n b L : ℕ} (w : Fin L → Fin n) (Fi : Fin n → AuxBlock b) : Prop :=
  ∃ pairs : Fin rankCap → Fin L × Fin L,
    LinearIndependent (ZMod 2) (fun j => pathVertex w (pairs j).1 + pathVertex w (pairs j).2) ∧
    ∀ j : Fin rankCap,
      (∑ k : Fin n, (pathVertex w (pairs j).1 + pathVertex w (pairs j).2) k • (Fi k).2) = 0

private def SmallRankHitBlock {d : ℕ} (code : ListCode d)
    (Fi : Fin (dyadicN d) → AuxBlock (dyadicB d)) : Prop :=
  ∃ g ∈ decodeDiffs code, (∑ k : Fin (dyadicN d), g k • (Fi k).2) = 0

private lemma badFresh_implies_large_or_small {d : ℕ}
    (T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d))
    (w : Fin (dyadicL d) → Fin (dyadicN d))
    (hw_inj : Function.Injective (pathVertex w))
    (hbad : (Finset.univ.filter (fun t : Fin (dyadicL d) => isFreshVertex T w t)).card <
      112 * dyadicM d) :
    (∃ B : Finset (Fin (dyadicM d)), B.card = dyadicM d / 64 ∧
      ∀ i ∈ B, LargeRankBlock w (fun k => T k i)) ∨
    (∃ (code : ListCode d) (B : Finset (Fin (dyadicM d))), B.card = dyadicM d / 64 ∧
      ∀ i ∈ B, SmallRankHitBlock code (fun k => T k i)) := by
  classical
  have hm_even := dyadicM_even d
  have hm64 := dyadicM_div64_mul d
  let FreshV := Finset.univ.filter (fun t : Fin (dyadicL d) => isFreshVertex T w t)
  let NonFreshV := Finset.univ.filter (fun t : Fin (dyadicL d) => ¬ isFreshVertex T w t)
  have hFreshV_eq : FreshV.card < 112 * dyadicM d := by
    dsimp [FreshV]
    rwa [card_filter_congr_inst Finset.univ (fun t : Fin (dyadicL d) => isFreshVertex T w t) _ _]
  have hV_sum : FreshV.card + NonFreshV.card = 128 * dyadicM d := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (dyadicL d))))
      (fun t : Fin (dyadicL d) => isFreshVertex T w t)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans (dyadicL_def d)
  have hNonFreshV_ge : 16 * dyadicM d + 1 ≤ NonFreshV.card := by omega
  let nonFreshBlocks (t : Fin (dyadicL d)) : Finset (Fin (dyadicM d)) :=
    Finset.univ.filter (fun i : Fin (dyadicM d) => ¬ isFreshAt T w t i)
  let nonFreshTimes (i : Fin (dyadicM d)) : Finset (Fin (dyadicL d)) :=
    Finset.univ.filter (fun t : Fin (dyadicL d) => ¬ isFreshAt T w t i)
  have hBlocks_gt : ∀ t ∈ NonFreshV, dyadicM d / 2 + 1 ≤ (nonFreshBlocks t).card := by
    intro t ht
    have hnot : ¬ isFreshVertex T w t := (Finset.mem_filter.mp ht).2
    unfold isFreshVertex at hnot
    have hlt0 := not_le.mp hnot
    have hlt : (Finset.univ.filter (fun i : Fin (dyadicM d) => isFreshAt T w t i)).card <
        dyadicM d / 2 := by
      rwa [card_filter_congr_inst Finset.univ (fun i : Fin (dyadicM d) => isFreshAt T w t i) _ _]
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (dyadicM d))))
      (fun i : Fin (dyadicM d) => isFreshAt T w t i)
    rw [Finset.card_univ, Fintype.card_fin] at hadd
    change _ + (nonFreshBlocks t).card = dyadicM d at hadd
    omega
  have hdouble_count :
      ∑ t : Fin (dyadicL d), (nonFreshBlocks t).card =
        ∑ i : Fin (dyadicM d), (nonFreshTimes i).card := by
    have hcard_ind1 : ∀ t : Fin (dyadicL d),
        (nonFreshBlocks t).card =
          ∑ i : Fin (dyadicM d), (if ¬ isFreshAt T w t i then 1 else 0) := by
      intro t; dsimp [nonFreshBlocks]; rw [Finset.card_filter]
    have hcard_ind2 : ∀ i : Fin (dyadicM d),
        (nonFreshTimes i).card =
          ∑ t : Fin (dyadicL d), (if ¬ isFreshAt T w t i then 1 else 0) := by
      intro i; dsimp [nonFreshTimes]; rw [Finset.card_filter]
    simp_rw [hcard_ind1, hcard_ind2]
    exact Finset.sum_comm
  have htotal_pairs : 8 * (dyadicM d) ^ 2 < ∑ i : Fin (dyadicM d), (nonFreshTimes i).card := by
    rw [← hdouble_count]
    have hsub_sum :
        NonFreshV.card * (dyadicM d / 2 + 1) ≤
          ∑ t : Fin (dyadicL d), (nonFreshBlocks t).card := by
      calc NonFreshV.card * (dyadicM d / 2 + 1)
          = ∑ _t ∈ NonFreshV, (dyadicM d / 2 + 1) := by simp
        _ ≤ ∑ t ∈ NonFreshV, (nonFreshBlocks t).card := Finset.sum_le_sum hBlocks_gt
        _ ≤ ∑ t : Fin (dyadicL d), (nonFreshBlocks t).card :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hcalc : 8 * (dyadicM d) ^ 2 < NonFreshV.card * (dyadicM d / 2 + 1) := by
      have : (16 * dyadicM d + 1) * (dyadicM d / 2 + 1) ≤
          NonFreshV.card * (dyadicM d / 2 + 1) :=
        Nat.mul_le_mul_right _ hNonFreshV_ge
      nlinarith
    exact lt_of_lt_of_le hcalc hsub_sum
  let Off : Finset (Fin (dyadicM d)) :=
    Finset.univ.filter (fun i : Fin (dyadicM d) => 4 * dyadicM d ≤ (nonFreshTimes i).card)
  have hOff_ge : dyadicM d / 32 ≤ Off.card := by
    by_contra! hlt
    have hpoint : ∀ i : Fin (dyadicM d),
        (nonFreshTimes i).card ≤
          4 * dyadicM d + (if i ∈ Off then 128 * dyadicM d else 0) := by
      intro i
      by_cases hi : i ∈ Off
      · have hleL : (nonFreshTimes i).card ≤ 128 * dyadicM d := by
          have hc := Finset.card_le_univ (nonFreshTimes i)
          rw [Fintype.card_fin] at hc
          exact hc.trans_eq (dyadicL_def d)
        simp only [hi, ↓reduceIte]; omega
      · have hlt4 : (nonFreshTimes i).card < 4 * dyadicM d := by
          simp only [Off, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
          exact hi
        simp only [hi, ↓reduceIte]; omega
    have hsum_le : ∑ i : Fin (dyadicM d), (nonFreshTimes i).card ≤
        dyadicM d * (4 * dyadicM d) + Off.card * (128 * dyadicM d) := by
      calc ∑ i : Fin (dyadicM d), (nonFreshTimes i).card
          ≤ ∑ i : Fin (dyadicM d),
              (4 * dyadicM d + (if i ∈ Off then 128 * dyadicM d else 0)) :=
            Finset.sum_le_sum fun i _ => hpoint i
        _ = (∑ _i : Fin (dyadicM d), 4 * dyadicM d) +
              ∑ i : Fin (dyadicM d), (if i ∈ Off then 128 * dyadicM d else 0) :=
            Finset.sum_add_distrib
        _ = dyadicM d * (4 * dyadicM d) + Off.card * (128 * dyadicM d) := by simp
    have hm32 : (dyadicM d / 32) * 32 = dyadicM d := by omega
    have hOff1 : Off.card + 1 ≤ dyadicM d / 32 := hlt
    have hcontra : dyadicM d * (4 * dyadicM d) + Off.card * (128 * dyadicM d) ≤
        8 * (dyadicM d) ^ 2 := by
      have : (Off.card + 1) * (128 * dyadicM d) ≤ (dyadicM d / 32) * (128 * dyadicM d) :=
        Nat.mul_le_mul_right _ hOff1
      nlinarith
    omega
  let OffLarge := Off.filter (fun i : Fin (dyadicM d) => LargeRankBlock w (fun k => T k i))
  let OffSmall := Off.filter (fun i : Fin (dyadicM d) => ¬ LargeRankBlock w (fun k => T k i))
  have hOff_split : OffLarge.card + OffSmall.card = Off.card :=
    Finset.card_filter_add_card_filter_not _
  have hm32_eq : 2 * (dyadicM d / 64) ≤ OffLarge.card + OffSmall.card := by
    rw [hOff_split]; omega
  by_cases hLarge : dyadicM d / 64 ≤ OffLarge.card
  · obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hLarge
    left
    refine ⟨B, hBcard, fun i hi => (Finset.mem_filter.mp (hBsub hi)).2⟩
  · have hSmall : dyadicM d / 64 ≤ OffSmall.card := by omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hSmall
    obtain ⟨code, hcode_cover⟩ := exists_listCode_covering_popularDiffs w
    right
    refine ⟨code, B, hBcard, ?_⟩
    intro i hiB
    have hiSmall : i ∈ OffSmall := hBsub hiB
    have hiOff : i ∈ Off := (Finset.mem_filter.mp hiSmall).1
    have hnotLarge : ¬ LargeRankBlock w (fun k => T k i) := (Finset.mem_filter.mp hiSmall).2
    have htimes_ge : 4 * dyadicM d ≤ (nonFreshTimes i).card := (Finset.mem_filter.mp hiOff).2
    let KilledPairs : Set (BinaryCube (dyadicN d)) :=
      {g | ∃ t₁ t₂ : Fin (dyadicL d), pathVertex w t₁ + pathVertex w t₂ = g ∧
        blockSuffixLinear T i g = 0}
    let Ki : Submodule (ZMod 2) (BinaryCube (dyadicN d)) :=
      Submodule.span (ZMod 2) KilledPairs
    have hKi_ker : Ki ≤ LinearMap.ker (blockSuffixLinear T i) := by
      refine Submodule.span_le.mpr ?_
      rintro g ⟨_, _, _, hg0⟩
      exact LinearMap.mem_ker.mpr hg0
    have hKi_rank : Module.finrank (ZMod 2) Ki < rankCap := by
      by_contra! hge
      obtain ⟨κ, a, ha_inj, hspan, hli⟩ :=
        exists_linearIndependent' (ZMod 2) (Subtype.val : KilledPairs → BinaryCube (dyadicN d))
      let _ : Fintype κ := Fintype.ofInjective a ha_inj
      have hH_eq : Submodule.span (ZMod 2)
          (Set.range ((Subtype.val : KilledPairs → BinaryCube (dyadicN d)) ∘ a)) = Ki := by
        rw [hspan, Subtype.range_coe]
      let Bκ := Module.Basis.span hli
      have hcard_κ : rankCap ≤ Fintype.card κ := by
        have hfin : Module.finrank (ZMod 2) Ki = Fintype.card κ := by
          rw [← hH_eq, Module.finrank_eq_card_basis Bκ]
        omega
      let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
      let pick (j : Fin rankCap) : κ := eκ.symm (Fin.castLE hcard_κ j)
      have hpick_inj : Function.Injective pick :=
        eκ.symm.injective.comp (Fin.castLE_injective hcard_κ)
      have hli_R : LinearIndependent (ZMod 2) (fun j : Fin rankCap => (a (pick j)).1) :=
        hli.comp pick hpick_inj
      have hex_p : ∀ j : Fin rankCap, ∃ p : Fin (dyadicL d) × Fin (dyadicL d),
          pathVertex w p.1 + pathVertex w p.2 = (a (pick j)).1 ∧
          blockSuffixLinear T i (a (pick j)).1 = 0 := by
        intro j
        rcases (a (pick j)).2 with ⟨t₁, t₂, heq, h0⟩
        exact ⟨(t₁, t₂), heq, h0⟩
      choose pairs hpairs using hex_p
      apply hnotLarge
      refine ⟨pairs, ?_, ?_⟩
      · have hfun_eq :
            (fun j : Fin rankCap => pathVertex w (pairs j).1 + pathVertex w (pairs j).2) =
              (fun j : Fin rankCap => (a (pick j)).1) :=
          funext fun j => (hpairs j).1
        rwa [hfun_eq]
      · intro j
        change blockSuffixLinear T i (pathVertex w (pairs j).1 + pathVertex w (pairs j).2) = 0
        rw [(hpairs j).1]
        exact (hpairs j).2
    have hcard_Ki : Fintype.card Ki ≤ 2 ^ rankCap := by
      let rK := Module.finrank (ZMod 2) Ki
      let eKi : Ki ≃ₗ[ZMod 2] BinaryCube rK := (Module.finBasis (ZMod 2) Ki).equivFun
      rw [Fintype.card_congr eKi.toEquiv]
      have hcard_bc : Fintype.card (BinaryCube rK) = 2 ^ rK := by simp [BinaryCube]
      rw [hcard_bc]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt hKi_rank)
    have hex_prev : ∀ t : {t // t ∈ nonFreshTimes i},
        ∃ s : Fin (dyadicL d), s.1 < t.1.1 ∧
          blockSuffixLinear T i (pathVertex w t.1 + pathVertex w s) = 0 := by
      intro t
      have hnf : ¬ isFreshAt T w t.1 i := (Finset.mem_filter.mp t.2).2
      unfold isFreshAt at hnf
      push Not at hnf
      rcases hnf with ⟨s, hst, heq⟩
      refine ⟨s, hst, ?_⟩
      rw [map_add, heq, vec_add_self]
    choose prev hprev using hex_prev
    let gMap (t : {t // t ∈ nonFreshTimes i}) : Ki :=
      ⟨pathVertex w t.1 + pathVertex w (prev t),
        Submodule.subset_span ⟨t.1, prev t, rfl, (hprev t).2⟩⟩
    have hpigeon : ∃ z : Ki,
        dyadicPopThresh d ≤
          (Finset.univ.filter (fun t : {t // t ∈ nonFreshTimes i} => gMap t = z)).card := by
      by_contra! hall
      have hsum_eq :
          (∑ z : Ki,
            (Finset.univ.filter (fun t : {t // t ∈ nonFreshTimes i} => gMap t = z)).card) =
            (nonFreshTimes i).card := by
        have h1 : (∑ z : Ki,
            (Finset.univ.filter (fun t : {t // t ∈ nonFreshTimes i} => gMap t = z)).card) =
            (Finset.univ : Finset {t // t ∈ nonFreshTimes i}).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext t; simp
          · intro z₁ _ z₂ _ hne
            exact Finset.disjoint_left.mpr fun t ht₁ ht₂ =>
              hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
        rw [h1, Finset.card_univ, Fintype.card_coe]
      have hsum_lt :
          (∑ z : Ki,
            (Finset.univ.filter (fun t : {t // t ∈ nonFreshTimes i} => gMap t = z)).card) <
            Fintype.card Ki * dyadicPopThresh d := by
        have hne_Ki : (Finset.univ : Finset Ki).Nonempty := ⟨0, Finset.mem_univ 0⟩
        calc ∑ z : Ki,
              (Finset.univ.filter (fun t : {t // t ∈ nonFreshTimes i} => gMap t = z)).card
            < ∑ _z : Ki, dyadicPopThresh d :=
              Finset.sum_lt_sum_of_nonempty hne_Ki (fun z _ => hall z)
          _ = Fintype.card Ki * dyadicPopThresh d := by simp
      have hprod_le : Fintype.card Ki * dyadicPopThresh d ≤ 4 * dyadicM d := by
        calc Fintype.card Ki * dyadicPopThresh d
            ≤ 2 ^ rankCap * dyadicPopThresh d := Nat.mul_le_mul_right _ hcard_Ki
          _ = 4 * dyadicM d := dyadicPopThresh_mul_rankCap d
      omega
    rcases hpigeon with ⟨z₀, hz₀_card⟩
    let Fib := Finset.univ.filter (fun t : {t // t ∈ nonFreshTimes i} => gMap t = z₀)
    have hFib_ne : Fib.Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2)
        ((dyadicPopThresh_ge_two d).trans hz₀_card))
    rcases hFib_ne with ⟨t₀, ht₀⟩
    have ht₀_eq : pathVertex w t₀.1 + pathVertex w (prev t₀) = z₀.1 :=
      congrArg Subtype.val (Finset.mem_filter.mp ht₀).2
    have hz₀_ne : z₀.1 ≠ 0 := by
      rw [← ht₀_eq]
      intro h0
      have heq_v : pathVertex w t₀.1 = pathVertex w (prev t₀) := by
        calc pathVertex w t₀.1 = pathVertex w t₀.1 + 0 := (add_zero _).symm
          _ = pathVertex w t₀.1 + (pathVertex w t₀.1 + pathVertex w (prev t₀)) := by rw [h0]
          _ = pathVertex w (prev t₀) := vec_add_cancel_left _ _
      have hlt_t := (hprev t₀).1
      have : t₀.1 = prev t₀ := hw_inj heq_v
      rw [this] at hlt_t
      exact lt_irrefl _ hlt_t
    let P := Finset.univ.image (pathVertex w)
    have hz₀_pop : z₀.1 ∈ popularDiffs P (dyadicPopThresh d) := by
      refine ⟨hz₀_ne, ?_⟩
      let embP : {t // t ∈ nonFreshTimes i} ↪ BinaryCube (dyadicN d) :=
        ⟨fun t => pathVertex w t.1, fun a b h => Subtype.ext (hw_inj h)⟩
      refine le_trans (hz₀_card.trans_eq (Finset.card_map embP).symm) ?_
      apply Finset.card_le_card
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨t, htFib, rfl⟩
      have hgt : pathVertex w t.1 + pathVertex w (prev t) = z₀.1 :=
        congrArg Subtype.val (Finset.mem_filter.mp htFib).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      have hadd_eq : embP t + z₀.1 = pathVertex w (prev t) := by
        change pathVertex w t.1 + z₀.1 = pathVertex w (prev t)
        rw [← hgt, vec_add_cancel_left]
      rw [hadd_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hz₀_in_code : z₀.1 ∈ decodeDiffs code := hcode_cover hz₀_pop
    have hz₀_killed : blockSuffixLinear T i z₀.1 = 0 := LinearMap.mem_ker.mp (hKi_ker z₀.2)
    exact ⟨z₀.1, hz₀_in_code, hz₀_killed⟩

private def eBlocksEquiv (n m b : ℕ) :
    (Fin m → (Fin n → AuxBlock b)) ≃ (Fin n → AuxSpace m b) where
  toFun F k i := F i k
  invFun T i k := T k i
  left_inv _ := rfl
  right_inv _ := rfl

private lemma uprob_largeRankBlock_le (d : ℕ)
    (w : Fin (dyadicL d) → Fin (dyadicN d)) :
    uprob (LargeRankBlock (b := dyadicB d) w) ≤
      (1 / 2 : ℝ) ^ (5 * rankCap * dyadicEm d) := by
  classical
  let PairTuple := Fin rankCap → Fin (dyadicL d) × Fin (dyadicL d)
  let TupleHit (pairs : PairTuple) (Fi : Fin (dyadicN d) → AuxBlock (dyadicB d)) : Prop :=
    LinearIndependent (ZMod 2) (fun j => pathVertex w (pairs j).1 + pathVertex w (pairs j).2) ∧
    ∀ j : Fin rankCap,
      (∑ k : Fin (dyadicN d), (pathVertex w (pairs j).1 + pathVertex w (pairs j).2) k • (Fi k).2) = 0
  have hsingle : ∀ pairs : PairTuple,
      uprob (TupleHit pairs) ≤ 1 / (2 : ℝ) ^ (rankCap * dyadicB d) := by
    intro pairs
    let g (j : Fin rankCap) : BinaryCube (dyadicN d) :=
      pathVertex w (pairs j).1 + pathVertex w (pairs j).2
    by_cases hli : LinearIndependent (ZMod 2) g
    · let eSplit :
          ((Fin (dyadicN d) → BinaryCube (dyadicB d)) ×
            (Fin (dyadicN d) → BinaryCube 3)) ≃
          (Fin (dyadicN d) → AuxBlock (dyadicB d)) :=
        { toFun := fun p k => (p.2 k, p.1 k)
          invFun := fun Fi => (fun k => (Fi k).2, fun k => (Fi k).1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let Φ : (Fin (dyadicN d) → BinaryCube (dyadicB d)) →+
          (Fin rankCap → BinaryCube (dyadicB d)) :=
        { toFun := fun Z j => ∑ k : Fin (dyadicN d), g j k • Z k
          map_zero' := by ext j l; simp
          map_add' := fun Z₁ Z₂ => by
            ext j l; simp [Finset.sum_apply, Finset.sum_add_distrib] }
      have hsurj : Function.Surjective Φ := evalBlocks_surjective g hli
      have hsub : ∀ Fi : Fin (dyadicN d) → AuxBlock (dyadicB d),
          TupleHit pairs Fi → Φ (fun k => (Fi k).2) = 0 := by
        intro Fi hFi
        ext j l
        exact congrFun (hFi.2 j) l
      have hcard_cod :
          (Fintype.card (Fin rankCap → BinaryCube (dyadicB d)) : ℝ) =
            (2 : ℝ) ^ (rankCap * dyadicB d) := by
        have hnat : Fintype.card (Fin rankCap → BinaryCube (dyadicB d)) =
            2 ^ (rankCap * dyadicB d) := by
          simp only [BinaryCube, Fintype.card_fun, Fintype.card_fin, ZMod.card]
          rw [← pow_mul, Nat.mul_comm]
        rw [hnat]; norm_num
      calc uprob (TupleHit pairs)
          ≤ uprob (fun Fi : Fin (dyadicN d) → AuxBlock (dyadicB d) =>
              Φ (fun k => (Fi k).2) = 0) := uprob_mono hsub
        _ = uprob (fun p :
              (Fin (dyadicN d) → BinaryCube (dyadicB d)) ×
                (Fin (dyadicN d) → BinaryCube 3) => Φ p.1 = 0) := by
            rw [← uprob_equiv eSplit]; rfl
        _ = uprob (fun Z : Fin (dyadicN d) → BinaryCube (dyadicB d) => Φ Z = 0) :=
            uprob_fst_prod (fun Z => Φ Z = 0)
        _ ≤ 1 / (Fintype.card (Fin rankCap → BinaryCube (dyadicB d)) : ℝ) :=
            uprob_addHom_eq_le Φ hsurj 0
        _ = 1 / (2 : ℝ) ^ (rankCap * dyadicB d) := by rw [hcard_cod]
    · have h0 : uprob (TupleHit pairs) = 0 := by
        rw [uprob_eq_filter_div]
        have hempty : Finset.univ.filter (TupleHit pairs) = ∅ := by
          ext Fi; simp [TupleHit, g, hli]
        simp [hempty]
      rw [h0]; positivity
  have hcard_tuples :
      (Fintype.card PairTuple : ℝ) = (2 : ℝ) ^ (2 * rankCap * (dyadicEm d + 7)) := by
    have hnat : Fintype.card PairTuple = 2 ^ (2 * rankCap * (dyadicEm d + 7)) := by
      simp only [PairTuple, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
        dyadicL_eq_em_pow d]
      rw [← pow_add, ← pow_mul]
      ring_nf
    rw [hnat]; norm_num
  have hexp := dyadic_largeRank_exp d
  calc uprob (LargeRankBlock (b := dyadicB d) w)
      = uprob (fun Fi => ∃ pairs : PairTuple, TupleHit pairs Fi) := rfl
    _ ≤ ∑ pairs : PairTuple, uprob (TupleHit pairs) := uprob_exists_le TupleHit
    _ ≤ ∑ _pairs : PairTuple, (1 / (2 : ℝ) ^ (rankCap * dyadicB d)) :=
        Finset.sum_le_sum fun p _ => hsingle p
    _ = (Fintype.card PairTuple : ℝ) / (2 : ℝ) ^ (rankCap * dyadicB d) := by
        simp [div_eq_mul_inv]
    _ ≤ (2 : ℝ) ^ (2 * rankCap * (dyadicEm d + 7)) /
          (2 : ℝ) ^ (2 * rankCap * (dyadicEm d + 7) + 5 * rankCap * dyadicEm d) := by
        rw [hcard_tuples]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) hexp)
    _ = (1 / 2 : ℝ) ^ (5 * rankCap * dyadicEm d) :=
        two_pow_div_two_pow_add _ _

private lemma uprob_largeRank_union_le (d : ℕ) :
    uprob (fun T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d) =>
      ∃ (w : Fin (dyadicL d) → Fin (dyadicN d)) (B : Finset (Fin (dyadicM d))),
        B.card = dyadicM d / 64 ∧ ∀ i ∈ B, LargeRankBlock w (fun k => T k i)) ≤ 1 / 16 := by
  classical
  let Idx := (Fin (dyadicL d) → Fin (dyadicN d)) × Finset (Fin (dyadicM d))
  let Ev (p : Idx) (T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d)) : Prop :=
    p.2.card = dyadicM d / 64 ∧ ∀ i ∈ p.2, LargeRankBlock p.1 (fun k => T k i)
  have hEv_prob : ∀ p : Idx, uprob (Ev p) ≤ (1 / 2 : ℝ) ^ (320 * dyadicEm d * dyadicM d) := by
    intro p
    by_cases hcard : p.2.card = dyadicM d / 64
    · have hpull : uprob (Ev p) ≤
          uprob (fun F : Fin (dyadicM d) → (Fin (dyadicN d) → AuxBlock (dyadicB d)) =>
            ∀ i ∈ p.2, LargeRankBlock p.1 (F i)) := by
        rw [← uprob_equiv (eBlocksEquiv (dyadicN d) (dyadicM d) (dyadicB d))]
        exact uprob_mono (fun _ hF i hi => hF.2 i hi)
      have hprod := uprob_sub_prod_le p.2 (fun _ => LargeRankBlock (b := dyadicB d) p.1)
        (by positivity) (fun _ _ => uprob_largeRankBlock_le d p.1)
      rw [hcard, ← pow_mul, dyadic_largeRank_prod_exp d] at hprod
      exact hpull.trans hprod
    · have h0 : uprob (Ev p) = 0 := by
        rw [uprob_eq_filter_div]
        have hempty : Finset.univ.filter (Ev p) = ∅ := by ext T; simp [Ev, hcard]
        simp [hempty]
      rw [h0]; positivity
  have hcard_Idx : (Fintype.card Idx : ℝ) ≤
      (2 : ℝ) ^ (256 * dyadicEm d * dyadicM d + dyadicM d) := by
    have hcard_nat : Fintype.card Idx = (dyadicN d) ^ (dyadicL d) * 2 ^ (dyadicM d) := by
      simp [Idx, Fintype.card_prod]
    have hnat_bound : (dyadicN d) ^ (dyadicL d) * 2 ^ (dyadicM d) ≤
        2 ^ (256 * dyadicEm d * dyadicM d + dyadicM d) := by
      calc (dyadicN d) ^ (dyadicL d) * 2 ^ (dyadicM d)
          ≤ (2 ^ (2 * dyadicEm d)) ^ (dyadicL d) * 2 ^ (dyadicM d) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (dyadicN_le_two_em d) (dyadicL d))
        _ = 2 ^ (2 * dyadicEm d * dyadicL d + dyadicM d) := by rw [← pow_mul, ← pow_add]
        _ = 2 ^ (256 * dyadicEm d * dyadicM d + dyadicM d) := by
            rw [dyadicL_def]; congr 1; ring
    rw [hcard_nat]
    exact_mod_cast hnat_bound
  have hexp_margin := dyadic_largeRank_margin d
  have hequiv : (fun T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d) =>
      ∃ (w : Fin (dyadicL d) → Fin (dyadicN d)) (B : Finset (Fin (dyadicM d))),
        B.card = dyadicM d / 64 ∧ ∀ i ∈ B, LargeRankBlock w (fun k => T k i)) =
      (fun T => ∃ p : Idx, Ev p T) := by
    ext T; simp [Idx, Ev, Prod.exists]
  rw [hequiv]
  calc uprob (fun T => ∃ p : Idx, Ev p T)
      ≤ ∑ p : Idx, uprob (Ev p) := uprob_exists_le Ev
    _ ≤ ∑ _p : Idx, (1 / 2 : ℝ) ^ (320 * dyadicEm d * dyadicM d) :=
        Finset.sum_le_sum fun p _ => hEv_prob p
    _ = (Fintype.card Idx : ℝ) * (1 / 2 : ℝ) ^ (320 * dyadicEm d * dyadicM d) := by simp
    _ ≤ (2 : ℝ) ^ (256 * dyadicEm d * dyadicM d + dyadicM d) *
          (1 / 2 : ℝ) ^ ((256 * dyadicEm d * dyadicM d + dyadicM d) + 4) := by
        refine mul_le_mul hcard_Idx ?_ (by positivity) (by positivity)
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) hexp_margin
    _ = 1 / 16 := two_pow_mul_half_pow_add_four _

private lemma uprob_smallRankHitBlock_le (d : ℕ) (code : ListCode d) :
    uprob (SmallRankHitBlock code) ≤ (1 / 2 : ℝ) ^ (13 * (dyadicU d) ^ 2) := by
  classical
  have hsingle : ∀ g ∈ decodeDiffs code,
      uprob (fun Fi : Fin (dyadicN d) → AuxBlock (dyadicB d) =>
        (∑ k : Fin (dyadicN d), g k • (Fi k).2) = 0) ≤ 1 / (2 : ℝ) ^ (dyadicB d) := by
    intro g hg
    have hg_ne : g ≠ 0 := decodeDiffs_ne_zero code hg
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (dyadicN d), g k₀ ≠ 0 := by
      by_contra! hall; exact hg_ne (funext hall)
    have hgk1 : g k₀ = 1 := (zmod2_zero_or_one (g k₀)).resolve_left hk₀
    let Φ : (Fin (dyadicN d) → AuxBlock (dyadicB d)) →+ BinaryCube (dyadicB d) :=
      { toFun := fun Fi => ∑ k : Fin (dyadicN d), g k • (Fi k).2
        map_zero' := by simp
        map_add' := fun F₁ F₂ => by
          change (∑ k : Fin (dyadicN d), g k • (F₁ k + F₂ k).2) = _
          simp [smul_add, Finset.sum_add_distrib] }
    have hsurj : Function.Surjective Φ := by
      intro y
      refine ⟨fun k => if k = k₀ then (0, y) else 0, ?_⟩
      change ∑ k : Fin (dyadicN d),
        g k • (if k = k₀ then ((0 : BinaryCube 3), y) else 0).2 = y
      rw [Finset.sum_eq_single k₀]
      · simp [hgk1]
      · intro k _ hne; simp [hne]
      · simp
    have hcard_b : (Fintype.card (BinaryCube (dyadicB d)) : ℝ) = (2 : ℝ) ^ (dyadicB d) := by
      have : Fintype.card (BinaryCube (dyadicB d)) = 2 ^ (dyadicB d) := by simp [BinaryCube]
      rw [this]; norm_num
    rw [← hcard_b]
    exact uprob_addHom_eq_le Φ hsurj 0
  have hcard_le :
      ((decodeDiffs code).card : ℝ) ≤
        (2 : ℝ) ^ (2 * (dyadicU d) ^ 2 + (rankCap + 44) + 2 * dyadicQ d) := by
    have h1 := decodeDiffs_card_le code
    rw [dyadicSmax_sq d] at h1
    exact_mod_cast h1
  have hexp := dyadic_smallRank_block_exp d
  calc uprob (SmallRankHitBlock code)
      ≤ ∑ g ∈ decodeDiffs code,
          uprob (fun Fi : Fin (dyadicN d) → AuxBlock (dyadicB d) =>
            (∑ k : Fin (dyadicN d), g k • (Fi k).2) = 0) :=
        uprob_exists_finset_le (decodeDiffs code) _
    _ ≤ ∑ _g ∈ decodeDiffs code, (1 / (2 : ℝ) ^ (dyadicB d)) := Finset.sum_le_sum hsingle
    _ = ((decodeDiffs code).card : ℝ) / (2 : ℝ) ^ (dyadicB d) := by simp [div_eq_mul_inv]
    _ ≤ (2 : ℝ) ^ (2 * (dyadicU d) ^ 2 + (rankCap + 44) + 2 * dyadicQ d) /
          (2 : ℝ) ^ ((2 * (dyadicU d) ^ 2 + (rankCap + 44) + 2 * dyadicQ d) + 13 * (dyadicU d) ^ 2) := by
        calc ((decodeDiffs code).card : ℝ) / (2 : ℝ) ^ (dyadicB d)
            ≤ (2 : ℝ) ^ (2 * (dyadicU d) ^ 2 + (rankCap + 44) + 2 * dyadicQ d) /
                (2 : ℝ) ^ (dyadicB d) :=
              div_le_div_of_nonneg_right hcard_le (by positivity)
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_right₀ (by norm_num) hexp)
    _ = (1 / 2 : ℝ) ^ (13 * (dyadicU d) ^ 2) :=
        two_pow_div_two_pow_add _ _

private lemma card_listCode_le (d : ℕ) :
    (Fintype.card (ListCode d) : ℝ) ≤
      (2 : ℝ) ^ ((dyadicM d / 32) * (dyadicU d) ^ 2 + dyadicM d) := by
  have hm64 := dyadicM_div64_mul d
  have hHamL : (Fintype.card (HammingSub (dyadicN d) (dyadicL d)) : ℝ) ≤
      (2 : ℝ) ^ (512 * dyadicQ d * dyadicM d) := by
    have h1 := card_hammingSub_le (dyadicL_pos d) (dyadicL_le_N d)
    have hratio : 4 * (dyadicN d : ℝ) / (dyadicL d : ℝ) ≤ (2 : ℝ) ^ (4 * dyadicQ d) := by
      have hL_pos : (0 : ℝ) < (dyadicL d : ℝ) := by exact_mod_cast dyadicL_pos d
      rw [div_le_iff₀ hL_pos]
      exact_mod_cast dyadic_kernel_ratio d
    calc (Fintype.card (HammingSub (dyadicN d) (dyadicL d)) : ℝ)
        ≤ ((2 : ℝ) ^ (4 * dyadicQ d)) ^ (dyadicL d) :=
          h1.trans (pow_le_pow_left₀ (by positivity) hratio _)
      _ = (2 : ℝ) ^ (512 * dyadicQ d * dyadicM d) := by
          rw [← pow_mul, dyadicL_def]; congr 1; ring
  have hFac1 :
      (Fintype.card (Fin (128 * dyadicU d) → HammingSub (dyadicN d) (dyadicL d)) : ℝ) ≤
        (2 : ℝ) ^ ((dyadicM d / 64) * (dyadicU d) ^ 2) := by
    have hcard :
        (Fintype.card (Fin (128 * dyadicU d) → HammingSub (dyadicN d) (dyadicL d)) : ℝ) =
          (Fintype.card (HammingSub (dyadicN d) (dyadicL d)) : ℝ) ^ (128 * dyadicU d) := by
      simp
    rw [hcard]
    calc (Fintype.card (HammingSub (dyadicN d) (dyadicL d)) : ℝ) ^ (128 * dyadicU d)
        ≤ ((2 : ℝ) ^ (512 * dyadicQ d * dyadicM d)) ^ (128 * dyadicU d) :=
          pow_le_pow_left₀ (by positivity) hHamL _
      _ = (2 : ℝ) ^ ((512 * dyadicQ d * dyadicM d) * (128 * dyadicU d)) := (pow_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ ((dyadicM d / 64) * (dyadicU d) ^ 2) :=
          pow_le_pow_right₀ (by norm_num) (dyadic_listCode_fac1_exp d)
  have h2h1 : 1 ≤ 2 * dyadicH d := by have := dyadicH_pos d; omega
  have hHam2h : (Fintype.card (HammingSub (dyadicN d) (2 * dyadicH d)) : ℝ) ≤
      (2 : ℝ) ^ (12 * dyadicQ d * dyadicH d) := by
    have h1 := card_hammingSub_le h2h1 (dyadic_two_H_le_N d)
    have hratio : 4 * (dyadicN d : ℝ) / ((2 * dyadicH d : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (6 * dyadicQ d) := by
      have hpos : (0 : ℝ) < ((2 * dyadicH d : ℕ) : ℝ) := by exact_mod_cast h2h1
      rw [div_le_iff₀ hpos]
      exact_mod_cast dyadic_listCode_fac2_ratio d
    calc (Fintype.card (HammingSub (dyadicN d) (2 * dyadicH d)) : ℝ)
        ≤ ((2 : ℝ) ^ (6 * dyadicQ d)) ^ (2 * dyadicH d) :=
          h1.trans (pow_le_pow_left₀ (by positivity) hratio _)
      _ = (2 : ℝ) ^ (12 * dyadicQ d * dyadicH d) := by rw [← pow_mul]; congr 1; ring
  have hFac2 :
      (Fintype.card (Fin (dyadicKdim d) →
        Fin (128 * dyadicU d) × Fin (128 * dyadicU d) ×
          HammingSub (dyadicN d) (2 * dyadicH d)) : ℝ) ≤
        (2 : ℝ) ^ ((dyadicM d / 64) * (dyadicU d) ^ 2) := by
    have h128u_le : ((128 * dyadicU d : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * dyadicQ d) := by
      exact_mod_cast dyadic_128U_le_pow2Q d
    have htriple :
        (Fintype.card (Fin (128 * dyadicU d) × Fin (128 * dyadicU d) ×
          HammingSub (dyadicN d) (2 * dyadicH d)) : ℝ) ≤
          (2 : ℝ) ^ (16 * dyadicQ d * dyadicH d) := by
      have hprod :
          (Fintype.card (Fin (128 * dyadicU d) × Fin (128 * dyadicU d) ×
            HammingSub (dyadicN d) (2 * dyadicH d)) : ℝ) =
          ((128 * dyadicU d : ℕ) : ℝ) * ((128 * dyadicU d : ℕ) : ℝ) *
            (Fintype.card (HammingSub (dyadicN d) (2 * dyadicH d)) : ℝ) := by
        simp [mul_assoc]
      rw [hprod]
      have hh1 : 1 ≤ dyadicH d := dyadicH_pos d
      have hexp_tr : 2 * dyadicQ d + 2 * dyadicQ d + 12 * dyadicQ d * dyadicH d ≤
          16 * dyadicQ d * dyadicH d := by nlinarith
      calc ((128 * dyadicU d : ℕ) : ℝ) * ((128 * dyadicU d : ℕ) : ℝ) *
            (Fintype.card (HammingSub (dyadicN d) (2 * dyadicH d)) : ℝ)
          ≤ (2 : ℝ) ^ (2 * dyadicQ d) * (2 : ℝ) ^ (2 * dyadicQ d) *
              (2 : ℝ) ^ (12 * dyadicQ d * dyadicH d) := by
            apply mul_le_mul (mul_le_mul h128u_le h128u_le (by positivity) (by positivity))
              hHam2h (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (2 * dyadicQ d + 2 * dyadicQ d + 12 * dyadicQ d * dyadicH d) := by
            rw [← pow_add, ← pow_add]
        _ ≤ (2 : ℝ) ^ (16 * dyadicQ d * dyadicH d) :=
            pow_le_pow_right₀ (by norm_num) hexp_tr
    have hcard_fun :
        (Fintype.card (Fin (dyadicKdim d) →
          Fin (128 * dyadicU d) × Fin (128 * dyadicU d) ×
            HammingSub (dyadicN d) (2 * dyadicH d)) : ℝ) =
          (Fintype.card (Fin (128 * dyadicU d) × Fin (128 * dyadicU d) ×
            HammingSub (dyadicN d) (2 * dyadicH d)) : ℝ) ^ (dyadicKdim d) := by
      simp
    rw [hcard_fun]
    calc (Fintype.card (Fin (128 * dyadicU d) × Fin (128 * dyadicU d) ×
            HammingSub (dyadicN d) (2 * dyadicH d)) : ℝ) ^ (dyadicKdim d)
        ≤ ((2 : ℝ) ^ (16 * dyadicQ d * dyadicH d)) ^ (dyadicKdim d) :=
          pow_le_pow_left₀ (by positivity) htriple _
      _ = (2 : ℝ) ^ ((16 * dyadicQ d * dyadicH d) * dyadicKdim d) := (pow_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ ((dyadicM d / 64) * (dyadicU d) ^ 2) :=
          pow_le_pow_right₀ (by norm_num) (dyadic_listCode_fac2_exp d)
  have hFac3 :
      (Fintype.card (Fin (dyadicSmax d) → BinaryCube (dyadicKdim d)) : ℝ) ≤
        (2 : ℝ) ^ (dyadicM d) := by
    have hnat : Fintype.card (Fin (dyadicSmax d) → BinaryCube (dyadicKdim d)) =
        2 ^ (dyadicSmax d * dyadicKdim d) := by
      simp only [BinaryCube, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [← pow_mul, Nat.mul_comm]
    rw [hnat]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (dyadic_listCode_fac3_exp d)
  have hprod_card : (Fintype.card (ListCode d) : ℝ) =
      (Fintype.card (Fin (128 * dyadicU d) → HammingSub (dyadicN d) (dyadicL d)) : ℝ) *
      ((Fintype.card (Fin (dyadicKdim d) →
        Fin (128 * dyadicU d) × Fin (128 * dyadicU d) ×
          HammingSub (dyadicN d) (2 * dyadicH d)) : ℝ) *
      (Fintype.card (Fin (dyadicSmax d) → BinaryCube (dyadicKdim d)) : ℝ)) := by
    simp [ListCode]
  rw [hprod_card]
  have hsum_exp :
      (dyadicM d / 64) * (dyadicU d) ^ 2 +
        ((dyadicM d / 64) * (dyadicU d) ^ 2 + dyadicM d) =
        (dyadicM d / 32) * (dyadicU d) ^ 2 + dyadicM d := by
    have hm32 : dyadicM d / 32 = 2 * (dyadicM d / 64) := by omega
    rw [hm32]; ring
  calc (Fintype.card (Fin (128 * dyadicU d) → HammingSub (dyadicN d) (dyadicL d)) : ℝ) *
        ((Fintype.card (Fin (dyadicKdim d) →
          Fin (128 * dyadicU d) × Fin (128 * dyadicU d) ×
            HammingSub (dyadicN d) (2 * dyadicH d)) : ℝ) *
        (Fintype.card (Fin (dyadicSmax d) → BinaryCube (dyadicKdim d)) : ℝ))
      ≤ (2 : ℝ) ^ ((dyadicM d / 64) * (dyadicU d) ^ 2) *
          ((2 : ℝ) ^ ((dyadicM d / 64) * (dyadicU d) ^ 2) * (2 : ℝ) ^ (dyadicM d)) := by
        apply mul_le_mul hFac1 (mul_le_mul hFac2 hFac3 (by positivity) (by positivity))
          (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((dyadicM d / 64) * (dyadicU d) ^ 2 +
          ((dyadicM d / 64) * (dyadicU d) ^ 2 + dyadicM d)) := by rw [← pow_add, ← pow_add]
    _ = (2 : ℝ) ^ ((dyadicM d / 32) * (dyadicU d) ^ 2 + dyadicM d) := by rw [hsum_exp]

private lemma uprob_smallRank_union_le (d : ℕ) :
    uprob (fun T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d) =>
      ∃ (code : ListCode d) (B : Finset (Fin (dyadicM d))),
        B.card = dyadicM d / 64 ∧ ∀ i ∈ B, SmallRankHitBlock code (fun k => T k i)) ≤ 1 / 16 := by
  classical
  let Idx := ListCode d × Finset (Fin (dyadicM d))
  let Ev (p : Idx) (T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d)) : Prop :=
    p.2.card = dyadicM d / 64 ∧ ∀ i ∈ p.2, SmallRankHitBlock p.1 (fun k => T k i)
  have hEv_prob : ∀ p : Idx, uprob (Ev p) ≤
      (1 / 2 : ℝ) ^ ((dyadicM d / 8) * (dyadicU d) ^ 2) := by
    intro p
    by_cases hcard : p.2.card = dyadicM d / 64
    · have hpull : uprob (Ev p) ≤
          uprob (fun F : Fin (dyadicM d) → (Fin (dyadicN d) → AuxBlock (dyadicB d)) =>
            ∀ i ∈ p.2, SmallRankHitBlock p.1 (F i)) := by
        rw [← uprob_equiv (eBlocksEquiv (dyadicN d) (dyadicM d) (dyadicB d))]
        exact uprob_mono (fun _ hF i hi => hF.2 i hi)
      have hprod := uprob_sub_prod_le p.2 (fun _ => SmallRankHitBlock p.1)
        (by positivity) (fun _ _ => uprob_smallRankHitBlock_le d p.1)
      rw [hcard, ← pow_mul] at hprod
      have hexp_ge : (dyadicM d / 8) * (dyadicU d) ^ 2 ≤
          13 * (dyadicU d) ^ 2 * (dyadicM d / 64) := by
        have hm64 := dyadicM_div64_mul d
        have hm8 : dyadicM d / 8 = 8 * (dyadicM d / 64) := by omega
        rw [hm8]; nlinarith
      exact hpull.trans (hprod.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) hexp_ge))
    · have h0 : uprob (Ev p) = 0 := by
        rw [uprob_eq_filter_div]
        have hempty : Finset.univ.filter (Ev p) = ∅ := by ext T; simp [Ev, hcard]
        simp [hempty]
      rw [h0]; positivity
  have hcard_Idx : (Fintype.card Idx : ℝ) ≤
      (2 : ℝ) ^ ((dyadicM d / 32) * (dyadicU d) ^ 2 + 2 * dyadicM d) := by
    have hprod : (Fintype.card Idx : ℝ) =
        (Fintype.card (ListCode d) : ℝ) * (2 : ℝ) ^ (dyadicM d) := by
      simp [Idx, Fintype.card_prod]
    rw [hprod]
    calc (Fintype.card (ListCode d) : ℝ) * (2 : ℝ) ^ (dyadicM d)
        ≤ (2 : ℝ) ^ ((dyadicM d / 32) * (dyadicU d) ^ 2 + dyadicM d) *
            (2 : ℝ) ^ (dyadicM d) :=
          mul_le_mul_of_nonneg_right (card_listCode_le d) (by positivity)
      _ = (2 : ℝ) ^ ((dyadicM d / 32) * (dyadicU d) ^ 2 + 2 * dyadicM d) := by
          rw [← pow_add]; congr 1; ring
  have hexp_margin := dyadic_smallRank_margin d
  have hequiv : (fun T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d) =>
      ∃ (code : ListCode d) (B : Finset (Fin (dyadicM d))),
        B.card = dyadicM d / 64 ∧ ∀ i ∈ B, SmallRankHitBlock code (fun k => T k i)) =
      (fun T => ∃ p : Idx, Ev p T) := by
    ext T; simp [Idx, Ev, Prod.exists]
  rw [hequiv]
  calc uprob (fun T => ∃ p : Idx, Ev p T)
      ≤ ∑ p : Idx, uprob (Ev p) := uprob_exists_le Ev
    _ ≤ ∑ _p : Idx, (1 / 2 : ℝ) ^ ((dyadicM d / 8) * (dyadicU d) ^ 2) :=
        Finset.sum_le_sum fun p _ => hEv_prob p
    _ = (Fintype.card Idx : ℝ) * (1 / 2 : ℝ) ^ ((dyadicM d / 8) * (dyadicU d) ^ 2) := by simp
    _ ≤ (2 : ℝ) ^ ((dyadicM d / 32) * (dyadicU d) ^ 2 + 2 * dyadicM d) *
          (1 / 2 : ℝ) ^ (((dyadicM d / 32) * (dyadicU d) ^ 2 + 2 * dyadicM d) + 4) := by
        refine mul_le_mul hcard_Idx ?_ (by positivity) (by positivity)
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) hexp_margin
    _ = 1 / 16 := two_pow_mul_half_pow_add_four _

/-- Main step-table existence theorem: for every codimension `d : ℕ`, there exists a step table
`T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d)` satisfying `GoodStepTable d T`. -/
theorem exists_goodStepTable (d : ℕ) :
    ∃ T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d), GoodStepTable d T := by
  classical
  let Ω := Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d)
  let Bad0 (T : Ω) : Prop := ¬ IsUniversalOn d (stepSetHalf T 0)
  let Bad1 (T : Ω) : Prop := ¬ IsUniversalOn d (stepSetHalf T 1)
  let BadK (T : Ω) : Prop :=
    ∃ v : BinaryCube (dyadicN d), v ≠ 0 ∧ hammingWeight v ≤ dyadicL d ∧ stepOffsetMap T v = 0
  let BadL (T : Ω) : Prop :=
    ∃ (w : Fin (dyadicL d) → Fin (dyadicN d)) (B : Finset (Fin (dyadicM d))),
      B.card = dyadicM d / 64 ∧ ∀ i ∈ B, LargeRankBlock w (fun k => T k i)
  let BadS (T : Ω) : Prop :=
    ∃ (code : ListCode d) (B : Finset (Fin (dyadicM d))),
      B.card = dyadicM d / 64 ∧ ∀ i ∈ B, SmallRankHitBlock code (fun k => T k i)
  let BadAny (T : Ω) : Prop := Bad0 T ∨ Bad1 T ∨ BadK T ∨ BadL T ∨ BadS T
  have h0 := uprob_not_universalHalf_le d 0
  have h1 := uprob_not_universalHalf_le d 1
  have hK := uprob_badKernel_le d
  have hL := uprob_largeRank_union_le d
  have hS := uprob_smallRank_union_le d
  have hAny_lt : uprob BadAny < 1 := by
    have hu1 := uprob_or_le Bad0 (fun T => Bad1 T ∨ BadK T ∨ BadL T ∨ BadS T)
    have hu2 := uprob_or_le Bad1 (fun T => BadK T ∨ BadL T ∨ BadS T)
    have hu3 := uprob_or_le BadK (fun T => BadL T ∨ BadS T)
    have hu4 := uprob_or_le BadL BadS
    linarith
  obtain ⟨T, hgood⟩ := exists_not_of_uprob_lt_one hAny_lt
  unfold BadAny at hgood
  push Not at hgood
  rcases hgood with ⟨hU0, hU1, hKer, hNoL, hNoS⟩
  have hU0' : IsUniversalOn d (stepSetHalf T 0) := of_not_not hU0
  have hU1' : IsUniversalOn d (stepSetHalf T 1) := of_not_not hU1
  refine ⟨T, ?_, ?_, ?_⟩
  · intro idx
    fin_cases idx
    · exact hU0'
    · exact hU1'
  · intro v hv_ne hwt h0_eq
    exact hKer ⟨v, hv_ne, hwt, h0_eq⟩
  · intro w hw_inj
    by_contra! hlt
    rcases badFresh_implies_large_or_small T w hw_inj hlt with
      ⟨B, hBc, hBL⟩ | ⟨code, B, hBc, hBS⟩
    · exact hNoL ⟨w, B, hBc, hBL⟩
    · exact hNoS ⟨code, B, hBc, hBS⟩

end TruthMines.Results.Green52AffineConverse
