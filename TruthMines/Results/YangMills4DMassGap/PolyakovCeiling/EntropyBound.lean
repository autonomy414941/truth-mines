module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Period
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Exact spectral-to-Rényi ceiling arithmetic

The true excited trace above the maximal eigenvalue bounds reciprocal
purity. The rounded decimal in the cylinder energy argument is replaced
by the rigorous inequality `32 log 24 < 1017/10`. The finite threshold
uses a rational exponential-series enclosure, not an approximate float.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.PolyakovCeiling

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

theorem log24_bound : 32 * Real.log 24 < (1017/10 : ℝ) := by
  have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ (1017/320:ℝ) by norm_num) 18
  norm_num [Finset.sum_range_succ, Nat.factorial] at hs
  have he : (24:ℝ) < Real.exp (1017/320) := by linarith
  have h := (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<24)).mpr he
  linarith

private theorem bernoulli_sub_pow (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) :
    1-(k:ℝ)*s ≤ (1-s)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hs1)
    nlinarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ)) (sq_nonneg s)]

private theorem finite_ceiling_constant :
    Real.exp (3/50:ℝ) < 1+(1-(1017/10:ℝ)/(51*4))^4 := by
  have h := Real.exp_bound' (show 0 ≤ (3/50:ℝ) by norm_num)
    (show (3/50:ℝ) ≤ 1 by norm_num) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

/-- A strictly positive lower bound for the excited relative trace at all
multiples of four and all couplings in the stated regime. -/
theorem ceiling_power (L : ℕ) (hL : 4 ≤ L) (hdiv : 4 ∣ L) {β : ℝ}
    (hβ : 51*(L:ℝ)^3 ≤ β) :
    Real.exp (3/50:ℝ) < 1+(1-(1017/10:ℝ)*(L:ℝ)^2/β)^L := by
  obtain ⟨k,hk⟩ := hdiv
  have hkp : 0 < k := by omega
  have hLp : 0 < (L:ℝ) := by positivity
  have hbp : 0 < β := lt_of_lt_of_le (by positivity) hβ
  let s : ℝ := (1017/10)*(L:ℝ)^2/β
  have hs : s ≤ (1017/10:ℝ)/(51*(L:ℝ)) := by
    dsimp [s]
    rw [div_le_div_iff₀ hbp (by positivity)]
    have h := mul_le_mul_of_nonneg_left hβ (show 0 ≤ (1017/10:ℝ) by norm_num)
    nlinarith
  have hs1 : s ≤ 1 := hs.trans (by
    rw [div_le_iff₀ (by positivity)]
    exact le_trans (by norm_num : (1017/10:ℝ) ≤ 51*4)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hL) (by norm_num)))
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hks : (k:ℝ)*s ≤ (1017/10:ℝ)/(51*4) := by
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
    rw [hk]
    push_cast
    field_simp
  have hbase : 1-(1017/10:ℝ)/(51*4) ≤ (1-s)^k := by
    linarith [bernoulli_sub_pow s hs0 hs1 k]
  have hpow := pow_le_pow_left₀
    (show 0 ≤ 1-(1017/10:ℝ)/(51*4) by norm_num) hbase 4
  rw [← pow_mul, Nat.mul_comm k 4, ← hk] at hpow
  exact finite_ceiling_constant.trans_le (add_le_add_left hpow 1)

/-- An actual transfer excited eigenvalue above the specified relative
threshold bounds the log of the reciprocal purity; no finite-rank cutoff. -/
theorem log_purity_gt_of_excited {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : ThermalTransfer H) {i j : T.Index} (hij : j ≠ i)
    (hi : 0 < T.value i) (htop : ∀ a, T.value a ≤ T.value i)
    (L : ℕ) (hL : 4 ≤ L) (hdiv : 4 ∣ L) {β : ℝ} (hβ : 51*(L:ℝ)^3 ≤ β)
    (hexc : (1-(1017/10:ℝ)*(L:ℝ)^2/β)*T.value i < T.value j) :
    (3/50:ℝ) < Real.log (1+T.defect L) := by
  classical
  have hp : 0 < L := by omega
  have hbp : 0 < β := lt_of_lt_of_le (by positivity) hβ
  let x : ℝ := 1-(1017/10:ℝ)*(L:ℝ)^2/β
  have hx : 0 ≤ x := by
    dsimp [x]
    rw [sub_nonneg, div_le_iff₀ hbp, one_mul]
    have h₁ : (4:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith [mul_nonneg (show 0 ≤ (51:ℝ)*(L:ℝ)-(1017/10:ℝ) by linarith)
      (sq_nonneg (L:ℝ))]
  have hpow := pow_le_pow_left₀ hx
    ((le_div_iff₀ hi).mpr (show x*T.value i ≤ T.value j from hexc.le)) L
  have hsum : T.value i^L+T.value j^L ≤ T.Z L := by
    have hh := (T.summable L hp).sum_le_tsum ({i,j}:Finset T.Index)
      (fun a _ => pow_nonneg (T.nonneg a) L)
    simpa [Finset.sum_insert, Ne.symm hij, ThermalTransfer.Z] using hh
  have he : x^L ≤ T.excess L i := by
    rw [ThermalTransfer.excess, le_sub_iff_add_le, le_div_iff₀ (pow_pos hi L)]
    rw [div_pow] at hpow
    have h := (le_div_iff₀ (pow_pos hi L)).mp hpow
    linarith
  have h := (ceiling_power L hL hdiv hβ).trans_le
    (add_le_add_left (he.trans (T.excess_le_defect hi htop hp)) 1)
  have hpos : 0 < 1+T.defect L := (Real.exp_pos _).trans h
  exact (Real.lt_log_iff_exp_lt hpos).mpr h

end TruthMines.Results.YangMills4DMassGap.PolyakovCeiling
