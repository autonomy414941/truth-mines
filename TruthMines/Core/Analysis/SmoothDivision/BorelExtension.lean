/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Émile Borel's Theorem and Half-Line Smooth Extension

This module formalizes Émile Borel's classical theorem on prescribed Taylor
series (É. Borel 1895; L. Hörmander, *The Analysis of Linear Partial
Differential Operators I*, Theorem 1.2.6) and its consequence for extending
one-sided smooth functions on a closed half-line to globally smooth functions
on `ℝ`:

* `exists_contDiff_iteratedDeriv_eq`: for every real sequence `c : ℕ → ℝ`,
  there exists a compactly supported `C^∞` function `f : ℝ → ℝ` with
  `iteratedDeriv n f 0 = c n` for every `n : ℕ`.
* `contDiff_zeroExtIci`: a `C^∞` function on `Set.Ici 0` whose one-sided
  iterated derivatives all vanish at `0` extends by `0` on `(-∞, 0)` to a
  globally `C^∞` function on `ℝ`.
* `exists_contDiff_eqOn_Ici` and `exists_contDiff_eqOn_Ici_of_base`: every
  `C^∞` function on `Set.Ici a` extends to a globally `C^∞` function on `ℝ`.
-/

@[expose] public noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.Core.Analysis.SmoothDivision

/-! ### Émile Borel's theorem on prescribed Taylor jets -/

private def borelBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private lemma borelBump_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    borelBump x = 0 := by
  apply borelBump.zero_of_le_dist
  simpa [borelBump, Real.dist_eq] using hx

private lemma exists_bound_iteratedDeriv_of_vanish_outside {h : ℝ → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hvanish : ∀ x : ℝ, 1 < |x| → h x = 0) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖iteratedDeriv j h x‖ ≤ C := by
  have hcont : Continuous (iteratedDeriv j h) :=
    hh.continuous_iteratedDeriv j (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · exact (hC x hx).trans (le_max_left _ _)
  · have hgt : 1 < |x| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hev : h =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen {y : ℝ | 1 < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hgt] with y hy
      exact hvanish y hy
    have hzero : iteratedDeriv j h x = 0 := by
      rw [hev.iteratedDeriv_eq j]
      simp
    rw [hzero, norm_zero]
    exact le_max_right _ _

private def bumpDerivBound (j : ℕ) : ℝ :=
  (exists_bound_iteratedDeriv_of_vanish_outside
    (borelBump.contDiff (n := (⊤ : ℕ∞)))
    (fun _ hx => borelBump_zero_of_one_le_abs hx.le) j).choose

private lemma bumpDerivBound_nonneg (j : ℕ) : 0 ≤ bumpDerivBound j :=
  (exists_bound_iteratedDeriv_of_vanish_outside
    (borelBump.contDiff (n := (⊤ : ℕ∞)))
    (fun _ hx => borelBump_zero_of_one_le_abs hx.le) j).choose_spec.1

private lemma norm_iteratedDeriv_borelBump_le (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j borelBump x‖ ≤ bumpDerivBound j :=
  (exists_bound_iteratedDeriv_of_vanish_outside
    (borelBump.contDiff (n := (⊤ : ℕ∞)))
    (fun _ hx => borelBump_zero_of_one_le_abs hx.le) j).choose_spec.2 x

private def bumpMaxBound (k : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range (k + 1), bumpDerivBound j

private lemma one_le_bumpMaxBound (k : ℕ) : 1 ≤ bumpMaxBound k := by
  have hsum : 0 ≤ ∑ j ∈ Finset.range (k + 1), bumpDerivBound j :=
    Finset.sum_nonneg fun j _ => bumpDerivBound_nonneg j
  unfold bumpMaxBound
  linarith

private lemma bumpMaxBound_mono {k m : ℕ} (hkm : k ≤ m) :
    bumpMaxBound k ≤ bumpMaxBound m := by
  unfold bumpMaxBound
  have hsub : Finset.range (k + 1) ⊆ Finset.range (m + 1) :=
    Finset.range_mono (Nat.succ_le_succ hkm)
  linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => bumpDerivBound_nonneg j)]

private lemma norm_iteratedDeriv_borelBump_le_max {j k : ℕ} (hjk : j ≤ k) (x : ℝ) :
    ‖iteratedDeriv j borelBump x‖ ≤ bumpMaxBound k := by
  have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjk)
  have hle : bumpDerivBound j ≤ ∑ i ∈ Finset.range (k + 1), bumpDerivBound i :=
    Finset.single_le_sum (fun i _ => bumpDerivBound_nonneg i) hmem
  exact (norm_iteratedDeriv_borelBump_le j x).trans (by unfold bumpMaxBound; linarith)

private def borelScale (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  max 1 (|c n| * (4 : ℝ) ^ n * bumpMaxBound n)

private lemma one_le_borelScale (c : ℕ → ℝ) (n : ℕ) : 1 ≤ borelScale c n :=
  le_max_left _ _

private lemma borelScale_pos (c : ℕ → ℝ) (n : ℕ) : 0 < borelScale c n :=
  lt_of_lt_of_le zero_lt_one (one_le_borelScale c n)

private def borelTerm (c : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (c n / (n.factorial : ℝ)) * (x ^ n * borelBump (borelScale c n * x))

private lemma contDiff_borelTerm (c : ℕ → ℝ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (borelTerm c n) := by
  unfold borelTerm
  have hscale : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => borelScale c n * x) :=
    contDiff_const.mul contDiff_id
  exact contDiff_const.mul ((contDiff_id.pow n).mul ((borelBump.contDiff (n := (⊤ : ℕ∞))).comp hscale))

private lemma borelTerm_zero_of_one_le_abs (c : ℕ → ℝ) (n : ℕ) {x : ℝ} (hx : 1 ≤ |x|) :
    borelTerm c n x = 0 := by
  have ht : 1 ≤ borelScale c n := one_le_borelScale c n
  have hmul : 1 ≤ |borelScale c n * x| := by
    rw [abs_mul, abs_of_pos (borelScale_pos c n)]
    nlinarith
  simp [borelTerm, borelBump_zero_of_one_le_abs hmul]

private lemma iteratedDeriv_borelTerm_zero (c : ℕ → ℝ) (k n : ℕ) :
    iteratedDeriv k (borelTerm c n) 0 = if k = n then c n else 0 := by
  have hcont : ContinuousAt (fun x : ℝ => borelScale c n * x) 0 :=
    (continuous_const.mul continuous_id).continuousAt
  have hbump1 : (fun x : ℝ => borelBump (borelScale c n * x)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (1 : ℝ)) := by
    have htend : Tendsto (fun x : ℝ => borelScale c n * x) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hcont.tendsto
    exact htend.eventually borelBump.eventuallyEq_one
  have hev : borelTerm c n =ᶠ[𝓝 (0 : ℝ)] fun x : ℝ => (c n / (n.factorial : ℝ)) * x ^ n := by
    filter_upwards [hbump1] with x hx
    simp [borelTerm, hx]
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  split_ifs with hkn
  · have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfac]
  · simp

private lemma nat_descFactorial_le_factorial (n j : ℕ) : n.descFactorial j ≤ n.factorial := by
  by_cases hjn : j ≤ n
  · have hmul : n.descFactorial j * (n - j).factorial = n.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (j.factorial),
        Nat.choose_mul_factorial_mul_factorial hjn]
    calc n.descFactorial j
        ≤ n.descFactorial j * (n - j).factorial :=
          Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
      _ = n.factorial := hmul
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hjn)]
    exact Nat.zero_le _

private lemma descFactorial_div_factorial_le_one (n j : ℕ) :
    (n.descFactorial j : ℝ) / (n.factorial : ℝ) ≤ 1 := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  rw [div_le_one hfac_pos]
  exact_mod_cast nat_descFactorial_le_factorial n j

private lemma norm_iteratedDeriv_borelTerm_le_of_lt (c : ℕ → ℝ) {k n : ℕ} (hkn : k < n) (x : ℝ) :
    ‖iteratedDeriv k (borelTerm c n) x‖ ≤ (1 / 2 : ℝ) ^ n := by
  let t : ℝ := borelScale c n
  have ht1 : 1 ≤ t := one_le_borelScale c n
  have ht_pos : 0 < t := borelScale_pos c n
  by_cases hx : 1 < t * |x|
  · have hopen : IsOpen {y : ℝ | 1 < t * |y|} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_abs)
    have hev : borelTerm c n =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      have hy' : 1 ≤ |t * y| := by
        rw [abs_mul, abs_of_pos ht_pos]
        exact hy.le
      simp [borelTerm, t, borelBump_zero_of_one_le_abs hy']
    rw [hev.iteratedDeriv_eq k]
    simp
  · have hx_le : |x| ≤ t⁻¹ := by
      have hle : t * |x| ≤ 1 := not_lt.mp hx
      have h1 : |x| ≤ 1 / t := (le_div_iff₀' ht_pos).mpr hle
      simpa [one_div] using h1
    have hpow_cd : ContDiffAt ℝ k (fun y : ℝ => y ^ n) x :=
      (contDiff_id.pow n).contDiffAt
    have hbump_cd : ContDiffAt ℝ k (fun y : ℝ => borelBump (t * y)) x :=
      (((borelBump.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.mul contDiff_id)).of_le
        (by simp)).contDiffAt
    have hleib : iteratedDeriv k (borelTerm c n) x =
        (c n / (n.factorial : ℝ)) *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * iteratedDeriv j (fun y : ℝ => y ^ n) x *
              iteratedDeriv (k - j) (fun y : ℝ => borelBump (t * y)) x := by
      unfold borelTerm
      rw [iteratedDeriv_const_mul_field]
      congr 1
      exact iteratedDeriv_fun_mul hpow_cd hbump_cd
    have hterm_le : ∀ j ∈ Finset.range (k + 1),
        ‖(c n / (n.factorial : ℝ)) *
          ((k.choose j : ℝ) * iteratedDeriv j (fun y : ℝ => y ^ n) x *
            iteratedDeriv (k - j) (fun y : ℝ => borelBump (t * y)) x)‖ ≤
        (k.choose j : ℝ) * (|c n| * bumpMaxBound k * t⁻¹) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow_d : iteratedDeriv j (fun y : ℝ => y ^ n) x =
          (n.descFactorial j : ℝ) * x ^ (n - j) := by
        simp
      have hbump_d : iteratedDeriv (k - j) (fun y : ℝ => borelBump (t * y)) x =
          t ^ (k - j) * iteratedDeriv (k - j) borelBump (t * x) := by
        have hcomp := congrFun (iteratedDeriv_comp_const_mul
          (n := k - j) (borelBump.contDiff (n := (⊤ : ℕ∞)).of_le (by simp)) t) x
        simpa using hcomp
      rw [hpow_d, hbump_d]
      have hrearr :
          (c n / (n.factorial : ℝ)) *
            ((k.choose j : ℝ) * ((n.descFactorial j : ℝ) * x ^ (n - j)) *
              (t ^ (k - j) * iteratedDeriv (k - j) borelBump (t * x))) =
          (k.choose j : ℝ) * c n * ((n.descFactorial j : ℝ) / (n.factorial : ℝ)) *
            (x ^ (n - j) * t ^ (k - j)) * iteratedDeriv (k - j) borelBump (t * x) := by
        ring
      rw [hrearr]
      simp only [Real.norm_eq_abs, abs_mul, abs_pow]
      have hch_nonneg : (0 : ℝ) ≤ (k.choose j : ℝ) := by positivity
      have hdesc_nonneg : (0 : ℝ) ≤ (n.descFactorial j : ℝ) / (n.factorial : ℝ) := by positivity
      have hdesc_le : |(n.descFactorial j : ℝ) / (n.factorial : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg hdesc_nonneg]
        exact descFactorial_div_factorial_le_one n j
      have hpow_cancel : |x| ^ (n - j) * |t| ^ (k - j) ≤ t⁻¹ := by
        rw [abs_of_pos ht_pos]
        have h1 : |x| ^ (n - j) ≤ t⁻¹ ^ (n - j) :=
          pow_le_pow_left₀ (abs_nonneg x) hx_le (n - j)
        have hsplit : n - j = (n - k) + (k - j) := by omega
        have h2 : t⁻¹ ^ (n - j) * t ^ (k - j) = t⁻¹ ^ (n - k) := by
          rw [hsplit, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ ht_pos.ne', one_pow, mul_one]
        have h3 : t⁻¹ ^ (n - k) ≤ t⁻¹ := by
          have hinv_le1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
          have hinv_nonneg : 0 ≤ t⁻¹ := inv_nonneg.mpr ht_pos.le
          have hnk_pos : 1 ≤ n - k := by omega
          calc t⁻¹ ^ (n - k) ≤ t⁻¹ ^ 1 := pow_le_pow_of_le_one hinv_nonneg hinv_le1 hnk_pos
            _ = t⁻¹ := pow_one _
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (h2.le.trans h3)
      have hb_le : |iteratedDeriv (k - j) borelBump (t * x)| ≤ bumpMaxBound k := by
        simpa [Real.norm_eq_abs] using
          norm_iteratedDeriv_borelBump_le_max (Nat.sub_le k j) (t * x)
      rw [abs_of_nonneg hch_nonneg]
      have hstep1 :
          (k.choose j : ℝ) * |c n| * |(n.descFactorial j : ℝ) / (n.factorial : ℝ)| ≤
            (k.choose j : ℝ) * |c n| * 1 := by
        gcongr
      have hstep2 :
          (k.choose j : ℝ) * |c n| * |(n.descFactorial j : ℝ) / (n.factorial : ℝ)| *
              (|x| ^ (n - j) * |t| ^ (k - j)) * |iteratedDeriv (k - j) borelBump (t * x)| ≤
            ((k.choose j : ℝ) * |c n| * 1) * t⁻¹ * bumpMaxBound k := by
        gcongr
      exact hstep2.trans (le_of_eq (by ring))
    have hsum_bound :
        ‖iteratedDeriv k (borelTerm c n) x‖ ≤
          (2 : ℝ) ^ k * (|c n| * bumpMaxBound k * t⁻¹) := by
      rw [hleib, Finset.mul_sum]
      calc
        ‖∑ j ∈ Finset.range (k + 1),
            (c n / (n.factorial : ℝ)) *
              ((k.choose j : ℝ) * iteratedDeriv j (fun y : ℝ => y ^ n) x *
                iteratedDeriv (k - j) (fun y : ℝ => borelBump (t * y)) x)‖
            ≤ ∑ j ∈ Finset.range (k + 1),
                ‖(c n / (n.factorial : ℝ)) *
                  ((k.choose j : ℝ) * iteratedDeriv j (fun y : ℝ => y ^ n) x *
                    iteratedDeriv (k - j) (fun y : ℝ => borelBump (t * y)) x)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (|c n| * bumpMaxBound k * t⁻¹) :=
              Finset.sum_le_sum hterm_le
        _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) * (|c n| * bumpMaxBound k * t⁻¹) := by
              rw [Finset.sum_mul]
        _ = (2 : ℝ) ^ k * (|c n| * bumpMaxBound k * t⁻¹) := by
              congr 1
              exact_mod_cast Nat.sum_range_choose k
    have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) hkn.le
    have hMk_le : bumpMaxBound k ≤ bumpMaxBound n := bumpMaxBound_mono hkn.le
    have ht_ge : |c n| * (4 : ℝ) ^ n * bumpMaxBound n ≤ t := le_max_right _ _
    have hfinal : (2 : ℝ) ^ k * (|c n| * bumpMaxBound k * t⁻¹) ≤ (1 / 2 : ℝ) ^ n := by
      have hM_nonneg : 0 ≤ bumpMaxBound k := by linarith [one_le_bumpMaxBound k]
      have h1 : (2 : ℝ) ^ k * (|c n| * bumpMaxBound k * t⁻¹) ≤
          (2 : ℝ) ^ n * (|c n| * bumpMaxBound n * t⁻¹) := by
        gcongr
      have h2 : (2 : ℝ) ^ n * (|c n| * bumpMaxBound n * t⁻¹) ≤ (1 / 2 : ℝ) ^ n := by
        have hdiv : (2 : ℝ) ^ n * (|c n| * bumpMaxBound n * t⁻¹) =
            (|c n| * (2 : ℝ) ^ n * bumpMaxBound n) / t := by
          ring
        rw [hdiv, div_le_iff₀ ht_pos]
        have hmul_eq : (1 / 2 : ℝ) ^ n * (|c n| * (4 : ℝ) ^ n * bumpMaxBound n) =
            |c n| * (2 : ℝ) ^ n * bumpMaxBound n := by
          calc (1 / 2 : ℝ) ^ n * (|c n| * (4 : ℝ) ^ n * bumpMaxBound n)
              = |c n| * ((1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n) * bumpMaxBound n := by ring
            _ = |c n| * (((1 / 2 : ℝ) * 4) ^ n) * bumpMaxBound n := by rw [← mul_pow]
            _ = |c n| * (2 : ℝ) ^ n * bumpMaxBound n := by norm_num
        calc |c n| * (2 : ℝ) ^ n * bumpMaxBound n
            = (1 / 2 : ℝ) ^ n * (|c n| * (4 : ℝ) ^ n * bumpMaxBound n) := hmul_eq.symm
          _ ≤ (1 / 2 : ℝ) ^ n * t := by gcongr
      exact h1.trans h2
    exact hsum_bound.trans hfinal

private def borelMajorant (c : ℕ → ℝ) (k n : ℕ) : ℝ :=
  if n ≤ k then
    (exists_bound_iteratedDeriv_of_vanish_outside (contDiff_borelTerm c n)
      (fun _ hx => borelTerm_zero_of_one_le_abs c n hx.le) k).choose
  else
    (1 / 2 : ℝ) ^ n

private lemma summable_borelMajorant (c : ℕ → ℝ) (k : ℕ) :
    Summable (borelMajorant c k) := by
  refine summable_geometric_two.congr_cofinite ?_
  have hfin : {n : ℕ | ¬ k < n}.Finite := by
    simpa [not_lt] using Set.finite_le_nat k
  filter_upwards [Filter.eventually_cofinite.mpr hfin] with n hn
  have hnotle : ¬ n ≤ k := not_le.mpr hn
  simp [borelMajorant, hnotle]

private lemma norm_iteratedFDeriv_borelTerm_le (c : ℕ → ℝ) (k n : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (borelTerm c n) x‖ ≤ borelMajorant c k n := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  unfold borelMajorant
  split_ifs with hnk
  · exact (exists_bound_iteratedDeriv_of_vanish_outside (contDiff_borelTerm c n)
      (fun _ hx => borelTerm_zero_of_one_le_abs c n hx.le) k).choose_spec.2 x
  · exact norm_iteratedDeriv_borelTerm_le_of_lt c (not_le.mp hnk) x

/-- **Émile Borel's Theorem** (1895; Hörmander, *The Analysis of Linear Partial
Differential Operators I*, Theorem 1.2.6): for every sequence `c : ℕ → ℝ`,
there exists a compactly supported `C^∞` function `f : ℝ → ℝ` whose `n`-th
derivative at `0` equals `c n` for every `n : ℕ`. -/
theorem exists_contDiff_iteratedDeriv_eq (c : ℕ → ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      ∀ n : ℕ, iteratedDeriv n f 0 = c n := by
  let f : ℝ → ℝ := fun x => ∑' n : ℕ, borelTerm c n x
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) f :=
    contDiff_tsum (fun n => contDiff_borelTerm c n)
      (fun k _ => summable_borelMajorant c k)
      (fun k n x _ => norm_iteratedFDeriv_borelTerm_le c k n x)
  have hsupp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro x hx
    by_contra hnot
    have hgt : 1 < |x| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hzero : f x = 0 := by
      have hterm0 : ∀ n : ℕ, borelTerm c n x = 0 := fun n => borelTerm_zero_of_one_le_abs c n hgt.le
      simp only [f, hterm0, tsum_zero]
    exact hx hzero
  have hderiv : ∀ k : ℕ, iteratedDeriv k f 0 = c k := by
    intro k
    have hfd := iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) (k := k)
      (fun n => contDiff_borelTerm c n)
      (fun j _ => summable_borelMajorant c j)
      (fun j n x _ => norm_iteratedFDeriv_borelTerm_le c j n x)
      (by simp) (0 : ℝ)
    have hsum_fd : Summable (fun n => iteratedFDeriv ℝ k (borelTerm c n) 0) :=
      Summable.of_norm_bounded (summable_borelMajorant c k)
        (fun n => norm_iteratedFDeriv_borelTerm_le c k n 0)
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ (fun _ => (1 : ℝ))
    have happly :
        iteratedFDeriv ℝ k f 0 (fun _ => 1) =
          ∑' n : ℕ, iteratedFDeriv ℝ k (borelTerm c n) 0 (fun _ => 1) := by
      rw [hfd]
      exact ev.map_tsum hsum_fd
    rw [iteratedDeriv_eq_iteratedFDeriv, happly]
    simp_rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_borelTerm_zero]
    simp
  exact ⟨f, hsmooth, hsupp, hderiv⟩

/-! ### Half-line smooth extension from `Set.Ici a` to `ℝ` -/

/-- Extension of a function on `Set.Ici 0` by `0` on `(-∞, 0)`. -/
def zeroExtIci (r : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then r x else 0

private lemma continuous_zeroExtIci {r : ℝ → ℝ}
    (hr : ContinuousOn r (Ici 0)) (h0 : r 0 = 0) :
    Continuous (zeroExtIci r) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : zeroExtIci r =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      simp [zeroExtIci, not_le.mpr hy]
    exact continuousAt_const.congr hev.symm
  · have hright : ContinuousWithinAt (zeroExtIci r) (Ici 0) 0 := by
      refine (hr 0 self_mem_Ici).congr (fun y hy => ?_) ?_
      · simp [zeroExtIci, mem_Ici.mp hy]
      · simp [zeroExtIci]
    have hleft : ContinuousWithinAt (zeroExtIci r) (Iic 0) 0 := by
      refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun y hy => ?_) ?_
      · by_cases hy0 : y = 0
        · subst hy0; simp [zeroExtIci, h0]
        · simp [zeroExtIci, not_le.mpr (lt_of_le_of_ne hy hy0)]
      · simp [zeroExtIci, h0]
    rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact hleft.union hright
  · have hev : zeroExtIci r =ᶠ[𝓝 x] r := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      simp [zeroExtIci, hy.le]
    have hcont_at : ContinuousAt r x := hr.continuousAt (Ici_mem_nhds hx)
    exact hcont_at.congr hev.symm

private lemma hasDerivAt_zeroExtIci {r : ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r (Ici 0)) (h0 : r 0 = 0) (hd0 : derivWithin r (Ici 0) 0 = 0) :
    ∀ x : ℝ, HasDerivAt (zeroExtIci r) (zeroExtIci (derivWithin r (Ici 0)) x) x := by
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : zeroExtIci r =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      simp [zeroExtIci, not_le.mpr hy]
    have hval : zeroExtIci (derivWithin r (Ici 0)) x = 0 := by
      simp [zeroExtIci, not_le.mpr hx]
    rw [hval]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · have hr_diff : DifferentiableWithinAt ℝ r (Ici 0) 0 :=
      (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hr |>.1 0 self_mem_Ici
    have hright : HasDerivWithinAt (zeroExtIci r) 0 (Ici 0) 0 := by
      have h1 : HasDerivWithinAt r 0 (Ici 0) 0 := by
        simpa [hd0] using hr_diff.hasDerivWithinAt
      exact h1.congr (fun y hy => by simp [zeroExtIci, mem_Ici.mp hy]) (by simp [zeroExtIci])
    have hleft : HasDerivWithinAt (zeroExtIci r) 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr (fun y hy => ?_) ?_
      · by_cases hy0 : y = 0
        · subst hy0; simp [zeroExtIci, h0]
        · simp [zeroExtIci, not_le.mpr (lt_of_le_of_ne hy hy0)]
      · simp [zeroExtIci, h0]
    have hunion : HasDerivWithinAt (zeroExtIci r) 0 (Iic 0 ∪ Ici 0) 0 :=
      hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa [zeroExtIci, hd0] using hunion
  · have hmem : Ici (0 : ℝ) ∈ 𝓝 x := Ici_mem_nhds hx
    have hr_diff : DifferentiableWithinAt ℝ r (Ici 0) x :=
      (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hr |>.1 x hx.le
    have hr_at : HasDerivAt r (derivWithin r (Ici 0) x) x :=
      hr_diff.hasDerivWithinAt.hasDerivAt hmem
    have hev : zeroExtIci r =ᶠ[𝓝 x] r := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      simp [zeroExtIci, hy.le]
    simpa [zeroExtIci, hx.le] using hr_at.congr_of_eventuallyEq hev

/-- If `r : ℝ → ℝ` is `C^∞` on `Set.Ici 0` and all of its one-sided iterated
derivatives vanish at `0`, then extending `r` by `0` on `(-∞, 0)` yields a
globally `C^∞` function on `ℝ`. -/
theorem contDiff_zeroExtIci {r : ℝ → ℝ}
    (hr : ContDiffOn ℝ (⊤ : ℕ∞) r (Ici 0))
    (hflat : ∀ n : ℕ, iteratedDerivWithin n r (Ici 0) 0 = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (zeroExtIci r) := by
  have hind : ∀ (n : ℕ) {u : ℝ → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) u (Ici 0) →
      (∀ k : ℕ, iteratedDerivWithin k u (Ici 0) 0 = 0) →
      ContDiff ℝ n (zeroExtIci u) := by
    intro n
    induction n with
    | zero =>
      intro u hu hu_flat
      change ContDiff ℝ (0 : WithTop ℕ∞) (zeroExtIci u)
      rw [contDiff_zero]
      exact continuous_zeroExtIci hu.continuousOn (by simpa [iteratedDerivWithin_zero] using hu_flat 0)
    | succ m ih =>
      intro u hu hu_flat
      change ContDiff ℝ ((m : WithTop ℕ∞) + 1) (zeroExtIci u)
      rw [contDiff_succ_iff_deriv]
      have hu0 : u 0 = 0 := by simpa [iteratedDerivWithin_zero] using hu_flat 0
      have hud0 : derivWithin u (Ici 0) 0 = 0 := by
        simpa [iteratedDerivWithin_one] using hu_flat 1
      have hhas := hasDerivAt_zeroExtIci (hu.of_le (by simp)) hu0 hud0
      refine ⟨fun x => (hhas x).differentiableAt, fun h => by simp at h, ?_⟩
      have hderiv_eq : deriv (zeroExtIci u) = zeroExtIci (derivWithin u (Ici 0)) := by
        ext x
        exact (hhas x).deriv
      rw [hderiv_eq]
      have hu'_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (derivWithin u (Ici 0)) (Ici 0) :=
        (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hu |>.2
      have hu'_flat : ∀ k : ℕ, iteratedDerivWithin k (derivWithin u (Ici 0)) (Ici 0) 0 = 0 := by
        intro k
        rw [← iteratedDerivWithin_succ']
        exact hu_flat (k + 1)
      exact ih hu'_smooth hu'_flat
  rw [contDiff_infty]
  exact fun n => hind n hr hflat

/-- **Half-Line Smooth Extension**: every function `f : ℝ → ℝ` that is `C^∞` on
`Set.Ici 0` extends to a globally `C^∞` function `F : ℝ → ℝ` agreeing with `f`
on `Set.Ici 0`. -/
theorem exists_contDiff_eqOn_Ici {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ici 0)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ Set.EqOn F f (Ici 0) := by
  let c : ℕ → ℝ := fun n => iteratedDerivWithin n f (Ici 0) 0
  obtain ⟨g, hg, -, hg_deriv⟩ := exists_contDiff_iteratedDeriv_eq c
  let r : ℝ → ℝ := f - g
  have hr_smooth : ContDiffOn ℝ (⊤ : ℕ∞) r (Ici 0) := hf.sub hg.contDiffOn
  have hr_flat : ∀ n : ℕ, iteratedDerivWithin n r (Ici 0) 0 = 0 := by
    intro n
    have hsub : iteratedDerivWithin n r (Ici 0) 0 =
        iteratedDerivWithin n f (Ici 0) 0 - iteratedDerivWithin n g (Ici 0) 0 :=
      iteratedDerivWithin_sub self_mem_Ici (uniqueDiffOn_Ici 0)
        ((hf.of_le (by simp)) 0 self_mem_Ici)
        ((hg.contDiffOn.of_le (by simp)) 0 self_mem_Ici)
    have hg_eq : iteratedDerivWithin n g (Ici 0) 0 = iteratedDeriv n g 0 :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
        ((hg.of_le (by simp)).contDiffAt) self_mem_Ici
    rw [hsub, hg_eq, hg_deriv n, sub_self]
  let F : ℝ → ℝ := fun x => g x + zeroExtIci r x
  refine ⟨F, hg.add (contDiff_zeroExtIci hr_smooth hr_flat), ?_⟩
  intro x hx
  simp [F, zeroExtIci, r, mem_Ici.mp hx]

/-- Shifted Half-Line Smooth Extension: every `C^∞` function on `Set.Ici a`
extends to a globally `C^∞` function on `ℝ`. -/
theorem exists_contDiff_eqOn_Ici_of_base (a : ℝ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ici a)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ Set.EqOn F f (Ici a) := by
  have hshift : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => f (x + a)) (Ici 0) := by
    refine hf.comp (contDiff_id.add contDiff_const).contDiffOn ?_
    intro x hx
    show a ≤ x + a
    linarith [show (0 : ℝ) ≤ x from hx]
  obtain ⟨G, hG, hG_eq⟩ := exists_contDiff_eqOn_Ici hshift
  refine ⟨fun x => G (x - a), hG.comp (contDiff_id.sub contDiff_const), ?_⟩
  intro x hx
  have hxa : x - a ∈ Ici (0 : ℝ) := sub_nonneg.mpr hx
  have h := hG_eq hxa
  simpa using h

end TruthMines.Core.Analysis.SmoothDivision
