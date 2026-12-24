module

public import TruthMines.Core.NumberTheory.Analytic.Waring.HuaDifferences
public import TruthMines.Core.NumberTheory.Analytic.ThreePrimes.MajorArcApproximation

/-!
# The major-arc approximation for kth powers

The rational part of the phase is periodic modulo the denominator.
Removing its exact complete mean leaves uniformly bounded partial sums,
to which the shared monotone-phase partial summation theorem applies.
The smooth remaining exponential sum is compared with the actual
oscillatory integral, with a bound on the total phase variation.
-/

@[expose] public section

open Finset Polynomial Complex MeasureTheory
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

theorem waringExpSum_Ioc_eq (k N : ℕ) (α : ℝ) :
    waringExpSum k N α = ∑ n ∈ Finset.Ioc 0 N, (𝐞 (α * (n : ℝ) ^ k) : ℂ) := by
  rw [waringExpSum_eq, Fin.sum_univ_eq_sum_range (fun n : ℕ ↦
    (𝐞 (α * ((n : ℝ) + 1) ^ k) : ℂ)) N]
  have hcast (n : ℕ) : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  simp_rw [hcast]
  rw [range_eq_Ico, sum_Ico_add' (fun n : ℕ ↦ (𝐞 (α * (n : ℝ) ^ k) : ℂ)) 0 N 1]
  apply sum_congr
  · ext n
    simp only [Finset.mem_Ioc, mem_Ico]
    omega
  · intro n _
    rfl

/-- The complete power sum over one period, using the representatives
1 through q (including the residue zero). -/
noncomputable def waringCompleteSum (k q : ℕ) (a : ℤ) : ℂ :=
  waringExpSum k q ((a : ℝ) / q)

theorem norm_waringCompleteSum_le (k q : ℕ) (a : ℤ) : ‖waringCompleteSum k q a‖ ≤ q :=
  norm_polynomialPhaseSum_le _ _

/-- The continuous oscillatory integral at the same scale and phase. -/
noncomputable def waringIntegral (k : ℕ) (X β : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..X, (𝐞 (β * x ^ k) : ℂ)

theorem norm_waringIntegral_le (k : ℕ) {X : ℝ} (hX : 0 ≤ X) (β : ℝ) :
    ‖waringIntegral k X β‖ ≤ X := by
  unfold waringIntegral
  rw [intervalIntegral.integral_of_le hX]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [hX])

private theorem fourierChar_power_modEq {q : ℕ} (hq : 0 < q) (k : ℕ) (a : ℤ)
    {n m : ℕ} (h : n ≡ m [MOD q]) :
    (𝐞 ((a : ℝ) / q * (n : ℝ) ^ k) : ℂ) = 𝐞 ((a : ℝ) / q * (m : ℝ) ^ k) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd.mp (h.symm.pow k))
  have he : (n : ℝ) ^ k - (m : ℝ) ^ k = (q : ℝ) * d := by exact_mod_cast hd
  have hphase : (a : ℝ) / q * (n : ℝ) ^ k =
      (a : ℝ) / q * (m : ℝ) ^ k + ((a * d : ℤ) : ℝ) := by
    rw [show (n : ℝ) ^ k = (m : ℝ) ^ k + (q : ℝ) * d by linarith]
    push_cast
    field_simp
  rw [hphase, fourierChar_add_intCast]

/-- The complete sum can be summed over the residue representatives
0 through q-1. -/
theorem waringCompleteSum_range_eq (k : ℕ) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    waringCompleteSum k q a = ∑ n ∈ range q, (𝐞 ((a : ℝ) / q * (n : ℝ) ^ k) : ℂ) := by
  unfold waringCompleteSum
  rw [waringExpSum_Ioc_eq]
  have hset : Ioc 0 q = insert q (Ico 1 q) := by
    ext n
    simp only [Finset.mem_Ioc, mem_insert, mem_Ico]
    omega
  have hset' : range q = insert 0 (Ico 1 q) := by
    ext n
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  rw [hset, hset', sum_insert (by simp), sum_insert (by simp)]
  congr 1
  apply fourierChar_power_modEq hq
  simp [Nat.ModEq]

private theorem sum_periodic_zero_prefix {q : ℕ} (c : ℕ → ℂ)
    (hp : ∀ n, c (n + q) = c n) (hz : ∑ n ∈ range q, c (n + 1) = 0) (M : ℕ) :
    ∑ n ∈ range M, c (n + 1) = ∑ n ∈ range (M % q), c (n + 1) := by
  have hshift (J n : ℕ) : c (J * q + n) = c n := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [show (J + 1) * q + n = (J * q + n) + q by rw [Nat.succ_mul]; omega, hp, ih]
  have hfull (J : ℕ) : ∑ n ∈ range (J * q), c (n + 1) = 0 := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Nat.succ_mul, sum_range_add, ih, zero_add]
      refine (sum_congr rfl fun n _ ↦ ?_).trans hz
      rw [show J * q + n + 1 = J * q + (n + 1) by omega, hshift]
  have hdiv : M = M / q * q + M % q := by rw [Nat.mul_comm, Nat.div_add_mod]
  nth_rw 1 [hdiv]
  rw [sum_range_add, hfull, zero_add]
  apply sum_congr rfl
  intro n _
  rw [show M / q * q + n + 1 = M / q * q + (n + 1) by omega, hshift]

private theorem norm_complete_mean_le_one (k : ℕ) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    ‖waringCompleteSum k q a / (q : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_natCast, div_le_one (by exact_mod_cast hq)]
  exact norm_waringCompleteSum_le _ _ _

private theorem norm_rationalPhase_centered_prefix_le (k : ℕ) {q : ℕ} (hq : 0 < q)
    (a : ℤ) (M : ℕ) :
    ‖∑ n ∈ Finset.Ioc 0 M,
      ((𝐞 ((a : ℝ) / q * (n : ℝ) ^ k) : ℂ) - waringCompleteSum k q a / (q : ℂ))‖ ≤ 2 * (q : ℝ) := by
  let c (n : ℕ) : ℂ := (𝐞 ((a : ℝ) / q * (n : ℝ) ^ k) : ℂ) - waringCompleteSum k q a / (q : ℂ)
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hzero : ∑ n ∈ range q, c (n + 1) = 0 := by
    unfold c
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    have he : (∑ n ∈ range q, (𝐞 ((a : ℝ) / q * ((n + 1 : ℕ) : ℝ) ^ k) : ℂ)) =
        waringCompleteSum k q a := by
      unfold waringCompleteSum
      rw [waringExpSum_eq, Fin.sum_univ_eq_sum_range (fun n : ℕ ↦
        (𝐞 ((a : ℝ) / q * ((n : ℝ) + 1) ^ k) : ℂ)) q]
      push_cast
      rfl
    rw [he]
    field_simp
    ring
  have hper (n : ℕ) : c (n + q) = c n := by
    unfold c
    rw [fourierChar_power_modEq hq k a (show n + q ≡ n [MOD q] by simp [Nat.ModEq])]
  have he : ∑ n ∈ Finset.Ioc 0 M, c n = ∑ n ∈ range M, c (n + 1) := by
    rw [range_eq_Ico, sum_Ico_add' c 0 M 1]
    apply sum_congr
    · ext n
      simp only [Finset.mem_Ioc, mem_Ico]
      omega
    · intro n _
      rfl
  change ‖∑ n ∈ Finset.Ioc 0 M, c n‖ ≤ _
  rw [he, sum_periodic_zero_prefix c hper hzero]
  calc
    _ ≤ ∑ _n ∈ range (M % q), (2 : ℝ) := norm_sum_le_of_le _ fun n _ ↦ by
      unfold c
      exact (norm_sub_le _ _).trans (by
        rw [Circle.norm_coe]
        linarith [norm_complete_mean_le_one k hq a])
    _ = 2 * ((M % q : ℕ) : ℝ) := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mod_lt M hq).le) (by norm_num)

/-- The discrete major-arc approximation before replacing the smooth sum
by its integral. -/
theorem waring_discrete_major_arc_approx {k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (N : ℕ) (a : ℤ) (β : ℝ) :
    ‖waringExpSum k N ((a : ℝ) / q + β) -
        waringCompleteSum k q a / (q : ℂ) * waringExpSum k N β‖ ≤
      (2 * (q : ℝ)) * (1 + 2 * Real.pi * |β| * (N : ℝ) ^ k) := by
  let c (n : ℕ) : ℂ := (𝐞 ((a : ℝ) / q * (n : ℝ) ^ k) : ℂ) - waringCompleteSum k q a / (q : ℂ)
  have hc (M : ℕ) (_ : M ≤ N) : ‖∑ n ∈ Finset.Ioc 0 M, c n‖ ≤ 2 * (q : ℝ) :=
    norm_rationalPhase_centered_prefix_le k hq a M
  have h := norm_sum_mul_fourierChar_monotone_le hc β (fun n : ℕ ↦ (n : ℝ) ^ k)
    (fun n m h ↦ pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) k)
  have hzero : ((0 : ℕ) : ℝ) ^ k = 0 := by simp [zero_pow hk.ne']
  rw [hzero, sub_zero] at h
  have he : waringExpSum k N ((a : ℝ) / q + β) -
      waringCompleteSum k q a / (q : ℂ) * waringExpSum k N β =
      ∑ n ∈ Finset.Ioc 0 N, c n * (𝐞 (β * (n : ℝ) ^ k) : ℂ) := by
    rw [waringExpSum_Ioc_eq, waringExpSum_Ioc_eq, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    unfold c
    rw [sub_mul, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul]
  rw [he]
  exact h

private theorem norm_riemann_power_error {k : ℕ} (hk : 0 < k) (N : ℕ) (β : ℝ) :
    ‖waringExpSum k N β - waringIntegral k N β‖ ≤ 2 * Real.pi * |β| * (N : ℝ) ^ k := by
  let f (x : ℝ) : ℂ := 𝐞 (β * x ^ k)
  have hf : Continuous f := by unfold f; fun_prop
  have he : waringExpSum k N β = ∑ n ∈ range N, f ((n : ℝ) + 1) := by
    unfold waringExpSum polynomialPhaseSum f
    simp
  have hi : (∑ n ∈ range N, ∫ x in (n : ℝ)..((n : ℝ) + 1), f x) = waringIntegral k N β := by
    unfold waringIntegral
    simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] using
      (intervalIntegral.sum_integral_adjacent_intervals (a := fun n : ℕ ↦ (n : ℝ))
        (n := N) (fun n _ ↦ hf.intervalIntegrable _ _))
  rw [he, ← hi, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ range N, 2 * Real.pi * |β| * (((n : ℝ) + 1) ^ k - (n : ℝ) ^ k) :=
      norm_sum_le_of_le _ fun n _ ↦ by
        have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have hd : f ((n : ℝ) + 1) - (∫ x in (n : ℝ)..((n : ℝ) + 1), f x) =
            ∫ x in (n : ℝ)..((n : ℝ) + 1), (f ((n : ℝ) + 1) - f x) := by
          rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable ..),
            intervalIntegral.integral_const, show (n : ℝ) + 1 - n = 1 by ring, one_smul]
        rw [hd, intervalIntegral.integral_of_le hle]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hbound (x : ℝ) (hx : x ∈ Set.Ioc (n : ℝ) ((n : ℝ) + 1)) :
            ‖f ((n : ℝ) + 1) - f x‖ ≤ 2 * Real.pi * |β| *
              (((n : ℝ) + 1) ^ k - (n : ℝ) ^ k) := by
          have hx0 : 0 ≤ x := (Nat.cast_nonneg _).trans hx.1.le
          unfold f
          refine (norm_fourierChar_sub_le _ _).trans ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr
            (pow_le_pow_left₀ hx0 hx.2 k))]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (sub_le_sub_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hx.1.le k) _)
            (mul_nonneg Real.two_pi_pos.le (abs_nonneg _))
        have hcont : Continuous (fun x : ℝ ↦ ‖f ((n : ℝ) + 1) - f x‖) :=
          (continuous_const.sub hf).norm
        refine (setIntegral_mono_on
          (hcont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self)
          (integrableOn_const (by simp)) measurableSet_Ioc hbound).trans_eq ?_
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, show (n : ℝ) + 1 - n = 1 by ring, one_smul]
    _ = _ := by
      rw [← mul_sum]
      have htel := sum_range_sub (fun n : ℕ ↦ (n : ℝ) ^ k) N
      push_cast at htel
      rw [htel]
      simp [zero_pow hk.ne']

/-- The standard major-arc approximation, with the complete sum and
continuous integral in their actual normalizations. -/
theorem waring_major_arc_approx {k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (N : ℕ) (a : ℤ) (β : ℝ) :
    ‖waringExpSum k N ((a : ℝ) / q + β) -
        waringCompleteSum k q a / (q : ℂ) * waringIntegral k N β‖ ≤
      (3 * (q : ℝ)) * (1 + 2 * Real.pi * |β| * (N : ℝ) ^ k) := by
  let z := waringCompleteSum k q a / (q : ℂ)
  calc
    _ ≤ ‖waringExpSum k N ((a : ℝ) / q + β) - z * waringExpSum k N β‖ +
        ‖z * (waringExpSum k N β - waringIntegral k N β)‖ := by
      rw [show waringExpSum k N ((a : ℝ) / q + β) -
        waringCompleteSum k q a / (q : ℂ) * waringIntegral k N β =
          (waringExpSum k N ((a : ℝ) / q + β) - z * waringExpSum k N β) +
            z * (waringExpSum k N β - waringIntegral k N β) by unfold z; ring]
      exact norm_add_le _ _
    _ ≤ 2 * (q : ℝ) * (1 + 2 * Real.pi * |β| * (N : ℝ) ^ k) +
        2 * Real.pi * |β| * (N : ℝ) ^ k := by
      refine add_le_add (waring_discrete_major_arc_approx hk hq N a β) ?_
      rw [norm_mul]
      have hz : ‖z‖ ≤ 1 := norm_complete_mean_le_one k hq a
      exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans
        (by simpa only [one_mul] using norm_riemann_power_error hk N β)
    _ ≤ _ := by
      have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
      have hterm : 0 ≤ 2 * Real.pi * |β| * (N : ℝ) ^ k := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr hq1) hterm]

end TruthMines.Core.NumberTheory.Analytic
