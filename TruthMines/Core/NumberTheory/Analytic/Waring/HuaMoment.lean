module

public import TruthMines.Core.NumberTheory.Analytic.Waring.HuaDifferences
public import TruthMines.Core.NumberTheory.Analytic.Waring.WeylInequality
public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.MinorArcs

/-!
# Hua's classical mean-value inequality

The signed last Weyl correlation is integrated using exact orthogonality.
At each nonzero frequency the positive shifts divide the frequency and
the remaining integer is uniquely determined by strict monotonicity.
The divisor subpower estimate therefore controls the number of solutions.
-/

@[expose] public section

open Finset Polynomial Complex ComplexConjugate MeasureTheory
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

/-- Sum of the kth powers of the positive variables in a finite tuple. -/
def waringTupleValue {m N : ℕ} (k : ℕ) (x : Fin m → Fin N) : ℤ :=
  ∑ i, (((x i).val : ℤ) + 1) ^ k

@[fun_prop] theorem continuous_waringExpSum (k N : ℕ) : Continuous (waringExpSum k N) := by
  rw [show waringExpSum k N = (fun α : ℝ ↦ ∑ n : Fin N,
    (𝐞 (α * (((n.val : ℝ) + 1) ^ k)) : ℂ)) from funext (waringExpSum_eq k N)]
  fun_prop

private theorem waringExpSum_pow_eq (k N m : ℕ) (α : ℝ) :
    waringExpSum k N α ^ m =
      ∑ x : Fin m → Fin N, (𝐞 (α * (waringTupleValue k x : ℝ)) : ℂ) := by
  rw [waringExpSum_eq, Fintype.sum_pow]
  apply sum_congr rfl
  intro x _
  rw [← coe_fourierChar_sum]
  congr 2
  unfold waringTupleValue
  push_cast
  rw [mul_sum]

private theorem norm_waringExpSum_pow_mul_fourier (k N m : ℕ) (d : ℤ) (α : ℝ) :
    ‖waringExpSum k N α‖ ^ (2 * m) * (𝐞 (α * d) : ℂ).re =
      ∑ x : Fin m → Fin N, ∑ y : Fin m → Fin N,
        (𝐞 (α * ((d + waringTupleValue k x - waringTupleValue k y : ℤ) : ℝ)) : ℂ).re := by
  let f := waringExpSum k N α
  have hc : ((‖f‖ ^ (2 * m) : ℝ) : ℂ) = f ^ m * conj (f ^ m) := by
    have hmul' : ((‖f‖ ^ 2 : ℝ) : ℂ) = f * conj f := by
      push_cast
      exact (Complex.mul_conj' f).symm
    rw [pow_mul, Complex.ofReal_pow, hmul', mul_pow, map_pow]
  have hmul : ((‖f‖ ^ (2 * m) : ℝ) : ℂ) * (𝐞 (α * d) : ℂ) =
      ∑ x : Fin m → Fin N, ∑ y : Fin m → Fin N,
        (𝐞 (α * ((d + waringTupleValue k x - waringTupleValue k y : ℤ) : ℝ)) : ℂ) := by
    rw [hc]
    unfold f
    rw [waringExpSum_pow_eq, map_sum, sum_mul, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro y _
    rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 2
    push_cast
    ring
  have hre := congrArg Complex.re hmul
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.re_sum] at hre
  exact hre

private theorem integral_re_fourierChar_mul_int (d : ℤ) :
    (∫ α in (0 : ℝ)..1, (𝐞 (α * d) : ℂ).re) = if d = 0 then (1 : ℝ) else 0 := by
  have hcont : Continuous (fun α : ℝ ↦ (𝐞 (α * d) : ℂ)) := by fun_prop
  have h := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (hcont.intervalIntegrable 0 1)
  change (∫ α in (0 : ℝ)..1, (𝐞 (α * d) : ℂ).re) =
    (∫ α in (0 : ℝ)..1, (𝐞 (α * d) : ℂ)).re at h
  rw [h, integral_fourierChar_mul_int]
  split_ifs <;> simp

private theorem hua_frequency_integral (k N m : ℕ) (d : ℤ) :
    (∫ α in (0 : ℝ)..1, ‖waringExpSum k N α‖ ^ (2 * m) * (𝐞 (α * d) : ℂ).re) =
      ∑ x : Fin m → Fin N, ∑ y : Fin m → Fin N,
        if waringTupleValue k y - waringTupleValue k x = d then (1 : ℝ) else 0 := by
  simp_rw [norm_waringExpSum_pow_mul_fourier]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun x _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun y _ ↦ ?_
      rw [integral_re_fourierChar_mul_int]
      have he : d + waringTupleValue k x - waringTupleValue k y = 0 ↔
          waringTupleValue k y - waringTupleValue k x = d := by omega
      simp only [he]
    · intro y _
      exact (by fun_prop : Continuous fun α : ℝ ↦
        (𝐞 (α * ((d + waringTupleValue k x - waringTupleValue k y : ℤ) : ℝ)) : ℂ).re).intervalIntegrable 0 1
  · intro x _
    exact (by fun_prop : Continuous fun α : ℝ ↦ ∑ y : Fin m → Fin N,
      (𝐞 (α * ((d + waringTupleValue k x - waringTupleValue k y : ℤ) : ℝ)) : ℂ).re).intervalIntegrable 0 1

private theorem waringTupleValue_bounds {m N : ℕ} (k : ℕ) (x : Fin m → Fin N) :
    0 ≤ waringTupleValue k x ∧ waringTupleValue k x ≤ (m : ℤ) * (N : ℤ) ^ k := by
  unfold waringTupleValue
  refine ⟨sum_nonneg (fun _ _ ↦ by positivity), ?_⟩
  calc
    _ ≤ ∑ _i : Fin m, (N : ℤ) ^ k := sum_le_sum (fun i _ ↦
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (x i).isLt) _)
    _ = _ := by simp

private theorem hua_count_fixed_frequency {r N k : ℕ} (hrk : r < k) {d : ℤ}
    (hd : 0 < d) :
    (∑ h : Fin r → Fin N, ∑ n ∈ range N, if huaDifferenceValue k h n = d then (1 : ℝ) else 0) ≤
      (d.natAbs.divisors.card : ℝ) ^ r := by
  classical
  let S := (univ : Finset (Fin r → Fin N)).filter
    (fun h ↦ ∃ n ∈ range N, huaDifferenceValue k h n = d)
  have hf (h : Fin r → Fin N) : (∑ n ∈ range N,
      if huaDifferenceValue k h n = d then (1 : ℝ) else 0) ≤ if h ∈ S then 1 else 0 := by
    by_cases hh : h ∈ S
    · obtain ⟨n, hn, he⟩ := (mem_filter.mp hh).2
      rw [ite_eq_left hh, sum_eq_single n]
      · simp [he]
      · intro m _ hmn
        exact ite_eq_right (fun hme ↦ hmn ((huaDifferenceValue_strictMono hrk h).injective (hme.trans he.symm)))
      · intro hn'
        exact (hn' hn).elim
    · rw [ite_eq_right hh]
      apply le_of_eq
      refine sum_eq_zero (fun n hn ↦ ite_eq_right fun he ↦ ?_)
      exact hh (mem_filter.mpr ⟨mem_univ _, n, hn, he⟩)
  have hcard : S.card ≤ d.natAbs.divisors.card ^ r := by
    apply card_positiveShiftTuples_le _ (by omega)
    intro h hh i
    obtain ⟨n, _, hn⟩ := (mem_filter.mp hh).2
    have hdvd := huaDifferenceValue_dvd k h n
    rw [hn] at hdvd
    have hi : ((h i).val : ℤ) + 1 ∣ d :=
      (dvd_prod_of_mem (fun i ↦ ((h i).val : ℤ) + 1) (mem_univ i)).trans hdvd
    have hcast : ((h i).val + 1 : ℕ) ∣ d.natAbs := by
      have he := Int.natAbs_dvd_natAbs.mpr hi
      simpa only [← Int.natCast_succ, Int.natAbs_natCast] using he
    exact hcast
  calc
    _ ≤ ∑ h : Fin r → Fin N, if h ∈ S then 1 else 0 := sum_le_sum fun h _ ↦ hf h
    _ = (S.card : ℝ) := by rw [← sum_filter]; simp
    _ ≤ _ := by exact_mod_cast hcard

private theorem hua_count_nonpositive_frequency {r N k : ℕ} (hrk : r < k) {d : ℤ} (hd : d ≤ 0) :
    (∑ h : Fin r → Fin N, ∑ n ∈ range N, if huaDifferenceValue k h n = d then (1 : ℝ) else 0) = 0 := by
  apply sum_eq_zero
  intro h _
  apply sum_eq_zero
  intro n _
  have hne : huaDifferenceValue k h n ≠ d := by
    intro he
    linarith [huaDifferenceValue_pos hrk h n]
  simp [hne]

/-- The actual real part of the last Weyl correlation, summed over all
positive shift tuples. -/
noncomputable def huaCorrelation (r k N : ℕ) (α : ℝ) : ℝ :=
  ∑ h : Fin r → Fin N, (weylShiftPhase (C α * X ^ k) N h).re

@[fun_prop] lemma continuous_huaCorrelation (r k N : ℕ) : Continuous (huaCorrelation r k N) := by
  unfold huaCorrelation
  simp_rw [weylShiftPhase_power_eq, Complex.re_sum]
  fun_prop

private theorem hua_correlation_integral_bound {r k m : ℕ} (hr : 0 < r) (hrk : r < k)
    (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ), 0 < N →
      (∫ α in (0 : ℝ)..1, ‖waringExpSum k N α‖ ^ (2 * m) * huaCorrelation r k N α) ≤
        C * (N : ℝ) ^ (2 * m) * (N : ℝ) ^ ε := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (hr.trans hrk)
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  let η := ε / ((k : ℝ) * r)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨D, hD, hτ⟩ := Sieve.card_divisors_le_rpow hη
  let C := (D * (m : ℝ) ^ η) ^ r
  have hC : 1 ≤ C := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD (Real.one_le_rpow hm1 hη.le))
  refine ⟨C, hC, ?_⟩
  intro N hN
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  let f (d : ℤ) (h : Fin r → Fin N) (n : ℕ) : ℝ :=
    if huaDifferenceValue k h n = d then 1 else 0
  have hf0 (d : ℤ) (h : Fin r → Fin N) (n : ℕ) : 0 ≤ f d h n := by unfold f; split_ifs <;> norm_num
  have hfixed (x y : Fin m → Fin N) :
      (∑ h : Fin r → Fin N, ∑ n ∈ range N,
        f (waringTupleValue k y - waringTupleValue k x) h n) ≤ C * (N : ℝ) ^ ε := by
    let d := waringTupleValue k y - waringTupleValue k x
    by_cases hd : 0 < d
    · have hbound : d ≤ (m : ℤ) * (N : ℤ) ^ k := by
        unfold d
        linarith [(waringTupleValue_bounds k x).1, (waringTupleValue_bounds k y).2]
      have hnat : d.natAbs ≤ m * N ^ k := by
        have he : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd.le
        exact_mod_cast (by simpa only [he, Nat.cast_mul, Nat.cast_pow] using hbound :
          (d.natAbs : ℤ) ≤ (m * N ^ k : ℕ))
      have hnatR : (d.natAbs : ℝ) ≤ (m : ℝ) * (N : ℝ) ^ k := by exact_mod_cast hnat
      have hpow : (d.natAbs : ℝ) ^ η ≤ (m : ℝ) ^ η * (N : ℝ) ^ ((k : ℝ) * η) := by
        refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hnatR hη.le).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (N : ℝ) k, ← Real.rpow_mul hN0.le]
      calc
        _ ≤ (d.natAbs.divisors.card : ℝ) ^ r := hua_count_fixed_frequency hrk hd
        _ ≤ (D * (d.natAbs : ℝ) ^ η) ^ r := pow_le_pow_left₀ (by positivity)
          (hτ _ (by omega)) _
        _ ≤ (D * ((m : ℝ) ^ η * (N : ℝ) ^ ((k : ℝ) * η))) ^ r :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hpow (by linarith)) _
        _ = _ := by
          rw [← mul_assoc, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((k : ℝ) * η)) r,
            ← Real.rpow_mul hN0.le]
          have he : ((k : ℝ) * η) * r = ε := by unfold η; field_simp
          rw [he]
    · change _ ≤ C * (N : ℝ) ^ ε
      have hz := hua_count_nonpositive_frequency (N := N) hrk (le_of_not_gt hd)
      change (∑ h : Fin r → Fin N, ∑ n ∈ range N, f d h n) = 0 at hz
      rw [hz]
      positivity
  have hpoint (α : ℝ) :
      ‖waringExpSum k N α‖ ^ (2 * m) * huaCorrelation r k N α =
        ∑ h : Fin r → Fin N, ∑ n ∈ range (weylShiftLength N h),
          ‖waringExpSum k N α‖ ^ (2 * m) *
            (𝐞 (α * (huaDifferenceValue k h n : ℝ)) : ℂ).re := by
    unfold huaCorrelation
    simp_rw [weylShiftPhase_power_eq, Complex.re_sum, mul_sum]
  have hT : (∫ α in (0 : ℝ)..1, ‖waringExpSum k N α‖ ^ (2 * m) * huaCorrelation r k N α) =
      ∑ h : Fin r → Fin N, ∑ n ∈ range (weylShiftLength N h),
        ∑ x : Fin m → Fin N, ∑ y : Fin m → Fin N,
          f (waringTupleValue k y - waringTupleValue k x) h n := by
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun h _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun n _ ↦ ?_
        rw [hua_frequency_integral]
        simp only [f, eq_comm]
      · intro n _
        exact (by fun_prop : Continuous fun α : ℝ ↦ ‖waringExpSum k N α‖ ^ (2 * m) *
          (𝐞 (α * (huaDifferenceValue k h n : ℝ)) : ℂ).re).intervalIntegrable 0 1
    · intro h _
      exact (by fun_prop : Continuous (fun α : ℝ ↦ ∑ n ∈ range (weylShiftLength N h),
        ‖waringExpSum k N α‖ ^ (2 * m) *
          (𝐞 (α * (huaDifferenceValue k h n : ℝ)) : ℂ).re)).intervalIntegrable 0 1
  calc
    _ = _ := hT
    _ ≤ ∑ h : Fin r → Fin N, ∑ n ∈ range N,
        ∑ x : Fin m → Fin N, ∑ y : Fin m → Fin N, f (waringTupleValue k y - waringTupleValue k x) h n := by
      refine sum_le_sum fun h _ ↦ sum_le_sum_of_subset_of_nonneg
        (range_subset_range.mpr (Nat.sub_le _ _)) (fun n _ _ ↦ ?_)
      exact sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ hf0 _ _ _
    _ = ∑ h : Fin r → Fin N, ∑ x : Fin m → Fin N, ∑ n ∈ range N,
        ∑ y : Fin m → Fin N, f (waringTupleValue k y - waringTupleValue k x) h n := by
      refine sum_congr rfl fun h _ ↦ ?_
      exact sum_comm
    _ = ∑ x : Fin m → Fin N, ∑ h : Fin r → Fin N, ∑ n ∈ range N,
        ∑ y : Fin m → Fin N, f (waringTupleValue k y - waringTupleValue k x) h n := sum_comm
    _ = ∑ x : Fin m → Fin N, ∑ h : Fin r → Fin N, ∑ y : Fin m → Fin N,
        ∑ n ∈ range N, f (waringTupleValue k y - waringTupleValue k x) h n := by
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun h _ ↦ ?_
      exact sum_comm
    _ = ∑ x : Fin m → Fin N, ∑ y : Fin m → Fin N, ∑ h : Fin r → Fin N,
        ∑ n ∈ range N, f (waringTupleValue k y - waringTupleValue k x) h n := by
      refine sum_congr rfl fun x _ ↦ ?_
      exact sum_comm
    _ ≤ ∑ _x : Fin m → Fin N, ∑ _y : Fin m → Fin N, C * (N : ℝ) ^ ε :=
      sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hfixed x y
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      rw [pow_mul, pow_two]
      ring

private theorem waringExpSum_sq_integral_eq (k N : ℕ) (hk : 0 < k) :
    (∫ α in (0 : ℝ)..1, ‖waringExpSum k N α‖ ^ 2) = (N : ℝ) := by
  have hh := hua_frequency_integral k N 1 0
  simp only [mul_one, Int.cast_zero, mul_zero, AddChar.map_zero_eq_one, Circle.coe_one, one_re] at hh
  rw [hh]
  let e := Equiv.funUnique (Fin 1) (Fin N)
  have he (x : Fin 1 → Fin N) : waringTupleValue k x = ((e x).val + 1 : ℤ) ^ k := by
    unfold waringTupleValue e
    simp [Equiv.funUnique, Equiv.piUnique]
  have hinj (a b : Fin N) : ((b.val : ℤ) + 1) ^ k - ((a.val : ℤ) + 1) ^ k = 0 ↔ a = b := by
    constructor
    · intro h
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hab : (a.val : ℤ) + 1 < (b.val : ℤ) + 1 := by exact_mod_cast (show a.val + 1 < b.val + 1 by omega)
        have hp := pow_lt_pow_left₀ hab (show 0 ≤ (a.val : ℤ) + 1 by positivity) (Nat.ne_of_gt hk)
        linarith
      · have hab : (b.val : ℤ) + 1 < (a.val : ℤ) + 1 := by exact_mod_cast (show b.val + 1 < a.val + 1 by omega)
        have hp := pow_lt_pow_left₀ hab (show 0 ≤ (b.val : ℤ) + 1 by positivity) (Nat.ne_of_gt hk)
        linarith
    · rintro rfl
      simp
  calc
    _ = ∑ a : Fin N, ∑ b : Fin N, if a = b then (1 : ℝ) else 0 := by
      rw [← e.sum_comp (fun a ↦ ∑ b : Fin N, if a = b then (1 : ℝ) else 0)]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← e.sum_comp (fun b ↦ if e x = b then (1 : ℝ) else 0)]
      refine sum_congr rfl fun y _ ↦ ?_
      simp only [he, hinj]
    _ = _ := by simp

private theorem weyl_raw_power_bound (r : ℕ) (hr : 0 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N L : ℕ), 0 < N → L ≤ N → ∀ p : ℝ[X],
      ‖polynomialPhaseSum p L‖ ^ (2 ^ r : ℕ) ≤
        C * ((N : ℝ) ^ (2 ^ r - 1 : ℕ) +
          (N : ℝ) ^ (2 ^ r - (r + 1) : ℕ) * ∑ h : Fin r → Fin N, (weylShiftPhase p L h).re) := by
  obtain ⟨C, hC, hbound⟩ := weyl_signed_differencing r hr
  refine ⟨C, hC, ?_⟩
  intro N L hN hL p
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hK : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
  have h := hbound N L hN hL p
  rw [div_pow, div_le_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  rw [mul_assoc, add_mul]
  have h1 : (1 / (N : ℝ)) * (N : ℝ) ^ (2 ^ r : ℕ) = (N : ℝ) ^ (2 ^ r - 1 : ℕ) := by
    nth_rw 1 [← Nat.sub_add_cancel (show 1 ≤ 2 ^ r by omega)]
    rw [pow_add, pow_one]
    field_simp
  have h2 : ((∑ h : Fin r → Fin N, (weylShiftPhase p L h).re) / (N : ℝ) ^ (r + 1)) *
      (N : ℝ) ^ (2 ^ r : ℕ) = (N : ℝ) ^ (2 ^ r - (r + 1) : ℕ) *
        ∑ h : Fin r → Fin N, (weylShiftPhase p L h).re := by
    nth_rw 1 [← Nat.sub_add_cancel hK]
    rw [pow_add]
    field_simp
    ring
  rw [h1, h2]

/-- **Hua's lemma.** Every dyadic moment up through order `2^k` of the
native power exponential sum has the classical bound with loss ε. -/
theorem hua_lemma (k : ℕ) (hk : 2 ≤ k) (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ), 0 < N →
      (∫ α in (0 : ℝ)..1, ‖waringExpSum k N α‖ ^ (2 ^ j : ℕ)) ≤
        C * (N : ℝ) ^ (2 ^ j - j : ℕ) * (N : ℝ) ^ ε := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst j
      refine ⟨1, le_rfl, ?_⟩
      intro N hN
      rw [show (2 ^ (0 + 1) : ℕ) = 2 by norm_num,
        waringExpSum_sq_integral_eq k N (by omega)]
      simp only [Nat.reduceAdd, Nat.reduceSub, pow_one, one_mul]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by exact_mod_cast hN) hε.le)
    · have hj' : 1 ≤ j := by omega
      have hjk' : j < k := by omega
      obtain ⟨D, hD, hprev⟩ := ih hj' hjk'.le
      obtain ⟨A, hA, hraw⟩ := weyl_raw_power_bound j (by omega)
      let m := 2 ^ (j - 1)
      have hm : 0 < m := by unfold m; positivity
      have hmK : 2 * m = 2 ^ j := by
        unfold m
        rw [← Nat.sub_add_cancel hj' (n := j)]; simp [pow_succ, Nat.mul_comm]
      obtain ⟨B, hB, hcorr⟩ := hua_correlation_integral_bound (r := j) (k := k) (m := m)
        (by omega) hjk' hm hε
      refine ⟨A * (D + B), one_le_mul_of_one_le_of_one_le hA (by linarith), ?_⟩
      intro N hN
      have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
      let K := 2 ^ j
      have hK : j + 1 ≤ K := Nat.lt_two_pow_self
      have hpoint (α : ℝ) :
          ‖waringExpSum k N α‖ ^ (2 ^ (j + 1) : ℕ) ≤
            A * ((N : ℝ) ^ (K - 1) * ‖waringExpSum k N α‖ ^ K +
              (N : ℝ) ^ (K - (j + 1)) * (‖waringExpSum k N α‖ ^ K * huaCorrelation j k N α)) := by
        have hh := hraw N N hN le_rfl (C α * X ^ k)
        change ‖waringExpSum k N α‖ ^ K ≤ A *
          ((N : ℝ) ^ (K - 1) + (N : ℝ) ^ (K - (j + 1)) * huaCorrelation j k N α) at hh
        rw [pow_succ (2 : ℕ) j, pow_mul, pow_two]
        exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)
      have hcont₁ : Continuous (fun α : ℝ ↦ ‖waringExpSum k N α‖ ^ K) :=
        (continuous_waringExpSum k N).norm.pow _
      have hcont₂ : Continuous (fun α : ℝ ↦ ‖waringExpSum k N α‖ ^ K * huaCorrelation j k N α) :=
        hcont₁.mul (continuous_huaCorrelation j k N)
      have hI₁ := (by fun_prop : Continuous fun α : ℝ ↦ ‖waringExpSum k N α‖ ^ (2 ^ (j + 1) : ℕ)).intervalIntegrable (μ := volume) 0 1
      have hI₂a := (hcont₁.const_mul ((N : ℝ) ^ (K - 1))).intervalIntegrable (μ := volume) 0 1
      have hI₂b := (hcont₂.const_mul ((N : ℝ) ^ (K - (j + 1)))).intervalIntegrable (μ := volume) 0 1
      have hI₂ := (hI₂a.add hI₂b).const_mul A
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hI₁ hI₂
        (fun α _ ↦ hpoint α)
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hI₂a hI₂b,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      have hcorr' := hcorr N hN
      rw [hmK] at hcorr'
      have hp := hprev N hN
      refine hmono.trans ?_
      calc
        _ ≤ A * ((N : ℝ) ^ (K - 1) * (D * (N : ℝ) ^ (K - j) * (N : ℝ) ^ ε) +
          (N : ℝ) ^ (K - (j + 1)) * (B * (N : ℝ) ^ K * (N : ℝ) ^ ε)) := by
          exact mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hp (by positivity))
            (mul_le_mul_of_nonneg_left hcorr' (by positivity))) (by linarith)
        _ = _ := by
          have hK' : 2 ^ (j + 1) - (j + 1) = (K - 1) + (K - j) := by
            rw [pow_succ]; change K * 2 - (j + 1) = _; omega
          have hK'' : 2 ^ (j + 1) - (j + 1) = (K - (j + 1)) + K := by
            rw [pow_succ]; change K * 2 - (j + 1) = _; omega
          have he₁ : (N : ℝ) ^ (K - 1) * (N : ℝ) ^ (K - j) =
              (N : ℝ) ^ (2 ^ (j + 1) - (j + 1) : ℕ) := by rw [← pow_add, ← hK']
          have he₂ : (N : ℝ) ^ (K - (j + 1)) * (N : ℝ) ^ K =
              (N : ℝ) ^ (2 ^ (j + 1) - (j + 1) : ℕ) := by rw [← pow_add, ← hK'']
          calc
            _ = A * (D * ((N : ℝ) ^ (K - 1) * (N : ℝ) ^ (K - j)) * (N : ℝ) ^ ε +
                B * ((N : ℝ) ^ (K - (j + 1)) * (N : ℝ) ^ K) * (N : ℝ) ^ ε) := by ring
            _ = _ := by rw [he₁, he₂]; ring

end TruthMines.Core.NumberTheory.Analytic
