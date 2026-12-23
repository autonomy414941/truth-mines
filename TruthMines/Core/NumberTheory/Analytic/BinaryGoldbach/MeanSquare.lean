module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import TruthMines.Core.NumberTheory.Analytic.BinaryGoldbach.SingularSeries
public import TruthMines.Core.NumberTheory.Analytic.ThreePrimes.MajorArcs
import TruthMines.Core.NumberTheory.Analytic.BinaryGoldbach.BesselInequality
import TruthMines.Core.NumberTheory.Analytic.BinaryGoldbach.SingularIntegral

/-!
# The binary Goldbach problem in mean square

`exists_sum_sq_binary_sub_le`: if the primes in progressions to moduli `q ≤ P` have error at most
`E` up to `N`, where `P ≥ 1` and `2 P³ < N`, then
`∑_{n ≤ N} (∑_{a + b = n} Λ(a) Λ(b) - 𝔖(n) n)² ≪ N³ (1 + log N)⁹ P^{-1/8} + N P¹⁰ E²`.

The minor arcs cannot be bounded for each `n` separately. Their contributions are the Fourier
coefficients of `S(α)²` restricted to the minor arcs, so Bessel's inequality bounds their mean
square by `sup |S|² ∫ |S|²`. On the major arcs the error is uniform in `n`, except for the tail of
the singular series, which is small in mean square.

## References

* R. C. Vaughan, *The Hardy–Littlewood Method*, §3.2.
-/

@[expose] public section

open Finset ArithmeticFunction MeasureTheory
open scoped FourierTransform ArithmeticFunction.Moebius

namespace TruthMines.Core.NumberTheory.Analytic

private theorem sum_piAntidiag_two (n : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 2)) n, ∏ i, f (x i) =
      ∑ x ∈ antidiagonal n, f x.1 * f x.2 := by
  refine sum_nbij' (fun x ↦ (x 0, x 1)) (fun x ↦ ![x.1, x.2]) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_piAntidiag, Fin.sum_univ_two] at hx
    exact mem_antidiagonal.2 hx.1
  · intro x hx
    rw [mem_antidiagonal] at hx
    rw [mem_piAntidiag, Fin.sum_univ_two]
    exact ⟨hx, fun i _ ↦ mem_univ i⟩
  · intro x _
    ext i
    fin_cases i <;> rfl
  · intro x _
    rfl
  · intro x _
    rw [Fin.prod_univ_two]

/-- **The minor arcs in mean square.** -/
private theorem sum_norm_sq_minorArcs_le {N : ℕ} (hN : 0 < N) {P : ℝ} (hP : 1 ≤ P) :
    ∑ n ∈ Ioc 0 N, ‖∫ α in Set.Ioc 0 1 \ majorArcs N P,
        primeExpSum N α ^ 2 * (𝐞 (-(α * n)) : ℂ)‖ ^ 2 ≤
      (30 * (2 * N / √P + (N : ℝ) ^ (4 / 5 : ℝ)) * (1 + Real.log N) ^ 4) ^ 2 *
        (5.4 * N * Real.log N) := by
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hM := measurableSet_majorArcs N P
  have hcont := continuous_primeExpSum N
  set C : ℝ := 30 * (2 * N / √P + (N : ℝ) ^ (4 / 5 : ℝ)) * (1 + Real.log N) ^ 4 with hC
  have hC0 : 0 ≤ C := by positivity
  set g : ℝ → ℂ := (majorArcs N P)ᶜ.indicator fun α ↦ primeExpSum N α ^ 2 with hg
  have hgn : ∀ α, ‖g α‖ ≤ C * ‖primeExpSum N α‖ := fun α ↦ by
    by_cases h : α ∈ majorArcs N P
    · rw [hg, Set.indicator_of_notMem (by simpa using h), norm_zero]
      positivity
    · rw [hg, Set.indicator_of_mem (by simpa using h), norm_pow, sq]
      exact mul_le_mul_of_nonneg_right (norm_primeExpSum_le_of_notMem_majorArcs hN hP h)
        (norm_nonneg _)
  have hgb : ∀ α, ‖g α‖ ≤ C ^ 2 := fun α ↦ by
    by_cases h : α ∈ majorArcs N P
    · rw [hg, Set.indicator_of_notMem (by simpa using h), norm_zero]
      positivity
    · rw [hg, Set.indicator_of_mem (by simpa using h), norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_primeExpSum_le_of_notMem_majorArcs hN hP h) 2
  have hgm : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 1)) :=
    ((hcont.pow 2).stronglyMeasurable.indicator hM.compl).aestronglyMeasurable
  have h1 := sum_norm_integral_mul_fourierChar_sq_le hgm hgb ((Ioc 0 N).map Nat.castEmbedding)
  rw [sum_map] at h1
  have h2 : ∀ n : ℕ, ∫ α in Set.Ioc 0 1 \ majorArcs N P,
      primeExpSum N α ^ 2 * (𝐞 (-(α * n)) : ℂ) =
        ∫ α in Set.Ioc 0 1, g α * (𝐞 (-(α * ((Nat.castEmbedding n : ℤ) : ℝ))) : ℂ) := fun n ↦ by
    rw [Set.sdiff_eq, ← setIntegral_indicator hM.compl]
    refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
    simp only [hg, Nat.castEmbedding_apply, Int.cast_natCast]
    by_cases h : α ∈ (majorArcs N P)ᶜ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  have hSi : IntegrableOn (fun α ↦ C ^ 2 * ‖primeExpSum N α‖ ^ 2) (Set.Ioc 0 1) :=
    (((hcont.norm.pow 2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).const_mul _
  have h3 : ∫ α in Set.Ioc 0 1, ‖g α‖ ^ 2 ≤ C ^ 2 * ∑ n ∈ Ioc 0 N, Λ n ^ 2 := by
    rw [← integral_norm_primeExpSum_sq, intervalIntegral.integral_of_le zero_le_one,
      ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun α ↦ sq_nonneg _) hSi
      (Filter.Eventually.of_forall fun α ↦ ?_)
    dsimp only
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgn α) 2
  rw [sum_congr rfl fun n _ ↦ by rw [h2 n]]
  exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left (sum_vonMangoldt_sq_le N) (sq_nonneg C)))

/-- The error for a single `n`: the minor arcs, the major arcs, the singular integral, and the tail
of the singular series. -/
private theorem abs_binary_sub_le {N n : ℕ} (hn0 : 0 < n) (hn : n ≤ N) {P : ℝ} (hP : 1 ≤ P)
    (hPN : 2 * P ^ 3 < N) {E : ℝ}
    (hE : ∀ q b : ℕ, 0 < q → (q : ℝ) ≤ P → b.Coprime q → ∀ M ≤ N,
      |∑ n ∈ Ioc 0 M, vonMangoldt.residueClass (b : ZMod q) n - M / q.totient| ≤ E) :
    |∑ x ∈ antidiagonal n, Λ x.1 * Λ x.2 - binarySingularSeries n * n| ≤
      ‖∫ α in Set.Ioc 0 1 \ majorArcs N P, primeExpSum N α ^ 2 * (𝐞 (-(α * n)) : ℂ)‖ +
        216 * P ^ 5 * E + 9 * (1 + Real.log N) * (N / P) +
        |binarySingularSeries n - ∑ q ∈ Ioc 0 ⌊P⌋₊, binaryCoeff n q| * N := by
  have hN : 0 < N := hn0.trans_le hn
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hP0 : 0 < P := by linarith
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hcont := continuous_primeExpSum N
  have hPP := le_self_pow₀ hP (show 3 ≠ 0 by norm_num)
  set R := ∑ x ∈ antidiagonal n, Λ x.1 * Λ x.2 with hR
  set T := ∑ q ∈ Ioc 0 ⌊P⌋₊, binaryCoeff n q with hT
  set f : ℝ → ℂ := fun α ↦ primeExpSum N α ^ 2 * (𝐞 (-(α * n)) : ℂ) with hf
  set J := ∫ β in (-(P / N))..(P / N), linearExpSum N β ^ 2 * (𝐞 (-(β * n)) : ℂ) with hJ
  have hfi : IntegrableOn f (Set.Ioc 0 1) :=
    ((show Continuous f by fun_prop).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have h1 : (R : ℂ) = (∫ α in Set.Ioc 0 1 ∩ majorArcs N P, f α) +
      ∫ α in Set.Ioc 0 1 \ majorArcs N P, f α := by
    rw [integral_inter_add_sdiff (measurableSet_majorArcs N P) hfi,
      ← intervalIntegral.integral_of_le zero_le_one, integral_primeExpSum_pow 2 hn,
      sum_piAntidiag_two n Λ]
  have h2 : ‖(∫ α in Set.Ioc 0 1 ∩ majorArcs N P, f α) - (T : ℂ) * J‖ ≤ 216 * P ^ 5 * E := by
    have h3 := norm_integral_majorArcs_sub_le 1 n hN hP hPN hE
    have h4 : (T : ℂ) = ∑ q ∈ Ioc 0 ⌊P⌋₊,
        (μ q : ℂ) ^ (1 + 1) * ramanujanSum q n / (q.totient : ℂ) ^ (1 + 1) := by
      rw [hT, Complex.ofReal_sum]
      exact sum_congr rfl fun q _ ↦ ofReal_binaryCoeff n q
    rw [h4]
    refine h3.trans (le_of_eq ?_)
    field_simp
    norm_num
    ring
  have h3 : ‖J - n‖ ≤ 3 / 2 * (N / P) := by
    have hδ : P / N ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hNr two_pos]
      linarith
    refine (norm_integral_linearExpSum_sq_sub_le hn0 hn (by positivity) hδ).trans ?_
    have h4 : 1 ≤ (N : ℝ) / P := by
      rw [one_le_div hP0]
      linarith
    have h5 : 1 / (2 * (P / N)) = 1 / 2 * ((N : ℝ) / P) := by field_simp
    rw [h5]
    linarith
  have h4 : |T| ≤ 6 * (1 + Real.log N) := abs_sum_binaryCoeff_le hn0 hn _
  have h5 : ((R - binarySingularSeries n * n : ℝ) : ℂ) =
      (∫ α in Set.Ioc 0 1 \ majorArcs N P, f α) +
        ((∫ α in Set.Ioc 0 1 ∩ majorArcs N P, f α) - T * J) + T * (J - n) +
        ((-(binarySingularSeries n - T) * n : ℝ) : ℂ) := by
    push_cast
    rw [h1]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h5]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl h2)) ?_)) ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul h4 h3 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, Nat.abs_cast]
    gcongr

/-- `N^{4/5} ≤ N / √P` when `2 P³ < N`. -/
private theorem rpow_le_div_sqrt {N : ℕ} {P : ℝ} (hP : 1 ≤ P) (hPN : 2 * P ^ 3 < N) :
    (N : ℝ) ^ (4 / 5 : ℝ) ≤ N / √P := by
  have hP0 : 0 < P := by linarith
  have h3 : 0 < P ^ 3 := by positivity
  have hNr : (0 : ℝ) < N := by linarith
  have h1 : √P ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by
    calc √P = (P ^ (5 / 2 : ℝ)) ^ (1 / 5 : ℝ) := by
          rw [← Real.rpow_mul hP0.le, Real.sqrt_eq_rpow]
          norm_num
      _ ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
          calc P ^ (5 / 2 : ℝ) ≤ P ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
            _ = P ^ 3 := by norm_cast
            _ ≤ N := by linarith
  rw [le_div_iff₀ (Real.sqrt_pos.2 hP0)]
  calc (N : ℝ) ^ (4 / 5 : ℝ) * √P ≤ (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) := by gcongr
    _ = N := by
        rw [← Real.rpow_add hNr]
        norm_num

/-- **The binary Goldbach problem in mean square**, for any error term `E` in the prime number
theorem for arithmetic progressions to moduli `q ≤ P`. -/
theorem exists_sum_sq_binary_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (P E : ℝ), 1 ≤ P →
    2 * P ^ 3 < N →
    (∀ q b : ℕ, 0 < q → (q : ℝ) ≤ P → b.Coprime q → ∀ M ≤ N,
      |∑ n ∈ Ioc 0 M, vonMangoldt.residueClass (b : ZMod q) n - M / q.totient| ≤ E) →
    ∑ n ∈ Ioc 0 N, (∑ x ∈ antidiagonal n, Λ x.1 * Λ x.2 - binarySingularSeries n * n) ^ 2 ≤
      C * (N ^ 3 * (1 + Real.log N) ^ 9 / P ^ (1 / 8 : ℝ) + N * P ^ 10 * E ^ 2) := by
  obtain ⟨K, hK, htail⟩ := exists_sum_sq_binarySingularSeries_sub_le
  refine ⟨4 * (8100 * 5.4 + 81 + 2 * K) + 4 * 216 ^ 2, by positivity, fun N P E hP hPN hE ↦ ?_⟩
  have hP0 : 0 < P := by linarith
  have hP3 : 0 < P ^ 3 := by positivity
  have hNr : (0 : ℝ) < N := by linarith
  have hN : 0 < N := by exact_mod_cast hNr
  set ℓ := 1 + Real.log N with hℓ
  have hℓ1 : 1 ≤ ℓ := by linarith [Real.log_natCast_nonneg N]
  have hℓ0 : 0 < ℓ := by linarith
  set D := P ^ (1 / 8 : ℝ) with hD
  have hD0 : 0 < D := by positivity
  have hDP : D ≤ P := by
    calc D ≤ P ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
      _ = P := Real.rpow_one P
  set X := (N : ℝ) ^ 3 * ℓ ^ 9 / D with hX
  -- the minor arcs
  have h1 : ∑ n ∈ Ioc 0 N, ‖∫ α in Set.Ioc 0 1 \ majorArcs N P,
      primeExpSum N α ^ 2 * (𝐞 (-(α * n)) : ℂ)‖ ^ 2 ≤ 8100 * 5.4 * X := by
    refine (sum_norm_sq_minorArcs_le hN hP).trans ?_
    have h2 := rpow_le_div_sqrt hP hPN
    calc (30 * (2 * N / √P + (N : ℝ) ^ (4 / 5 : ℝ)) * ℓ ^ 4) ^ 2 * (5.4 * N * Real.log N)
        ≤ (30 * (2 * N / √P + N / √P) * ℓ ^ 4) ^ 2 * (5.4 * N * ℓ) := by
          gcongr
          linarith
      _ = 8100 * 5.4 * (N ^ 3 * ℓ ^ 9 / √P ^ 2) := by
          field_simp
          ring
      _ ≤ _ := by
          rw [Real.sq_sqrt hP0.le, hX]
          gcongr
  -- the singular integral
  have h2 : ∑ _n ∈ Ioc 0 N, (9 * ℓ * (N / P)) ^ 2 ≤ 81 * X := by
    rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
    calc (N : ℝ) * (9 * ℓ * (N / P)) ^ 2 = 81 * (N ^ 3 * ℓ ^ 2 / P ^ 2) := by
          field_simp
          ring
      _ ≤ _ := by
          rw [hX]
          have h3 : D ≤ P ^ 2 := hDP.trans (le_self_pow₀ hP two_ne_zero)
          have h4 : ℓ ^ 2 ≤ ℓ ^ 9 := pow_le_pow_right₀ hℓ1 (by norm_num)
          gcongr
  -- the tail of the singular series
  have h3 : ∑ n ∈ Ioc 0 N,
      (|binarySingularSeries n - ∑ q ∈ Ioc 0 ⌊P⌋₊, binaryCoeff n q| * N) ^ 2 ≤ 2 * K * X := by
    have hQ : 0 < ⌊P⌋₊ := Nat.floor_pos.2 hP
    have hQr : (1 : ℝ) ≤ ⌊P⌋₊ := by exact_mod_cast hQ
    have h4 : D ≤ 2 * (⌊P⌋₊ : ℝ) ^ (1 / 8 : ℝ) := by
      calc D ≤ (2 * (⌊P⌋₊ : ℝ)) ^ (1 / 8 : ℝ) := by
            refine Real.rpow_le_rpow hP0.le ?_ (by norm_num)
            linarith [Nat.lt_floor_add_one P]
        _ = 2 ^ (1 / 8 : ℝ) * (⌊P⌋₊ : ℝ) ^ (1 / 8 : ℝ) :=
            Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 2 ^ (1 : ℝ) * (⌊P⌋₊ : ℝ) ^ (1 / 8 : ℝ) := by
            gcongr <;> norm_num
        _ = _ := by rw [Real.rpow_one]
    have h5 : (0 : ℝ) < (⌊P⌋₊ : ℝ) ^ (1 / 8 : ℝ) := by positivity
    calc _ = (∑ n ∈ Ioc 0 N,
          (binarySingularSeries n - ∑ q ∈ Ioc 0 ⌊P⌋₊, binaryCoeff n q) ^ 2) * N ^ 2 := by
          rw [sum_mul]
          exact sum_congr rfl fun n _ ↦ by rw [mul_pow, sq_abs]
      _ ≤ K * N * ℓ / (⌊P⌋₊ : ℝ) ^ (1 / 8 : ℝ) * N ^ 2 := by
          gcongr
          exact htail N _ hQ
      _ = K * (N ^ 3 * ℓ / (⌊P⌋₊ : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ ≤ K * (2 * (N ^ 3 * ℓ ^ 9 / D)) := by
          refine mul_le_mul_of_nonneg_left ?_ hK.le
          have h6 : ℓ ≤ ℓ ^ 9 := le_self_pow₀ hℓ1 (by norm_num)
          rw [mul_div_assoc', div_le_div_iff₀ h5 hD0]
          calc (N : ℝ) ^ 3 * ℓ * D ≤
                N ^ 3 * ℓ ^ 9 * (2 * (⌊P⌋₊ : ℝ) ^ (1 / 8 : ℝ)) := by gcongr
            _ = _ := by ring
      _ = _ := by rw [hX]; ring
  have h4 : ∑ _n ∈ Ioc 0 N, (216 * P ^ 5 * E) ^ 2 = 216 ^ 2 * (N * P ^ 10 * E ^ 2) := by
    rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
    ring
  have hsq : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :=
    fun a b c d ↦ by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
        sq_nonneg (b - d), sq_nonneg (c - d)]
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ N * P ^ 10 * E ^ 2 := by positivity
  calc ∑ n ∈ Ioc 0 N, (∑ x ∈ antidiagonal n, Λ x.1 * Λ x.2 - binarySingularSeries n * n) ^ 2
      ≤ ∑ n ∈ Ioc 0 N, 4 * (‖∫ α in Set.Ioc 0 1 \ majorArcs N P,
          primeExpSum N α ^ 2 * (𝐞 (-(α * n)) : ℂ)‖ ^ 2 + (216 * P ^ 5 * E) ^ 2 +
          (9 * ℓ * (N / P)) ^ 2 +
          (|binarySingularSeries n - ∑ q ∈ Ioc 0 ⌊P⌋₊, binaryCoeff n q| * N) ^ 2) := by
        refine sum_le_sum fun n hn ↦ ?_
        rw [mem_Ioc] at hn
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_binary_sub_le hn.1 hn.2 hP hPN hE) 2).trans
          (hsq _ _ _ _)
    _ ≤ 4 * (8100 * 5.4 * X + 216 ^ 2 * (N * P ^ 10 * E ^ 2) + 81 * X + 2 * K * X) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, h4]
        gcongr
    _ ≤ _ := by
        have h5 : 0 ≤ 2 * K * (N * P ^ 10 * E ^ 2) := by positivity
        have h6 : 0 ≤ 216 ^ 2 * X := by positivity
        nlinarith

end TruthMines.Core.NumberTheory.Analytic
