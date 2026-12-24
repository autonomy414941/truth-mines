module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Elementary growth estimates for Dirichlet L-functions

Periodic partial sums and Mellin continuation bound the entire, pole-removed character function
on each positive half-plane. The Euler inverse gives a uniform lower bound on the line `Re s = 2`.
Neither estimate requires a statement about zero locations.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Filter Topology DirichletCharacter MeasureTheory Set Metric Asymptotics
open scoped Classical

/-- The entire function attached to a Dirichlet character `χ` modulo `N`: it is `L(s, χ)` when `χ`
is nontrivial, and `(s - 1) L(s, χ)` with the removable singularity at `s = 1` filled in when `χ` is
trivial. -/
noncomputable def poleFreeLFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  if χ = 1 then LFunctionTrivChar₁ N else LFunction χ

theorem differentiable_poleFreeLFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Differentiable ℂ (poleFreeLFunction χ) := by
  unfold poleFreeLFunction
  split_ifs with h
  · exact differentiable_LFunctionTrivChar₁ N
  · exact differentiable_LFunction h

/-- The entire pole-removed function has no zero on the closed half-plane of absolute
convergence including its boundary. -/
theorem poleFreeLFunction_ne_zero_of_one_le_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 ≤ s.re) : poleFreeLFunction χ s ≠ 0 := by
  unfold poleFreeLFunction
  split_ifs with h
  · rcases eq_or_ne s 1 with rfl | h1
    · exact LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [LFunctionTrivChar₁, Function.update_of_ne h1]
      exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re _ (.inr h1) hs)
  · exact LFunction_ne_zero_of_one_le_re χ (.inl h) hs

/-! ## Growth in the half-plane `Re s > 0` -/

/-- Partial sums of an `N`-periodic function stay within `2 N` of their mean value. -/
private theorem norm_sum_sub_mean_le {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (m : ℕ) : ‖∑ k ∈ Finset.Icc 1 m, f k - (∑ a, f a) / N * m‖ ≤ 2 * N := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hrange : ∑ k ∈ Finset.range N, f k = ∑ a, f a := by
    refine Finset.sum_bij' (fun k _ => (k : ZMod N)) (fun a _ => a.val)
      (fun _ _ => Finset.mem_univ _) (fun a _ => Finset.mem_range.mpr a.val_lt)
      (fun k hk => ?_) (fun a _ => ?_) (fun _ _ => rfl)
    · exact ZMod.val_cast_of_lt (Finset.mem_range.mp hk)
    · exact ZMod.natCast_zmod_val a
  let S : ℕ → ℂ := fun m => ∑ k ∈ Finset.range (m + 1), f k
  have hstep (m : ℕ) : S (m + N) = S m + ∑ a, f a := by
    induction m with
    | zero =>
      simp only [S, zero_add, Finset.sum_range_succ, hrange, Finset.sum_range_zero]
      simp [add_comm]
    | succ m ih =>
      have h1 : S (m + 1 + N) = S (m + N) + f ((m + N + 1 : ℕ) : ZMod N) := by
        rw [show m + 1 + N = m + N + 1 by ring]; exact Finset.sum_range_succ _ _
      have h2 : S (m + 1) = S m + f ((m + 1 : ℕ) : ZMod N) := Finset.sum_range_succ _ _
      rw [h1, h2, ih]
      push_cast
      rw [ZMod.natCast_self, add_zero]
      ring
  have hper (q r : ℕ) : S (r + q * N) = S r + q * ∑ a, f a := by
    induction q with
    | zero => simp
    | succ q ih => rw [show r + (q + 1) * N = r + q * N + N by ring, hstep, ih]; push_cast; ring
  have hmean : ‖(∑ a, f a) / N‖ ≤ 1 := by
    rw [norm_div, div_le_one (by simpa using NeZero.pos N)]
    refine (norm_sum_le_of_le _ fun a _ => hf a).trans ?_
    simp
  have hI : ∑ k ∈ Finset.Icc 1 m, f k = S m - f 0 := by
    have : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by ext; simp; omega
    simp only [S]
    rw [this, Finset.sum_insert (by simp)]
    simp
  have hm : m % N + m / N * N = m := Nat.mod_add_div' m N
  have hSr : S (m % N) - f 0 = ∑ k ∈ Finset.Icc 1 (m % N), f k := by
    have : Finset.range (m % N + 1) = insert 0 (Finset.Icc 1 (m % N)) := by ext; simp; omega
    simp only [S]
    rw [this, Finset.sum_insert (by simp)]
    simp
  have hmc : (m : ℂ) = (m % N : ℕ) + (m / N : ℕ) * N := by exact_mod_cast hm.symm
  have key : ∑ k ∈ Finset.Icc 1 m, f k - (∑ a, f a) / N * m =
      ∑ k ∈ Finset.Icc 1 (m % N), f k - (∑ a, f a) / N * (m % N : ℕ) := by
    rw [hI, ← hSr]
    conv_lhs => rw [← hm]
    rw [hper]
    push_cast
    field_simp
    ring
  have hr : ((m % N : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.mod_lt m (NeZero.pos N)).le
  rw [key]
  calc _ ≤ ‖∑ k ∈ Finset.Icc 1 (m % N), f k‖ + ‖(∑ a, f a) / N * (m % N : ℕ)‖ := norm_sub_le _ _
    _ ≤ (m % N : ℕ) + 1 * (m % N : ℕ) := by
        gcongr
        · exact (norm_sum_le_of_le (Finset.Icc 1 (m % N)) fun a _ => hf a).trans (by simp)
        · rw [norm_mul, Complex.norm_natCast]
          gcongr
    _ ≤ 2 * N := by linarith

/-- **Continuation by partial summation.** If `∑_{k ≤ m} f k = c m + O(B)`, then `(s - 1) L(f, s)`
continues to a function on `Re s > 0` that is explicitly bounded there. The function `H` below is
the Mellin transform of the remainder in the partial sums. -/
private theorem exists_continuation_of_partialSums (f : ℕ → ℂ) (c : ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ m : ℕ, ‖∑ k ∈ Finset.Icc 1 m, f k - c * m‖ ≤ B) (hc : ‖c‖ ≤ 1)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable f s) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s | 0 < s.re} ∧
      (∀ s : ℂ, 0 < s.re → ‖H s‖ ≤ (B + 1) / s.re) ∧
      (∀ s : ℂ, 1 < s.re → LSeries f s = c * s / (s - 1) + s * H s) ∧
      ∀ s : ℂ, H s = ∫ t : ℝ in Ioi 1,
        (t : ℂ)^(-s-1) * ((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k)-c*t) := by
  let g : ℝ → ℂ := (Ioi (1 : ℝ)).indicator fun t => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k - c * t
  have hgB (t : ℝ) : ‖g t‖ ≤ B + 1 := by
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [g, indicator_of_mem ht]
      have ht0 : (0 : ℝ) ≤ t := zero_le_one.trans (mem_Ioi.mp ht).le
      have h1 : ‖c * (⌊t⌋₊ : ℂ) - c * t‖ ≤ 1 := by
        rw [← mul_sub, norm_mul]
        have : ‖((⌊t⌋₊ : ℂ) - t)‖ ≤ 1 := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_le]
          constructor <;> linarith [Nat.floor_le ht0, Nat.lt_floor_add_one t]
        nlinarith [norm_nonneg c, norm_nonneg ((⌊t⌋₊ : ℂ) - t)]
      calc _ = ‖(∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k - c * ⌊t⌋₊) + (c * (⌊t⌋₊ : ℂ) - c * t)‖ := by ring_nf
        _ ≤ B + 1 := (norm_add_le _ _).trans (add_le_add (hf _) h1)
    · simp only [g, indicator_of_notMem ht, norm_zero]; positivity
  have hgm : Measurable g := by
    refine Measurable.indicator ?_ measurableSet_Ioi
    exact ((measurable_from_nat (f := fun m => ∑ k ∈ Finset.Icc 1 m, f k)).comp
      Nat.measurable_floor).sub (by fun_prop)
  have hgl : LocallyIntegrableOn g (Ioi 0) :=
    ((locallyIntegrable_const (B + 1)).mono hgm.aestronglyMeasurable
      (Eventually.of_forall fun t => (hgB t).trans (le_abs_self _))).locallyIntegrableOn _
  have hgtop : g =O[atTop] fun t : ℝ => t ^ (-(0 : ℝ)) := by
    simp only [neg_zero, Real.rpow_zero]
    exact IsBigO.of_bound (B + 1) (Eventually.of_forall fun t => by simpa using hgB t)
  have hgbot (b : ℝ) : g =O[𝓝[>] 0] fun t : ℝ => t ^ (-b) := by
    refine EventuallyEq.trans_isBigO (f₂ := 0) ?_ (isBigO_zero _ _)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
    simp [g, not_lt.mpr (mem_Iio.mp ht).le]
  have hconv (s : ℂ) (hs : 0 < s.re) : MellinConvergent g (-s) :=
    mellinConvergent_of_isBigO_rpow (b := -s.re - 1) hgl hgtop (by simpa using hs) (hgbot _)
      (by simp)
  have hind (s : ℂ) : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • g t) = (Ioi (1 : ℝ)).indicator
      fun t => (t : ℂ) ^ (-s - 1) * (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k - c * t) := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [g, indicator_of_mem ht, smul_eq_mul]
    · simp only [g, indicator_of_notMem ht, smul_zero]
  have hsub : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 := inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)
  have hH (s : ℂ) : mellin g (-s) = ∫ t : ℝ in Ioi 1,
      (t : ℂ) ^ (-s - 1) * (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k - c * t) := by
    rw [mellin, hind, setIntegral_indicator measurableSet_Ioi, hsub]
  refine ⟨fun s => mellin g (-s), fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, hH⟩
  · have h := mellin_differentiableAt_of_isBigO_rpow (s := -s) (b := -s.re - 1) hgl hgtop
      (by simpa using hs) (hgbot _) (by simp)
    exact (h.comp s differentiableAt_id.neg).differentiableWithinAt
  · have hint : IntegrableOn (fun t : ℝ => (B + 1) * t ^ (-s.re - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
    have hval : ∫ t : ℝ in Ioi 1, (B + 1) * t ^ (-s.re - 1) = (B + 1) / s.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos]
      simp [div_eq_mul_inv]
    rw [← hval]
    dsimp only
    rw [hH]
    refine norm_integral_le_of_norm_le hint ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := one_pos.trans ht
    have h1 := hgB t
    simp only [g, indicator_of_mem ht] at h1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, mul_comm]
    simp only [sub_re, neg_re, one_re]
    gcongr
  · have hs0 : 0 < s.re := by linarith
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hs)
    have hO :
        (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
      refine IsBigO.of_bound (B + 1) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.rpow_one, Real.norm_of_nonneg (by positivity)]
      calc _ = ‖(∑ k ∈ Finset.Icc 1 n, f k - c * n) + c * n‖ := by ring_nf
        _ ≤ B + 1 * n := by
            refine (norm_add_le _ _).trans (add_le_add (hf n) ?_)
            rw [norm_mul, Complex.norm_natCast]
            gcongr
        _ ≤ (B + 1) * n := by nlinarith
    have hA : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) *
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k - c * t)) (Ioi 1) := by
      have h := hconv s hs0
      rw [MellinConvergent, hind] at h
      have h' := h.mono_set (Ioi_subset_Ioi zero_le_one : Ioi (1 : ℝ) ⊆ Ioi 0)
      exact h'.congr_fun (fun t ht => indicator_of_mem ht _) measurableSet_Ioi
    have hre : (-s).re < -1 := by simpa using hs
    have hC : IntegrableOn (fun t : ℝ => c * (t : ℂ) ^ (-s)) (Ioi 1) :=
      (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul c
    have hsplit : ∫ t : ℝ in Ioi 1, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1)) =
        mellin g (-s) + c / (s - 1) := by
      have hval : ∫ t : ℝ in Ioi 1, c * (t : ℂ) ^ (-s) = c / (s - 1) := by
        rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
        have : -s + 1 ≠ 0 := by
          intro h; apply hs1; linear_combination -h
        simp only [ofReal_one, one_cpow]
        field_simp
        ring
      rw [hH, ← hval, ← integral_add hA hC]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (one_pos.trans ht).ne'
      rw [show -(s + 1) = -s - 1 by ring, Complex.cpow_sub _ _ ht0, Complex.cpow_one]
      field_simp
      ring
    rw [LSeries_eq_mul_integral f zero_le_one hs (hsum s hs) hO, hsplit]
    field_simp
    ring

private theorem nonprincipal_eqOn_continuation {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) {H : ℂ → ℂ} (hHd : DifferentiableOn ℂ H {s | 0 < s.re})
    (hHs : ∀ s : ℂ, 1 < s.re → LSeries (fun n => χ n) s = s * H s) :
    EqOn (LFunction χ) (fun s => s*H s) {s | 0 < s.re} := by
  let U : Set ℂ := {s | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  have h2 : (2:ℂ) ∈ U := by norm_num [U]
  have hL := (differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU
  have hHa := hHd.analyticOnNhd hU
  refine hL.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_id.mul hHa) hUc h2 ?_
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (1:ℝ) < (2:ℂ).re by norm_num)] with z hz
  rw [LFunction_eq_LSeries χ hz,hHs z hz]

/-- The same partial-summation continuation used for the polynomial growth estimate,
made explicit for a nonprincipal character. Its periodic mean is zero. -/
theorem nonprincipal_LFunction_eq_partialSum_integral {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    LFunction χ s = s * ∫ t : ℝ in Ioi 1,
      (t:ℂ)^(-s-1) * (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) := by
  have hf (m : ℕ) : ‖∑ k ∈ Finset.Icc 1 m, χ k - (0:ℂ)*m‖ ≤ 2*N := by
    simpa [χ.sum_eq_zero_of_ne_one hχ] using norm_sum_sub_mean_le χ χ.norm_le_one m
  obtain ⟨H,hHd,_,hHs,hHi⟩ := exists_continuation_of_partialSums (fun n => χ n) 0 (2*N)
    (by positivity) hf (by simp) (fun z hz => LSeriesSummable_of_one_lt_re χ hz)
  have he : ∀ z : ℂ, 1 < z.re → LSeries (fun n => χ n) z = z*H z := by
    intro z hz
    simpa using hHs z hz
  rw [nonprincipal_eqOn_continuation χ hχ hHd he hs]
  change s*H s = _
  rw [hHi s]
  simp

/-- Small-power growth near the line `Re s = 1` for nonprincipal characters.
Interpolate the two elementary bounds for periodic partial sums, avoiding any
ERH or zero-free hypothesis. This is the growth input for the classical Siegel
argument and its derivative estimate. -/
theorem norm_LFunction_nonprincipal_small_power {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) {s : ℂ} (hs : 1-η/2 ≤ s.re) :
    ‖LFunction χ s‖ ≤ ‖s‖*(2/η)*(2*(N:ℝ))^η := by
  let T : ℝ := 2*(N:ℝ)
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hT : 0 < T := by dsimp [T]; positivity
  have hσ : 0 < s.re := by linarith
  have hden : 0 < s.re+η-1 := by linarith
  have hExp : -s.re-η < -1 := by linarith
  have hf (t : ℝ) (ht : 1 < t) :
      ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k‖ ≤ T^η*t^(1-η) := by
    let S := ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k
    have ht0 : 0 < t := by linarith
    have hST : ‖S‖ ≤ T := by
      simpa [S,T,χ.sum_eq_zero_of_ne_one hχ] using norm_sum_sub_mean_le χ χ.norm_le_one ⌊t⌋₊
    have hSt : ‖S‖ ≤ t := by
      dsimp [S]
      calc _ ≤ (⌊t⌋₊ : ℝ) := (norm_sum_le_of_le (Finset.Icc 1 ⌊t⌋₊) (fun k _ => χ.norm_le_one k)).trans (by simp)
        _ ≤ _ := Nat.floor_le ht0.le
    change ‖S‖ ≤ _
    by_cases h : t ≤ T
    · calc ‖S‖ ≤ t := hSt
        _ = t^η*t^(1-η) := by
          rw [← Real.rpow_add ht0,show η+(1-η)=1 by ring,Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht0.le h hη.le) (by positivity)
    · calc ‖S‖ ≤ T := hST
        _ = T^η*T^(1-η) := by
          rw [← Real.rpow_add hT,show η+(1-η)=1 by ring,Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hT.le (le_of_not_ge h) (sub_nonneg.mpr hη1)) (by positivity)
  have hI : IntegrableOn (fun t : ℝ => T^η*t^(-s.re-η)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hExp one_pos).const_mul _
  have hval : ∫ t : ℝ in Ioi 1, T^η*t^(-s.re-η) = T^η/(s.re+η-1) := by
    rw [integral_const_mul,integral_Ioi_rpow_of_lt hExp one_pos]
    simp only [Real.one_rpow]
    field_simp [hden.ne',show -s.re-η+1 ≠ 0 by linarith]; ring
  have hnorm : ‖∫ t : ℝ in Ioi 1, (t:ℂ)^(-s-1)*(∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k)‖ ≤
      T^η/(s.re+η-1) := by
    rw [← hval]
    refine norm_integral_le_of_norm_le hI ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := by linarith [mem_Ioi.mp ht]
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht0,sub_re,neg_re,one_re]
    calc _ ≤ t^(-s.re-1)*(T^η*t^(1-η)) := mul_le_mul_of_nonneg_left (hf t ht) (by positivity)
      _ = T^η*(t^(-s.re-1)*t^(1-η)) := by ring
      _ = T^η*t^(-s.re-η) := by rw [← Real.rpow_add ht0,show -s.re-1+(1-η) = -s.re-η by ring]
  rw [nonprincipal_LFunction_eq_partialSum_integral χ hχ hσ,norm_mul]
  calc _ ≤ ‖s‖*(T^η/(s.re+η-1)) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg s)
    _ ≤ ‖s‖*(T^η/(η/2)) := by gcongr; linarith
    _ = _ := by dsimp [T]; field_simp [hη.ne']

/-- A uniform polynomial bound for the entire, pole-removed character function on any
closed right half-plane `Re s ≥ ε > 0`. One can take `A = (2N+1)/ε` when this is at least one. -/
theorem norm_poleFreeLFunction_le_of_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} {A : ℝ} (hs : 0 < s.re) (hA : 1 ≤ A) (hB : 2 * (N : ℝ) + 1 ≤ A * s.re) :
    ‖poleFreeLFunction χ s‖ ≤ A * (‖s‖ + 1) ^ 2 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  let c : ℂ := (∑ a, χ a) / N
  have hc : ‖c‖ ≤ 1 := by
    simp only [c]
    rw [norm_div, Complex.norm_natCast, div_le_one (by linarith)]
    exact (norm_sum_le_of_le _ fun a _ => χ.norm_le_one a).trans (by simp)
  obtain ⟨H, hHd, hHb, hHs, _⟩ := exists_continuation_of_partialSums (fun n => χ n) c (2 * N)
    (by positivity) (norm_sum_sub_mean_le χ χ.norm_le_one) hc
    fun s hs => LSeriesSummable_of_one_lt_re χ hs
  let U : Set ℂ := {s | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by norm_num [U]
  have hev : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)
  have hsU : s ∈ U := hs
  have hHs' : ‖H s‖ ≤ A := by
    refine (hHb s hsU).trans ?_
    rw [div_le_iff₀ hsU]
    linarith
  have hL := (differentiable_poleFreeLFunction χ).differentiableOn.analyticOnNhd hU
  have hHa := hHd.analyticOnNhd hU
  have hns := norm_nonneg s
  by_cases hχ : χ = 1
  · have heq : EqOn (poleFreeLFunction χ) (fun z => c * z + (z - 1) * (z * H z)) U := by
      refine hL.eqOn_of_preconnected_of_eventuallyEq ?_ hUc h2 ?_
      · exact (analyticOnNhd_const.mul analyticOnNhd_id).add
          ((analyticOnNhd_id.sub analyticOnNhd_const).mul (analyticOnNhd_id.mul hHa))
      · filter_upwards [hev] with z hz
        have hz1 : z ≠ 1 := by rintro rfl; simp at hz
        have hz2 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
        have := hHs z hz
        rw [poleFreeLFunction, ite_eq_left hχ, LFunctionTrivChar₁, Function.update_of_ne hz1,
          LFunctionTrivChar, ← hχ, LFunction_eq_LSeries χ hz, this]
        field_simp
    rw [heq hsU]
    have h1 : ‖s - 1‖ ≤ ‖s‖ + 1 := (norm_sub_le _ _).trans (by simp)
    calc ‖c * s + (s - 1) * (s * H s)‖ ≤ ‖c‖ * ‖s‖ + ‖s - 1‖ * (‖s‖ * ‖H s‖) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_mul]
      _ ≤ 1 * ‖s‖ + (‖s‖ + 1) * (‖s‖ * (A)) := by gcongr
      _ ≤ A * (‖s‖ + 1) ^ 2 := by nlinarith [mul_nonneg hns hns]
  · have hc0 : c = 0 := by simp only [c]; rw [χ.sum_eq_zero_of_ne_one hχ, zero_div]
    have he : ∀ z : ℂ, 1 < z.re → LSeries (fun n => χ n) z = z*H z := by
      intro z hz
      simpa [hc0] using hHs z hz
    rw [poleFreeLFunction,ite_eq_right hχ,nonprincipal_eqOn_continuation χ hχ hHd he hs,norm_mul]
    calc ‖s‖ * ‖H s‖ ≤ ‖s‖ * (A) := by gcongr
      _ ≤ A * (‖s‖ + 1) ^ 2 := by nlinarith [mul_nonneg hns hns]

/-- `|(s - 1) L(s, χ)|` for trivial `χ`, and `|L(s, χ)|` otherwise, is at least `1 / 2` on the line
`Re s = 2`. -/
theorem half_le_norm_poleFreeLFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : s.re = 2) : 1 / 2 ≤ ‖poleFreeLFunction χ s‖ := by
  have hs1 : 1 < s.re := by linarith
  have hL : 1 / 2 ≤ ‖LFunction χ s‖ := by
    have hmul := LSeries.mul_mu_eq_one χ hs1
    have hmu :
        ‖LSeries ((fun n : ℕ => χ n) * fun n => (ArithmeticFunction.moebius n : ℂ)) s‖ ≤ 2 := by
      have hterm (n : ℕ) : ‖LSeries.term ((fun n : ℕ => χ n) *
          fun n => (ArithmeticFunction.moebius n : ℂ)) s n‖ ≤ 1 / (n : ℝ) ^ 2 := by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [LSeries.norm_term_eq, ite_eq_right hn, hs, Real.rpow_ofNat, Pi.mul_apply, norm_mul]
          gcongr
          have h1 := χ.norm_le_one n
          have h2 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          nlinarith [norm_nonneg (χ n), norm_nonneg (ArithmeticFunction.moebius n : ℂ)]
      refine (tsum_of_norm_bounded hasSum_zeta_two hterm).trans ?_
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    rw [← LFunction_eq_LSeries χ hs1] at hmul
    have := congrArg norm hmul
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (LFunction χ s)]
  unfold poleFreeLFunction
  split_ifs with hχ
  · have hs' : s ≠ 1 := by rintro rfl; simp at hs1
    rw [LFunctionTrivChar₁, Function.update_of_ne hs', norm_mul]
    have h1 : 1 ≤ ‖s - 1‖ := by
      have := Complex.re_le_norm (s - 1)
      simp only [sub_re, one_re, hs] at this
      linarith
    subst hχ
    exact hL.trans (le_mul_of_one_le_left (norm_nonneg _) h1)
  · exact hL

end TruthMines.Core.NumberTheory.Analytic
