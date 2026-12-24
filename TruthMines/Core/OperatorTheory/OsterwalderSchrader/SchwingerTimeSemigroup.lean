module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerScaleLimit
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.BoundedOrbit
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Intrinsic scalar Osterwalder--Schrader time semigroup

From scalar Schwinger data, advance actual positive-time test polynomials.
Translation covariance yields symmetry. Tempered polynomial bounds make every
damped orbit bounded, giving contractivity by the existing bounded-orbit theorem
on the semidefinite
form domain, and the same radical completion gives the self-adjoint,
positive, strongly continuous semigroup. No limiting classical probability
measure or a pre-existing physical time action is assumed.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped NNReal Topology
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- The intrinsic positive-time Hilbert construction uses translation
covariance only on the actual pairs entering its form. The fixed-order
bounds are individual tempered bounds, not a uniform all-degree estimate. -/
structure ReflectedOSTimeData {L : Type*} (F : Family L) : Prop where
  normalized : ∀ (w : Fin 0 → L) (f : Test 0), F 0 w f = f 0
  order_bound : ∀ n (w : Fin n → L), ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ f : Test n, ‖F n w f‖ ≤ C * osGrowthNorm k f
  translations : ∀ (p q : PositiveWord L) (a : Euclidean4),
    let f := reflectedTestPair timeFlip p.test q.test
    F (p.degree + q.degree) (reflectedLabels p q) f =
      F (p.degree + q.degree) (reflectedLabels p q) (translationTest _ a f)
  reflected : ReflectionPositiveSchwinger F

/-- The full-test covariance used by the continuum scaling input restricts
to the same intrinsic time construction. -/
theorem ScalarOSTimeData.reflectedTimeData {L : Type*} {F : Family L}
    (h : ScalarOSTimeData F) : ReflectedOSTimeData F where
  normalized := h.normalized
  order_bound := h.order_bound
  translations p q a := h.translations _ (reflectedLabels p q)
    (reflectedTestPair timeFlip p.test q.test) a
  reflected := h.reflected

theorem timeFlip_add_timeVector (x : Euclidean4) (t : ℝ) :
    timeFlip (x + timeVector t) = timeFlip x - timeVector t := by
  ext j
  by_cases hj : j = 0
  · subst j
    simp [timeFlip_apply, sub_eq_add_neg]
  · simp [timeFlip_apply, timeVector, EuclideanSpace.single, hj, sub_eq_add_neg]

theorem schwingerKernel_advance_symmetric_reflected {L : Type*} (F : Family L)
    (h : ReflectedOSTimeData F) (t : ℝ≥0) (p q : PositiveWord L) :
    schwingerKernel F (advanceWord t p) q = schwingerKernel F p (advanceWord t q) := by
  have hTest :
      reflectedTestPair timeFlip (translationTest p.degree (-timeVector t) p.test) q.test =
        translationTest (p.degree + q.degree) (timeVector t)
          (reflectedTestPair timeFlip p.test (translationTest q.degree (-timeVector t) q.test)) := by
    ext x
    simp only [reflectedTestPair_apply, translationTest_apply]
    simp [timeFlip_add_timeVector, sub_eq_add_neg, add_assoc]
  change F (p.degree + q.degree) (reflectedLabels p q)
        (reflectedTestPair timeFlip (translationTest p.degree (-timeVector t) p.test) q.test) =
      F (p.degree + q.degree) (reflectedLabels p q)
        (reflectedTestPair timeFlip p.test (translationTest q.degree (-timeVector t) q.test))
  rw [hTest]
  exact (h.translations p (advanceWord t q) (timeVector t)).symm

theorem timeVector_add (s t : ℝ) :
    timeVector (s + t) = timeVector s + timeVector t := by
  ext j
  by_cases hj : j = 0
  · subst j
    simp
  · simp [timeVector, EuclideanSpace.single, hj]

theorem translationTest_add {n : ℕ} (a b : Euclidean4) (f : Test n) :
    translationTest n a (translationTest n b f) = translationTest n (a + b) f := by
  ext x
  simp [translationTest_apply, add_assoc]

theorem advanceWord_add {L : Type*} (s t : ℝ≥0) (p : PositiveWord L) :
    advanceWord s (advanceWord t p) = advanceWord (s + t) p := by
  have mkEq {n : ℕ} (w : Fin n → L) (f g : Test n) (hf : PositiveOrdered f)
      (hg : PositiveOrdered g) (e : f = g) :
      PositiveWord.mk n w f hf = PositiveWord.mk n w g hg := by
    subst g
    rfl
  apply mkEq p.labels
  change translationTest p.degree (-timeVector s) (translationTest p.degree (-timeVector t) p.test) =
    translationTest p.degree (-timeVector ((s : ℝ) + (t : ℝ))) p.test
  rw [translationTest_add, timeVector_add, neg_add]

theorem schwingerPair_advance_symmetric_reflected {L : Type*} (F : Family L)
    (h : ReflectedOSTimeData F) (t : ℝ≥0) (p q : TestPolynomial L) :
    schwingerPair F (advancePolynomial t p) q = schwingerPair F p (advancePolynomial t q) := by
  have hRw (x : PositiveWord L) :
      realizePolynomial (schwingerKernel F x) (advancePolynomial t q) =
        realizePolynomial (fun y => schwingerKernel F x (advanceWord t y)) q :=
    realizePolynomial_advance (schwingerKernel F x) t q
  have hLw (x : PositiveWord L) :
      realizePolynomial (schwingerKernel F (advanceWord t x)) q =
        realizePolynomial (fun y => schwingerKernel F x (advanceWord t y)) q := by
    exact congrArg (fun K => realizePolynomial K q) (funext (schwingerKernel_advance_symmetric_reflected F h t x))
  unfold schwingerPair
  rw [advancePolynomial, realizePolynomial_map]
  simp only [realizePolynomial_single, one_smul]
  congr 1
  exact congrArg (fun k => realizePolynomial k p) (by
    funext x
    exact congrArg star ((hLw x).trans (hRw x).symm))

theorem timeVector_norm (t : ℝ) : ‖timeVector t‖ = |t| := by
  simp [timeVector, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

/-- Advance all slots on the positive side of the cut together. -/
noncomputable def shiftSecondBlock (n k : ℕ) (t : ℝ) : Fin (n + k) → Euclidean4 :=
  Fin.append (fun _ : Fin n => 0) (fun _ : Fin k => timeVector t)

/-- Shifting the second physical block is exactly advance of the second
test in the original reflected pair. -/
theorem reflectedTestPair_advance_second {n k : ℕ} (f : Test n) (g : Test k) (t : ℝ) :
    reflectedTestPair timeFlip f (translationTest k (-timeVector t) g) =
      (reflectedTestPair timeFlip f g).compSubConstCLM ℂ (shiftSecondBlock n k t) := by
  ext x
  simp [reflectedTestPair_apply, translationTest_apply, shiftSecondBlock, sub_eq_add_neg]

private theorem word_advance_polynomial_bound {L : Type*} {F : Family L}
    (h : ReflectedOSTimeData F) (t : ℝ≥0) (p q : PositiveWord L) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ n : ℕ, ‖schwingerKernel F p (advanceWord (n • t) q)‖ ≤ C * (1 + (n : ℝ)) ^ k := by
  let d := p.degree + q.degree
  let f := reflectedTestPair timeFlip p.test q.test
  obtain ⟨k, C, hC, hB⟩ := h.order_bound d (reflectedLabels p q)
  refine ⟨C * ((1 + (d : ℝ)) ^ k * (1 + (t : ℝ)) ^ k) * osGrowthNorm k f,
    k, ?_, fun n => ?_⟩
  · exact mul_nonneg (mul_nonneg hC (by positivity)) (osGrowthNorm_nonneg _ _)
  let u := timeVector ((n • t : ℝ≥0) : ℝ)
  let a : Fin d → Euclidean4 := shiftSecondBlock p.degree q.degree ((n • t : ℝ≥0) : ℝ)
  have ht : reflectedTestPair timeFlip p.test (translationTest q.degree (-u) q.test) =
      f.compSubConstCLM ℂ a :=
    reflectedTestPair_advance_second p.test q.test ((n • t : ℝ≥0) : ℝ)
  have hu : ‖u‖ = (n : ℝ) * (t : ℝ) := by
    rw [show ‖u‖ = ‖timeVector ((n • t : ℝ≥0) : ℝ)‖ from rfl, timeVector_norm,
      abs_of_nonneg (NNReal.coe_nonneg _)]
    simp [nsmul_eq_mul]
  have ha : ‖a‖ ≤ (n : ℝ) * (t : ℝ) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    apply Fin.addCases
    · intro j
      simpa only [a, shiftSecondBlock, Fin.append_left, norm_zero] using
        (show 0 ≤ (n : ℝ) * (t : ℝ) by positivity)
    · intro j
      simpa only [a, shiftSecondBlock, Fin.append_right, u, hu] using (show (n : ℝ) * (t : ℝ) ≤ _ from le_rfl)
  have hpow : (1 + ‖a‖) ^ k ≤ ((1 + (t : ℝ)) * (1 + (n : ℝ))) ^ k := by
    apply pow_le_pow_left₀ (by positivity) _ _
    nlinarith [ha, NNReal.coe_nonneg t, (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  calc
    _ = ‖F d (reflectedLabels p q) (f.compSubConstCLM ℂ a)‖ := by
      change ‖F d (reflectedLabels p q)
        (reflectedTestPair timeFlip p.test (translationTest q.degree (-u) q.test))‖ = _
      exact congrArg (fun g : Test d => ‖F d (reflectedLabels p q) g‖) ht
    _ ≤ C * osGrowthNorm k (f.compSubConstCLM ℂ a) := hB _
    _ ≤ C * (((1 + (d : ℝ)) ^ k * (1 + ‖a‖) ^ k) * osGrowthNorm k f) :=
      mul_le_mul_of_nonneg_left (osGrowthNorm_translate_le k f a) hC
    _ ≤ C * (((1 + (d : ℝ)) ^ k * ((1 + (t : ℝ)) * (1 + (n : ℝ))) ^ k) * osGrowthNorm k f) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) (osGrowthNorm_nonneg _ _)) hC
    _ = _ := by rw [mul_pow]; ring

private theorem damped_word_tendsto {L : Type*} {F : Family L}
    (h : ReflectedOSTimeData F) (t : ℝ≥0) (p q : PositiveWord L)
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    Tendsto (fun n : ℕ => (↑(r ^ n) : ℂ) * schwingerKernel F p (advanceWord (n • t) q))
      atTop (𝓝 0) := by
  obtain ⟨C, k, hC, hbound⟩ := word_advance_polynomial_bound h t p q
  have hlim : Tendsto (fun n : ℕ => (C * 2 ^ k) * ((n : ℝ) ^ k * r ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_const_mul_const_pow_of_lt_one k hr hr₁).const_mul (C * 2 ^ k)
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim ε hε] with n hn hl
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [dist_eq_norm, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr _)]
  rw [Real.dist_eq, sub_zero] at hl
  calc
    _ ≤ r ^ n * (C * (1 + (n : ℝ)) ^ k) := mul_le_mul_of_nonneg_left (hbound n) (pow_nonneg hr _)
    _ ≤ r ^ n * (C * (2 * (n : ℝ)) ^ k) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) hC) (pow_nonneg hr _)
    _ = (C * 2 ^ k) * ((n : ℝ) ^ k * r ^ n) := by rw [mul_pow]; ring
    _ < ε := (le_abs_self _).trans_lt hl

theorem schwingerPair_advance_sum {L : Type*} (F : Family L)
    (t : ℝ≥0) (p q : TestPolynomial L) :
    schwingerPair F p (advancePolynomial t q) =
      p.sum (fun x a => q.sum (fun y b => star a * b * schwingerKernel F x (advanceWord t y))) := by
  have h (x : PositiveWord L) :
      realizePolynomial (schwingerKernel F x) (advancePolynomial t q) =
        realizePolynomial (fun y => schwingerKernel F x (advanceWord t y)) q :=
    realizePolynomial_advance (schwingerKernel F x) t q
  classical
  unfold schwingerPair
  simp_rw [h]
  simp only [realizePolynomial, Finsupp.linearCombination_apply,
    Finsupp.sum, smul_eq_mul, star_sum, star_mul, star_star, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  ring

private theorem damped_polynomial_pair_tendsto {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (t : ℝ≥0) (p q : TestPolynomial L) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    Tendsto (fun n : ℕ => (↑(r ^ n) : ℂ) * schwingerPair F p (advancePolynomial (n • t) q))
      atTop (𝓝 0) := by
  have hc : Tendsto (fun n : ℕ =>
      ∑ x ∈ p.support, ∑ y ∈ q.support,
        star (p x) * q y * ((↑(r ^ n) : ℂ) * schwingerKernel F x (advanceWord (n • t) y)))
      atTop (𝓝 (∑ x ∈ p.support, ∑ _y ∈ q.support, (0 : ℂ))) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => by
      simpa only [mul_zero] using
        (damped_word_tendsto h t x y hr hr₁).const_mul (star (p x) * q y)
  rw [Finset.sum_const_zero, Finset.sum_const_zero] at hc
  apply hc.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [schwingerPair_advance_sum, Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem timeVector_zero : timeVector 0 = 0 := by
  ext j
  simp [timeVector, EuclideanSpace.single]

theorem advanceWord_zero {L : Type*} (p : PositiveWord L) :
    advanceWord 0 p = p := by
  have mkEq {n : ℕ} (w : Fin n → L) (f g : Test n) (hf : PositiveOrdered f)
      (hg : PositiveOrdered g) (e : f = g) :
      PositiveWord.mk n w f hf = PositiveWord.mk n w g hg := by
    subst g
    rfl
  apply mkEq p.labels
  change translationTest p.degree (-timeVector 0) p.test = p.test
  ext x
  simp [timeVector_zero]

theorem advancePolynomial_zero {L : Type*} (p : TestPolynomial L) :
    advancePolynomial 0 p = p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single x a => simp [advancePolynomial, realizePolynomial_single, advanceWord_zero]

theorem advancePolynomial_add {L : Type*} (s t : ℝ≥0) (p : TestPolynomial L) :
    advancePolynomial s (advancePolynomial t p) = advancePolynomial (s + t) p := by
  change realizePolynomial _ (realizePolynomial _ _) = _
  rw [realizePolynomial_map]
  simp [advancePolynomial, realizePolynomial_single, advanceWord_add]

theorem iterate_advancePolynomial {L : Type*} (t : ℝ≥0) (p : TestPolynomial L) (n : ℕ) :
    (advancePolynomial t)^[n] p = advancePolynomial (n • t) p := by
  induction n with
  | zero => simpa using (advancePolynomial_zero p).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, advancePolynomial_add, succ_nsmul']

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

noncomputable def intrinsicShift_reflected {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (t : ℝ≥0) : FormDomain (schwingerForm F h.reflected) →ₗ[ℂ] FormDomain (schwingerForm F h.reflected) :=
  advancePolynomial t

theorem intrinsicShift_contracts_reflected {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (t : ℝ≥0) (x : FormDomain (schwingerForm F h.reflected)) :
    ‖intrinsicShift_reflected h t x‖ ≤ ‖x‖ := by
  let T := intrinsicShift_reflected h t
  let p : TestPolynomial L := x
  have hSym : T.IsSymmetric := fun u v => schwingerPair_advance_symmetric_reflected F h t u v
  change ‖T x‖ ≤ ‖x‖
  apply le_of_not_gt
  intro hx
  have hTx : 0 < ‖T x‖ := (norm_nonneg x).trans_lt hx
  let r : ℝ := (1 + ‖x‖ / ‖T x‖) / 2
  have rr : r * ‖T x‖ = (‖T x‖ + ‖x‖) / 2 := by
    dsimp [r]
    field_simp
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := by
    have hd : ‖x‖ / ‖T x‖ < 1 := (div_lt_one hTx).2 hx
    dsimp [r]
    linarith
  let R := (r : ℂ) • T
  have hR : R.IsSymmetric := by
    intro u v
    change inner ℂ ((r : ℂ) • T u) v = inner ℂ u ((r : ℂ) • T v)
    rw [inner_smul_left, inner_smul_right, hSym u v]
    simp
  have hIter (n : ℕ) : R^[n] x = (r : ℂ) ^ n • T^[n] x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', pow_succ']
      change (r : ℂ) • T ((r : ℂ) ^ n • T^[n] x) = _
      rw [map_smul, mul_smul]
  let b (n : ℕ) := ‖(↑((r ^ 2) ^ n) : ℂ) *
    schwingerPair F p (advancePolynomial (n • (t + t)) p)‖
  have hbn : Tendsto b atTop (𝓝 0) := by
    have hc := (damped_polynomial_pair_tendsto h (t+t) p p (sq_nonneg r)
      ((sq_lt_one_iff_abs_lt_one r).2 (by simpa [abs_of_nonneg hr] using hr₁))).norm
    simpa only [b, norm_zero] using hc
  have hEv : ∀ᶠ n : ℕ in atTop, b n < 1 := hbn.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hEv
  let C := 1 + ∑ n ∈ Finset.range M, b n
  have hbC (n : ℕ) : b n ≤ C := by
    by_cases hn : n < M
    · have hn' : b n ≤ ∑ j ∈ Finset.range M, b j :=
        Finset.single_le_sum (fun j _ => (show 0 ≤ b j from norm_nonneg _)) (Finset.mem_range.mpr hn)
      exact hn'.trans (le_add_of_nonneg_left zero_le_one)
    · exact (hM n (le_of_not_gt hn)).le.trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => norm_nonneg _))
  have hB : ∃ B : ℝ, ∀ n : ℕ, ‖R^[n] x‖ ≤ B := by
    refine ⟨Real.sqrt C, fun n => ?_⟩
    have hsq : ‖T^[n] x‖ ^ 2 = (schwingerPair F p (advancePolynomial (n • (t + t)) p)).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      change (schwingerPair F ((advancePolynomial t)^[n] p)
        ((advancePolynomial t)^[n] p)).re = _
      rw [iterate_advancePolynomial, schwingerPair_advance_symmetric_reflected F h,
        advancePolynomial_add, ← nsmul_add]
    have hsq' : ‖R^[n] x‖ ^ 2 ≤ b n := by
      rw [hIter, norm_smul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
        ← pow_mul, Nat.mul_comm n 2, pow_mul, hsq]
      simpa only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (sq_nonneg r) _)] using
        mul_le_mul_of_nonneg_left (Complex.re_le_norm
          (schwingerPair F p (advancePolynomial (n • (t+t)) p))) (pow_nonneg (sq_nonneg r) n)
    calc
      _ = Real.sqrt (‖R^[n] x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (hsq'.trans (hbC n))
  have hbound := norm_apply_le_of_symmetric_bounded_orbit R hR x hB
  have hbound' : r * ‖T x‖ ≤ ‖x‖ := by
    simpa only [R, LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
      using hbound
  linarith [rr]


open UniformSpace

noncomputable def intrinsicRestriction_reflected {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (t : ℝ≥0) : FormDomain (schwingerForm F h.reflected) →L[ℂ] FormDomain (schwingerForm F h.reflected) :=
  (intrinsicShift_reflected h t).mkContinuous 1 fun x => by
    rw [one_mul]
    exact intrinsicShift_contracts_reflected h t x

noncomputable def intrinsicT_reflected {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (t : ℝ≥0) : FormDomain.PhysicalHilbert (schwingerForm F h.reflected) →L[ℂ]
      FormDomain.PhysicalHilbert (schwingerForm F h.reflected) :=
  (intrinsicRestriction_reflected h t).completion

theorem intrinsicT_q_reflected {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (t : ℝ≥0) (p : TestPolynomial L) :
    intrinsicT_reflected h t (FormDomain.quantize (schwingerForm F h.reflected) p) =
      FormDomain.quantize (schwingerForm F h.reflected) (advancePolynomial t p) :=
  ContinuousLinearMap.completion_apply_coe (intrinsicRestriction_reflected h t)
    (show FormDomain (schwingerForm F h.reflected) from p)

theorem intrinsicT_zero_reflected {L : Type*} {F : Family L} (h : ReflectedOSTimeData F) :
    intrinsicT_reflected h 0 = 1 := by
  ext v
  induction v using Completion.induction_on with
  | hp => exact isClosed_eq (intrinsicT_reflected h 0).continuous continuous_id
  | ih x =>
    let p : TestPolynomial L := x
    change intrinsicT_reflected h 0 (FormDomain.quantize (schwingerForm F h.reflected) p) = _
    rw [intrinsicT_q_reflected, advancePolynomial_zero]
    rfl

theorem intrinsicT_add_reflected {L : Type*} {F : Family L} (h : ReflectedOSTimeData F) (s t : ℝ≥0) :
    intrinsicT_reflected h (s + t) = intrinsicT_reflected h s * intrinsicT_reflected h t := by
  ext v
  induction v using Completion.induction_on with
  | hp =>
    exact isClosed_eq (intrinsicT_reflected h (s+t)).continuous ((intrinsicT_reflected h s) * (intrinsicT_reflected h t)).continuous
  | ih x =>
    let p : TestPolynomial L := x
    change intrinsicT_reflected h (s + t) (FormDomain.quantize (schwingerForm F h.reflected) p) =
      intrinsicT_reflected h s (intrinsicT_reflected h t (FormDomain.quantize (schwingerForm F h.reflected) p))
    simp only [intrinsicT_q_reflected, advancePolynomial_add]

theorem intrinsicT_isSelfAdjoint_reflected {L : Type*} {F : Family L}
    (h : ReflectedOSTimeData F) (t : ℝ≥0) : IsSelfAdjoint (intrinsicT_reflected h t) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro v w
  induction v, w using Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih v w =>
    let p : TestPolynomial L := v
    let q : TestPolynomial L := w
    change inner ℂ (intrinsicT_reflected h t (FormDomain.quantize (schwingerForm F h.reflected) p))
        (FormDomain.quantize (schwingerForm F h.reflected) q) =
      inner ℂ (FormDomain.quantize (schwingerForm F h.reflected) p)
        (intrinsicT_reflected h t (FormDomain.quantize (schwingerForm F h.reflected) q))
    simp only [intrinsicT_q_reflected, FormDomain.inner_quantize]
    exact schwingerPair_advance_symmetric_reflected F h t p q

theorem intrinsicT_norm_reflected {L : Type*} {F : Family L}
    (h : ReflectedOSTimeData F) (t : ℝ≥0) : ‖intrinsicT_reflected h t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound (intrinsicT_reflected h t) zero_le_one
  intro x
  rw [one_mul]
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (intrinsicT_reflected h t).continuous.norm continuous_norm
  | ih x =>
    change ‖intrinsicT_reflected h t (x : Completion (FormDomain (schwingerForm F h.reflected)))‖ ≤ _
    unfold intrinsicT_reflected
    rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
    exact intrinsicShift_contracts_reflected h t x

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

open Filter ContinuousLinearMap TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped NNReal Topology SchwartzMap

theorem intrinsicT_isPositive_reflected {L : Type*} {F : Family L}
    (h : ReflectedOSTimeData F) (t : ℝ≥0) : (intrinsicT_reflected h t).IsPositive := by
  let s : ℝ≥0 := t / 2
  have hs : s + s = t := add_halves _
  refine ⟨(intrinsicT_isSelfAdjoint_reflected h t).isSymmetric, fun x => ?_⟩
  have he := congrArg (fun A => A x) (intrinsicT_add_reflected h s s)
  rw [hs] at he
  change intrinsicT_reflected h t x = intrinsicT_reflected h s (intrinsicT_reflected h s x) at he
  have he' : inner ℂ (intrinsicT_reflected h s (intrinsicT_reflected h s x)) x =
      inner ℂ (intrinsicT_reflected h s x) (intrinsicT_reflected h s x) :=
    (intrinsicT_isSelfAdjoint_reflected h s).isSymmetric (intrinsicT_reflected h s x) x
  change 0 ≤ (inner ℂ (intrinsicT_reflected h t x) x).re
  rw [he, he']
  exact inner_self_nonneg (𝕜 := ℂ) (x := intrinsicT_reflected h s x)

private theorem timeVector_eq_smul (t : ℝ) : timeVector t = t • timeVector 1 := by
  ext j
  by_cases hj : j = 0
  · subst j
    simp
  · simp [timeVector, EuclideanSpace.single, hj]

private theorem continuous_timeVector : Continuous timeVector := by
  rw [show timeVector = (fun t : ℝ => t • timeVector 1) from funext timeVector_eq_smul]
  exact continuous_id.smul continuous_const

private theorem continuous_shiftSecondBlock (n k : ℕ) : Continuous (shiftSecondBlock n k) := by
  apply continuous_pi
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa only [shiftSecondBlock, Fin.append_left] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : Euclidean4)))
  · intro i
    simpa only [shiftSecondBlock, Fin.append_right] using continuous_timeVector

theorem schwingerKernel_continuous_advance {L : Type*} (F : Family L) (p q : PositiveWord L) :
    Continuous (fun t : ℝ≥0 => schwingerKernel F p (advanceWord t q)) := by
  let Λ : Test (p.degree + q.degree) →L[ℂ] ℂ :=
    F (p.degree + q.degree) (reflectedLabels p q)
  have hT : Continuous (fun t : ℝ≥0 =>
      (reflectedTestPair timeFlip p.test q.test).compSubConstCLM ℂ
        (shiftSecondBlock p.degree q.degree t)) :=
    (translation_parameter_continuous _).comp
      ((continuous_shiftSecondBlock _ _).comp NNReal.continuous_coe)
  have h := Λ.continuous.comp hT
  change Continuous (fun t : ℝ≥0 => Λ ((reflectedTestPair timeFlip p.test q.test).compSubConstCLM ℂ
    (shiftSecondBlock p.degree q.degree t))) at h
  simp only [← reflectedTestPair_advance_second] at h
  change Continuous (fun t : ℝ≥0 => Λ (reflectedTestPair timeFlip p.test
    (translationTest q.degree (-timeVector t) q.test)))
  exact h

theorem schwingerPair_continuous_advance {L : Type*} (F : Family L) (p q : TestPolynomial L) :
    Continuous (fun t : ℝ≥0 => schwingerPair F p (advancePolynomial t q)) := by
  simp only [schwingerPair_advance_sum, Finsupp.sum]
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    continuous_const.mul (schwingerKernel_continuous_advance F x y)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

open Filter TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped NNReal Topology

theorem intrinsicT_cross_q_reflected {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (s t : ℝ≥0) (p : TestPolynomial L) :
    let Q := FormDomain.quantize (schwingerForm F h.reflected) p
    inner ℂ (intrinsicT_reflected h s Q) (intrinsicT_reflected h t Q) =
      schwingerPair F p (advancePolynomial (s + t) p) := by
  let Q := FormDomain.quantize (schwingerForm F h.reflected) p
  change inner ℂ (intrinsicT_reflected h s Q) (intrinsicT_reflected h t Q) = _
  have hS : inner ℂ (intrinsicT_reflected h s Q) (intrinsicT_reflected h t Q) =
      inner ℂ Q (intrinsicT_reflected h s (intrinsicT_reflected h t Q)) :=
    (intrinsicT_isSelfAdjoint_reflected h s).isSymmetric Q (intrinsicT_reflected h t Q)
  rw [hS]
  have he : intrinsicT_reflected h s (intrinsicT_reflected h t Q) = intrinsicT_reflected h (s + t) Q :=
    (congrArg (fun A => A Q) (intrinsicT_add_reflected h s t)).symm
  rw [he]
  dsimp only [Q]
  rw [intrinsicT_q_reflected, FormDomain.inner_quantize]
  rfl

theorem intrinsicT_dist_sq_q_reflected {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (s t : ℝ≥0) (p : TestPolynomial L) :
    let Q := FormDomain.quantize (schwingerForm F h.reflected) p
    let v (r : ℝ≥0) := schwingerPair F p (advancePolynomial r p)
    ‖intrinsicT_reflected h s Q - intrinsicT_reflected h t Q‖ ^ 2 =
      ((v (s + s) - v (s + t)) - (v (t + s) - v (t + t))).re := by
  dsimp only
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp only [inner_sub_left, inner_sub_right, intrinsicT_cross_q_reflected]
  change (schwingerPair F p (advancePolynomial (s+s) p) -
      schwingerPair F p (advancePolynomial (t+s) p) -
      (schwingerPair F p (advancePolynomial (s+t) p) - schwingerPair F p (advancePolynomial (t+t) p))).re = _
  congr 1
  ring

theorem intrinsicT_q_continuous_reflected {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (p : TestPolynomial L) :
    Continuous (fun t : ℝ≥0 => intrinsicT_reflected h t (FormDomain.quantize (schwingerForm F h.reflected) p)) := by
  let Q := FormDomain.quantize (schwingerForm F h.reflected) p
  let v (r : ℝ≥0) := schwingerPair F p (advancePolynomial r p)
  have hv : Continuous v := schwingerPair_continuous_advance F p p
  apply continuous_iff_continuousAt.mpr
  intro s
  let R (t : ℝ≥0) := ((v (t + t) - v (t+s)) - (v (s+t) - v (s+s))).re
  have hR : Continuous R := Complex.continuous_re.comp
    (((hv.comp (continuous_id.add continuous_id)).sub (hv.comp (continuous_id.add continuous_const))).sub
      ((hv.comp (continuous_const.add continuous_id)).sub continuous_const))
  have hEq : (fun t : ℝ≥0 => dist (intrinsicT_reflected h t Q) (intrinsicT_reflected h s Q)) =
      (fun t : ℝ≥0 => Real.sqrt (R t)) := by
    funext t
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (intrinsicT_reflected h t Q - intrinsicT_reflected h s Q))]
    exact congrArg Real.sqrt (intrinsicT_dist_sq_q_reflected h t s p)
  have hD : Continuous (fun t : ℝ≥0 => dist (intrinsicT_reflected h t Q) (intrinsicT_reflected h s Q)) := by
    rw [hEq]
    exact Real.continuous_sqrt.comp hR
  have hd := hD.tendsto s
  change Tendsto (fun t : ℝ≥0 => dist (intrinsicT_reflected h t Q) (intrinsicT_reflected h s Q))
    (𝓝 s) (𝓝 (dist (intrinsicT_reflected h s Q) (intrinsicT_reflected h s Q))) at hd
  rw [dist_self] at hd
  change Tendsto (fun t : ℝ≥0 => intrinsicT_reflected h t Q) (𝓝 s) (𝓝 (intrinsicT_reflected h s Q))
  rw [Metric.tendsto_nhds] at hd ⊢
  intro ε hε
  filter_upwards [hd ε hε] with t ht
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using ht

private theorem intrinsicT_dist_le {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (t : ℝ≥0) (x y : FormDomain.PhysicalHilbert (schwingerForm F h.reflected)) :
    dist (intrinsicT_reflected h t x) (intrinsicT_reflected h t y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact ((intrinsicT_reflected h t).le_opNorm (x-y)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (intrinsicT_norm_reflected h t))

theorem intrinsicT_continuous_reflected {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (x : FormDomain.PhysicalHilbert (schwingerForm F h.reflected)) :
    Continuous (fun t : ℝ≥0 => intrinsicT_reflected h t x) := by
  apply Metric.continuous_iff.mpr
  intro t ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨v, hv⟩ := (FormDomain.denseRange_quantize (schwingerForm F h.reflected)).exists_dist_lt x hε'
  let Q := FormDomain.quantize (schwingerForm F h.reflected) v
  have hv' : dist x Q < ε / 3 := hv
  obtain ⟨δ, hδ, hc⟩ := Metric.continuous_iff.mp (intrinsicT_q_continuous_reflected h v) t _ hε'
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have h1 := intrinsicT_dist_le h s x Q
  have h2 := intrinsicT_dist_le h t Q x
  have h3 := hc s hs
  change dist (intrinsicT_reflected h s Q) (intrinsicT_reflected h t Q) < ε / 3 at h3
  have h4 := dist_triangle (intrinsicT_reflected h s x) (intrinsicT_reflected h s Q) (intrinsicT_reflected h t x)
  have h5 := dist_triangle (intrinsicT_reflected h s Q) (intrinsicT_reflected h t Q) (intrinsicT_reflected h t x)
  rw [dist_comm Q x] at h2
  linarith

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped NNReal

/-- The physical class of the degree-zero unit test. -/
noncomputable def intrinsicVacuum_reflected {L : Type*} {F : Family L} (h : ReflectedOSTimeData F) :
    FormDomain.PhysicalHilbert (schwingerForm F h.reflected) :=
  FormDomain.quantize (schwingerForm F h.reflected) (Finsupp.single (vacuumWord L) 1)

theorem intrinsicT_vacuum_reflected {L : Type*} {F : Family L} (h : ReflectedOSTimeData F)
    (t : ℝ≥0) : intrinsicT_reflected h t (intrinsicVacuum_reflected h) = intrinsicVacuum_reflected h := by
  simp only [intrinsicVacuum_reflected, intrinsicT_q_reflected, advancePolynomial, realizePolynomial_single,
    one_smul, advanceWord_vacuum]

theorem intrinsicVacuum_norm_reflected {L : Type*} {F : Family L} (h : ReflectedOSTimeData F) :
    ‖intrinsicVacuum_reflected h‖ = 1 := by
  have hi : inner ℂ (intrinsicVacuum_reflected h) (intrinsicVacuum_reflected h) = 1 := by
    rw [intrinsicVacuum_reflected, FormDomain.inner_quantize]
    change schwingerPair F (Finsupp.single (vacuumWord L) 1) (Finsupp.single (vacuumWord L) 1) = 1
    simp only [schwingerPair, realizePolynomial_single, one_smul, star_star,
      vacuumKernel_of_normalization F h.normalized]
  have hn := inner_self_eq_norm_sq (𝕜 := ℂ) (intrinsicVacuum_reflected h)
  change (inner ℂ (intrinsicVacuum_reflected h) (intrinsicVacuum_reflected h)).re = ‖intrinsicVacuum_reflected h‖ ^ 2 at hn
  rw [hi, Complex.one_re] at hn
  nlinarith [norm_nonneg (intrinsicVacuum_reflected h)]

/-- OS I, §4.1: the normalized intrinsic Schwinger completion carries
a strongly continuous semigroup of positive self-adjoint contractions.
Spatial E4 is not needed in this theorem. -/
theorem intrinsic_time_semigroup_quantization_reflected {L : Type*} {F : Family L} (h : ReflectedOSTimeData F) :
    intrinsicT_reflected h 0 = 1 ∧
    (∀ s t, intrinsicT_reflected h (s+t) = intrinsicT_reflected h s * intrinsicT_reflected h t) ∧
    (∀ t, (intrinsicT_reflected h t).IsPositive ∧ IsSelfAdjoint (intrinsicT_reflected h t) ∧ ‖intrinsicT_reflected h t‖ ≤ 1) ∧
    (∀ x, Continuous (fun t : ℝ≥0 => intrinsicT_reflected h t x)) ∧
    ‖intrinsicVacuum_reflected h‖ = 1 ∧
    (∀ t, intrinsicT_reflected h t (intrinsicVacuum_reflected h) = intrinsicVacuum_reflected h) :=
  ⟨intrinsicT_zero_reflected h, intrinsicT_add_reflected h,
    fun t => ⟨intrinsicT_isPositive_reflected h t, intrinsicT_isSelfAdjoint_reflected h t, intrinsicT_norm_reflected h t⟩,
    intrinsicT_continuous_reflected h, intrinsicVacuum_norm_reflected h, intrinsicT_vacuum_reflected h⟩


/-! The original full-test API is the same construction restricted to the original input. -/

theorem schwingerKernel_advance_symmetric {L : Type*} (F : Family L)
    (h : ScalarOSTimeData F) (t : ℝ≥0) (p q : PositiveWord L) :
    schwingerKernel F (advanceWord t p) q = schwingerKernel F p (advanceWord t q) :=
  schwingerKernel_advance_symmetric_reflected F h.reflectedTimeData t p q

theorem schwingerPair_advance_symmetric {L : Type*} (F : Family L)
    (h : ScalarOSTimeData F) (t : ℝ≥0) (p q : TestPolynomial L) :
    schwingerPair F (advancePolynomial t p) q = schwingerPair F p (advancePolynomial t q) :=
  schwingerPair_advance_symmetric_reflected F h.reflectedTimeData t p q

noncomputable def intrinsicShift {L : Type*} {F : Family L} (h : ScalarOSTimeData F)
    (t : ℝ≥0) : FormDomain (schwingerForm F h.reflected) →ₗ[ℂ] FormDomain (schwingerForm F h.reflected) :=
  intrinsicShift_reflected h.reflectedTimeData t

theorem intrinsicShift_contracts {L : Type*} {F : Family L} (h : ScalarOSTimeData F)
    (t : ℝ≥0) (x : FormDomain (schwingerForm F h.reflected)) :
    ‖intrinsicShift h t x‖ ≤ ‖x‖ :=
  intrinsicShift_contracts_reflected h.reflectedTimeData t x

noncomputable def intrinsicRestriction {L : Type*} {F : Family L} (h : ScalarOSTimeData F)
    (t : ℝ≥0) : FormDomain (schwingerForm F h.reflected) →L[ℂ] FormDomain (schwingerForm F h.reflected) :=
  intrinsicRestriction_reflected h.reflectedTimeData t

noncomputable def intrinsicT {L : Type*} {F : Family L} (h : ScalarOSTimeData F)
    (t : ℝ≥0) : FormDomain.PhysicalHilbert (schwingerForm F h.reflected) →L[ℂ]
      FormDomain.PhysicalHilbert (schwingerForm F h.reflected) :=
  intrinsicT_reflected h.reflectedTimeData t

theorem intrinsicT_q {L : Type*} {F : Family L} (h : ScalarOSTimeData F)
    (t : ℝ≥0) (p : TestPolynomial L) :
    intrinsicT h t (FormDomain.quantize (schwingerForm F h.reflected) p) =
      FormDomain.quantize (schwingerForm F h.reflected) (advancePolynomial t p) :=
  intrinsicT_q_reflected h.reflectedTimeData t p

theorem intrinsicT_zero {L : Type*} {F : Family L} (h : ScalarOSTimeData F) :
    intrinsicT h 0 = 1 :=
  intrinsicT_zero_reflected h.reflectedTimeData

theorem intrinsicT_add {L : Type*} {F : Family L} (h : ScalarOSTimeData F) (s t : ℝ≥0) :
    intrinsicT h (s + t) = intrinsicT h s * intrinsicT h t :=
  intrinsicT_add_reflected h.reflectedTimeData s t

theorem intrinsicT_isSelfAdjoint {L : Type*} {F : Family L}
    (h : ScalarOSTimeData F) (t : ℝ≥0) : IsSelfAdjoint (intrinsicT h t) :=
  intrinsicT_isSelfAdjoint_reflected h.reflectedTimeData t

theorem intrinsicT_norm {L : Type*} {F : Family L}
    (h : ScalarOSTimeData F) (t : ℝ≥0) : ‖intrinsicT h t‖ ≤ 1 :=
  intrinsicT_norm_reflected h.reflectedTimeData t

theorem intrinsicT_isPositive {L : Type*} {F : Family L}
    (h : ScalarOSTimeData F) (t : ℝ≥0) : (intrinsicT h t).IsPositive :=
  intrinsicT_isPositive_reflected h.reflectedTimeData t

theorem intrinsicT_cross_q {L : Type*} {F : Family L} (h : ScalarOSTimeData F)
    (s t : ℝ≥0) (p : TestPolynomial L) :
    let Q := FormDomain.quantize (schwingerForm F h.reflected) p
    inner ℂ (intrinsicT h s Q) (intrinsicT h t Q) =
      schwingerPair F p (advancePolynomial (s + t) p) :=
  intrinsicT_cross_q_reflected h.reflectedTimeData s t p

theorem intrinsicT_dist_sq_q {L : Type*} {F : Family L} (h : ScalarOSTimeData F)
    (s t : ℝ≥0) (p : TestPolynomial L) :
    let Q := FormDomain.quantize (schwingerForm F h.reflected) p
    let v (r : ℝ≥0) := schwingerPair F p (advancePolynomial r p)
    ‖intrinsicT h s Q - intrinsicT h t Q‖ ^ 2 =
      ((v (s + s) - v (s + t)) - (v (t + s) - v (t + t))).re :=
  intrinsicT_dist_sq_q_reflected h.reflectedTimeData s t p

theorem intrinsicT_q_continuous {L : Type*} {F : Family L} (h : ScalarOSTimeData F)
    (p : TestPolynomial L) :
    Continuous (fun t : ℝ≥0 => intrinsicT h t (FormDomain.quantize (schwingerForm F h.reflected) p)) :=
  intrinsicT_q_continuous_reflected h.reflectedTimeData p

theorem intrinsicT_continuous {L : Type*} {F : Family L} (h : ScalarOSTimeData F)
    (x : FormDomain.PhysicalHilbert (schwingerForm F h.reflected)) :
    Continuous (fun t : ℝ≥0 => intrinsicT h t x) :=
  intrinsicT_continuous_reflected h.reflectedTimeData x

/-- Preserve the original definitional quantization of the vacuum (also
used by downstream explicit unfolding). -/
noncomputable def intrinsicVacuum {L : Type*} {F : Family L} (h : ScalarOSTimeData F) :
    FormDomain.PhysicalHilbert (schwingerForm F h.reflected) :=
  FormDomain.quantize (schwingerForm F h.reflected) (Finsupp.single (vacuumWord L) 1)

theorem intrinsicT_vacuum {L : Type*} {F : Family L} (h : ScalarOSTimeData F)
    (t : ℝ≥0) : intrinsicT h t (intrinsicVacuum h) = intrinsicVacuum h :=
  intrinsicT_vacuum_reflected h.reflectedTimeData t

theorem intrinsicVacuum_norm {L : Type*} {F : Family L} (h : ScalarOSTimeData F) :
    ‖intrinsicVacuum h‖ = 1 :=
  intrinsicVacuum_norm_reflected h.reflectedTimeData

theorem intrinsic_time_semigroup_quantization {L : Type*} {F : Family L} (h : ScalarOSTimeData F) :
    intrinsicT h 0 = 1 ∧
    (∀ s t, intrinsicT h (s+t) = intrinsicT h s * intrinsicT h t) ∧
    (∀ t, (intrinsicT h t).IsPositive ∧ IsSelfAdjoint (intrinsicT h t) ∧ ‖intrinsicT h t‖ ≤ 1) ∧
    (∀ x, Continuous (fun t : ℝ≥0 => intrinsicT h t x)) ∧
    ‖intrinsicVacuum h‖ = 1 ∧
    (∀ t, intrinsicT h t (intrinsicVacuum h) = intrinsicVacuum h) :=
  intrinsic_time_semigroup_quantization_reflected h.reflectedTimeData

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
