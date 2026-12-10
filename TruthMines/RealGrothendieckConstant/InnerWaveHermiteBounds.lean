import TruthMines.RealGrothendieckConstant.OuterHermiteProfileBounds

/-!
# Inner-Wave Exponential Polynomial Enclosures, Unnormalized Head Transfer, and 4D Box Assembly

This module establishes the analytical soundness bridge for the `16π`-periodic inner auxiliary
wave `innerPeriodicWave` and combines the outer and inner Hermite–Fourier approximations on the
4D Cartesian box `S_box = range 2944 ×ˢ (range 2944)⁴`:

1. **Unnormalized `(π / 2) ε (2 + ε)` `ℓ²`-to-`ℓ¹` Head Error Transfer**
   (`sum_range_succ_abs_multiGaussianPolyCoeff_sub_le_odd_unnormalized`):
   Removes the `∑ Aapprox² ≤ 1` hypothesis from `sum_range_succ_abs_multiGaussianPolyCoeff_sub_le_odd`
   using only Parseval `∑ A² ≤ 1` and `|A + Ã| ≤ 2 |A| + |A - Ã|`.
2. **Real-Coefficient `16π`-Periodic Exponential Polynomial Ring**
   (`evalExp16Pi`, `norm_cexp_sub_taylor_nine_le`, `norm_unit_mul_sub_approx_le`,
   `hermiteComplexCoeff_evalExp16Pi`):
   Provides uniform `L^∞(ℝ)` norm bounds, degree-`8` complex exponential Taylor bounds,
   amplification-free unit-circle power-step bounds, and exact 1D Gaussian-Hermite projections.
3. **Super-Exponential `hermiteGaussMode` Tail Bound & Multiplicative Recurrence**
   (`hermiteGaussMode_neg`, `hermiteGaussMode_succ`, `abs_hermiteGaussMode_le_of_ge_64`):
   Proves `|hermiteGaussMode α k| ≤ 10⁻³⁵` uniformly for `|α| ≥ 64` and `k ≤ 2943`.
4. **4D Plane-Wave Real/Imaginary Integrals & Combined Outer/Inner Box Error Theorem**
   (`integral_auxHermiteProd_mul_cos_inner`, `integral_auxHermiteProd_mul_sin_inner`,
   `sum_sq_finset_tri_three`):
   Reduces `∑_{jb ∈ S_box} (hermiteSignCoeff doublyPeriodicShift jb - Aapprox jb)²` to the sum of
   the outer uniform Fourier error, the outer matrix factorization residual, and the 4D-propagated
   inner 1D Hermite errors.
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

noncomputable section

open scoped Real BigOperators
open MeasureTheory ProbabilityTheory

/-! ## 1. Unnormalized `(π / 2) ε (2 + ε)` `ℓ²`-to-`ℓ¹` Head Perturbation Bound -/

lemma finset_weighted_sq_sub_le_unnormalized {ι : Type*} (S : Finset ι)
    (A Aapprox w : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hA : (∑ i ∈ S, (A i) ^ 2) ≤ 1)
    (hdiff : (∑ i ∈ S, (A i - Aapprox i) ^ 2) ≤ ε ^ 2)
    (_hw_nn : ∀ i ∈ S, 0 ≤ w i) (hw_le : ∀ i ∈ S, w i ≤ 1) :
    (π / 2) * (∑ i ∈ S, |(A i) ^ 2 - (Aapprox i) ^ 2| * w i) ≤
      (π / 2) * ε * (2 + ε) := by
  have hpi2_nn : (0 : ℝ) ≤ π / 2 := div_nonneg Real.pi_pos.le (by norm_num)
  have hpt : ∀ i ∈ S,
      |(A i) ^ 2 - (Aapprox i) ^ 2| * w i ≤
        2 * (|A i - Aapprox i| * |A i|) + (A i - Aapprox i) ^ 2 := by
    intro i hi
    have hw1 : |(A i) ^ 2 - (Aapprox i) ^ 2| * w i ≤ |(A i) ^ 2 - (Aapprox i) ^ 2| :=
      mul_le_of_le_one_right (abs_nonneg _) (hw_le i hi)
    have hfac : (A i) ^ 2 - (Aapprox i) ^ 2 = (A i - Aapprox i) * (A i + Aapprox i) := by ring
    have htri : |A i + Aapprox i| ≤ 2 * |A i| + |A i - Aapprox i| := by
      have heq : A i + Aapprox i = 2 * A i - (A i - Aapprox i) := by ring
      rw [heq]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine hw1.trans ?_
    rw [hfac, abs_mul]
    calc |A i - Aapprox i| * |A i + Aapprox i|
        ≤ |A i - Aapprox i| * (2 * |A i| + |A i - Aapprox i|) :=
          mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = 2 * (|A i - Aapprox i| * |A i|) + |A i - Aapprox i| ^ 2 := by ring
      _ = 2 * (|A i - Aapprox i| * |A i|) + (A i - Aapprox i) ^ 2 := by rw [sq_abs]
  have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i => |A i - Aapprox i|) (fun i => |A i|)
  simp_rw [sq_abs] at hcs_sq
  have hprod_le : (∑ i ∈ S, (A i - Aapprox i) ^ 2) * (∑ i ∈ S, (A i) ^ 2) ≤ ε ^ 2 := by
    calc (∑ i ∈ S, (A i - Aapprox i) ^ 2) * (∑ i ∈ S, (A i) ^ 2)
        ≤ ε ^ 2 * 1 := mul_le_mul hdiff hA
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg ε)
      _ = ε ^ 2 := mul_one _
  have hcross : (∑ i ∈ S, |A i - Aapprox i| * |A i|) ≤ ε := by
    have hnn : 0 ≤ ∑ i ∈ S, |A i - Aapprox i| * |A i| :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq hε]
    exact Real.sqrt_le_sqrt (hcs_sq.trans hprod_le)
  have hsum_le : (∑ i ∈ S, |(A i) ^ 2 - (Aapprox i) ^ 2| * w i) ≤ ε * (2 + ε) := by
    calc (∑ i ∈ S, |(A i) ^ 2 - (Aapprox i) ^ 2| * w i)
        ≤ ∑ i ∈ S, (2 * (|A i - Aapprox i| * |A i|) + (A i - Aapprox i) ^ 2) :=
          Finset.sum_le_sum hpt
      _ = 2 * (∑ i ∈ S, |A i - Aapprox i| * |A i|) + ∑ i ∈ S, (A i - Aapprox i) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * ε + ε ^ 2 := by linarith [hcross, hdiff]
      _ = ε * (2 + ε) := by ring
  calc (π / 2) * (∑ i ∈ S, |(A i) ^ 2 - (Aapprox i) ^ 2| * w i)
      ≤ (π / 2) * (ε * (2 + ε)) := mul_le_mul_of_nonneg_left hsum_le hpi2_nn
    _ = (π / 2) * ε * (2 + ε) := by ring

/-- **Unnormalized Odd-Parity `ℓ²`-to-`ℓ¹` Head Error Bound**:
Eliminates the `∑_{S} Aapprox² ≤ 1` hypothesis from
`sum_range_succ_abs_multiGaussianPolyCoeff_sub_le_odd`, charging `(π / 2) * ε * (2 + ε)` using
only `‖hermiteSignCoeff Φ‖_{ℓ²} ≤ 1` and `‖hermiteSignCoeff Φ - Aapprox‖_{ℓ²(S)} ≤ ε`. -/
theorem sum_range_succ_abs_multiGaussianPolyCoeff_sub_le_odd_unnormalized {mAux : ℕ}
    {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ) (hoddΦ : ∀ x, Φ (-x) = -Φ x)
    {P : Polynomial ℝ} (hP0 : P.coeff 0 = 0) (hP1 : polyL1Norm P ≤ 1)
    (N : ℕ) (S : Finset (ℕ × (Fin mAux → ℕ)))
    (hS : ∀ jb : ℕ × (Fin mAux → ℕ),
      Odd (jb.1 + ∑ r : Fin mAux, jb.2 r) → jb.1 + (∑ r : Fin mAux, jb.2 r) ≤ N + 1 → jb ∈ S)
    (Aapprox : ℕ × (Fin mAux → ℕ) → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : (∑ jb ∈ S, (hermiteSignCoeff Φ jb - Aapprox jb) ^ 2) ≤ ε ^ 2) :
    (∑ k ∈ Finset.range (N + 1),
      |multiGaussianPolyCoeff Φ P (k + 1) -
        (π / 2) * ∑ jb ∈ S, (Aapprox jb) ^ 2 *
          (P ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin mAux, jb.2 r)).coeff (k + 1)|) ≤
      (π / 2) * ε * (2 + ε) := by
  have hpi2_pos : (0 : ℝ) < π / 2 := div_pos Real.pi_pos (by norm_num)
  have hA_bd : (∑ jb ∈ S, (hermiteSignCoeff Φ jb) ^ 2) ≤ 1 :=
    sum_le_hasSum S (fun _ _ => sq_nonneg _) (hasSum_hermiteSignCoeff_sq hΦ)
  let cTerm : (ℕ × (Fin mAux → ℕ)) → ℕ → ℝ := fun jb m =>
    (P ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin mAux, jb.2 r)).coeff m
  have hpt : ∀ k ∈ Finset.range (N + 1),
      |multiGaussianPolyCoeff Φ P (k + 1) -
        (π / 2) * ∑ jb ∈ S, (Aapprox jb) ^ 2 * cTerm jb (k + 1)| ≤
      (π / 2) * ∑ jb ∈ S, |(hermiteSignCoeff Φ jb) ^ 2 - (Aapprox jb) ^ 2| * |cTerm jb (k + 1)| := by
    intro k hk
    rw [Finset.mem_range] at hk
    unfold multiGaussianPolyCoeff
    have hfin : (∑' jb : ℕ × (Fin mAux → ℕ), (hermiteSignCoeff Φ jb) ^ 2 * cTerm jb (k + 1)) =
        ∑ jb ∈ S, (hermiteSignCoeff Φ jb) ^ 2 * cTerm jb (k + 1) := by
      refine tsum_eq_sum fun jb hjb => ?_
      rcases Nat.even_or_odd (jb.1 + ∑ r : Fin mAux, jb.2 r) with hev | hodd
      · have hz : hermiteSignCoeff Φ jb = 0 := hermiteSignCoeff_eq_zero_of_even hΦ hoddΦ jb hev
        rw [hz, zero_pow two_ne_zero, zero_mul]
      · have hgt : k + 1 < jb.1 + ∑ r : Fin mAux, jb.2 r := by
          by_contra hle
          exact hjb (hS jb hodd
            (Nat.le_trans (Nat.not_lt.mp hle) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))))
        dsimp [cTerm]
        rw [mehlerTerm_coeff_eq_zero_of_lt hP0 jb.1 _ (k + 1) hgt, mul_zero]
    change |(π / 2) * (∑' jb, (hermiteSignCoeff Φ jb) ^ 2 * cTerm jb (k + 1)) -
      (π / 2) * ∑ jb ∈ S, (Aapprox jb) ^ 2 * cTerm jb (k + 1)| ≤ _
    rw [hfin, ← mul_sub, abs_mul, abs_of_pos hpi2_pos]
    refine mul_le_mul_of_nonneg_left ?_ hpi2_pos.le
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun jb _ => ?_))
    rw [← sub_mul, abs_mul]
  have hswap : (∑ k ∈ Finset.range (N + 1),
      (π / 2) * ∑ jb ∈ S, |(hermiteSignCoeff Φ jb) ^ 2 - (Aapprox jb) ^ 2| * |cTerm jb (k + 1)|) =
      (π / 2) * ∑ jb ∈ S, |(hermiteSignCoeff Φ jb) ^ 2 - (Aapprox jb) ^ 2| *
        (∑ k ∈ Finset.range (N + 1), |cTerm jb (k + 1)|) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg ((π / 2) * ·) (Finset.sum_congr rfl fun jb _ => ?_)
    rw [Finset.mul_sum]
  refine ((Finset.sum_le_sum hpt).trans_eq hswap).trans ?_
  exact finset_weighted_sq_sub_le_unnormalized S (hermiteSignCoeff Φ) Aapprox
    (fun jb => ∑ k ∈ Finset.range (N + 1), |cTerm jb (k + 1)|)
    hε hA_bd hdiff
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (fun jb _ => sum_range_succ_abs_mehlerTerm_coeff_le hP1 N jb.1 _)

/-! ## 2. Real-Coefficient `16π`-Periodic Exponential Polynomials -/

/-- `16π`-periodic exponential polynomial `∑_{m = -M}^M d_m exp(i (m / 8) y)` with real
coefficients `d : ℤ → ℝ`. -/
def evalExp16Pi (d : ℤ → ℝ) (M : ℕ) (y : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    (d m : ℂ) * Complex.exp (((((m : ℝ) / 8) * y : ℝ) : ℂ) * Complex.I)

lemma measurable_evalExp16Pi (d : ℤ → ℝ) (M : ℕ) : Measurable (evalExp16Pi d M) := by
  unfold evalExp16Pi
  refine Finset.measurable_sum _ fun m _ => ?_
  refine measurable_const.mul (Complex.continuous_exp.measurable.comp ?_)
  exact (Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id)).mul_const
    Complex.I

lemma norm_evalExp16Pi_le (d : ℤ → ℝ) (M : ℕ) (y : ℝ) :
    ‖evalExp16Pi d M y‖ ≤ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), |d m| := by
  unfold evalExp16Pi
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma abs_innerPeriodicWave_le (y : ℝ) : |innerPeriodicWave y| ≤ 1136 / 100 := by
  unfold innerPeriodicWave
  refine (abs_sinePolyDeriv_le 10 innerHarmonicAmp innerHarmonicFreq 0 y).trans ?_
  simp only [pow_zero, mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  dsimp [innerHarmonicAmp, pengLinearCoeff, ramp8PiCoeff, pengInnerAmp]
  norm_num

lemma norm_cexp_sub_taylor_nine_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 20) :
    ‖Complex.exp z - ∑ m ∈ Finset.range 9, z ^ m / (m.factorial : ℂ)‖ ≤ 1 / 10 ^ 17 := by
  have hz1 : ‖z‖ ≤ 1 := hz.trans (by norm_num)
  have hb := Complex.exp_bound hz1 (n := 9) (by decide)
  refine hb.trans ?_
  have hpow : ‖z‖ ^ 9 ≤ (1 / 20 : ℝ) ^ 9 := pow_le_pow_left₀ (norm_nonneg z) hz 9
  calc ‖z‖ ^ 9 * ((Nat.succ 9 : ℝ) * ((Nat.factorial 9 : ℝ) * (9 : ℝ))⁻¹)
      ≤ (1 / 20 : ℝ) ^ 9 * ((Nat.succ 9 : ℝ) * ((Nat.factorial 9 : ℝ) * (9 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ 1 / 10 ^ 17 := by norm_num [Nat.factorial]

lemma norm_unit_mul_sub_approx_le {Fn F1 En E1 Enext : ℂ} {δn δ1 τ : ℝ}
    (hFn : ‖Fn‖ = 1) (hF1 : ‖F1‖ = 1)
    (hdn : ‖Fn - En‖ ≤ δn) (hd1 : ‖F1 - E1‖ ≤ δ1)
    (htr : ‖En * E1 - Enext‖ ≤ τ) :
    ‖Fn * F1 - Enext‖ ≤ δn + (1 + δn) * δ1 + τ := by
  have hEn_bd : ‖En‖ ≤ 1 + δn := by
    have h1 : ‖En‖ - ‖Fn‖ ≤ ‖Fn - En‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le En Fn
    linarith [hFn]
  have hsplit : Fn * F1 - Enext = (Fn - En) * F1 + En * (F1 - E1) + (En * E1 - Enext) := by ring
  rw [hsplit]
  have htri1 := norm_add_le ((Fn - En) * F1 + En * (F1 - E1)) (En * E1 - Enext)
  have htri2 := norm_add_le ((Fn - En) * F1) (En * (F1 - E1))
  have hm1 : ‖(Fn - En) * F1‖ ≤ δn := by
    rw [norm_mul, hF1, mul_one]; exact hdn
  have hm2 : ‖En * (F1 - E1)‖ ≤ (1 + δn) * δ1 := by
    rw [norm_mul]
    exact mul_le_mul hEn_bd hd1 (norm_nonneg _) ((norm_nonneg En).trans hEn_bd)
  linarith

lemma hermiteComplexCoeff_evalExp16Pi (d : ℤ → ℝ) (M k : ℕ) :
    hermiteComplexCoeff (evalExp16Pi d M) k =
      (Complex.I ^ k) *
        ((∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          d m * hermiteGaussMode ((m : ℝ) / 8) k : ℝ) : ℂ) := by
  unfold hermiteComplexCoeff evalExp16Pi
  have hpsi_c : MemLp (fun y : ℝ => (normHermite k y : ℂ)) 2 (gaussianReal 0 1) := by
    refine (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.measurable.comp (measurable_normHermite k)).aestronglyMeasurable).mpr ?_
    simpa [Complex.norm_real, sq_abs] using (memLp_normHermite k).integrable_sq
  have hint_m : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      Integrable (fun y : ℝ =>
        (normHermite k y : ℂ) *
          ((d m : ℂ) * Complex.exp (((((m : ℝ) / 8) * y : ℝ) : ℂ) * Complex.I)))
        (gaussianReal 0 1) := by
    intro m _
    have hbd_m : MemLp
        (fun y : ℝ => (d m : ℂ) * Complex.exp (((((m : ℝ) / 8) * y : ℝ) : ℂ) * Complex.I))
        2 (gaussianReal 0 1) := by
      refine MemLp.of_bound ?_ |d m| (Filter.Eventually.of_forall fun y => ?_)
      · refine (measurable_const.mul (Complex.continuous_exp.measurable.comp ?_)).aestronglyMeasurable
        exact (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul measurable_id)).mul_const Complex.I
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hpsi_c.integrable_mul hbd_m
  have hdist : (fun y : ℝ =>
      (normHermite k y : ℂ) *
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (d m : ℂ) * Complex.exp (((((m : ℝ) / 8) * y : ℝ) : ℂ) * Complex.I)) =
      fun y : ℝ =>
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (normHermite k y : ℂ) *
            ((d m : ℂ) * Complex.exp (((((m : ℝ) / 8) * y : ℝ) : ℂ) * Complex.I)) := by
    ext y; rw [Finset.mul_sum]
  rw [hdist, MeasureTheory.integral_finsetSum _ hint_m]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hpull : (fun a : ℝ =>
      (normHermite k a : ℂ) *
        ((d m : ℂ) * Complex.exp ((m : ℂ) / 8 * (a : ℂ) * Complex.I))) =
      fun a : ℝ =>
        (d m : ℂ) *
          ((normHermite k a : ℂ) *
            Complex.exp (((((m : ℝ) / 8) * a : ℝ) : ℂ) * Complex.I)) := by
    ext a; push_cast; ring
  rw [hpull, MeasureTheory.integral_const_mul]
  have hmode := hermiteComplexCoeff_cexp ((m : ℝ) / 8) k
  unfold hermiteComplexCoeff at hmode
  rw [hmode]
  ring

/-! ## 3. `hermiteGaussMode` Parity, Recurrence, and Super-Exponential Tail (`|α| ≥ 64`) -/

lemma hermiteGaussMode_neg (α : ℝ) (k : ℕ) :
    hermiteGaussMode (-α) k = (-1 : ℝ) ^ k * hermiteGaussMode α k := by
  unfold hermiteGaussMode
  have h1 : (-α) ^ k = (-1 : ℝ) ^ k * α ^ k := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have h2 : (-α) ^ 2 = α ^ 2 := by ring
  rw [h1, h2]
  ring

lemma hermiteGaussMode_zero (α : ℝ) :
    hermiteGaussMode α 0 = Real.exp (-α ^ 2 / 2) := by
  unfold hermiteGaussMode
  simp

lemma hermiteGaussMode_succ (α : ℝ) (k : ℕ) :
    hermiteGaussMode α (k + 1) = (α / √((k + 1 : ℕ) : ℝ)) * hermiteGaussMode α k := by
  unfold hermiteGaussMode
  have hfac : (((k + 1).factorial : ℝ)) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [pow_succ', hfac, Real.sqrt_mul hk1_pos.le]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hk_pos), ne_of_gt (Real.sqrt_pos.mpr hk1_pos)]

/-- Uniform super-exponential decay bound: for `|α| ≥ 64` and `k ≤ 2943`,
`|hermiteGaussMode α k| ≤ 10⁻³⁰`. -/
theorem abs_hermiteGaussMode_le_of_ge_64 {α : ℝ} (hα : 64 ≤ |α|) {k : ℕ} (hk : k ≤ 2943) :
    |hermiteGaussMode α k| ≤ 1 / 10 ^ 30 := by
  have hsq_ge : (4096 : ℝ) ≤ α ^ 2 := by
    rw [← sq_abs α]
    calc (4096 : ℝ) = (64 : ℝ) ^ 2 := by norm_num
      _ ≤ |α| ^ 2 := pow_le_pow_left₀ (by norm_num) hα 2
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hmode_sq : (hermiteGaussMode α k) ^ 2 =
      ((α ^ 2) ^ k / (k.factorial : ℝ)) * Real.exp (-α ^ 2) := by
    unfold hermiteGaussMode
    rw [mul_pow, div_pow, Real.sq_sqrt hfac_pos.le, ← pow_mul, mul_comm k 2, pow_mul,
      ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hterm : (4 / 5 * α ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (4 / 5 * α ^ 2) := by
    have hnn : (0 : ℝ) ≤ 4 / 5 * α ^ 2 := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hnn (k + 1)
    have hsingle : (4 / 5 * α ^ 2) ^ k / (k.factorial : ℝ) ≤
        ∑ j ∈ Finset.range (k + 1), (4 / 5 * α ^ 2) ^ j / (j.factorial : ℝ) :=
      Finset.single_le_sum
        (fun j _ => div_nonneg (pow_nonneg hnn j) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact hsingle.trans hsum
  have hscale : (α ^ 2) ^ k / (k.factorial : ℝ) ≤
      (5 / 4 : ℝ) ^ k * Real.exp (4 / 5 * α ^ 2) := by
    have hid : (α ^ 2) ^ k = (5 / 4 : ℝ) ^ k * (4 / 5 * α ^ 2) ^ k := by
      rw [← mul_pow]; congr 1; ring
    rw [hid, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hterm (by positivity)
  have hpow_k : (5 / 4 : ℝ) ^ k ≤ (5 / 4 : ℝ) ^ 2943 :=
    pow_le_pow_right₀ (by norm_num) hk
  have hexp_decay : Real.exp (4 / 5 * α ^ 2) * Real.exp (-α ^ 2) ≤ Real.exp (-819 : ℝ) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith
  have hexp_819 : (5 / 4 : ℝ) ^ 2943 * (10 : ℝ) ^ 60 ≤ Real.exp 819 := by
    have he1 : (27182818 / 10000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h40 : (5 / 4 : ℝ) ^ 74 * 32 ≤ (27182818 / 10000000 : ℝ) ^ 20 := by norm_num
    have h2960 : (5 / 4 : ℝ) ^ 2943 ≤ (5 / 4 : ℝ) ^ (74 * 40) :=
      pow_le_pow_right₀ (by norm_num) (by decide)
    have h1024 : (10 : ℝ) ^ 60 ≤ (32 : ℝ) ^ 40 := by norm_num
    calc (5 / 4 : ℝ) ^ 2943 * (10 : ℝ) ^ 60
        ≤ (5 / 4 : ℝ) ^ (74 * 40) * (32 : ℝ) ^ 40 :=
          mul_le_mul h2960 h1024 (by positivity) (by positivity)
      _ = ((5 / 4 : ℝ) ^ 74 * 32) ^ 40 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((27182818 / 10000000 : ℝ) ^ 20) ^ 40 := pow_le_pow_left₀ (by positivity) h40 40
      _ = (27182818 / 10000000 : ℝ) ^ 800 := by rw [← pow_mul]
      _ ≤ (Real.exp 1) ^ 800 := pow_le_pow_left₀ (by norm_num) he1 800
      _ = Real.exp ((800 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 800).symm
      _ ≤ Real.exp 819 := Real.exp_le_exp.mpr (by norm_num)
  have hsq_bd : (hermiteGaussMode α k) ^ 2 ≤ (1 / 10 ^ 30 : ℝ) ^ 2 := by
    rw [hmode_sq]
    calc ((α ^ 2) ^ k / (k.factorial : ℝ)) * Real.exp (-α ^ 2)
        ≤ ((5 / 4 : ℝ) ^ k * Real.exp (4 / 5 * α ^ 2)) * Real.exp (-α ^ 2) :=
          mul_le_mul_of_nonneg_right hscale (Real.exp_pos _).le
      _ = (5 / 4 : ℝ) ^ k * (Real.exp (4 / 5 * α ^ 2) * Real.exp (-α ^ 2)) := by ring
      _ ≤ (5 / 4 : ℝ) ^ 2943 * Real.exp (-819 : ℝ) :=
          mul_le_mul hpow_k hexp_decay (by positivity) (by positivity)
      _ ≤ (1 / 10 ^ 30 : ℝ) ^ 2 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 819)]
          have hrew : (1 / 10 ^ 30 : ℝ) ^ 2 * Real.exp 819 =
              Real.exp 819 / (10 : ℝ) ^ 60 := by
            have h30 : (1 / (10 : ℝ) ^ 30) ^ 2 = ((10 : ℝ) ^ 60)⁻¹ := by
              rw [one_div, inv_pow, ← pow_mul]
            rw [h30, inv_mul_eq_div]
          rw [hrew, le_div_iff₀ (by positivity)]
          exact hexp_819
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 30)]
  refine Real.sqrt_le_sqrt ?_
  rwa [sq_abs]

/-! ## 4. 4D Plane-Wave Real/Imaginary Projections & Minkowski Sum-of-Squares Helper -/

lemma integral_auxHermiteProd_mul_cos_sum {mAux : ℕ} (B : ℝ → ℝ) (hB : Measurable B)
    (β : Fin mAux → ℕ) (ω : ℝ) :
    (∫ x, auxHermiteProd β x * Real.cos (ω * ∑ r : Fin mAux, B (x r))
      ∂(auxStdGaussian mAux)) =
    (∏ r : Fin mAux,
      hermiteComplexCoeff (fun y => Complex.exp (((ω * B y : ℝ) : ℂ) * Complex.I)) (β r)).re := by
  have hmeas_sum : Measurable (fun x : Fin mAux → ℝ => ∑ r : Fin mAux, B (x r)) :=
    Finset.measurable_sum _ fun r _ => hB.comp (measurable_pi_apply r)
  have hcexp_mem : MemLp
      (fun x : Fin mAux → ℝ =>
        Complex.exp ((ω : ℂ) * ((∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I))
      2 (auxStdGaussian mAux) := by
    refine MemLp.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
    · refine (Complex.continuous_exp.measurable.comp ?_).aestronglyMeasurable
      exact ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hmeas_sum)).mul_const
        Complex.I)
    · have heq : (ω : ℂ) * ((∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I =
          ((ω * ∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
  have haux_c : MemLp (fun x : Fin mAux → ℝ => (auxHermiteProd β x : ℂ))
      2 (auxStdGaussian mAux) := by
    refine (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.measurable.comp
        (measurable_auxHermiteProd β)).aestronglyMeasurable).mpr ?_
    simpa [Complex.norm_real, sq_abs] using (memLp_auxHermiteProd β).integrable_sq
  have hint : Integrable
      (fun x : Fin mAux → ℝ =>
        (auxHermiteProd β x : ℂ) *
          Complex.exp ((ω : ℂ) * ((∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I))
      (auxStdGaussian mAux) := haux_c.integrable_mul hcexp_mem
  have hfac := congrArg Complex.re (integral_auxHermiteProd_mul_cexp_sum (B := B) β ω)
  have hre_comm := Complex.reCLM.integral_comp_comm hint
  dsimp at hre_comm
  rw [← hre_comm] at hfac
  have hlhs : (∫ x,
      ((auxHermiteProd β x : ℂ) *
        Complex.exp ((ω : ℂ) * ((∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I)).re
      ∂(auxStdGaussian mAux)) =
      ∫ x, auxHermiteProd β x * Real.cos (ω * ∑ r : Fin mAux, B (x r))
        ∂(auxStdGaussian mAux) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have harg : (ω : ℂ) * ((∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I =
        ((ω * ∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp only
    rw [harg, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [hlhs] at hfac
  rw [hfac]
  congr 2
  ext r
  unfold hermiteComplexCoeff
  congr 1
  ext y
  push_cast
  ring

lemma integral_auxHermiteProd_mul_sin_sum {mAux : ℕ} (B : ℝ → ℝ) (hB : Measurable B)
    (β : Fin mAux → ℕ) (ω : ℝ) :
    (∫ x, auxHermiteProd β x * Real.sin (ω * ∑ r : Fin mAux, B (x r))
      ∂(auxStdGaussian mAux)) =
    (∏ r : Fin mAux,
      hermiteComplexCoeff (fun y => Complex.exp (((ω * B y : ℝ) : ℂ) * Complex.I)) (β r)).im := by
  have hmeas_sum : Measurable (fun x : Fin mAux → ℝ => ∑ r : Fin mAux, B (x r)) :=
    Finset.measurable_sum _ fun r _ => hB.comp (measurable_pi_apply r)
  have hcexp_mem : MemLp
      (fun x : Fin mAux → ℝ =>
        Complex.exp ((ω : ℂ) * ((∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I))
      2 (auxStdGaussian mAux) := by
    refine MemLp.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
    · refine (Complex.continuous_exp.measurable.comp ?_).aestronglyMeasurable
      exact ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hmeas_sum)).mul_const
        Complex.I)
    · have heq : (ω : ℂ) * ((∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I =
          ((ω * ∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
  have haux_c : MemLp (fun x : Fin mAux → ℝ => (auxHermiteProd β x : ℂ))
      2 (auxStdGaussian mAux) := by
    refine (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.measurable.comp
        (measurable_auxHermiteProd β)).aestronglyMeasurable).mpr ?_
    simpa [Complex.norm_real, sq_abs] using (memLp_auxHermiteProd β).integrable_sq
  have hint : Integrable
      (fun x : Fin mAux → ℝ =>
        (auxHermiteProd β x : ℂ) *
          Complex.exp ((ω : ℂ) * ((∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I))
      (auxStdGaussian mAux) := haux_c.integrable_mul hcexp_mem
  have hfac := congrArg Complex.im (integral_auxHermiteProd_mul_cexp_sum (B := B) β ω)
  have him_comm := Complex.imCLM.integral_comp_comm hint
  dsimp at him_comm
  rw [← him_comm] at hfac
  have hlhs : (∫ x,
      ((auxHermiteProd β x : ℂ) *
        Complex.exp ((ω : ℂ) * ((∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I)).im
      ∂(auxStdGaussian mAux)) =
      ∫ x, auxHermiteProd β x * Real.sin (ω * ∑ r : Fin mAux, B (x r))
        ∂(auxStdGaussian mAux) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have harg : (ω : ℂ) * ((∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I =
        ((ω * ∑ r : Fin mAux, B (x r) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp only
    rw [harg, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [hlhs] at hfac
  rw [hfac]
  congr 2
  ext r
  unfold hermiteComplexCoeff
  congr 1
  ext y
  push_cast
  ring

/-- `ℓ²` triangle inequality on any finite index set `S`:
if `∑ (f - g)² ≤ e₁²` and `∑ (g - h)² ≤ e₂²` (`e₁, e₂ ≥ 0`), then `∑ (f - h)² ≤ (e₁ + e₂)²`. -/
lemma finset_l2_triangle {ι : Type*} (S : Finset ι) (f g h : ι → ℝ)
    {e₁ e₂ : ℝ} (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (h1 : (∑ i ∈ S, (f i - g i) ^ 2) ≤ e₁ ^ 2)
    (h2 : (∑ i ∈ S, (g i - h i) ^ 2) ≤ e₂ ^ 2) :
    (∑ i ∈ S, (f i - h i) ^ 2) ≤ (e₁ + e₂) ^ 2 := by
  have hexp : ∀ i, (f i - h i) ^ 2 =
      (f i - g i) ^ 2 + 2 * ((f i - g i) * (g i - h i)) + (g i - h i) ^ 2 := fun _ => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => |f i - g i|) (fun i => |g i - h i|)
  simp_rw [sq_abs] at hcs
  have hprod : (∑ i ∈ S, (f i - g i) ^ 2) * (∑ i ∈ S, (g i - h i) ^ 2) ≤ (e₁ * e₂) ^ 2 := by
    calc (∑ i ∈ S, (f i - g i) ^ 2) * (∑ i ∈ S, (g i - h i) ^ 2)
        ≤ e₁ ^ 2 * e₂ ^ 2 := mul_le_mul h1 h2
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg e₁)
      _ = (e₁ * e₂) ^ 2 := by ring
  have habs_cross : (∑ i ∈ S, |f i - g i| * |g i - h i|) ≤ e₁ * e₂ := by
    have hnn : 0 ≤ ∑ i ∈ S, |f i - g i| * |g i - h i| :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq (mul_nonneg he₁ he₂)]
    exact Real.sqrt_le_sqrt (hcs.trans hprod)
  have hcross : (∑ i ∈ S, (f i - g i) * (g i - h i)) ≤ e₁ * e₂ := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans habs_cross
    rw [← abs_mul]; exact le_abs_self _
  nlinarith

end

end TruthMines.RealGrothendieckConstant
