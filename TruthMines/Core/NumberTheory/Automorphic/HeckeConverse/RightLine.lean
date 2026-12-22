module

public import TruthMines.Core.NumberTheory.Automorphic.HeckeConverse.Gamma
public import TruthMines.Core.NumberTheory.Automorphic.HeckeConverse.Fourier

/-! # Inverse Mellin transformation on the absolutely convergent line -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane Filter MeasureTheory Set
open scoped Topology Real
namespace TruthMines.Core.NumberTheory.Automorphic.HeckeConverse

open ExtendedRiemannHypothesis.Rectangle

/-- A common right half-plane of absolute convergence obtained from the input growth. -/
theorem exists_abs_line {a : ℕ → ℂ} (ha : PolynomialGrowth a) :
    ∃ A : ℝ, ∀ s : ℂ, A < s.re → LSeriesSummable a s := by
  obtain ⟨d, C, hC, hb⟩ := ha
  refine ⟨(d : ℝ) + 1, fun s hs => LSeriesSummable_of_le_const_mul_rpow hs
    ⟨C * 2 ^ d, fun n hn => ?_⟩⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hpow := pow_le_pow_left₀ (show 0 ≤ (n : ℝ) + 1 by positivity)
    (show (n : ℝ) + 1 ≤ 2 * n by linarith) d
  rw [add_sub_cancel_right, Real.rpow_natCast, mul_assoc, ← mul_pow]
  exact (hb n).trans (mul_le_mul_of_nonneg_left hpow hC.le)

private def laplaceExp (t : ℝ) : ℂ := Real.exp (-t)

private theorem mellin_laplaceExp {s : ℂ} (hs : 0 < s.re) :
    mellin laplaceExp s = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => mul_comm ..

/-- Inverse Mellin transform of Euler's gamma integral. -/
theorem mellinInv_gamma {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x) :
    mellinInv σ Complex.Gamma x = (Real.exp (-x) : ℂ) := by
  have hs : 0 < σ := lt_of_lt_of_le zero_lt_one hσ
  have he (t : ℝ) : mellin laplaceExp (xy σ t) = Complex.Gamma (xy σ t) :=
    mellin_laplaceExp (by simpa using hs)
  have hconv : MellinConvergent laplaceExp σ := by
    simpa only [MellinConvergent, laplaceExp, smul_eq_mul, mul_comm] using
      Complex.GammaIntegral_convergent (s := σ) hs
  have hvertical : VerticalIntegrable (mellin laplaceExp) σ :=
    (gamma_vertical hσ).congr (Eventually.of_forall fun t => (he t).symm)
  have h := mellinInv_mellin_eq σ laplaceExp hx hconv hvertical (by unfold laplaceExp; fun_prop)
  change mellinInv σ Complex.Gamma x = laplaceExp x
  rw [← h]
  unfold mellinInv
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun t => congrArg _ (he t).symm)

/-- All absolute Dirichlet coefficients together give a single uniform bound on the line. -/
theorem norm_lseries_le {a : ℕ → ℂ} {σ : ℝ} (hA : LSeriesSummable a σ) (t : ℝ) :
    ‖LSeries a (xy σ t)‖ ≤ ∑' n, ‖LSeries.term a σ n‖ := by
  have he (n : ℕ) : ‖LSeries.term a (xy σ t) n‖ = ‖LSeries.term a σ n‖ := by
    simp [LSeries.norm_term_eq]
  exact (norm_tsum_le_tsum_norm (hA.norm.congr fun n => (he n).symm)).trans_eq
    (tsum_congr he)

/-- Invert the gamma times Dirichlet series term by term. The bound is
summable over the coefficient index and integrable on the vertical line. -/
theorem inverse_gamma_dirichlet {a : ℕ → ℂ} (ha0 : a 0 = 0) {σ u : ℝ}
    (hσ : 1 ≤ σ) (hA : LSeriesSummable a σ) (hu : 0 < u) :
    HasSum (fun n : ℕ => a n * (Real.exp (-(u * n)) : ℂ))
      (mellinInv σ (fun s => Complex.Gamma s * LSeries a s) u) := by
  let K (t : ℝ) := (u : ℂ) ^ (-xy σ t) * Complex.Gamma (xy σ t)
  let B (n : ℕ) := ‖LSeries.term a σ n‖
  have he (n : ℕ) (t : ℝ) : ‖LSeries.term a (xy σ t) n‖ = B n := by
    simp [B, LSeries.norm_term_eq]
  have hB : Summable B := hA.norm
  have hK (t : ℝ) : ‖K t‖ = u ^ (-σ) * ‖Complex.Gamma (xy σ t)‖ := by
    simp [K, Complex.norm_cpow_eq_rpow_re_of_pos hu]
  have hKN : Integrable (fun t : ℝ => ‖K t‖) := by
    simpa only [hK, xy] using (gamma_vertical hσ).norm.const_mul (u ^ (-σ))
  have hKC : Continuous K := by
    apply Continuous.mul
    · unfold xy
      fun_prop (disch := exact Complex.ofReal_ne_zero.mpr hu.ne')
    · refine continuous_iff_continuousAt.mpr fun t => ?_
      refine (Complex.differentiableAt_Gamma _ (fun n hn => ?_)).continuousAt.comp ?_
      · have e := congrArg Complex.re hn
        simp at e
        have := Nat.cast_nonneg (α := ℝ) n
        linarith
      · unfold xy; fun_prop
  have hterm (n : ℕ) : Continuous (fun t : ℝ => LSeries.term a (xy σ t) n) := by
    by_cases hn : n = 0
    · simpa [hn, LSeries.term] using (continuous_const (y := (0 : ℂ)) : Continuous (fun _ : ℝ => (0 : ℂ)))
    · simp only [LSeries.term, ite_eq_right hn]
      apply Continuous.div continuous_const
      · unfold xy; fun_prop (disch := exact_mod_cast hn)
      · intro x
        exact Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hn))
  have hsum := hasSum_integral_of_dominated_convergence
    (F := fun (n : ℕ) (t : ℝ) => K t * LSeries.term a (xy σ t) n)
    (f := fun t : ℝ => K t * LSeries a (xy σ t))
    (μ := volume) (fun n t => ‖K t‖ * B n)
    (fun n => (hKC.mul (hterm n)).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun t => by rw [norm_mul, he])
    (Eventually.of_forall fun t => hB.mul_left ‖K t‖)
    (by simpa only [tsum_mul_left] using hKN.mul_const (∑' n, B n))
    (Eventually.of_forall fun t =>
      ((hA.of_re_le_re (s' := xy σ t) (by simp)).hasSum.mul_left (K t)))
  let c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have point (n : ℕ) : a n * (Real.exp (-(u * n)) : ℂ) =
      c * ∫ t, K t * LSeries.term a (xy σ t) n := by
    by_cases hn : n = 0
    · simp [hn, ha0, LSeries.term]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [← mellinInv_gamma hσ (mul_pos hu hn')]
    unfold mellinInv
    rw [RCLike.real_smul_eq_coe_mul]
    change a n * (c * ∫ t : ℝ, ((u * n : ℝ) : ℂ) ^ (-xy σ t) • Complex.Gamma (xy σ t)) = _
    rw [show a n * (c * ∫ t : ℝ, ((u * n : ℝ) : ℂ) ^ (-xy σ t) • Complex.Gamma (xy σ t)) =
      c * (a n * ∫ t : ℝ, ((u * n : ℝ) : ℂ) ^ (-xy σ t) • Complex.Gamma (xy σ t)) by ring,
      ← integral_const_mul]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      have hm : ((u : ℂ) * (n : ℂ)) ^ xy σ t =
          (u : ℂ) ^ xy σ t * (n : ℂ) ^ xy σ t := by
        simpa only [Complex.ofReal_natCast] using Complex.mul_cpow_ofReal_nonneg hu.le hn'.le (xy σ t)
      simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast, LSeries.term,
        ite_eq_right hn, K, Complex.cpow_neg, div_eq_mul_inv, hm, mul_inv_rev]
      ring
  convert (hsum.mul_left c) using 1
  · exact funext point
  · unfold mellinInv
    rw [RCLike.real_smul_eq_coe_mul]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by simp only [smul_eq_mul, K, xy, mul_assoc]

end TruthMines.Core.NumberTheory.Automorphic.HeckeConverse
