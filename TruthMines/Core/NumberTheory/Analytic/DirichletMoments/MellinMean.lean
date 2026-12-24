module

public import TruthMines.Core.NumberTheory.Analytic.DirichletMoments.PolynomialMean
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Mean squares of Mellin-smoothed Dirichlet polynomials

An integrable Cauchy-weight majorant on a vertical Mellin kernel permits the
mean value estimate of the shifted polynomials to be used without paying a
logarithm. The majorant is independent of the kernel; in particular the
kernel may depend on the central spectral parameter.
-/

@[expose] public section

open Complex Finset MeasureTheory Filter

namespace TruthMines.Core.NumberTheory.Analytic.DirichletMoments

open Classical in
/-- A single integrable majorant controls every Mellin-smoothed polynomial
whose kernel is bounded by D/(1+v²). Its mean over the central interval and
primitive characters costs precisely the polynomial mean-square bound
times D²/4. -/
theorem exists_mellin_polynomial_majorant {q : ℕ} [NeZero q] {M : ℕ}
    (hM : 0 < M) (S : Finset ℕ) (hS : S ⊆ Icc 1 M) (a : ℕ → ℂ)
    {U D : ℝ} (hU : 0 ≤ U) :
    ∃ G : DirichletCharacter ℂ q → ℝ → ℝ,
      (∀ χ t, 0 ≤ G χ t) ∧
      (∀ χ, IntegrableOn (G χ) (Set.Icc (-U) U)) ∧
      (∀ (χ : DirichletCharacter ℂ q) (t : ℝ) (K : ℝ → ℂ),
        Integrable (fun v => K v * (∑ n ∈ S, a n * χ (n : ZMod q) *
          exp ((-(Real.log n) : ℝ) * I * ((t + v : ℝ) : ℂ)))) →
        (∀ v, ‖K v‖ ≤ D * (1+v^2)⁻¹) →
        ‖(2*(Real.pi:ℂ))⁻¹ * ∫ v, K v * (∑ n ∈ S, a n * χ (n : ZMod q) *
          exp ((-(Real.log n) : ℝ) * I * ((t + v : ℝ) : ℂ)))‖^2 ≤ G χ t) ∧
      (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∫ t in Set.Icc (-U) U, G χ t) ≤
        D^2/4 * ((q.totient : ℝ) * (2*U+2*Real.pi*M/q) * ∑ n ∈ S, ‖a n‖^2) := by
  classical
  let P (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
    ∑ n ∈ S, a n * χ (n : ZMod q) * exp ((-(Real.log n) : ℝ) * I * (t : ℂ))
  let w (v : ℝ) : ℝ := (1+v^2)⁻¹
  let E := Set.Icc (-U) U
  let A := ∑ n ∈ S, ‖a n‖
  let J (χ : DirichletCharacter ℂ q) (t v : ℝ) : ℝ := w v * ‖P χ (t+v)‖^2
  let C := D^2/(4*Real.pi)
  let G (χ : DirichletCharacter ℂ q) (t : ℝ) := C * ∫ v, J χ t v
  have hw (v : ℝ) : 0 ≤ w v := by unfold w; positivity
  have hwC : Continuous w := by
    unfold w
    exact (by fun_prop : Continuous fun v : ℝ => 1+v^2).inv₀ (fun v => by positivity)
  have hwi : Integrable w := integrable_inv_one_add_sq
  have hwint : (∫ v, w v) = Real.pi := integral_univ_inv_one_add_sq
  have hA : 0 ≤ A := by unfold A; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hPc (χ : DirichletCharacter ℂ q) : Continuous (P χ) := by unfold P; fun_prop
  have hP (χ : DirichletCharacter ℂ q) (t : ℝ) : ‖P χ t‖ ≤ A := by
    unfold P A
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    have he : ((-(Real.log n) : ℝ) : ℂ)*I*(t:ℂ) =
      ((-(Real.log n)*t : ℝ) : ℂ)*I := by push_cast; ring
    rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
  have hJp (χ : DirichletCharacter ℂ q) (t v : ℝ) : 0 ≤ J χ t v := by unfold J; positivity
  have hJb (χ : DirichletCharacter ℂ q) (t v : ℝ) : J χ t v ≤ w v * A^2 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hP χ _) _) (hw v)
  have hJi (χ : DirichletCharacter ℂ q) (t : ℝ) : Integrable (J χ t) := by
    apply Integrable.mono' (hwi.mul_const (A^2))
    · exact (by unfold J; fun_prop : Continuous (J χ t)).aestronglyMeasurable
    · exact Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (hJp χ t v)]; exact hJb _ _ _
  have hJiP (χ : DirichletCharacter ℂ q) :
      Integrable (Function.uncurry (J χ)) ((volume.restrict E).prod volume) := by
    let _ : IsFiniteMeasure (volume.restrict E) := by unfold E; infer_instance
    apply Integrable.mono' ((integrable_const (A^2)).mul_prod hwi)
    · exact (by unfold J Function.uncurry; fun_prop :
        Continuous (Function.uncurry (J χ))).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by
        change ‖J χ z.1 z.2‖ ≤ A^2*w z.2
        rw [Real.norm_of_nonneg (hJp χ _ _),mul_comm]
        exact hJb _ _ _
  have hGi (χ : DirichletCharacter ℂ q) : IntegrableOn (G χ) E :=
    (hJiP χ).integral_prod_left.const_mul C
  have hG0 (χ : DirichletCharacter ℂ q) (t : ℝ) : 0 ≤ G χ t :=
    mul_nonneg hC (integral_nonneg (hJp χ t))
  refine ⟨G,hG0,hGi,?_,?_⟩
  · intro χ t K hKi hK
    change Integrable (fun v => K v * P χ (t+v)) at hKi
    change ‖(2*(Real.pi:ℂ))⁻¹ * ∫ v, K v*P χ (t+v)‖^2 ≤ G χ t
    let f (v : ℝ) := Real.sqrt (w v)
    let g (v : ℝ) := f v * ‖P χ (t+v)‖
    have hf0 (v : ℝ) : 0 ≤ f v := Real.sqrt_nonneg _
    have hg0 (v : ℝ) : 0 ≤ g v := by unfold g; positivity
    have hfc : Continuous f := hwC.sqrt
    have hgc : Continuous g := by unfold g; fun_prop
    have hfsq (v : ℝ) : f v^2 = w v := Real.sq_sqrt (hw v)
    have hgsq (v : ℝ) : g v^2 = J χ t v := by unfold g J; rw [mul_pow,hfsq]
    have hfLp : MemLp f 2 volume := (memLp_two_iff_integrable_sq hfc.aestronglyMeasurable).mpr
      (by simpa only [hfsq] using hwi)
    have hgLp : MemLp g 2 volume := (memLp_two_iff_integrable_sq hgc.aestronglyMeasurable).mpr
      (by simpa only [hgsq] using hJi χ t)
    have hfg (v : ℝ) : f v*g v = w v*‖P χ (t+v)‖ := by unfold g; rw [← mul_assoc,← sq,hfsq]
    have hi := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall hf0) (Eventually.of_forall hg0)
      (by simpa using hfLp) (by simpa using hgLp)
    have hCS : (∫ v, w v*‖P χ (t+v)‖) ≤
        Real.sqrt Real.pi * Real.sqrt (∫ v, J χ t v) := by
      simpa only [hfg,Real.rpow_two,hfsq,hgsq,hwint,Real.sqrt_eq_rpow] using hi
    have hCS2 := pow_le_pow_left₀
      (integral_nonneg (fun v => mul_nonneg (hw v) (norm_nonneg _))) hCS 2
    rw [mul_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt (integral_nonneg (hJp χ t))] at hCS2
    have hNormI : Integrable (fun v => w v*‖P χ (t+v)‖) := by
      apply Integrable.mono' (hwi.mul_const A)
      · exact (hwC.mul ((hPc χ).comp (continuous_const.add continuous_id)).norm).aestronglyMeasurable
      · exact Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (mul_nonneg (hw v) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left (hP χ _) (hw v)
    have hnorm := (norm_integral_le_integral_norm (fun v => K v * P χ (t+v))).trans
      (show (∫ v, ‖K v*P χ (t+v)‖) ≤ D*(∫ v, w v*‖P χ (t+v)‖) by
        rw [← integral_const_mul]
        apply integral_mono hKi.norm (hNormI.const_mul D)
        intro v
        change ‖K v * P χ (t+v)‖ ≤ D*(w v*‖P χ (t+v)‖)
        rw [norm_mul,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hK v) (norm_nonneg _))
    have hfactor : ‖(2*(Real.pi:ℂ))⁻¹‖ = (2*Real.pi)⁻¹ := by
      rw [norm_inv,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_mul,hfactor,mul_pow]
    calc _ ≤ ((2*Real.pi)⁻¹)^2 * ((D*(∫ v,w v*‖P χ (t+v)‖))^2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (by positivity)
      _ ≤ G χ t := by
        dsimp only [G]
        rw [mul_pow]
        calc _ ≤ ((2*Real.pi)⁻¹)^2 * (D^2*(Real.pi*(∫ v,J χ t v))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCS2 (by positivity)) (by positivity)
          _ = _ := by unfold C; field_simp [Real.pi_ne_zero]; ring
  · have hswap (χ : DirichletCharacter ℂ q) :
        (∫ t in E, G χ t) = C * ∫ v, w v*(∫ t in E, ‖P χ (t+v)‖^2) := by
      unfold G
      rw [integral_const_mul,integral_integral_swap (hJiP χ)]
      simp_rw [J,integral_const_mul]
    have hright (χ : DirichletCharacter ℂ q) :
        Integrable (fun v=>w v*(∫ t in E, ‖P χ (t+v)‖^2)) := by
      simpa only [Function.uncurry,J,integral_const_mul] using (hJiP χ).integral_prod_right
    let B : ℝ := (q.totient : ℝ)*(2*U+2*Real.pi*M/q)*∑ n ∈ S, ‖a n‖^2
    have hB (v : ℝ) : (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∫ t in E, ‖P χ (t+v)‖^2) ≤ B :=
      dirichlet_polynomial_mean_square_le hM S hS a hU v
    change (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∫ t in E, G χ t) ≤ D^2/4*B
    simp_rw [hswap]
    rw [← mul_sum,← integral_finsetSum _ (fun χ _ => hright χ)]
    simp_rw [← mul_sum]
    calc _ ≤ C * ∫ v, w v*B := by
          apply mul_le_mul_of_nonneg_left _ hC
          apply integral_mono
          · simpa only [mul_sum] using
              (integrable_finsetSum _ (fun χ _ => hright χ) :
                Integrable (fun v => ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
                  w v*(∫ t in E, ‖P χ (t+v)‖^2)))
          · exact hwi.mul_const B
          · intro v
            exact mul_le_mul_of_nonneg_left (hB v) (hw v)
      _ = _ := by rw [integral_mul_const,hwint]; unfold C; field_simp [Real.pi_ne_zero]

end TruthMines.Core.NumberTheory.Analytic.DirichletMoments
