module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.FourierShift

/-! Canonical Fourier–Laplace continuation with exact bounded convex tube extension and joint parameter continuity. -/

@[expose] public section
set_option autoImplicit false

noncomputable section
open Set Filter MeasureTheory Complex
open scoped BigOperators Topology NNReal ENNReal FourierTransform RealInnerProductSpace
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

section MomentPowerSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private def frequencyMonomial (n : ℕ) (L : H →L[ℂ] ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => H) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap (fun _ => L)

private theorem continuous_frequencyMonomial (n : ℕ) :
    Continuous (frequencyMonomial (H := H) n) :=
  (ContinuousMultilinearMap.compContinuousLinearMapLRight
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ)).cont.comp
      (continuous_pi (fun _ => continuous_id))

private theorem norm_frequencyMonomial_le (n : ℕ) (L : H →L[ℂ] ℂ) :
    ‖frequencyMonomial n L‖ ≤ ‖L‖^n := by
  simpa only [frequencyMonomial,ContinuousMultilinearMap.norm_mkPiAlgebra,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul] using
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ)
      (fun _ : Fin n => L))

private theorem frequencyMonomial_diagonal (n : ℕ) (L : H →L[ℂ] ℂ) (h : H) :
    frequencyMonomial n L (fun _ => h) = (L h)^n := by
  simp only [frequencyMonomial,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- The actual inverse Fourier integral is jointly analytic whenever
there is a genuine exponential margin. Its coefficients are the Bochner
integrals of the full multilinear moments on the complex gap space. -/
theorem tube_inverse_analytic_at (μ : Measure E) [μ.HasTemperateGrowth]
    (L : E → H →L[ℂ] ℂ) (hL : Continuous L) (f : E → ℂ)
    (hf : AEStronglyMeasurable f μ) (z₀ : H)
    {δ M D : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hN : ∀ x, ‖L x‖ ≤ D*‖x‖)
    (hB : ∀ᵐ x ∂μ, ‖f x*Complex.exp (L x z₀)‖ ≤ M*Real.exp (-(δ*‖x‖))) :
    AnalyticAt ℂ (fun z : H => ∫ x, f x*Complex.exp (L x z) ∂μ) z₀ := by
  have h2D : 0 < 2*(D+1) := mul_pos (by norm_num) (by linarith)
  have hr0 : 0 < δ/(2*(D+1)) := div_pos hδ h2D
  let r : ℝ≥0 := ⟨δ/(2*(D+1)),hr0.le⟩
  have hr : 0 < (r:ℝ) := hr0
  have hrD : D*(r:ℝ) ≤ δ/2 := by
    change D*(δ/(2*(D+1))) ≤ δ/2
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2*(D+1))).2
    nlinarith
  let a (x : E) := f x*Complex.exp (L x z₀)
  let g (x : E) := M * Real.exp (-((δ/2)*‖x‖))
  have hg : Integrable g μ := by
    have h := (integrable_norm_pow_exp_neg_mul_norm μ (show 0<δ/2 by positivity) 0).const_mul M
    simpa only [g,pow_zero,one_mul] using h
  have hEva (z : H) : Continuous (fun x : E => L x z) :=
    (ContinuousLinearMap.apply ℂ ℂ z).continuous.comp hL
  have hA : AEStronglyMeasurable a μ :=
    hf.mul (Complex.continuous_exp.comp (hEva z₀)).aestronglyMeasurable
  let J (n : ℕ) (x : E) : ContinuousMultilinearMap ℂ (fun _ : Fin n => H) ℂ :=
    (a x/(n.factorial:ℂ)) • frequencyMonomial n (L x)
  have hJmeas (n : ℕ) : AEStronglyMeasurable (J n) μ := by
    change AEStronglyMeasurable (fun x : E => (a x/(n.factorial:ℂ)) • frequencyMonomial n (L x)) μ
    simp only [div_eq_mul_inv]
    exact (hA.mul aestronglyMeasurable_const).smul
      ((continuous_frequencyMonomial n).comp hL).aestronglyMeasurable
  have hWeighted (n : ℕ) : ∀ᵐ x ∂μ, ‖J n x‖*(r:ℝ)^n ≤ g x := by
    filter_upwards [hB] with x hx
    have hLin : ‖L x‖*(r:ℝ) ≤ (δ/2)*‖x‖ := by
      calc
        _ ≤ (D*‖x‖)*(r:ℝ) := mul_le_mul_of_nonneg_right (hN x) hr.le
        _ = (D*(r:ℝ))*‖x‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hrD (norm_nonneg _)
    have hPow := pow_le_pow_left₀ (mul_nonneg (norm_nonneg (L x)) hr.le) hLin n
    rw [mul_pow] at hPow
    have hExp := Real.pow_div_factorial_le_exp _ (show 0 ≤ (δ/2)*‖x‖ by positivity) n
    have hAq : ‖a x‖ ≤ M*Real.exp (-(δ*‖x‖)) := hx
    change ‖(a x/(n.factorial:ℂ)) • frequencyMonomial n (L x)‖*(r:ℝ)^n ≤ g x
    rw [norm_smul,norm_div,Complex.norm_natCast,mul_assoc]
    calc
      _ ≤ (‖a x‖/(n.factorial:ℝ))*(‖L x‖^n*(r:ℝ)^n) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_frequencyMonomial_le n (L x)) (pow_nonneg hr.le _))
          (by positivity)
      _ ≤ (‖a x‖/(n.factorial:ℝ))*(((δ/2)*‖x‖)^n) :=
        mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = ‖a x‖*(((δ/2)*‖x‖)^n/(n.factorial:ℝ)) := by ring
      _ ≤ ‖a x‖*Real.exp ((δ/2)*‖x‖) := mul_le_mul_of_nonneg_left hExp (norm_nonneg _)
      _ ≤ (M*Real.exp (-(δ*‖x‖)))*Real.exp ((δ/2)*‖x‖) :=
        mul_le_mul_of_nonneg_right hAq (Real.exp_pos _).le
      _ = g x := by
        rw [mul_assoc,← Real.exp_add]
        congr 2
        ring
  have hJint (n : ℕ) : Integrable (J n) μ := by
    refine (hg.div_const ((r:ℝ)^n)).mono' (hJmeas n) ?_
    filter_upwards [hWeighted n] with q hq
    exact (le_div_iff₀ (pow_pos hr _)).2 hq
  let p : FormalMultilinearSeries ℂ H ℂ := fun n => ∫ x, J n x ∂μ
  let A₀ : ℝ := ∫ x, g x ∂μ
  have hRadius : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound A₀
    intro n
    calc
      _ ≤ (∫ x, ‖J n x‖ ∂μ)*(r:ℝ)^n :=
        mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (pow_nonneg hr.le _)
      _ = ∫ x, ‖J n x‖*(r:ℝ)^n ∂μ := (integral_mul_const _ _).symm
      _ ≤ A₀ := integral_mono_ae ((hJint n).norm.mul_const _) hg (hWeighted n)
  refine ⟨p, (r:ℝ≥0∞),⟨hRadius,ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hr),?_⟩⟩
  intro h hh
  have hh' : ‖h‖ < (r:ℝ) := by
    simpa only [Metric.eball_coe,Metric.mem_ball,dist_zero_right] using hh
  let s := ‖h‖/(r:ℝ)
  have hs₀ : 0 ≤ s := div_nonneg (norm_nonneg _) hr.le
  have hs₁ : s < 1 := (div_lt_one hr).2 hh'
  let T (n : ℕ) (x : E) : ℂ := J n x (fun _ => h)
  have hTval (n : ℕ) (x : E) :
      T n x = a x*((L x h)^n/(n.factorial:ℂ)) := by
    simp only [T,J,ContinuousMultilinearMap.smul_apply,frequencyMonomial_diagonal,smul_eq_mul]
    ring
  have hTint (n : ℕ) : Integrable (T n) μ := by
    exact (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => H) ℂ (fun _ => h)).integrable_comp
      (hJint n)
  have hScale (n : ℕ) : (r:ℝ)^n*s^n = ‖h‖^n := by
    rw [← mul_pow]
    have he : (r:ℝ)*s = ‖h‖ := by dsimp [s]; field_simp [hr.ne']
    rw [he]
  have hTBound (n : ℕ) : ∀ᵐ x ∂μ, ‖T n x‖ ≤ g x*s^n := by
    filter_upwards [hWeighted n] with q hq
    calc
      _ ≤ ‖J n q‖ * ‖h‖^n := by
        simpa only [T,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
          ((J n q).le_opNorm (fun _ => h))
      _ = (‖J n q‖*(r:ℝ)^n)*s^n := by rw [mul_assoc,hScale]
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (pow_nonneg hs₀ _)
  have hTsum : Summable (fun n => ∫ x, ‖T n x‖ ∂μ) := by
    apply ((summable_geometric_of_lt_one hs₀ hs₁).mul_left A₀).of_norm_bounded
    intro n
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ x, g x*s^n ∂μ := integral_mono_ae (hTint n).norm (hg.mul_const _) (hTBound n)
      _ = A₀*s^n := integral_mul_const _ _
  have hTerm (n : ℕ) : (p n fun _ => h) = ∫ x, T n x ∂μ :=
    ContinuousMultilinearMap.integral_apply (hJint n) _
  have hSumz (x : E) :
      HasSum (fun n => T n x) (f x*Complex.exp (L x (z₀+h))) := by
    simp only [hTval]
    rw [map_add,Complex.exp_add,← mul_assoc]
    apply HasSum.mul_left
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hS := hasSum_integral_of_summable_integral_norm hTint hTsum
  have heq : (∫ x, ∑' n, T n x ∂μ) = ∫ x, f x*Complex.exp (L x (z₀+h)) ∂μ := by
    exact integral_congr_ae (Eventually.of_forall fun x => (hSumz x).tsum_eq)
  rw [heq] at hS
  have heqTerm : (fun n : ℕ => ∫ x, T n x ∂μ) =
      (fun n : ℕ => p n (fun _ : Fin n => h)) := by
    funext n
    exact (hTerm n).symm
  rw [heqTerm] at hS
  exact hS

end MomentPowerSeries

/-- Actual all-angle Fourier inverse admits a joint complex power series,
with the strict margin obtained from the same seed angular hull. -/
theorem scaled_inverse_analytic_at {d : ℕ} (B : Set (RealLog d))
    (f : RealLog d → ℂ) (hf : AEStronglyMeasurable f volume) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ q v, v ∈ B → ‖f q‖ ≤ M*Real.exp ((2*Real.pi)*inner ℝ q v))
    (z : ComplexLog d) (hz : logIm z ∈ interior (convexHull ℝ B)) :
    AnalyticAt ℂ (fun w : ComplexLog d => ∫ q : RealLog d,
      f q*Complex.exp (scaledFourierPhase q w)) z := by
  have hC : Continuous (scaledFourierPhase (d := d)) := by
    change Continuous (fun q : RealLog d => ((2*Real.pi : ℝ):ℂ) • FourierPhase q)
    exact continuous_fourierPhase.const_smul ((2*Real.pi : ℝ):ℂ)
  obtain ⟨δ,hδ,hδB⟩ := log_frequency_margin B f hM hB hz
  apply tube_inverse_analytic_at volume scaledFourierPhase hC f hf z hδ hM
    (show 0 ≤ 2*Real.pi*(d:ℝ) by positivity) scaledFourierPhase_norm
  apply Eventually.of_forall
  intro q
  rw [norm_mul,Complex.norm_exp,scaledFourierPhase_re]
  exact hδB q

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube


namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

private theorem complexGaussianInverse_analytic {d : ℕ} (z : ComplexLog d) :
    AnalyticAt ℂ complexGaussianInverse z := by
  classical
  let M (i : Fin d) := (PiLp.proj 2 (fun _ : Fin d => ℂ) i : ComplexLog d →L[ℂ] ℂ)
  have hP (i : Fin d) : AnalyticAt ℂ (fun w : ComplexLog d => (M i w)^2) z :=
    ((M i).analyticAt z).pow 2
  have hS (s : Finset (Fin d)) : AnalyticAt ℂ (fun w : ComplexLog d => ∑ i ∈ s, (M i w)^2) z := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexLog d => (0:ℂ)) z)
    | @insert i s hi ih =>
      convert (hP i).add ih using 1
      funext w
      simp [Finset.sum_insert hi]
  exact (hS Finset.univ).cexp


private theorem real_seed_integrable {d : ℕ}
    (F : RealLog d → RealLog d → ℂ) {M : ℝ}
    (hC : Continuous (fun x => F x 0)) (hB : ∀ x, ‖F x 0‖ ≤ M) :
    Integrable (realRegSeed F) := by
  have hG : Continuous (realRegSeed F) := hC.mul (by fun_prop)
  apply (integrable_euclideanGaussian.const_mul M).mono' hG.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖F x 0*Complex.exp ((-‖x‖^2 : ℝ):ℂ)‖ ≤ M*Real.exp (-‖x‖^2)
  rw [norm_mul,Complex.norm_exp,Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (hB x) (Real.exp_pos _).le

def actualLogLift {d : ℕ} (F : RealLog d → RealLog d → ℂ) (z : ComplexLog d) : ℂ :=
  (∫ q : RealLog d, (𝓕 (realRegSeed F) q)*Complex.exp (scaledFourierPhase q z)) *
    complexGaussianInverse z

/-- Fourier-Laplace extension of the bounded normalized physical seed
to the interior of the common log convex hull.  The real trace is the
original seed by the actual Euclidean Fourier inversion theorem. -/
theorem bounded_log_seed_analytic_extension {d : ℕ} (B : Set (RealLog d))
    (hOrigin : (0:RealLog d) ∈ interior (convexHull ℝ B))
    (F : RealLog d → RealLog d → ℂ)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hRad : ∀ v ∈ B, ‖v‖ ≤ R)
    (hCont : ∀ y ∈ rayHull B, Continuous (fun x => F x y))
    (hF : ∀ y ∈ rayHull B, ∀ x, ‖F x y‖ ≤ M)
    (hHol : ∀ v ∈ B, 0 < ‖v‖ → ∀ p : RealLog d, DifferentiableOn ℂ
      (fun z : ℂ => F (p+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
      {z | z.im ∈ Icc (0:ℝ) ‖v‖}) :
    AnalyticOnNhd ℂ (actualLogLift F) {z | logIm z ∈ interior (convexHull ℝ B)} ∧
      ∀ x : RealLog d, actualLogLift F (ofRealLog x) = F x 0 := by
  obtain ⟨D,hD,hDec⟩ := bounded_real_seed_fourier_decay B F hM hR hRad hCont hF hHol
  let g := realRegSeed F
  let f := 𝓕 g
  let P (z : ComplexLog d) := ∫ q : RealLog d, f q*Complex.exp (scaledFourierPhase q z)
  have h0 : (0:RealLog d) ∈ rayHull B := Or.inl rfl
  have hG : Continuous g := by
    change Continuous (fun x : RealLog d => F x 0 * Complex.exp ((-‖x‖^2 : ℝ):ℂ))
    exact (hCont _ h0).mul (by fun_prop)
  have hg : Integrable g := real_seed_integrable F (hCont 0 h0) (hF 0 h0)
  have hfc : Continuous f := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have hfmeas := hfc.aestronglyMeasurable (μ := (volume : Measure (RealLog d)))
  have hf : Integrable f := by
    obtain ⟨δ,hδ,h⟩ := log_frequency_margin B f hD hDec hOrigin
    apply ((integrable_norm_pow_exp_neg_mul_norm volume hδ 0).const_mul D).mono' hfmeas
    apply Eventually.of_forall
    intro q
    simpa using h q
  refine ⟨?_,?_⟩
  · intro z hz
    exact (scaled_inverse_analytic_at B f hfmeas hD hDec z hz).mul (complexGaussianInverse_analytic z)
  · intro x
    change P (ofRealLog x)*complexGaussianInverse (ofRealLog x) = F x 0
    rw [show P (ofRealLog x) = 𝓕⁻ f x from scaled_inverse_real f x,
      show 𝓕⁻ f x = g x from hg.fourierInv_fourier_eq hf hG.continuousAt,
      complexGaussianInverse_real]
    unfold g realRegSeed
    rw [mul_assoc,← Complex.exp_add,← Complex.ofReal_add,neg_add_cancel,Complex.ofReal_zero,
      Complex.exp_zero,mul_one]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube


open Set Filter MeasureTheory Complex
open scoped BigOperators RealInnerProductSpace FourierTransform Topology
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

def logTube {d : ℕ} (B : Set (RealLog d)) : Set (ComplexLog d) :=
  {z | logIm z ∈ interior (convexHull ℝ B)}

theorem logIm_continuous {d : ℕ} : Continuous (logIm (d := d)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp <| continuous_pi fun i =>
    Complex.continuous_im.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℂ) i)

private theorem logTube_open {d : ℕ} (B : Set (RealLog d)) : IsOpen (logTube B) :=
  isOpen_interior.preimage logIm_continuous

theorem logIm_ofRealLog {d : ℕ} (x : RealLog d) :
    logIm (ofRealLog x) = 0 := by
  ext i
  change ((x i : ℝ):ℂ).im = 0
  exact Complex.ofReal_im _

private def logVertical {d : ℕ} (z : ComplexLog d) (t : ℂ) : ComplexLog d :=
  ofRealLog (WithLp.toLp 2 (fun i => (z i).re))+t • (ofRealLog (logIm z))

private theorem logVertical_analytic {d : ℕ} (z : ComplexLog d) (t : ℂ) :
    AnalyticAt ℂ (logVertical z) t := by
  let D : ℂ →L[ℂ] ComplexLog d := (ContinuousLinearMap.id ℂ ℂ).smulRight (ofRealLog (logIm z))
  exact analyticAt_const.add (D.analyticAt t)

private theorem logVertical_im {d : ℕ} (z : ComplexLog d) (t : ℂ) :
    logIm (logVertical z t) = t.im • logIm z := by
  ext i
  change (((z i).re:ℂ)+t*((z i).im:ℂ)).im = t.im*(z i).im
  simp [Complex.mul_im,mul_comm]

private theorem logVertical_real {d : ℕ} (z : ComplexLog d) (t : ℝ) :
    logVertical z (t:ℂ) =
      ofRealLog (WithLp.toLp 2 (fun i => (z i).re+t*(z i).im)) := by
  ext i
  change (z i).re+t*((z i).im:ℂ) = (((z i).re+t*(z i).im : ℝ):ℂ)
  push_cast
  rfl

private theorem logVertical_at_I {d : ℕ} (z : ComplexLog d) :
    logVertical z I = z := by
  ext i
  change (z i).re+I*((z i).im:ℂ) = z i
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

/-- Uniqueness on the actual Euclidean log tube, using one vertical
complex line so inactive real coordinate directions are not mistaken
for a complex open patch. -/
theorem logTube_eqOn_of_real {d : ℕ} (B : Set (RealLog d))
    (h0 : (0:RealLog d) ∈ interior (convexHull ℝ B)) {f g : ComplexLog d → ℂ}
    (hf : DifferentiableOn ℂ f (logTube B)) (hg : DifferentiableOn ℂ g (logTube B))
    (he : ∀ x : RealLog d, f (ofRealLog x) = g (ofRealLog x)) :
    EqOn f g (logTube B) := by
  intro z hz
  let p := logVertical z
  let V := p ⁻¹' logTube B
  have hV : IsOpen V := (logTube_open B).preimage
    (continuous_iff_continuousAt.mpr fun t => (logVertical_analytic z t).continuousAt)
  have hcv : Convex ℝ V := by
    intro a ha b hb c e hc he' hs
    change logIm (p (c • a+e • b)) ∈ interior (convexHull ℝ B)
    change logIm (p a) ∈ interior (convexHull ℝ B) at ha
    change logIm (p b) ∈ interior (convexHull ℝ B) at hb
    rw [logVertical_im] at ha hb ⊢
    have h : (c • a+e • b).im • logIm z = c • (a.im • logIm z)+e • (b.im • logIm z) := by
      simp only [Complex.add_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero,add_smul,smul_smul]
    rw [h]
    exact (convex_convexHull ℝ B).interior ha hb hc he' hs
  have hp0 : (0:ℂ) ∈ V := by
    change logIm (p 0) ∈ interior (convexHull ℝ B)
    simpa only [p,logVertical_im,Complex.zero_im,zero_smul] using h0
  have hI : I ∈ V := by change logVertical z I ∈ logTube B; rwa [logVertical_at_I]
  have hFa : DifferentiableOn ℂ (f ∘ p) V := by
    intro u hu
    exact (((hf (p u) hu).differentiableAt ((logTube_open B).mem_nhds hu)).comp u
      (logVertical_analytic z u).differentiableAt).differentiableWithinAt
  have hGa : DifferentiableOn ℂ (g ∘ p) V := by
    intro u hu
    exact (((hg (p u) hu).differentiableAt ((logTube_open B).mem_nhds hu)).comp u
      (logVertical_analytic z u).differentiableAt).differentiableWithinAt
  let s (n : ℕ) : ℂ := ((1/((n:ℝ)+1):ℝ):ℂ)
  have hS : Tendsto s atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0))
    change Tendsto (Complex.ofReal ∘ fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 (0:ℂ))
    simpa only [Complex.ofReal_zero] using h
  have hCl : (0:ℂ) ∈ closure ({u | (f ∘ p) u = (g ∘ p) u} \ {0}) := by
    apply mem_closure_of_tendsto hS
    filter_upwards [] with n
    refine ⟨?_,?_⟩
    · change f (p (s n)) = g (p (s n))
      rw [show p (s n) = ofRealLog
        (WithLp.toLp 2 (fun i => (z i).re+(1/((n:ℝ)+1))*(z i).im)) from logVertical_real z _]
      exact he _
    · have hP : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      simpa only [mem_singleton_iff,s,Complex.ofReal_eq_zero] using hP.ne'
  have hEq := (hFa.analyticOnNhd hV).eqOn_of_preconnected_of_mem_closure
    (hGa.analyticOnNhd hV) hcv.isPreconnected hp0 hCl hI
  simpa only [Function.comp_apply,p,logVertical_at_I] using hEq

/-- Convexification preserves the exact normalized seed bound.  The
reciprocal uses the same original scalar on each cut and the very same
Fourier extension theorem, not an unproved global strip envelope. -/
theorem bounded_log_seed_analytic_extension_with_exact_bound {d : ℕ} (B : Set (RealLog d))
    (hOrigin : (0:RealLog d) ∈ interior (convexHull ℝ B))
    (F : RealLog d → RealLog d → ℂ)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hRad : ∀ v ∈ B, ‖v‖ ≤ R)
    (hCont : ∀ y ∈ rayHull B, Continuous (fun x => F x y))
    (hF : ∀ y ∈ rayHull B, ∀ x, ‖F x y‖ ≤ M)
    (hHol : ∀ v ∈ B, 0 < ‖v‖ → ∀ p : RealLog d, DifferentiableOn ℂ
      (fun z : ℂ => F (p+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
      {z | z.im ∈ Icc (0:ℝ) ‖v‖}) :
    AnalyticOnNhd ℂ (actualLogLift F) (logTube B) ∧
      (∀ x : RealLog d, actualLogLift F (ofRealLog x) = F x 0) ∧
        ∀ z ∈ logTube B, ‖actualLogLift F z‖ ≤ M := by
  obtain ⟨hG,hGa⟩ := bounded_log_seed_analytic_extension B hOrigin F hM hR hRad hCont hF hHol
  refine ⟨hG,hGa,?_⟩
  let G := actualLogLift F
  intro z hz
  change ‖G z‖ ≤ M
  by_contra! hNo
  let A := G z
  let J (x y : RealLog d) := (F x y-A)⁻¹
  have hn (x y : RealLog d) (hy : y ∈ rayHull B) : F x y-A ≠ 0 := by
    intro h
    have hd := hF y hy x
    rw [sub_eq_zero.mp h] at hd
    exact (not_lt_of_ge hd hNo)
  have hJc (y : RealLog d) (hy : y ∈ rayHull B) : Continuous (fun x => J x y) :=
    ((hCont y hy).sub continuous_const).inv₀ (fun x => hn x y hy)
  have hJb (y : RealLog d) (hy : y ∈ rayHull B) (x : RealLog d) :
      ‖J x y‖ ≤ (‖A‖-M)⁻¹ := by
    rw [show J x y = (F x y-A)⁻¹ from rfl,norm_inv]
    have hT : ‖A‖ ≤ ‖F x y‖+‖F x y-A‖ := by
      have h := norm_sub_le (F x y) (F x y-A)
      simpa only [sub_sub_cancel] using h
    apply inv_anti₀ (sub_pos.mpr hNo)
    linarith [hF y hy x]
  have hJh (v : RealLog d) (hv : v ∈ B) (hvp : 0 < ‖v‖) (p : RealLog d) :
      DifferentiableOn ℂ (fun u : ℂ => J (p+u.re • (‖v‖⁻¹ • v)) (u.im • (‖v‖⁻¹ • v)))
      {u | u.im ∈ Icc (0:ℝ) ‖v‖} := by
    apply ((hHol v hv hvp p).sub (differentiableOn_const A)).inv
    intro u hu
    exact hn _ _ (rayHull_seg hv hvp hu)
  obtain ⟨hQ,hQa⟩ := bounded_log_seed_analytic_extension B hOrigin J
    (inv_nonneg.mpr (sub_nonneg.mpr hNo.le)) hR hRad hJc hJb hJh
  let Q := actualLogLift J
  have he : EqOn (fun w => (G w-A)*Q w) (fun _ => (1:ℂ)) (logTube B) :=
    logTube_eqOn_of_real B hOrigin (((hG.sub analyticOnNhd_const).mul hQ).differentiableOn) (differentiableOn_const (1:ℂ))
    (fun x => by dsimp only [G,Q]; rw [hGa,hQa,show J x 0 = (F x 0-A)⁻¹ from rfl,mul_inv_cancel₀ (hn x 0 (Or.inl rfl))])
  have h := he hz
  simp [A] at h

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube


noncomputable section
open Set Filter MeasureTheory Complex
open scoped BigOperators RealInnerProductSpace FourierTransform Topology
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

section ParametricInverse
variable {E P H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
  [TopologicalSpace P] [FirstCountableTopology P]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Pulling all parameters through the same exponentially damped
Fourier-Laplace integral gives joint continuity. The quantitative
exponential domination must be uniform in the parameter. -/
theorem tube_inverse_joint_continuous_at (μ : Measure E) [μ.HasTemperateGrowth]
    (L : E → H →L[ℂ] ℂ) (hL : Continuous L) (f : P → E → ℂ)
    (hf : ∀ p, AEStronglyMeasurable (f p) μ)
    {p₀ : P} {z₀ : H} (hPf : ∀ x, ContinuousAt (fun p => f p x) p₀)
    {δ M D : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hN : ∀ x, ‖L x‖ ≤ D*‖x‖)
    (hB : ∀ p, ∀ᵐ x ∂μ, ‖f p x*Complex.exp (L x z₀)‖ ≤ M*Real.exp (-(δ*‖x‖))) :
    ContinuousAt (fun a : P×H => ∫ x, f a.1 x*Complex.exp (L x a.2) ∂μ) (p₀,z₀) := by
  let F (p : P×H) (x : E) := f p.1 x * Complex.exp (L x p.2)
  let r : ℝ := δ/(2*(D+1))
  have hr : 0 < r := div_pos hδ (mul_pos (by norm_num) (by linarith))
  have hd : D*r ≤ δ/2 := by
    change D*(δ/(2*(D+1))) ≤ δ/2
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity : 0 < 2*(D+1))).2 (by nlinarith)
  have hFc (z : H) : Continuous (fun x => Complex.exp (L x z)) :=
    Complex.continuous_exp.comp ((ContinuousLinearMap.apply ℂ ℂ z).continuous.comp hL)
  have hMeas (p : P×H) : AEStronglyMeasurable (F p) μ := (hf p.1).mul (hFc p.2).aestronglyMeasurable
  have hDom : Integrable (fun x : E => M*Real.exp (-((δ/2)*‖x‖))) μ := by
    simpa only [pow_zero,one_mul] using
      (integrable_norm_pow_exp_neg_mul_norm μ (show 0 < δ/2 by positivity) 0).const_mul M
  have hC : ∀ᵐ x ∂μ, ContinuousAt (fun a : P×H => F a x) (p₀,z₀) := by
    apply Eventually.of_forall
    intro x
    have hp : ContinuousAt (fun a : P×H => f a.1 x) (p₀,z₀) := by
      change ContinuousAt ((fun p : P => f p x) ∘ Prod.fst) (p₀,z₀)
      exact (hPf x).comp continuous_fst.continuousAt
    have hz : Continuous (fun a : P×H => Complex.exp (L x a.2)) :=
      Complex.continuous_exp.comp ((L x).continuous.comp continuous_snd)
    exact hp.mul hz.continuousAt
  refine continuousAt_of_dominated (F := F) (Eventually.of_forall hMeas) ?_ hDom hC
  · have hBall := (continuous_snd.tendsto (p₀,z₀)).eventually_mem (Metric.ball_mem_nhds z₀ hr)
    filter_upwards [hBall] with p hp
    filter_upwards [hB p.1] with x hx
    have hΔ : (L x (p.2-z₀)).re ≤ (δ/2)*‖x‖ := by
      calc
        _ ≤ ‖L x (p.2-z₀)‖ := Complex.re_le_norm _
        _ ≤ ‖L x‖*‖p.2-z₀‖ := (L x).le_opNorm _
        _ ≤ (D*‖x‖)*r := mul_le_mul (hN x)
          (by simpa only [dist_eq_norm] using (Metric.mem_ball.1 hp).le)
          (norm_nonneg _) (by positivity)
        _ = (D*r)*‖x‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    have he : F p x = (f p.1 x*Complex.exp (L x z₀))*Complex.exp (L x (p.2-z₀)) := by
      dsimp only [F]
      rw [map_sub,mul_assoc,← Complex.exp_add]
      congr 2
      ring
    rw [he,norm_mul,Complex.norm_exp]
    calc
      _ ≤ (M*Real.exp (-(δ*‖x‖)))*Real.exp ((δ/2)*‖x‖) :=
        mul_le_mul hx (Real.exp_le_exp.mpr hΔ) (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
end ParametricInverse

theorem actual_real_seed_fourier_continuous_at {d : ℕ} {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P]
    (F : P → RealLog d → RealLog d → ℂ) {M : ℝ}
    (hC : ∀ p, Continuous (fun x => F p x 0))
    (hB : ∀ p x, ‖F p x 0‖ ≤ M)
    {p₀ : P} (hP : ∀ x, ContinuousAt (fun p => F p x 0) p₀) (q : RealLog d) :
    ContinuousAt (fun p => 𝓕 (realRegSeed (F p)) q) p₀ := by
  simp only [fourier_realRegSeed]
  refine continuousAt_of_dominated (F := fun p x => carrierSlice (F p) q x 0)
    (Eventually.of_forall fun p => (carrierSlice_integrable q 0 (hC p) (hB p)).aestronglyMeasurable) ?_
    (integrable_euclideanGaussian.const_mul M) ?_
  · apply Eventually.of_forall
    intro p
    apply Eventually.of_forall
    intro x
    rw [carrierSlice_norm,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
      inner_zero_right,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (hB p x) (Real.exp_pos _).le
  · apply Eventually.of_forall
    intro x
    simp only [carrierSlice,gaussianFourierCarrier,gaussianRegularization]
    exact ((hP x).mul continuousAt_const).mul continuousAt_const

def actualParametricLogLift {d : ℕ} {P : Type*} (F : P → RealLog d → RealLog d → ℂ)
    (p : P) (z : ComplexLog d) : ℂ :=
  actualLogLift (F p) z

/-- The constructed, canonically normalized continuation is jointly
continuous in the real external parameters and the complex log chart.
The margin exists simultaneously for all parameters because the same
rotated Gaussian bound is used on every cut. -/
theorem actual_parametric_log_lift_continuous_at {d : ℕ} {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P]
    (B : Set (RealLog d)) (F : P → RealLog d → RealLog d → ℂ)
    {M R : ℝ} (hM : 0 ≤ M) (_hR : 0 ≤ R)
    (hRad : ∀ v ∈ B, ‖v‖ ≤ R)
    (hCont : ∀ p y, y ∈ rayHull B → Continuous (fun x => F p x y))
    (hF : ∀ p y, y ∈ rayHull B → ∀ x, ‖F p x y‖ ≤ M)
    (hHol : ∀ p v, v ∈ B → 0 < ‖v‖ → ∀ x : RealLog d, DifferentiableOn ℂ
      (fun z : ℂ => F p (x+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
      {z | z.im ∈ Icc (0:ℝ) ‖v‖})
    {p₀ : P} (hP : ∀ x, ContinuousAt (fun p => F p x 0) p₀)
    {z₀ : ComplexLog d} (hz : z₀ ∈ logTube B) :
    ContinuousAt (fun w : P×ComplexLog d => actualParametricLogLift F w.1 w.2) (p₀,z₀) := by
  let M' := (M*Real.exp (R^2))*(∫ x : RealLog d, Real.exp (-‖x‖^2))
  have hM' : 0 ≤ M' := mul_nonneg (mul_nonneg hM (Real.exp_pos _).le)
    (integral_nonneg fun x => (Real.exp_pos (-‖x‖^2)).le)
  let f (p : P) (q : RealLog d) := 𝓕 (realRegSeed (F p)) q
  have hDecay (p : P) (q v : RealLog d) (hv : v ∈ B) :
      ‖f p q‖ ≤ M'*Real.exp ((2*Real.pi)*(inner ℝ q v)) :=
    normalized_seed_explicit_fourier_decay B (F p) hM hRad (hCont p) (hF p) (hHol p) q v hv
  have h0 : (0:RealLog d) ∈ rayHull B := Or.inl rfl
  have hFmeas (p : P) : AEStronglyMeasurable (f p) volume :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (real_seed_integrable (F p) (hCont p 0 h0) (hF p 0 h0))).aestronglyMeasurable
  have hFP (q : RealLog d) : ContinuousAt (fun p => f p q) p₀ :=
    actual_real_seed_fourier_continuous_at F (fun p => hCont p 0 h0) (fun p => hF p 0 h0) hP q
  have hL : Continuous (scaledFourierPhase (d := d)) := by
    change Continuous (fun q : RealLog d => ((2*Real.pi:ℝ):ℂ) • FourierPhase q)
    exact continuous_fourierPhase.const_smul ((2*Real.pi:ℝ):ℂ)
  change logIm z₀ ∈ interior (convexHull ℝ B) at hz
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hR' : Metric.ball (logIm z₀) (2*(r/2)) ⊆ convexHull ℝ B := by
    rw [show 2*(r/2)=r by ring]
    exact hrB
  let δ := 2*Real.pi*(r/2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hUniform (p : P) : ∀ᵐ q ∂(volume : Measure (RealLog d)),
      ‖f p q*Complex.exp (scaledFourierPhase q z₀)‖ ≤ M'*Real.exp (-(δ*‖q‖)) := by
    apply Eventually.of_forall
    intro q
    obtain ⟨v,hv,hq⟩ := select_decay_slice (show 0 < r/2 by positivity) hR' q
    rw [norm_mul,Complex.norm_exp,scaledFourierPhase_re]
    calc
      _ ≤ (M'*Real.exp ((2*Real.pi)*inner ℝ q v))*Real.exp (-(2*Real.pi)*inner ℝ q (logIm z₀)) :=
        mul_le_mul_of_nonneg_right (hDecay p q v hv) (Real.exp_pos _).le
      _ = M'*Real.exp ((2*Real.pi)*(inner ℝ q v-inner ℝ q (logIm z₀))) := by
        rw [mul_assoc,← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM'
        have h := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*Real.pi)
        convert h using 1 <;> dsimp [δ] <;> ring
  have hh := tube_inverse_joint_continuous_at volume scaledFourierPhase hL f hFmeas hFP
    hδ hM' (show 0 ≤ 2*Real.pi*(d:ℝ) by positivity) scaledFourierPhase_norm hUniform
  have hGaussian : ContinuousAt (complexGaussianInverse (d := d)) z₀ :=
    (complexGaussianInverse_analytic z₀).continuousAt
  have hGaussProd : ContinuousAt (complexGaussianInverse ∘ (Prod.snd : P×ComplexLog d → _)) (p₀,z₀) :=
    hGaussian.comp continuous_snd.continuousAt
  exact hh.mul hGaussProd

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube


noncomputable section
open Set Filter MeasureTheory Complex
open scoped BigOperators RealInnerProductSpace FourierTransform Topology
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

/-- The actual single parametric analytic lift has the exact original
real trace, the sharp seed norm bound on the convex angular domain,
and joint continuity; the continuous family is not selected arbitrarily
from separate pointwise existential statements. -/
theorem actual_parametric_bounded_log_extension {d : ℕ} {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P]
    (B : Set (RealLog d)) (hOrigin : (0:RealLog d) ∈ interior (convexHull ℝ B))
    (F : P → RealLog d → RealLog d → ℂ)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hRad : ∀ v ∈ B, ‖v‖ ≤ R)
    (hCont : ∀ p y, y ∈ rayHull B → Continuous (fun x => F p x y))
    (hF : ∀ p y, y ∈ rayHull B → ∀ x, ‖F p x y‖ ≤ M)
    (hHol : ∀ p v, v ∈ B → 0 < ‖v‖ → ∀ x : RealLog d, DifferentiableOn ℂ
      (fun z : ℂ => F p (x+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
      {z | z.im ∈ Icc (0:ℝ) ‖v‖})
    (hP : ∀ p₀ x, ContinuousAt (fun p => F p x 0) p₀) :
    (∀ p, AnalyticOnNhd ℂ (actualParametricLogLift F p) (logTube B)) ∧
    (∀ p x, actualParametricLogLift F p (ofRealLog x) = F p x 0) ∧
    (∀ p z, z ∈ logTube B → ‖actualParametricLogLift F p z‖ ≤ M) ∧
    ContinuousOn (fun a : P×ComplexLog d => actualParametricLogLift F a.1 a.2)
      ((univ : Set P) ×ˢ logTube B) := by
  have hjoint : ContinuousOn (fun a : P×ComplexLog d => actualParametricLogLift F a.1 a.2)
      ((univ : Set P) ×ˢ logTube B) :=
    fun w hw => (actual_parametric_log_lift_continuous_at B F hM hR hRad hCont hF hHol
      (hP w.1) hw.2).continuousWithinAt
  have h (p : P) := bounded_log_seed_analytic_extension_with_exact_bound B hOrigin
    (F p) hM hR hRad (hCont p) (hF p) (hHol p)
  exact ⟨fun p => (h p).1,fun p => (h p).2.1,fun p => (h p).2.2,hjoint⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
