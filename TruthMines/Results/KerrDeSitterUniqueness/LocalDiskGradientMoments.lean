/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientKernel

/-! # Native disk moment estimate

The segment bound and Young's inequality are applied to the genuine
gradient and inverse-distance kernel. The latter's exact L^r integral
gives the square-root growth of the L^k constants in dimension two.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem inverseDiskKernel_integrable {D : ℝ} (hD : 0<D) :
    Integrable (inverseDiskKernel D) (volume:Measure Plane) := by
  unfold inverseDiskKernel
  rw [integrable_indicator_iff measurableSet_ball]
  simpa [Real.rpow_neg (norm_nonneg _),Real.rpow_one] using
    integrableOn_norm_rpow hD (p:=1) (by norm_num)

theorem diskGradient_bounded {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (c : Plane) (D : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x, diskGradient u c D x ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall c D).exists_bound_of_continuousOn
    (gradientMagnitude_continuous hu).continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x => ?_⟩
  by_cases hx : x∈ball c D
  · rw [diskGradient,indicator_of_mem hx]
    exact (le_abs_self _).trans ((hC x (ball_subset_closedBall hx)).trans (le_max_left _ _))
  · rw [diskGradient,indicator_of_notMem hx]
    exact le_max_right _ _

theorem gradientKernel_product_integrable {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    {D : ℝ} (hD : 0<D) (c x : Plane) (R : ℝ) :
    Integrable (fun y => inverseDiskKernel D (x-y)*diskGradient u c R y) := by
  obtain ⟨C,hC,hC'⟩ := diskGradient_bounded hu c R
  have hmp : MeasurePreserving (fun y : Plane => x-y) volume volume := by
    have := (measurePreserving_add_left (volume:Measure Plane) x).comp
      (Measure.measurePreserving_neg (volume:Measure Plane))
    simpa [sub_eq_add_neg,Function.comp_def] using this
  have hi := hmp.integrable_comp_of_integrable (inverseDiskKernel_integrable hD)
  refine (hi.const_mul C).mono'
    (((inverseDiskKernel_measurable D).comp (measurable_const.sub measurable_id)).mul
      (diskGradient_measurable hu c R)).aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_mul, Real.norm_of_nonneg (inverseDiskKernel_nonneg D _),
    Real.norm_of_nonneg (diskGradient_nonneg u c R _)]
  exact by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hC' y) (inverseDiskKernel_nonneg D (x-y))

theorem ofReal_gradientKernel_integral {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    {D : ℝ} (hD : 0<D) (c x : Plane) (R : ℝ) :
    ENNReal.ofReal (∫ y, inverseDiskKernel D (x-y)*diskGradient u c R y) =
      planarConv (fun y => ENNReal.ofReal (inverseDiskKernel D y))
        (fun y => ENNReal.ofReal (diskGradient u c R y)) x := by
  rw [ofReal_integral_eq_lintegral_ofReal (gradientKernel_product_integrable hu hD c x R)
    (Filter.Eventually.of_forall fun y => mul_nonneg (inverseDiskKernel_nonneg D _) (diskGradient_nonneg u c R _))]
  unfold planarConv
  apply lintegral_congr
  intro y
  exact ENNReal.ofReal_mul (inverseDiskKernel_nonneg D _)

theorem inverseDiskKernel_power_integral {D p : ℝ} (hD : 0<D) (hp : 0<p) (hp' : p<2) :
    (∫⁻ x, (ENNReal.ofReal (inverseDiskKernel D x))^p) =
      ENNReal.ofReal (surfaceMass*(D^(2-p)/(2-p))) := by
  have he : (fun x => (ENNReal.ofReal (inverseDiskKernel D x))^p) =
      (ball (0:Plane) D).indicator (fun x => ENNReal.ofReal (‖x‖^(-p))) := by
    funext x
    by_cases hx : x∈ball (0:Plane) D
    · rw [inverseDiskKernel,indicator_of_mem hx,indicator_of_mem hx,
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (norm_nonneg x)) hp.le]
      congr 1
      rw [← Real.rpow_neg_one ‖x‖,← Real.rpow_mul (norm_nonneg x),neg_one_mul]
    · rw [inverseDiskKernel,indicator_of_notMem hx,indicator_of_notMem hx,ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos hp]
  rw [he,lintegral_indicator measurableSet_ball,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_rpow hD hp')
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _),
    integral_norm_rpow hD hp']

theorem diskGradient_square_integral {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (c : Plane) (D : ℝ) :
    (∫⁻ x, (ENNReal.ofReal (diskGradient u c D x))^(2:ℝ)) =
      ENNReal.ofReal (∫ x in ball c D, (gradientMagnitude u x)^2) := by
  have he : (fun x => (ENNReal.ofReal (diskGradient u c D x))^(2:ℝ)) =
      (ball c D).indicator (fun x => ENNReal.ofReal ((gradientMagnitude u x)^2)) := by
    funext x
    by_cases hx : x∈ball c D
    · rw [diskGradient,indicator_of_mem hx,indicator_of_mem hx,
        ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ gradientMagnitude u x from norm_nonneg _) (by norm_num : 0≤(2:ℝ)), Real.rpow_two]
    · simp [diskGradient,indicator_of_notMem hx]
  rw [he,lintegral_indicator measurableSet_ball,
    ← ofReal_integral_eq_lintegral_ofReal (f:=fun x : Plane => (gradientMagnitude u x)^2)
      (continuous_integrableOn_ball (show Continuous (fun x : Plane => (gradientMagnitude u x)^2) from
        (gradientMagnitude_continuous hu).pow 2) c D)
      (Filter.Eventually.of_forall fun x => sq_nonneg (gradientMagnitude u x))]

def diskDirichletEnergy (u : Plane → ℝ) (c : Plane) (R : ℝ) : ℝ :=
  ∫ y in ball c (3*R), (gradientMagnitude u y)^2

theorem diskDirichletEnergy_nonneg (u : Plane → ℝ) (c : Plane) (R : ℝ) :
    0 ≤ diskDirichletEnergy u c R := integral_nonneg fun _ => sq_nonneg _

/-- The derivative norm is the actual Euclidean squared gradient in the
canonical coordinate basis. -/
theorem gradientMagnitude_sq_eq_gradSq (u : Plane → ℝ) (x : Plane) :
    (gradientMagnitude u x)^2 =
      TruthMines.Core.Analysis.EllipticRegularity.Frequency.gradSq u x := by
  unfold gradientMagnitude TruthMines.Core.Analysis.EllipticRegularity.Frequency.gradSq
    TruthMines.Core.Analysis.EllipticRegularity.partialDeriv
  simpa [TruthMines.Core.Analysis.EllipticRegularity.stdBasis,EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 2) ℝ).norm_dual (fderiv ℝ u x)

theorem diskDirichletEnergy_eq_gradSq (u : Plane → ℝ) (c : Plane) (R : ℝ) :
    diskDirichletEnergy u c R =
      ∫ x in ball c (3*R), TruthMines.Core.Analysis.EllipticRegularity.Frequency.gradSq u x := by
  unfold diskDirichletEnergy
  apply setIntegral_congr_fun measurableSet_ball
  intro x _
  exact gradientMagnitude_sq_eq_gradSq u x

def diskKernelPowerMass (R q : ℝ) : ℝ :=
  surfaceMass*((2*R)^(2-youngExponent q)/(2-youngExponent q))

/-- Exact Young moment bound prior to simplifying its constants. -/
theorem diskMean_moment_le_exact {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    {R : ℝ} (hR : 0<R) (c : Plane) {q : ℝ} (hq : 2≤q) :
    (∫ x in ball c R, |u x-diskMean u c R|^q) ≤
      (4/surfaceMass)^q * (diskKernelPowerMass R q)^(q/2+1) *
        (diskDirichletEnergy u c R)^(q/2) := by
  let K (x : Plane) := ENNReal.ofReal (inverseDiskKernel (2*R) x)
  let f (x : Plane) := ENNReal.ofReal (diskGradient u c (3*R) x)
  let A := diskKernelPowerMass R q
  let B := diskDirichletEnergy u c R
  let C := 4/surfaceMass
  have hC : 0≤C := div_nonneg (by norm_num) surfaceMass_pos.le
  have hD : 0<2*R := by positivity
  have hA : 0≤A := by
    dsimp [A,diskKernelPowerMass]
    exact mul_nonneg surfaceMass_pos.le (div_nonneg (Real.rpow_nonneg hD.le _)
      (sub_nonneg.mpr (youngExponent_lt_two hq).le))
  have hB : 0≤B := diskDirichletEnergy_nonneg _ _ _
  have hK : Measurable K := (inverseDiskKernel_measurable _).ennreal_ofReal
  have hf : Measurable f := (diskGradient_measurable hu _ _).ennreal_ofReal
  have hpt : ∀ x∈ball c R, ENNReal.ofReal (|u x-diskMean u c R|^q) ≤
      (ENNReal.ofReal C)^q * (planarConv K f x)^q := by
    intro x hx
    have h := ENNReal.ofReal_le_ofReal (diskMean_deviation_le_kernel hu hR hx)
    rw [ENNReal.ofReal_mul hC, ofReal_gradientKernel_integral hu hD c x (3*R)] at h
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (u x-diskMean u c R)) (by linarith : 0≤q)]
    exact (ENNReal.rpow_le_rpow h (by linarith)).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ (by linarith))
  have hi : IntegrableOn (fun x => |u x-diskMean u c R|^q) (ball c R) := by
    apply continuous_integrableOn_ball
    exact (hu.continuous.sub continuous_const).abs.rpow_const (fun _ => Or.inr (by linarith))
  have hY := planarConv_young_rpow hK hf hq
  have hbound : ENNReal.ofReal (∫ x in ball c R, |u x-diskMean u c R|^q) ≤
      ENNReal.ofReal (C^q*A^(q/2+1)*B^(q/2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)]
    calc
      _ ≤ ∫⁻ x in ball c R, (ENNReal.ofReal C)^q * (planarConv K f x)^q :=
        setLIntegral_mono' measurableSet_ball hpt
      _ ≤ ∫⁻ x, (ENNReal.ofReal C)^q * (planarConv K f x)^q :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = (ENNReal.ofReal C)^q * ∫⁻ x, (planarConv K f x)^q :=
        lintegral_const_mul'' _ ((planarConv_measurable hK hf).pow_const q).aemeasurable
      _ ≤ (ENNReal.ofReal C)^q *
        (ENNReal.ofReal A)^(q/2+1)*(ENNReal.ofReal B)^(q/2) := by
        rw [show (∫⁻ x, K x^youngExponent q)=ENNReal.ofReal A from
          inverseDiskKernel_power_integral hD (youngExponent_pos hq) (youngExponent_lt_two hq),
          show (∫⁻ y, f y^(2:ℝ))=ENNReal.ofReal B from diskGradient_square_integral hu c (3*R)] at hY
        rw [mul_assoc]
        exact mul_le_mul_right hY _
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg hC (by linarith : 0≤q),
          ENNReal.ofReal_rpow_of_nonneg hA (by linarith : 0≤q/2+1),
          ENNReal.ofReal_rpow_of_nonneg hB (by linarith : 0≤q/2),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hC _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg hA _))]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤C^q*A^(q/2+1)*B^(q/2))).mp hbound

private theorem nat_le_two_pow (k : ℕ) : k ≤ 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h : 0<2^k := pow_pos (by decide) _
    omega

def diskMomentConstant (R : ℝ) : ℝ :=
  (4/surfaceMass)*(2*max surfaceMass 1*max ((2*R)^2) 1)

theorem diskMomentConstant_pos (R : ℝ) : 0 < diskMomentConstant R := by
  unfold diskMomentConstant
  have h₁ : 0 < max surfaceMass 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h₂ : 0 < max ((2*R)^2) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact mul_pos (div_pos (by norm_num) surfaceMass_pos) (by positivity)

private theorem kernelPowerMass_moment {R : ℝ} (hR : 0<R) {k : ℕ} (hk : 2≤k) :
    (diskKernelPowerMass R k)^((k:ℝ)/2+1) ≤
      (2*max surfaceMass 1*max ((2*R)^2) 1*Real.sqrt k)^k := by
  let t : ℝ := k
  let M := max surfaceMass 1
  let N := max ((2*R)^2) 1
  let D := 2*R
  have ht : 2≤t := by dsimp [t]; exact_mod_cast hk
  have ht0 : 0<t := by linarith
  have hM : 1≤M := le_max_right _ _
  have hN : 1≤N := le_max_right _ _
  have hD : 0<D := by dsimp [D]; positivity
  have hformula : diskKernelPowerMass R k =
      (surfaceMass*(t+2)/4)*D^(4/(t+2)) := by
    unfold diskKernelPowerMass youngExponent
    change surfaceMass*(D^(2-2*t/(t+2))/(2-2*t/(t+2))) = _
    rw [show 2-2*t/(t+2)=4/(t+2) by field_simp; ring]
    field_simp
  have ha : 0≤surfaceMass*(t+2)/4 := div_nonneg (mul_nonneg surfaceMass_pos.le (by linarith)) (by norm_num)
  have ha' : surfaceMass*(t+2)/4 ≤ M*t := by
    calc
      _ = surfaceMass*((t+2)/4) := by ring
      _ ≤ M*((t+2)/4) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hM)
  have hA : (diskKernelPowerMass R k)^(t/2+1) =
      (surfaceMass*(t+2)/4)^(t/2+1)*D^2 := by
    rw [hformula,Real.mul_rpow ha (Real.rpow_nonneg hD.le _),← Real.rpow_mul hD.le,
      show 4/(t+2)*(t/2+1)=2 by field_simp; ring,Real.rpow_two]
  rw [hA]
  have htk : t≤(2:ℝ)^k := by dsimp [t]; exact_mod_cast nat_le_two_pow k
  have hsqrt : t^(t/2)=(Real.sqrt t)^k := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul ht0.le]
    congr 1
    dsimp [t]
    ring
  have hMpow : M^(t/2+1)≤M^k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  have hNpow : D^2≤N^k := by
    calc
      _ ≤ N := le_max_left _ _
      _ ≤ N^k := by
        rw [← Real.rpow_natCast]
        calc N = N^(1:ℝ) := (Real.rpow_one N).symm
             _ ≤ N^(k:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  calc
    _ ≤ (M*t)^(t/2+1)*D^2 := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ha ha' (by linarith)) (sq_nonneg D)
    _ = (M^(t/2+1)*t^(t/2)*t)*D^2 := by
      rw [Real.mul_rpow (zero_le_one.trans hM) ht0.le,Real.rpow_add ht0,Real.rpow_one]; ring
    _ ≤ (M^k*(Real.sqrt t)^k*(2:ℝ)^k)*N^k := by
      rw [hsqrt]
      gcongr
    _ = _ := by
      change M^k* (Real.sqrt (k:ℝ))^k*2^k*N^k =
        (2*M*N*Real.sqrt (k:ℝ))^k
      simp only [mul_pow]
      ring

/-- The genuine disk L^k moment bound with square-root growth in k. -/
theorem diskMean_moment_le {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    {R : ℝ} (hR : 0<R) (c : Plane) {k : ℕ} (hk : 2≤k) :
    (∫ x in ball c R, |u x-diskMean u c R|^k) ≤
      (diskMomentConstant R * Real.sqrt k * Real.sqrt (diskDirichletEnergy u c R))^k := by
  have h := diskMean_moment_le_exact hu hR c (q:=(k:ℝ)) (by exact_mod_cast hk)
  simp_rw [Real.rpow_natCast] at h
  have hG := diskDirichletEnergy_nonneg u c R
  have hs : (diskDirichletEnergy u c R)^((k:ℝ)/2) =
      (Real.sqrt (diskDirichletEnergy u c R))^k := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hG]
    congr 1
    ring
  rw [hs] at h
  refine h.trans ?_
  calc
    _ ≤ (4/surfaceMass)^k *
        (2*max surfaceMass 1*max ((2*R)^2) 1*Real.sqrt k)^k *
        (Real.sqrt (diskDirichletEnergy u c R))^k := by
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul_of_nonneg_left (kernelPowerMass_moment hR hk)
          (pow_nonneg (div_nonneg (by norm_num) surfaceMass_pos.le) _)
      · positivity
    _ = _ := by simp only [diskMomentConstant,mul_pow]; ring

/-- The moment estimate on a local open disk, using the actual local
Fréchet derivative and no global smooth extension as a premise. -/
theorem diskMean_local_moment_le {u : Plane → ℝ} {R S : ℝ}
    (hR : 0<R) (hRS : 3*R<S) (c : Plane) (hu : ContDiffOn ℝ ∞ u (ball c S))
    {k : ℕ} (hk : 2≤k) :
    (∫ x in ball c R, |u x-diskMean u c R|^k) ≤
      (diskMomentConstant R * Real.sqrt k * Real.sqrt (diskDirichletEnergy u c R))^k := by
  obtain ⟨v,hv,he,_⟩ := exists_smooth_disk_extension (by positivity : 0<3*R) hRS hu
  have hsub : ball c R ⊆ ball c (3*R) := ball_subset_ball (by linarith)
  have hm : diskMean v c R = diskMean u c R := by
    unfold diskMean
    congr 1
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    exact he (ball_subset_closedBall (hsub hx))
  have hg : diskDirichletEnergy v c R = diskDirichletEnergy u c R := by
    unfold diskDirichletEnergy
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    have hEq : v =ᶠ[𝓝 x] u := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact he (ball_subset_closedBall hy)
    have hf : fderiv ℝ v x = fderiv ℝ u x := hEq.fderiv_eq
    change ‖fderiv ℝ v x‖^2 = ‖fderiv ℝ u x‖^2
    rw [hf]
  have h := diskMean_moment_le hv hR c hk
  rw [hm,hg] at h
  convert h using 1
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  change |u x-diskMean u c R|^k = |v x-diskMean u c R|^k
  rw [he (ball_subset_closedBall (hsub hx))]

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
