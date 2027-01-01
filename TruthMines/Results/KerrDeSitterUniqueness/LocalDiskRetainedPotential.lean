/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskRetainedCentered

/-! # Local L³ bound for the retained-disc potential

The arbitrary additive constants in the two fields are not bounded by
assumption. A tangent-line form of Jensen's inequality on the same
inner disk bounds their exponential prefactor by the actual L¹ mass.
The centered exponential bounds then control the true cubic integral.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- The actual multiplicative potential, with its possibly varying prefactor. -/
def retainedDiskPotential (W a F : Plane → ℝ) (k : ℝ) (x : Plane) : ℝ :=
  k*Real.exp (2*(W x-a x+F x))

private theorem retainedDiskPotential_nonneg {W a F : Plane → ℝ} {k : ℝ}
    (hk : 0 ≤ k) (x : Plane) : 0 ≤ retainedDiskPotential W a F k x :=
  mul_nonneg hk (Real.exp_pos _).le

private theorem retained_half_energy_le {a : Plane → ℝ}
    (ha : ContDiffOn ℝ ∞ a (ball (0:Plane) 4)) :
    diskDirichletEnergy a 0 (1/2) ≤
      ∫ x in ball (0:Plane) 3, (gradientMagnitude a x)^2 := by
  obtain ⟨v,hv,he,_⟩ := exists_smooth_disk_extension
    (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)<4) ha
  have hderiv (x : Plane) (hx : x ∈ ball (0:Plane) 3) :
      gradientMagnitude v x = gradientMagnitude a x := by
    have H : v =ᶠ[𝓝 x] a := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact he (ball_subset_closedBall hy)
    exact congrArg norm H.fderiv_eq
  have hsub : ball (0:Plane) (3*(1/2)) ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  have heq : diskDirichletEnergy a 0 (1/2) = diskDirichletEnergy v 0 (1/2) := by
    unfold diskDirichletEnergy
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    change gradientMagnitude a x ^ 2 = gradientMagnitude v x ^ 2
    rw [hderiv x (hsub hx)]
  rw [heq,diskDirichletEnergy]
  refine (setIntegral_mono_set
    (continuous_integrableOn_ball ((gradientMagnitude_continuous hv).pow 2) 0 3)
    (Eventually.of_forall fun x => sq_nonneg (gradientMagnitude v x))
    (Eventually.of_forall hsub)).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  change gradientMagnitude v x ^ 2 = gradientMagnitude a x ^ 2
  rw [hderiv x hx]

/-- Small-disc estimate with actual superharmonic source and actual
gradient energies. The two arbitrary means are not assumed bounded. -/
theorem retainedDiskPotential_cubic_bound {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ ε>0, ∃ C≥0, ∀ (W a F : Plane → ℝ) (k : ℝ),
      0 ≤ k →
      ContDiffOn ℝ ∞ W (ball (0:Plane) 4) →
      ContDiffOn ℝ ∞ a (ball (0:Plane) 4) →
      (∀ x ∈ ball (0:Plane) 3, |F x| ≤ B) →
      (∀ x ∈ ball (0:Plane) 3, Laplacian.laplacian W x ≤ 0) →
      (∫ x in ball (0:Plane) 3, -Laplacian.laplacian W x) ≤ ε →
      (∫ x in ball (0:Plane) 3, gradientMagnitude W x) ≤ 1 →
      (∫ x in ball (0:Plane) 3, (gradientMagnitude a x)^2) ≤ ε →
      IntegrableOn (retainedDiskPotential W a F k) (ball (0:Plane) 3) →
      (∫ x in ball (0:Plane) 3, retainedDiskPotential W a F k x) ≤ A*ε →
      IntegrableOn (fun x => retainedDiskPotential W a F k x ^ 3) (ball (0:Plane) (1/2)) ∧
        (∫ x in ball (0:Plane) (1/2), retainedDiskPotential W a F k x ^ 3) ≤ C := by
  let D := 12*diskMomentConstant (1/2)*Real.exp 1
  have hD : 0 < D := mul_pos (mul_pos (by norm_num) (diskMomentConstant_pos _)) (Real.exp_pos _)
  let ε := min 1 (min (surfaceMass/24) ((1/(2*D))^2))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min
    (div_pos surfaceMass_pos (by norm_num)) (sq_pos_of_pos (by positivity)))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεs : ε ≤ surfaceMass/24 := (min_le_right _ _).trans (min_le_left _ _)
  have hεD : ε ≤ (1/(2*D))^2 := (min_le_right _ _).trans (min_le_right _ _)
  let V := volume.real (ball (0:Plane) (1/2))
  have hV : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num : (0:ℝ)<1/2)).ne'
      measure_ball_lt_top.ne
  let K := A*Real.exp (2*B)/V
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hA (Real.exp_pos _).le) hV.le
  let C := (K^3*Real.exp (6*B)/2)*(retainedWExpConstant 12+(2*V+1))
  have hExpB : 0 ≤ Real.exp (6*B) :=
    zero_le_one.trans (Real.one_le_exp (mul_nonneg (by norm_num) hB))
  have hC : 0 ≤ C := mul_nonneg
    (div_nonneg (mul_nonneg (pow_nonneg hK 3) hExpB) (by norm_num))
    (add_nonneg (retainedWExpConstant_nonneg _) (by positivity))
  refine ⟨ε,hε,C,hC,?_⟩
  intro W a F k hk hW ha hF hneg hsource hgrad hEa hQI hQ
  let Q := retainedDiskPotential W a F k
  let w := fun x => W x-diskMean W 0 (1/2)
  let p := fun x => a x-diskMean a 0 (1/2)
  let q₀ := k*Real.exp (2*(diskMean W 0 (1/2)-diskMean a 0 (1/2)))
  have hq₀ : 0 ≤ q₀ := mul_nonneg hk (Real.exp_pos _).le
  let μ := (volume : Measure Plane).restrict (ball (0:Plane) (1/2))
  have hsub : ball (0:Plane) (1/2) ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  have hsub' : closedBall (0:Plane) (1/2) ⊆ ball 0 4 := by
    intro x hx
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by norm_num))
  have hW12 : 12*(∫ x in ball (0:Plane) 3, -Laplacian.laplacian W x) ≤ surfaceMass/2 := by
    linarith [hsource.trans hεs]
  obtain ⟨hWI,hWB⟩ := retainedW_centered_exponential (s:=12) (by norm_num) hW hneg hgrad hW12
  have hEs : diskDirichletEnergy a 0 (1/2) ≤ (1/(2*D))^2 :=
    (retained_half_energy_le ha).trans (hEa.trans hεD)
  have hsmall : 12*diskMomentConstant (1/2)*Real.sqrt (diskDirichletEnergy a 0 (1/2))*
      Real.exp 1 ≤ 1/2 := by
    have H := Real.sqrt_le_sqrt hEs
    rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity : 0≤1/(2*D))] at H
    calc
      _ = D*Real.sqrt (diskDirichletEnergy a 0 (1/2)) := by unfold D; ring
      _ ≤ D*(1/(2*D)) := mul_le_mul_of_nonneg_left H hD.le
      _ = _ := by field_simp [hD.ne']
  obtain ⟨hAI,hAB⟩ := diskMean_local_exponential_le (u:=a) (R:=1/2) (S:=4) (s:=12)
    (by norm_num) (by norm_num) (by norm_num) 0 ha hsmall
  have hQinner : Integrable Q μ := hQI.mono_set hsub
  have hQIbound : (∫ x,Q x ∂μ) ≤ A := by
    refine (setIntegral_mono_set hQI
      (Eventually.of_forall (retainedDiskPotential_nonneg hk)) (Eventually.of_forall hsub)).trans ?_
    exact hQ.trans (by simpa using mul_le_mul_of_nonneg_left hε1 hA)
  have hwI : Integrable w μ :=
    (((hW.continuousOn.mono hsub').sub continuousOn_const).integrableOn_compact
      (isCompact_closedBall 0 (1/2))).mono_set ball_subset_closedBall
  have hpI : Integrable p μ :=
    (((ha.continuousOn.mono hsub').sub continuousOn_const).integrableOn_compact
      (isCompact_closedBall 0 (1/2))).mono_set ball_subset_closedBall
  have hW0 : (∫ x,w x ∂μ)=0 := diskMean_centered_integral_zero (by norm_num)
    ((hW.continuousOn.mono hsub').integrableOn_compact (isCompact_closedBall 0 (1/2)) |>.mono_set
      ball_subset_closedBall)
  have hA0 : (∫ x,p x ∂μ)=0 := diskMean_centered_integral_zero (by norm_num)
    ((ha.continuousOn.mono hsub').integrableOn_compact (isCompact_closedBall 0 (1/2)) |>.mono_set
      ball_subset_closedBall)
  have hV' : μ.real univ = V := measureReal_restrict_apply_univ _
  have hQeq (x : Plane) : Q x = q₀*Real.exp (2*(w x-p x+F x)) := by
    unfold Q retainedDiskPotential q₀ w p
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  -- Jensen's tangent inequality on the inner disk with zero centered means.
  let J (x : Plane) := q₀*Real.exp (-2*B)*(1+2*(w x-p x))
  have hJ : Integrable J μ :=
    ((integrableOn_const (C:=(1:ℝ)) measure_ball_lt_top.ne).add
      ((hwI.sub hpI).const_mul 2)).const_mul _
  have hJle (x : Plane) (hx : x ∈ ball (0:Plane) (1/2)) : J x ≤ Q x := by
    have hFx := (abs_le.mp (hF x (hsub hx))).1
    calc
      _ ≤ q₀*Real.exp (-2*B)*Real.exp (2*(w x-p x)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [Real.add_one_le_exp (2*(w x-p x))]
      _ = q₀*Real.exp (-2*B+2*(w x-p x)) := by rw [mul_assoc,← Real.exp_add]
      _ ≤ _ := by
        rw [hQeq]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hq₀
  have hJint : (∫ x,J x ∂μ) = q₀*Real.exp (-2*B)*V := by
    unfold J
    have hi₁ : Integrable (fun _ : Plane => (1:ℝ)) μ :=
      integrableOn_const measure_ball_lt_top.ne
    have hi₂ : Integrable (fun x => 2*(w x-p x)) μ := (hwI.sub hpI).const_mul 2
    rw [integral_const_mul,integral_add hi₁ hi₂,integral_const,hV',smul_eq_mul,
      integral_const_mul,integral_sub hwI hpI,hW0,hA0]
    ring
  have hJbound : q₀*Real.exp (-2*B)*V ≤ A := by
    rw [← hJint]
    exact (integral_mono_ae hJ hQinner (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hJle x hx)).trans hQIbound
  have hfactor : q₀ ≤ K := by
    have H := (le_div_iff₀ hV).mpr hJbound
    rw [show -2*B=-(2*B) by ring,Real.exp_neg,← div_eq_mul_inv] at H
    have H' := (div_le_iff₀ (Real.exp_pos (2*B))).mp H
    unfold K
    convert H' using 1
    ring
  -- At order six use 2xy ≤ x²+y², i.e. the two-factor Hölder bound.
  let E (x : Plane) := (K^3*Real.exp (6*B)/2)*
      (Real.exp (12*w x)+Real.exp (12*|p x|))
  have hEI : Integrable E μ := (hWI.add hAI).const_mul _
  have hpt (x : Plane) (hx : x ∈ ball (0:Plane) (1/2)) : Q x^3 ≤ E x := by
    have hFx := (abs_le.mp (hF x (hsub hx))).2
    have hpow : Q x^3 = q₀^3*Real.exp (6*(w x-p x+F x)) := by
      rw [hQeq,mul_pow,← Real.exp_nat_mul]
      congr 2
      norm_num
      ring
    have hExpo : Real.exp (6*(w x-p x+F x)) ≤
        Real.exp (6*B)*Real.exp (6*w x)*Real.exp (6*|p x|) := by
      rw [← Real.exp_add,← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [neg_le_abs (p x)])
    have hAM : Real.exp (6*w x)*Real.exp (6*|p x|) ≤
        (Real.exp (12*w x)+Real.exp (12*|p x|))/2 := by
      have H := sq_nonneg (Real.exp (6*w x)-Real.exp (6*|p x|))
      rw [show Real.exp (12*w x)=Real.exp (6*w x)^2 by rw [← Real.exp_nat_mul]; congr 1; norm_num; ring,
        show Real.exp (12*|p x|)=Real.exp (6*|p x|)^2 by rw [← Real.exp_nat_mul]; congr 1; norm_num; ring]
      nlinarith
    calc
      _ = q₀^3*Real.exp (6*(w x-p x+F x)) := hpow
      _ ≤ K^3*Real.exp (6*(w x-p x+F x)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq₀ hfactor 3) (Real.exp_pos _).le
      _ ≤ K^3*(Real.exp (6*B)*Real.exp (6*w x)*Real.exp (6*|p x|)) :=
        mul_le_mul_of_nonneg_left hExpo (by positivity)
      _ = (K^3*Real.exp (6*B))*(Real.exp (6*w x)*Real.exp (6*|p x|)) := by ring
      _ ≤ _ := by
        unfold E
        have H := mul_le_mul_of_nonneg_left hAM (by positivity : 0≤K^3*Real.exp (6*B))
        convert H using 1
        ring
  have hQI3 : Integrable (fun x => Q x^3) μ := by
    apply hEI.mono' (hQinner.aestronglyMeasurable.pow 3)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    change ‖Q x^3‖ ≤ E x
    rw [Real.norm_of_nonneg (show 0 ≤ Q x^3 from pow_nonneg (retainedDiskPotential_nonneg hk x) 3)]
    exact hpt x hx
  refine ⟨hQI3,?_⟩
  change (∫ x,Q x^3 ∂μ) ≤ C
  calc
    _ ≤ ∫ x,E x ∂μ := integral_mono_ae hQI3 hEI (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hpt x hx)
    _ ≤ _ := by
      unfold E C
      rw [integral_const_mul,integral_add hWI hAI]
      exact mul_le_mul_of_nonneg_left (add_le_add hWB hAB) (by positivity)

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
