/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHorizonAtom

/-! # Area-only subcritical logarithmic potential bound

Extend the Jensen argument of LocalDiskLogJensen to every radial
inverse-power exponent p₀ strictly below the planar integrability
threshold 2, using the genuine polar integral. This gives an exponent
strictly greater than 2 for the exponential of a sequence whose source
mass is strictly below 2π. No analogous line exponent is asserted.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def subcriticalAreaMajorant (D p0 : ℝ) (x : Plane) : ℝ :=
  1+D^p0*‖x‖^(-p0)

private theorem subcriticalAreaMajorant_nonneg {D p0 : ℝ} (hD : 0≤D) (x : Plane) :
    0≤subcriticalAreaMajorant D p0 x := by unfold subcriticalAreaMajorant; positivity

private theorem subcriticalAreaMajorant_ge_one {D p0 : ℝ} (hD : 0≤D) (x : Plane) :
    1≤subcriticalAreaMajorant D p0 x := by
  unfold subcriticalAreaMajorant
  exact le_add_of_nonneg_right (by positivity)

private theorem subcriticalAreaMajorant_measurable (D p0 : ℝ) :
    Measurable (subcriticalAreaMajorant D p0) := by unfold subcriticalAreaMajorant; fun_prop

private theorem subcriticalAreaMajorant_integrableOn {D p0 : ℝ}
    (hD : 0<D) (hp0 : p0<2) :
    IntegrableOn (subcriticalAreaMajorant D p0) (ball 0 D) := by
  unfold subcriticalAreaMajorant
  exact (integrableOn_const (measure_ball_lt_top.ne)).add
    ((integrableOn_norm_rpow hD (p:=p0) hp0).const_mul _)

/-- The exact planar radial integral, finite even when the exponent is
above the corresponding one-dimensional threshold. -/
theorem subcriticalAreaMajorant_integral {D p0 : ℝ} (hD : 0<D) (hp0 : p0<2) :
    (∫ x in ball (0:Plane) D, subcriticalAreaMajorant D p0 x) =
    (volume : Measure Plane).real (ball 0 D) +
      D^p0*(surfaceMass*(D^(2-p0)/(2-p0))) := by
  unfold subcriticalAreaMajorant
  rw [integral_add (integrableOn_const measure_ball_lt_top.ne)
    ((integrableOn_norm_rpow hD (p:=p0) hp0).const_mul _),
    integral_const_mul, integral_norm_rpow hD hp0]
  simp

private theorem exp_diskLog_le_subcritical_majorant {D p p0 : ℝ}
    (hD : 0<D) (hp : p≤p0) {x : Plane} (hx : x∈ball 0 D) :
    Real.exp (p*diskLog D x) ≤ subcriticalAreaMajorant D p0 x := by
  by_cases hz : x=0
  · simp [diskLog, hz]
    exact subcriticalAreaMajorant_ge_one hD.le _
  have hn := norm_pos_iff.mpr hz
  calc
    _ ≤ Real.exp (p0*diskLog D x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hp (diskLog_nonneg hD hx))
    _ = D^p0*‖x‖^(-p0) := by
      unfold diskLog
      rw [mul_comm, ← Real.rpow_def_of_pos (div_pos hD hn),
        Real.div_rpow hD.le hn.le, Real.rpow_neg hn.le, div_eq_mul_inv]
    _ ≤ _ := by unfold subcriticalAreaMajorant; linarith

private theorem subcritical_diskLog_bound {D p0 : ℝ} (hD : 0<D) (hp0 : 0<p0)
    {x : Plane} (hx : x∈ball 0 D) :
    diskLog D x ≤ (1/p0)*subcriticalAreaMajorant D p0 x := by
  have h := Real.add_one_le_exp (p0*diskLog D x)
  have h' := exp_diskLog_le_subcritical_majorant hD (p:=p0) le_rfl hx
  rw [one_div,inv_mul_eq_div]
  exact (le_div_iff₀ hp0).2 (by linarith)

private theorem subcritical_exp_logPotential_le_average (ν : Measure Plane) [IsFiniteMeasure ν] [NeZero ν]
    {D s p0 : ℝ} (hD : 0 < D) (hs : 0 ≤ s) (hp0 : 0<p0)
    (hsmall : s * ν.real univ ≤ p0 * surfaceMass) (x : Plane)
    (hx : ∀ᵐ y ∂ν, y-x ∈ ball 0 D)
    (hi : Integrable (fun y => subcriticalAreaMajorant D p0 (y-x)) ν) :
    Real.exp (s / surfaceMass * (∫ y, diskLog D (y-x) ∂ν)) ≤
      (ν.real univ)⁻¹ * ∫ y, subcriticalAreaMajorant D p0 (y-x) ∂ν := by
  let M := ν.real univ
  let p := s*M/surfaceMass
  have hM : 0 < M := ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (NeZero.ne ν))
    (measure_ne_top ν univ)
  have hp : 0 ≤ p := div_nonneg (mul_nonneg hs hM.le) surfaceMass_pos.le
  have hp' : p ≤ p0 := by
    apply (div_le_iff₀ surfaceMass_pos).2
    dsimp [p,M]
    linarith
  have hm : Measurable (fun y => diskLog D (y-x)) :=
    Real.measurable_log.comp (measurable_const.div (continuous_norm.comp
      (continuous_id.sub continuous_const)).measurable)
  have hl : Integrable (fun y => diskLog D (y-x)) ν := by
    apply (hi.const_mul (1/p0)).mono' hm.aestronglyMeasurable
    filter_upwards [hx] with y hy
    simpa [Real.norm_eq_abs,abs_of_nonneg (diskLog_nonneg hD hy)] using subcritical_diskLog_bound hD hp0 hy
  have he : Integrable (fun y => Real.exp (p*diskLog D (y-x))) ν := by
    apply hi.mono' (Real.continuous_exp.measurable.comp (measurable_const.mul hm)).aestronglyMeasurable
    filter_upwards [hx] with y hy
    simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using exp_diskLog_le_subcritical_majorant hD hp' hy
  have hj := convexOn_exp.map_average_le (μ:=ν)
    (f:=fun y => p*diskLog D (y-x)) Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => mem_univ _) (hl.const_mul p) he
  rw [average_eq, average_eq, integral_const_mul, smul_eq_mul, smul_eq_mul] at hj
  have hcoef : (ν.real univ)⁻¹ * (p * ∫ y, diskLog D (y-x) ∂ν) =
      s/surfaceMass*(∫ y, diskLog D (y-x) ∂ν) := by
    dsimp [p,M] at *
    field_simp [hM.ne',surfaceMass_pos.ne']
  rw [hcoef] at hj
  refine hj.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hM.le))
  apply integral_mono_ae he hi
  filter_upwards [hx] with y hy
  exact exp_diskLog_le_subcritical_majorant hD hp' hy

private theorem subcritical_exponential_integral_of_log_bound {α : Type*} [MeasurableSpace α]
    (μtarget : Measure α) [IsFiniteMeasure μtarget] (ν : Measure Plane) [IsFiniteMeasure ν]
    {D s A C p0 : ℝ} (hD : 0 < D) (hs : 0 ≤ s) (hp0 : 0<p0)
    (hsmall : s * ν.real univ ≤ p0*surfaceMass)
    (z : α → Plane) (hz : Measurable z) (Q : α → ℝ) (hQ : Measurable Q)
    (hμtargetmass : μtarget.real univ ≤ C)
    (hpoint : ∀ᵐ t ∂μtarget, (∀ᵐ y ∂ν, y-z t ∈ ball 0 D) ∧
      Q t ≤ A+(∫ y, diskLog D (y-z t) ∂ν)/surfaceMass)
    (hsource : ∀ᵐ y ∂ν, Integrable (fun t => subcriticalAreaMajorant D p0 (y-z t)) μtarget ∧
      (∫ t, subcriticalAreaMajorant D p0 (y-z t) ∂μtarget) ≤ C) :
    Integrable (fun t => Real.exp (s*Q t)) μtarget ∧
      (∫ t, Real.exp (s*Q t) ∂μtarget) ≤ Real.exp (s*A)*C := by
  by_cases hν : ν=0
  · subst ν
    have hle : ∀ᵐ t ∂μtarget, Real.exp (s*Q t) ≤ Real.exp (s*A) := by
      filter_upwards [hpoint] with t ht
      have hq : Q t ≤ A := by simpa using ht.2
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq hs)
    have hi : Integrable (fun t => Real.exp (s*Q t)) μtarget := by
      apply (integrable_const (Real.exp (s*A))).mono'
        (Real.continuous_exp.measurable.comp (measurable_const.mul hQ)).aestronglyMeasurable
      filter_upwards [hle] with t ht
      simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using ht
    refine ⟨hi,?_⟩
    calc
      _ ≤ ∫ t, Real.exp (s*A) ∂μtarget := integral_mono_ae hi (integrable_const _) hle
      _ = Real.exp (s*A)*μtarget.real univ := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hμtargetmass (Real.exp_pos _).le
  let : NeZero ν := ⟨hν⟩
  let F (p : Plane × α) := subcriticalAreaMajorant D p0 (p.1-z p.2)
  have hF : Measurable F := (subcriticalAreaMajorant_measurable D p0).comp
    (measurable_fst.sub (hz.comp measurable_snd))
  have hi : Integrable F (ν.prod μtarget) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    refine ⟨hsource.mono fun y hy => hy.1,?_⟩
    apply (integrable_const C).mono' hF.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards [hsource] with y hy
    have he : (∫ t, ‖F (y,t)‖ ∂μtarget) = ∫ t, subcriticalAreaMajorant D p0 (y-z t) ∂μtarget := by
      apply integral_congr_ae
      filter_upwards with t
      change ‖subcriticalAreaMajorant D p0 (y-z t)‖ = _
      rw [Real.norm_eq_abs,abs_of_nonneg (subcriticalAreaMajorant_nonneg hD.le _)]
    rw [he,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun t => subcriticalAreaMajorant_nonneg hD.le _)]
    exact hy.2
  let B (t : α) := Real.exp (s*A) * (ν.real univ)⁻¹ * ∫ y, F (y,t) ∂ν
  have hB : Integrable B μtarget := hi.integral_prod_right.const_mul _
  have hM : 0 < ν.real univ := ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hν) (measure_ne_top ν univ)
  have hle : ∀ᵐ t ∂μtarget, Real.exp (s*Q t) ≤ B t := by
    filter_upwards [hpoint,hi.prod_left_ae] with t ht hti
    have hj := subcritical_exp_logPotential_le_average ν hD hs hp0 hsmall (z t) ht.1 hti
    calc
      _ ≤ Real.exp (s*(A+(∫ y, diskLog D (y-z t) ∂ν)/surfaceMass)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hs)
      _ = Real.exp (s*A)*Real.exp (s/surfaceMass*(∫ y, diskLog D (y-z t) ∂ν)) := by
        rw [mul_add, Real.exp_add]
        rw [show s*((∫ y, diskLog D (y-z t) ∂ν)/surfaceMass) =
          s/surfaceMass*(∫ y, diskLog D (y-z t) ∂ν) by ring]
      _ ≤ _ := by
        dsimp [B,F]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le
  have hQint : Integrable (fun t => Real.exp (s*Q t)) μtarget := by
    apply hB.mono' (Real.continuous_exp.measurable.comp (measurable_const.mul hQ)).aestronglyMeasurable
    filter_upwards [hle] with t ht
    simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using ht
  refine ⟨hQint,?_⟩
  calc
    _ ≤ ∫ t, B t ∂μtarget := integral_mono_ae hQint hB hle
    _ = Real.exp (s*A)*(ν.real univ)⁻¹ * ∫ y, ∫ t, F (y,t) ∂μtarget ∂ν := by
      unfold B
      rw [integral_const_mul, ← integral_integral_swap hi]
    _ ≤ Real.exp (s*A)*(ν.real univ)⁻¹ * ∫ y, C ∂ν := by
      apply mul_le_mul_of_nonneg_left
      · exact integral_mono_ae hi.integral_prod_left (integrable_const C) (hsource.mono fun y hy => hy.2)
      · positivity
    _ = Real.exp (s*A)*C := by
      simp only [integral_const,smul_eq_mul]
      field_simp [hM.ne']


def subcriticalDiskAreaConstant (R p0 : ℝ) : ℝ :=
  ∫ x in ball (0:Plane) (2*R), subcriticalAreaMajorant (2*R) p0 x

private theorem subcritical_majorant_area {D R p0 : ℝ} (hD : 0<D)
    (hp0 : p0<2) (c y : Plane) (hsub : ball c R ⊆ ball y D) :
    IntegrableOn (fun x=>subcriticalAreaMajorant D p0 (y-x)) (ball c R) ∧
    (∫ x in ball c R, subcriticalAreaMajorant D p0 (y-x)) ≤
      ∫ x in ball (0:Plane) D, subcriticalAreaMajorant D p0 x := by
  have hi := integrableOn_ball_translate (z:=y) (subcriticalAreaMajorant_integrableOn hD hp0)
  have he : (fun x=>subcriticalAreaMajorant D p0 (y-x)) =
      fun x=>subcriticalAreaMajorant D p0 (x-y) := by
    funext x
    simp [subcriticalAreaMajorant,norm_sub_rev]
  rw [he]
  refine ⟨hi.mono_set hsub,?_⟩
  rw [←integral_ball_sub_translate _ y D]
  exact setIntegral_mono_set hi
    (Filter.Eventually.of_forall fun x=>subcriticalAreaMajorant_nonneg hD.le (x-y))
    (Filter.Eventually.of_forall hsub)

/-- Full subcritical mass range for the actual area measure. -/
theorem superharmonic_subcritical_exp_area_global {q : Plane → ℝ}
    (hq : ContDiff ℝ ∞ q) {R s p0 : ℝ} (hR : 0<R) (hs : 0≤s)
    (hp0 : 0<p0) (hp2 : p0<2) (c : Plane)
    (hneg : ∀ x∈ball c R,Laplacian.laplacian q x≤0)
    (hsmall : s*(∫ x in ball c R,-Laplacian.laplacian q x)≤p0*surfaceMass) :
    IntegrableOn (fun x=>Real.exp (s*q x)) (ball c (R/2)) ∧
    (∫ x in ball c (R/2),Real.exp (s*q x)) ≤
      Real.exp (s*localMeanBound q c R)*subcriticalDiskAreaConstant R p0 := by
  let f := positiveLaplacianSource q
  let ν := diskSourceMeasure f c R
  let μ := (volume : Measure Plane).restrict (ball c (R/2))
  have hf := positiveLaplacianSource_continuous hq
  have hp := positiveLaplacianSource_nonneg q
  let : IsFiniteMeasure ν := diskSourceMeasure_finite hf c R
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hmass : ν.real univ = ∫ x in ball c R, -Laplacian.laplacian q x := by
    rw [diskSourceMeasure_mass hf hp]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    exact max_eq_right (neg_nonneg.mpr (hneg x hx))
  have hsmall' : s * ν.real univ ≤ p0*surfaceMass := by simpa [hmass] using hsmall
  have hν : ∀ᵐ y ∂ν, y ∈ ball c R := diskSourceMeasure_ae_ball f c R
  have hD : 0 < 2*R := by positivity
  have hkernel (y : Plane) (hy : y∈ball c R) :
      Integrable (fun x=>subcriticalAreaMajorant (2*R) p0 (y-x)) μ ∧
      (∫ x,subcriticalAreaMajorant (2*R) p0 (y-x) ∂μ)≤subcriticalDiskAreaConstant R p0 := by
    have hsub : ball c (R/2) ⊆ ball y (2*R) := by
      intro x hx
      rw [mem_ball] at *
      linarith [dist_triangle x c y,dist_comm c y]
    exact subcritical_majorant_area hD hp2 c y hsub
  have hμmass : μ.real univ ≤ subcriticalDiskAreaConstant R p0 := by
    obtain ⟨hi,hle⟩ := hkernel c (mem_ball_self hR)
    have h := integral_mono_ae (integrable_const (1:ℝ)) hi
      (Filter.Eventually.of_forall fun t=>subcriticalAreaMajorant_ge_one hD.le (c-t))
    simpa using h.trans hle
  exact subcritical_exponential_integral_of_log_bound μ ν hD hs hp0 hsmall'
    id measurable_id q hq.continuous.measurable hμmass
    (by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=ball c (R/2)) measurableSet_ball] with t ht
      refine ⟨?_,(superharmonic_pointwise_bounds hq hR c hneg ht).2⟩
      filter_upwards [hν] with y hy
      simpa [mem_ball,dist_eq_norm] using ball_subset_large_center hR ht hy)
    (hν.mono fun y hy=>hkernel y hy)

/-- Local version, with no assumption on the function outside the
larger open disk. -/
theorem superharmonic_subcritical_exp_area {q : Plane → ℝ} {R S s p0 : ℝ}
    (hR : 0<R) (hRS : R<S) (hs : 0≤s) (hp0 : 0<p0) (hp2 : p0<2)
    (c : Plane) (hq : ContDiffOn ℝ ∞ q (ball c S))
    (hneg : ∀ x∈ball c R,Laplacian.laplacian q x≤0)
    (hsmall : s*(∫ x in ball c R,-Laplacian.laplacian q x)≤p0*surfaceMass) :
    IntegrableOn (fun x=>Real.exp (s*q x)) (ball c (R/2)) ∧
    (∫ x in ball c (R/2),Real.exp (s*q x)) ≤
      Real.exp (s*localMeanBound q c R)*subcriticalDiskAreaConstant R p0 := by
  obtain ⟨v,hv,he,hlap⟩ := exists_smooth_disk_extension hR hRS hq
  have hvneg : ∀ x ∈ ball c R, Laplacian.laplacian v x ≤ 0 := fun x hx => hlap hx ▸ hneg x hx
  have hvsmall : s*(∫ x in ball c R, -Laplacian.laplacian v x) ≤ p0*surfaceMass := by
    rw [show (∫ x in ball c R, -Laplacian.laplacian v x) = ∫ x in ball c R, -Laplacian.laplacian q x by
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      exact congrArg Neg.neg (hlap hx)]
    exact hsmall
  have hmean : localMeanBound v c R = localMeanBound q c R := by
    unfold localMeanBound
    congr 2
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    exact congrArg abs (he (ball_subset_closedBall hx))
  have hvEq (x : Plane) (hx : x ∈ ball c (R/2)) : v x = q x :=
    he (ball_subset_closedBall (ball_subset_ball (by linarith : R/2≤R) hx))
  obtain ⟨hi,hle⟩ := superharmonic_subcritical_exp_area_global hv hR hs hp0 hp2 c hvneg hvsmall
  have heq : (fun x => Real.exp (s*v x)) =ᵐ[volume.restrict (ball c (R/2))]
      fun x => Real.exp (s*q x) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [hvEq x hx]
  refine ⟨hi.congr heq,?_⟩
  rwa [←integral_congr_ae heq,←hmean]

/-- Combined open-horizon estimate: the given line exponential bound
excludes critical concentration and gives a strictly superquadratic
exponential moment on a smaller actual area disk. -/
theorem horizon_subcritical_area_uniform
    (q : ℕ → Plane → ℝ) {R M A : ℝ} (hR : 0<R)
    (e : Plane) (he : ‖e‖=1)
    (hgood : ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (q n) (ball 0 (4*R)) ∧
      (∀ x ∈ ball 0 (3*R), Laplacian.laplacian (q n) x ≤ 0) ∧
      (∫ x in ball (0:Plane) (3*R), |q n x|) ≤ M ∧
      IntegrableOn (fun t:ℝ=>Real.exp (q n (t • e))) (Ioo (-R) R) ∧
      (∫ t in Ioo (-R) R, Real.exp (q n (t • e))) ≤ A) :
    ∃ r∈Ioo (0:ℝ) R, ∃ s>2, ∃ B : ℝ,
      ∀ᶠ n in atTop,
        IntegrableOn (fun x=>Real.exp (s*q n x)) (ball 0 r) ∧
        (∫ x in ball (0:Plane) r,Real.exp (s*q n x))≤B := by
  obtain ⟨r,hr,m,hm,hm',hmass⟩ := exists_eventually_subcritical_source_mass q hR e he hgood
  let s := 2+(surfaceMass-m)/(1+m)
  have hs : 2<s := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hm') (by linarith))
  have hmul : s*m < 2*surfaceMass := by
    have h : (surfaceMass-m)/(1+m)*m ≤ surfaceMass-m := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by linarith : 0<1+m)).2 (by nlinarith)
    dsimp [s]
    nlinarith only [hm,hm',h]
  let p0 := (2+s*m/surfaceMass)/2
  have hp0 : 0<p0 := by
    have h := div_nonneg (mul_nonneg (by linarith : 0≤s) hm) surfaceMass_pos.le
    dsimp [p0]
    linarith
  have hp2 : p0<2 := by
    have h := (div_lt_iff₀ surfaceMass_pos).2 hmul
    dsimp [p0]
    linarith
  have hp : s*m≤p0*surfaceMass := by
    have h := (div_lt_iff₀ surfaceMass_pos).2 hmul
    apply (div_le_iff₀ surfaceMass_pos).1
    dsimp [p0]
    linarith
  let B := Real.exp (s*(8/r^2*M/surfaceMass))*subcriticalDiskAreaConstant r p0
  refine ⟨r/2,⟨by linarith [hr.1],by linarith [hr.2]⟩,s,hs,B,?_⟩
  filter_upwards [hgood,hmass] with n hn hmn
  obtain ⟨hq,hneg,hmean,_,_⟩ := hn
  have hsub : ball (0:Plane) r ⊆ ball 0 (3*R) := ball_subset_ball (by linarith [hr.2])
  have hsmall : s*(∫ x in ball (0:Plane) r,-Laplacian.laplacian (q n) x)≤p0*surfaceMass :=
    (mul_le_mul_of_nonneg_left hmn (by linarith)).trans hp
  obtain ⟨hi,hle⟩ := superharmonic_subcritical_exp_area hr.1 (show r<4*R by linarith [hr.2])
    (by linarith : 0≤s) hp0 hp2 (0:Plane) hq (fun x hx=>hneg x (hsub hx)) hsmall
  refine ⟨hi,hle.trans ?_⟩
  obtain ⟨v,hv,hev,_⟩ := exists_smooth_disk_extension
    (show 0<3*R by positivity) (show 3*R<4*R by linarith) hq
  have hqi : IntegrableOn (fun x=>|q n x|) (ball (0:Plane) (3*R)) :=
    (continuous_integrableOn_ball hv.continuous.abs 0 _).congr_fun
      (fun x hx=>congrArg abs (hev (ball_subset_closedBall hx))) measurableSet_ball
  have hmean' := (setIntegral_mono_set hqi (Filter.Eventually.of_forall fun _=>abs_nonneg _)
    (Filter.Eventually.of_forall hsub)).trans hmean
  have hmb : localMeanBound (q n) 0 r ≤ 8/r^2*M/surfaceMass := by
    unfold localMeanBound
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmean' (by positivity)) surfaceMass_pos.le
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hmb (by linarith)))
  exact integral_nonneg fun _=>subcriticalAreaMajorant_nonneg (show 0≤2*r by linarith [hr.1]) _

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
