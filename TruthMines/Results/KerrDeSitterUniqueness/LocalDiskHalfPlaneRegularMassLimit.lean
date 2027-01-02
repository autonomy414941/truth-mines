/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneRegularGreen
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonFirstMoment
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneCancellationKernel
import Mathlib.Tactic

/-! # The genuine planar approximate identity on a half-disk

Its interior unit mass and its reflected zero mass are consequences
of the actual disk flux normalization, local continuity, and
separation from the lower half-plane. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def greenRegularScale (n:ℕ):ℝ := ((n:ℝ)+1)⁻¹

theorem greenRegularScale_pos (n:ℕ):0<greenRegularScale n:=by unfold greenRegularScale;positivity

theorem greenRegularScale_tendsto : Tendsto greenRegularScale atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp halfCutScale_tendsto

private theorem regularMass_disk_limit {s:ℝ}(hs:0<s)(z:Plane):
    Tendsto (fun n=>∫ y in ball z s,regularGreenMass (greenRegularScale n) (z 0) (z 1) y)
      atTop (𝓝 1):=by
  simp_rw [regularGreenMass_disk (greenRegularScale_pos _) hs]
  have H:Tendsto (fun n=>s^2/(s^2+greenRegularScale n ^ 2)) atTop
      (𝓝 (s^2/(s^2+(0:ℝ)^2))):=
    tendsto_const_nhds.div (tendsto_const_nhds.add (greenRegularScale_tendsto.pow 2))
      (show s^2+(0:ℝ)^2≠0 by positivity)
  simpa [hs.ne'] using H

private theorem upperHalfDisk_subset_center_ball {R:ℝ}{z:Plane}
    (hz:z∈flatUpperHalfDisk R):flatUpperHalfDisk R⊆ball z (2*R):=by
  intro y hy
  have H:=dist_triangle y (0:Plane) z
  rw [dist_comm (0:Plane) z] at H
  exact mem_ball.mpr (by linarith [mem_ball.mp hy.1,mem_ball.mp hz.1])

private theorem regularMass_intOn {R e:ℝ}(he:0<e)(a b:ℝ):
    IntegrableOn (regularGreenMass e a b) (flatUpperHalfDisk R):=
  ((regularGreenMass_continuous he a b).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).mono_set (fun _ hy=>ball_subset_closedBall hy.1)

private theorem regularMass_half_le_one {R e:ℝ}(hR:0<R)(he:0<e)
    {z:Plane}(hz:z∈flatUpperHalfDisk R):
    (∫ y in flatUpperHalfDisk R,regularGreenMass e (z 0) (z 1) y)≤1:=by
  have hI:IntegrableOn (regularGreenMass e (z 0) (z 1)) (ball z (2*R)):=
    ((regularGreenMass_continuous he _ _).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  calc
    _≤∫ y in ball z (2*R),regularGreenMass e (z 0) (z 1) y:=
      setIntegral_mono_set hI (Filter.Eventually.of_forall (regularGreenMass_nonneg _ _ _))
        (upperHalfDisk_subset_center_ball hz).eventuallySubset
    _=(2*R)^2/((2*R)^2+e^2):=regularGreenMass_disk he (by positivity) z
    _≤1:=(div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem regularGreenMass_half_limit {R:ℝ}(hR:0<R){z:Plane}(hz:z∈flatUpperHalfDisk R):
    Tendsto (fun n=>∫ y in flatUpperHalfDisk R,regularGreenMass (greenRegularScale n) (z 0) (z 1) y)
      atTop (𝓝 1):=by
  have hOpen:IsOpen (flatUpperHalfDisk R):=
    isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
  obtain ⟨s,hs,hsub⟩:=Metric.isOpen_iff.mp hOpen z hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (regularMass_disk_limit hs z)
    tendsto_const_nhds ?_ ?_
  · intro n
    exact setIntegral_mono_set (regularMass_intOn (R:=R) (greenRegularScale_pos n) _ _)
      (Filter.Eventually.of_forall (regularGreenMass_nonneg _ _ _)) hsub.eventuallySubset
  · intro n
    exact regularMass_half_le_one hR (greenRegularScale_pos n) hz

private theorem regularMass_tail_bound {e s:ℝ}(_he:0<e)(hs:0<s)
    {z y:Plane}(hy:s≤‖z-y‖):
    regularGreenMass e (z 0) (z 1) y≤e^2/(Real.pi*s^4):=by
  unfold regularGreenMass
  rw [halfGreenSq_norm]
  apply div_le_div_of_nonneg_left (sq_nonneg e) (by positivity)
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  have H:s^2≤‖z-y‖^2+e^2:=((sq_le_sq₀ hs.le (norm_nonneg _)).mpr hy).trans
    (le_add_of_nonneg_right (sq_nonneg _))
  calc s^4=(s^2)^2:=by ring
       _≤_ := pow_le_pow_left₀ (sq_nonneg _) H 2

/-- The mass paired with an actual continuous field concentrates at
the interior evaluation point. -/
theorem regularGreenMass_half_pair_limit {R:ℝ}(hR:0<R){z:Plane}
    (hz:z∈flatUpperHalfDisk R){u:Plane→ℝ}(hu:Continuous u):
    Tendsto (fun n=>∫ y in flatUpperHalfDisk R,u y*regularGreenMass (greenRegularScale n) (z 0) (z 1) y)
      atTop (𝓝 (u z)):=by
  let D:=flatUpperHalfDisk R
  let K:=fun n=>regularGreenMass (greenRegularScale n) (z 0) (z 1)
  have hm:MeasurableSet D:=flatUpperHalfDisk_measurable R
  have hF:volume D<⊤:=(measure_mono (show D⊆ball (0:Plane) R from inter_subset_left)).trans_lt measure_ball_lt_top
  have hI(n:ℕ):IntegrableOn (K n) D:=regularMass_intOn (greenRegularScale_pos n) _ _
  have hC(n:ℕ):Continuous (K n):=regularGreenMass_continuous (greenRegularScale_pos n) _ _
  have hN(n:ℕ)(y:Plane):0≤K n y:=regularGreenMass_nonneg _ _ _ _
  have hErrI(n:ℕ):IntegrableOn (fun y=>(u y-u z)*K n y) D:=
    (((hu.sub continuous_const).mul (hC n)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (fun _ hy=>ball_subset_closedBall hy.1)
  obtain ⟨M,hM⟩:∃M:ℝ,∀y∈closedBall (0:Plane) R,‖u y‖≤M:=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn hu.continuousOn
  let C:=max M 0
  have hCb(y:Plane)(hy:y∈D):|u y|≤C:=by
    rw [←Real.norm_eq_abs]
    exact (hM y (ball_subset_closedBall hy.1)).trans (le_max_left _ _)
  have hE:Tendsto (fun n=>∫ y in D,(u y-u z)*K n y) atTop (𝓝 0):=by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨s,hs,hsmall⟩:=Metric.continuousAt_iff.mp hu.continuousAt (ε/2) (by positivity)
    let A(n:ℕ):ℝ:=2*C*(greenRegularScale n)^2/(Real.pi*s^4)
    have hA:Tendsto A atTop (𝓝 0):=by
      have H: Tendsto (fun n=>2*C*(greenRegularScale n)^2/(Real.pi*s^4))
          atTop (𝓝 (2*C*(0:ℝ)^2/(Real.pi*s^4))):=
        (tendsto_const_nhds.mul (greenRegularScale_tendsto.pow 2)).div_const _
      simpa [A] using H
    have hAT:Tendsto (fun n=>A n*volume.real D) atTop (𝓝 0):=by
      simpa using hA.mul_const (volume.real D)
    filter_upwards [(tendsto_order.mp hAT).2 (ε/2) (by positivity)] with n hn
    rw [Real.dist_eq,sub_zero]
    have hb(y:Plane)(hy:y∈D):|(u y-u z)*K n y|≤(ε/2)*K n y+A n:=by
      rw [abs_mul,abs_of_nonneg (hN n y)]
      by_cases h:s>dist y z
      · have H:|u y-u z|≤ε/2:=(by simpa [Real.dist_eq] using (hsmall h).le)
        exact (mul_le_mul_of_nonneg_right H (hN n y)).trans
          (le_add_of_nonneg_right (by dsimp [A,C];positivity))
      · have H:|u y-u z|≤2*C:=by
          have J:=abs_sub_le (u y) 0 (u z)
          simp only [sub_zero,zero_sub,abs_neg] at J
          linarith [hCb y hy,hCb z hz]
        have hsep:s≤‖z-y‖:=by rw [←dist_eq_norm,dist_comm];exact le_of_not_gt h
        have HT:K n y≤(greenRegularScale n)^2/(Real.pi*s^4):=
          regularMass_tail_bound (greenRegularScale_pos n) hs hsep
        calc
          _≤(2*C)*((greenRegularScale n)^2/(Real.pi*s^4)):=
            mul_le_mul H HT (hN n y) (by dsimp [C];positivity)
          _=A n:=by unfold A;ring
          _≤_:=le_add_of_nonneg_left (mul_nonneg (by positivity) (hN n y))
    have hdom:IntegrableOn (fun y=>(ε/2)*K n y+A n) D:=
      ((hI n).const_mul _).add (integrableOn_const hF.ne)
    calc
      _≤∫ y in D,|(u y-u z)*K n y|:=by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ:=volume.restrict D) (fun y=>(u y-u z)*K n y))
      _≤∫ y in D,(ε/2)*K n y+A n:=
        setIntegral_mono_on (hErrI n).abs hdom hm hb
      _=(ε/2)*(∫ y in D,K n y)+A n*volume.real D:=by
        rw [integral_add ((hI n).const_mul _) (integrableOn_const hF.ne),integral_const_mul,integral_const]
        simp [mul_comm]
      _<ε:=by
        have H:=mul_le_mul_of_nonneg_left (regularMass_half_le_one hR (greenRegularScale_pos n) hz) (by positivity:0≤ε/2)
        linarith
  have hV:Tendsto (fun n=>u z*(∫ y in D,K n y)) atTop (𝓝 (u z*1)):=
    tendsto_const_nhds.mul (regularGreenMass_half_limit hR hz)
  have hV':Tendsto (fun n=>u z*(∫ y in D,K n y)) atTop (𝓝 (u z)):=by simpa using hV
  have H:=hE.add hV'
  rw [zero_add] at H
  refine H.congr' (Filter.Eventually.of_forall fun n=>?_ )
  rw [←integral_const_mul,←integral_add (hErrI n) ((hI n).const_mul _)]
  apply integral_congr_ae
  filter_upwards with y
  ring

/-- The reflected pole is separated from the true upper half-disk. -/
theorem regularGreenMass_reflected_pair_limit {R:ℝ}{z:Plane}(hz:0<z 1)
    {u:Plane→ℝ}(hu:Continuous u):
    Tendsto (fun n=>∫ y in flatUpperHalfDisk R,u y*regularGreenMass (greenRegularScale n) (z 0) (-z 1) y)
      atTop (𝓝 0):=by
  let D:=flatUpperHalfDisk R
  have hm:MeasurableSet D:=flatUpperHalfDisk_measurable R
  have hF:volume D<⊤:=(measure_mono (show D⊆ball (0:Plane) R from inter_subset_left)).trans_lt measure_ball_lt_top
  obtain ⟨M,hM⟩:∃M:ℝ,∀y∈closedBall (0:Plane) R,‖u y‖≤M:=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn hu.continuousOn
  let C:=max M 0
  have hCb(y:Plane)(hy:y∈D):|u y|≤C:=by
    rw [←Real.norm_eq_abs]
    exact (hM y (ball_subset_closedBall hy.1)).trans (le_max_left _ _)
  have hI(n:ℕ):IntegrableOn (fun y=>u y*regularGreenMass (greenRegularScale n) (z 0) (-z 1) y) D:=
    ((hu.mul (regularGreenMass_continuous (greenRegularScale_pos n) _ _)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set (fun _ hy=>ball_subset_closedBall hy.1)
  let A(n:ℕ):ℝ:=C*(greenRegularScale n)^2/(Real.pi*(z 1)^4)
  have hA:Tendsto A atTop (𝓝 0):=by
    have H:Tendsto (fun n=>C*(greenRegularScale n)^2/(Real.pi*(z 1)^4)) atTop
        (𝓝 (C*(0:ℝ)^2/(Real.pi*(z 1)^4))):=
      (tendsto_const_nhds.mul (greenRegularScale_tendsto.pow 2)).div_const _
    simpa [A] using H
  have hAT:Tendsto (fun n=>A n*volume.real D) atTop (𝓝 0):=by
    simpa using hA.mul_const (volume.real D)
  have hbound(n:ℕ)(y:Plane)(hy:y∈D):
      |u y*regularGreenMass (greenRegularScale n) (z 0) (-z 1) y|≤A n:=by
    rw [abs_mul,abs_of_nonneg (regularGreenMass_nonneg _ _ _ _)]
    have H:(z 1)^2≤halfGreenSq (z 0) (-z 1) y+(greenRegularScale n)^2:=by
      unfold halfGreenSq
      have hy0:0<y 1:=hy.2
      nlinarith [sq_nonneg (y 0-z 0),sq_nonneg (greenRegularScale n),mul_nonneg hy0.le hz.le,sq_nonneg (y 1)]
    have J:regularGreenMass (greenRegularScale n) (z 0) (-z 1) y≤
        (greenRegularScale n)^2/(Real.pi*(z 1)^4):=by
      unfold regularGreenMass
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      rw [show (z 1)^4=((z 1)^2)^2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) H 2
    exact (mul_le_mul (hCb y hy) J (regularGreenMass_nonneg _ _ _ _) (by dsimp [C];positivity)).trans_eq (by unfold A;ring)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(tendsto_order.mp hAT).2 ε hε] with n hn
  rw [Real.dist_eq,sub_zero]
  calc
    _≤∫ y in D,|u y*regularGreenMass (greenRegularScale n) (z 0) (-z 1) y|:=by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ:=volume.restrict D) (fun y=>u y*regularGreenMass (greenRegularScale n) (z 0) (-z 1) y)
    _≤∫ _ in D,A n:=setIntegral_mono_on (hI n).abs (integrableOn_const hF.ne) hm (hbound n)
    _=A n*volume.real D:=by rw [integral_const];simp [mul_comm]
    _<ε:=hn

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
