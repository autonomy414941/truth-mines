/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinLatitudeApproximation
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinStripTwist
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinSubsolutionConnection
import Mathlib.Tactic

/-! The geometric logarithmic area inequality for an arbitrary genuine
two-horizon exterior. Finite harmonic comparison fields approximate
the cumulative latitude from below; no existence theorem for a
singular boundary-value problem, area floor, or Type D is assumed. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
namespace TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison

variable (S:Space)(T:GlobalTwist S)(C:ℝ)
variable {δ:ℝ}(D:ApproxData S δ)
local notation "v" => ApproxData.v D
local notation "Yh" => nariaiComparisonY T.J v
local notation "Z" => fieldZ S C v
local notation "K" => fieldK S C v
local notation "B" => fieldB S T Yh

private theorem approx_sin_zero (p:OrbitPlane)(h:sin p.2=0):sin (v p)=0:=
  strip_axial_sin_zero S.μ D.N D.M D.c D.d p h
private theorem approx_rate_pos {p:OrbitPlane}(hp:p∈closedOrbitRect2):0<orbD 1 v p:=by
  rw [approx_v_rate S D];exact approx_vy_pos S D hp
private theorem approx_quot_pos {p:OrbitPlane}(hp:p∈closedOrbitRect2):0<latSinQuot v p:=by
  apply quotient_pos v (approx_v_smooth S D) (approx_sin_zero S D) hp (approx_rate_pos S D hp)
  · intro h
    rcases h with h|h
    · rw [show p=(p.1,0) from Prod.ext rfl h]
      exact (approx_v_ends S D p.1).1
    · rw [show p=(p.1,π) from Prod.ext rfl h]
      exact (approx_v_ends S D p.1).2
  · exact fun hy=>approx_v_interior S D (p:=p) hp.1 hy
private theorem approx_grad_pos {p:OrbitPlane}(hp:p∈closedOrbitRect2):0<latGradSq S v p:=
  latGradSq_pos S v (approx_rate_pos S D hp)

theorem approx_K_smoothAt (hc:0<C){p:OrbitPlane}(hp:p∈closedOrbitRect2):
    ContDiffAt ℝ ∞ K p:=
  fieldK_smoothAt S C v hc (approx_v_smooth S D) (approx_sin_zero S D)
    (approx_quot_pos S D hp) (approx_grad_pos S D hp)

theorem approx_total_flux (hc:0<C)(hC:C+9*S.Λ^2*T.J^2/C^2≤1):
    (∫ y in (0:ℝ)..π,horizonFlux S π y*K (π,y)+horizonFlux S 0 y*K (0,y))≤0:=by
  have hv:=approx_v_smooth S D
  have hY:=twist_hat_smooth T.J hv
  have hz:=approx_sin_zero S D
  have h0(p:OrbitPlane)(hp:sin p.2=0):Yh p=T.Y p:=twist_hat_axis S T S.μ D.N D.M D.c D.d p hp
  have h1(p:OrbitPlane)(hp:sin p.2=0):orbD 1 Yh p=orbD 1 T.Y p:=
    (twist_hat_jets S T hv hz p hp).1
  have h2(p:OrbitPlane)(hp:sin p.2=0):orbD 1 (orbD 1 Yh) p=orbD 1 (orbD 1 T.Y) p:=
    (twist_hat_jets S T hv hz p hp).2
  have hb:=fieldB_smooth S T Yh hY h0 h1
  have cl(p:OrbitPlane)(hp:p∈Exterior):p∈closedOrbitRect2:=
    ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  have zs:=fieldZ_smooth S C v hv hz
  have div(p:OrbitPlane)(hp:p∈Exterior):
      S.μ⁻¹^2*orbD 0 (flux S K Z B 0) p+orbD 1 (flux S K Z B 1) p≤0:=by
    apply comparison_subsolution_div S T C v hc hC hv _ hz _ _ _ hb hp
    · intro q hq
      exact angle_harmonic S.μ_pos.ne' D.N D.M D.c D.d q
    · intro q hq
      have e:=approx_v_interior S D (p:=q) (Ioo_subset_Icc_self hq.1) hq.2
      exact sin_pos_of_pos_of_lt_pi e.1 e.2
    · exact fun q hq=>approx_quot_pos S D (cl q hq)
    · exact fun q hq=>approx_grad_pos S D (cl q hq)
  apply integrated_horizon_comparison S K Z B (fun p hp=>approx_K_smoothAt S C D hc hp)
    (fun p _=>zs.contDiffAt) (fun p _=>hb.contDiffAt)
    (fun p hp=>fieldZ_pos S C v hc (approx_quot_pos S D hp)) _ div
  intro x hx y hy
  have sy:sin y=0:=by rcases hy with h|h <;> simp [h]
  have yp:y∈Icc 0 π:=by rcases hy with h|h <;> simp [h,pi_pos.le]
  have va:v (x,y)=y:=angle_at_sin_zero S.μ D.N D.M D.c D.d (x,y) sy
  have vx:orbD 0 v (x,y)=0:=angle_xderiv_at_sin_zero S.μ D.N D.M D.c D.d x y sy
  exact ⟨fieldK_axis S C v hc hv hz x y hx hy va vx (approx_rate_pos S D (p:=(x,y)) ⟨hx,yp⟩),
    fieldB_axis_zero S T Yh hY h0 h1 h2 (x,y) sy⟩

def logOffset (δ x:ℝ):ℝ:=log ((C/S.Λ)*((1-δ)^2*2/Latitude.mass (latWeight S x)))

private theorem K_interior_lower (hc:0<C)(hd:0<δ)(hd1:δ<1){x:ℝ}(hx:x=0∨x=π)
    {y:ℝ}(hy:y∈Ioo 0 π):
    logOffset S C δ x≤K (x,y):=by
  let p:OrbitPlane:=(x,y)
  let g:=latWeight S x
  have gc:=latWeight_cont S x
  have gp:∀ y∈Icc 0 π,0<g y:=fun y _=>latWeight_pos S x y
  have mp:=Latitude.mass_pos g gc gp
  have xx:x∈Icc 0 π:=by rcases hx with h|h <;> simp [h,pi_pos.le]
  have pp:p∈closedOrbitRect2:=⟨xx,Ioo_subset_Icc_self hy⟩
  have vv:=approx_v_interior S D (p:=p) xx hy
  have sv:0<sin (v p):=sin_pos_of_pos_of_lt_pi vv.1 vv.2
  have dy:=approx_rate_pos S D pp
  have dg:=approx_grad_pos S D pp
  have Vp:0<S.V p:=mul_pos (sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S p)
  have den:0<areaDensity S x y:=mul_pos Vp (exp_pos _)
  have E:K p+srcK S p=log ((C/S.Λ)*sin (v p))+(1/2)*log (latGradSq S v p):=
    fieldK_value S C v hc hy sv
  have ar:log (areaDensity S x y)=srcK S p:=by
    unfold areaDensity srcK p
    rw [log_mul Vp.ne' (exp_pos _).ne',log_exp]
    ring
  have sq:(orbD 1 v p)^2≤latGradSq S v p:=by
    unfold latGradSq
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have l:=Real.log_le_log (sq_pos_of_pos dy) sq
  rw [log_pow] at l
  have l':2*log (orbD 1 v p)≤log (latGradSq S v p):=by exact_mod_cast l
  have r:log ((C/S.Λ)*sin (v p)*orbD 1 v p/areaDensity S x y)≤K p:=by
    rw [log_div (mul_ne_zero (mul_ne_zero (div_ne_zero hc.ne' S.Λ_pos.ne') sv.ne') dy.ne') den.ne',
      log_mul (mul_ne_zero (div_ne_zero hc.ne' S.Λ_pos.ne') sv.ne') dy.ne',ar]
    linarith only [E,l']
  have Dens:=approx_density_bound S D hd hd1 hx hy
  rw [←approx_v_rate S D] at Dens
  change (1-δ)^2*(2*areaDensity S x y/Latitude.mass g)≤sin (v p)*orbD 1 v p at Dens
  have q:((C/S.Λ)*((1-δ)^2*2/Latitude.mass g))≤
      (C/S.Λ)*sin (v p)*orbD 1 v p/areaDensity S x y:=by
    apply (le_div_iff₀ den).2
    calc
      _=(C/S.Λ)*((1-δ)^2*(2*areaDensity S x y/Latitude.mass g)):=by ring
      _≤(C/S.Λ)*(sin (v p)*orbD 1 v p):=mul_le_mul_of_nonneg_left Dens (div_pos hc S.Λ_pos).le
      _=_:=by ring
  have q0:0<(C/S.Λ)*((1-δ)^2*2/Latitude.mass g):=mul_pos (div_pos hc S.Λ_pos)
    (div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hd1)) (by norm_num)) mp)
  exact (Real.log_le_log q0 q).trans r

theorem K_horizon_lower (hc:0<C)(hd:0<δ)(hd1:δ<1){x:ℝ}(hx:x=0∨x=π)
    {y:ℝ}(hy:y∈Icc 0 π):logOffset S C δ x≤K (x,y):=by
  have xx:x∈Icc 0 π:=by rcases hx with h|h <;> simp [h,pi_pos.le]
  have cc:ContinuousOn (fun y=>K (x,y)) (Icc 0 π):=fun y hy=>
    ((approx_K_smoothAt S C D hc ⟨xx,hy⟩).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  apply le_on_closure (fun y hy=>K_interior_lower S C D hc hd hd1 hx hy) continuousOn_const _
  · rwa [closure_Ioo pi_pos.ne]
  · rwa [closure_Ioo pi_pos.ne]

include D in
theorem approx_flux_area_bound (hc:0<C)(hC:C+9*S.Λ^2*T.J^2/C^2≤1)
    (hd:0<δ)(hd1:δ<1):
    horizonMass S π*logOffset S C δ π+horizonMass S 0*logOffset S C δ 0≤0:=by
  have KF(x:ℝ)(hx:x=0∨x=π):ContinuousOn (fun y=>K (x,y)) (Icc 0 π):=by
    have xx:x∈Icc 0 π:=by rcases hx with h|h <;> simp [h,pi_pos.le]
    exact fun y hy=>((approx_K_smoothAt S C D hc ⟨xx,hy⟩).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hF(x:ℝ):Continuous (horizonFlux S x):=(horizonFlux_smooth S x).continuous
  have fInt(x:ℝ)(hx:x=0∨x=π):IntervalIntegrable (fun y=>horizonFlux S x y*K (x,y)) volume 0 π:=
    ((hF x).continuousOn.mul (KF x hx)).intervalIntegrable_of_Icc pi_pos.le
  have I(x:ℝ)(hx:x=0∨x=π):horizonMass S x*logOffset S C δ x≤
      ∫ y in (0:ℝ)..π,horizonFlux S x y*K (x,y):=by
    have HI:IntervalIntegrable (fun y=>horizonFlux S x y*logOffset S C δ x) volume 0 π:=
      ((hF x).mul continuous_const).intervalIntegrable 0 π
    have H: (∫ y in (0:ℝ)..π,horizonFlux S x y*logOffset S C δ x)≤
        ∫ y in (0:ℝ)..π,horizonFlux S x y*K (x,y):=by
      apply intervalIntegral.integral_mono_on (μ:=volume) pi_pos.le HI (fInt x hx)
      intro y hy
      apply mul_le_mul_of_nonneg_left (K_horizon_lower S C D hc hd hd1 hx hy)
      unfold horizonFlux areaDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
      exact mul_nonneg (surfaceGravityProfile_pos S _).le
        (mul_nonneg (mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)
          (vProfile_pos S _).le) (exp_pos _).le)
    rw [intervalIntegral.integral_mul_const] at H
    exact H
  have F:=approx_total_flux S T C D hc hC
  rw [intervalIntegral.integral_add (fInt π (Or.inr rfl)) (fInt 0 (Or.inl rfl))] at F
  linarith [I π (Or.inr rfl),I 0 (Or.inl rfl)]

/-- The actual geometric entropy inequality, uniform over all positive
conformal moduli. The masses are the physical surface-gravity/area
fluxes defined directly on the frozen spacetime, not abstract input. -/
theorem physical_log_area_bound (hc:0<C)(hC:C+9*S.Λ^2*T.J^2/C^2≤1):
    0≤horizonMass S π*log (S.Λ*areaSlice S π/(4*π*C))+
      horizonMass S 0*log (S.Λ*areaSlice S 0/(4*π*C)):=by
  let F:ℝ→ℝ:=fun δ=>horizonMass S π*logOffset S C δ π+horizonMass S 0*logOffset S C δ 0
  have e:∀ δ∈Ioo (0:ℝ) (1/2),F δ≤0:=by
    intro δ hδ
    have δ1:δ<1:=hδ.2.trans (by norm_num)
    obtain ⟨D⟩:=exists_approxData S hδ.1 δ1
    exact approx_flux_area_bound S T C D hc hC hδ.1 δ1
  have mp(x:ℝ):0<Latitude.mass (latWeight S x):=
    Latitude.mass_pos _ (latWeight_cont S x) (fun y _=>latWeight_pos S x y)
  have fc(x:ℝ):ContinuousOn (fun δ=>logOffset S C δ x) (Icc 0 (1/2)):=by
    unfold logOffset
    apply ContinuousOn.log
    · exact (continuous_const.mul (((continuous_const.sub continuous_id).pow 2).mul
        continuous_const |>.div_const _)).continuousOn
    · intro t ht
      exact (mul_pos (div_pos hc S.Λ_pos)
        (div_pos (mul_pos (sq_pos_of_pos (by linarith [ht.2])) (by norm_num)) (mp x))).ne'
  have cont:ContinuousOn F (Icc 0 (1/2)):=
    (continuousOn_const.mul (fc π)).add (continuousOn_const.mul (fc 0))
  have cont':ContinuousOn F (closure (Ioo 0 (1/2:ℝ))):=by
    rw [closure_Ioo (by norm_num : (0:ℝ)≠1/2)];exact cont
  have H:F 0≤0:=le_on_closure e cont' continuousOn_const
    (by rw [closure_Ioo (by norm_num : (0:ℝ)≠1/2)];norm_num)
  have R(x:ℝ):logOffset S C 0 x= -log (S.Λ*areaSlice S x/(4*π*C)):=by
    unfold logOffset
    rw [sub_zero,one_pow,one_mul,areaSlice_eq_latMass,←log_inv]
    congr 1
    field_simp [hc.ne',S.Λ_pos.ne',(mp x).ne',pi_ne_zero]
    ring
  change horizonMass S π*logOffset S C 0 π+horizonMass S 0*logOffset S C 0 0≤0 at H
  rw [R π,R 0] at H
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison
