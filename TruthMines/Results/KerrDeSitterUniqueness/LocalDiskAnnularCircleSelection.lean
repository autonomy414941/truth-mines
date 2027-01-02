/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGreenBounds
public import TruthMines.Core.Probability.VonMisesFisher.CircleSphere
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
import all TruthMines.Core.Probability.VonMisesFisher.CircleSphere
import all TruthMines.Results.KerrDeSitterUniqueness.NativeStripPoincare
import Mathlib.Tactic

/-! # Selection of a bounded actual circle from annular energy

The genuine planar polar formula selects a radius whose surface
integral of the zeroth and first derivative energies is bounded.
The uniform surface law on the actual circle is the ordinary
angular integral; the fundamental theorem of calculus then bounds
the entire circle. No equation for the scalar is required.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff Interval
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity.Frequency (unitSphere_norm)
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Probability.VonMisesFisher
open TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem annulus_polar_integral {e:Plane→ℝ}(he:Continuous e)
    {R:ℝ}(hR:0<R):
    (∫ z in ball (0:Plane) (2*R) \ closedBall 0 R,e z)=
      ∫ s in R..2*R,s*sphereIntegral e s:=by
  let K:=ball (0:Plane) (2*R) \ closedBall 0 R
  let f:=K.indicator e
  have hKm:MeasurableSet K:=measurableSet_ball.diff isClosed_closedBall.measurableSet
  have hi:Integrable f:=(integrable_indicator_iff hKm).mpr
    ((he.continuousOn.integrableOn_compact (isCompact_closedBall (0:Plane) (2*R))).mono_set
      (fun _ hz=>ball_subset_closedBall hz.1))
  change (∫ z in K,e z)=_
  rw [←integral_indicator hKm,integral_polar (n:=2) (by decide) hi]
  simp only [Nat.reduceSubDiff,pow_one]
  rw [intervalIntegral.integral_of_le (show R≤2*R by linarith),
    ←setIntegral_congr_set Ioo_ae_eq_Ioc,←integral_indicator measurableSet_Ioo,
    ←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs:0<s
  · rw [indicator_of_mem (show s∈Ioi (0:ℝ) from hs)]
    by_cases hsK:s∈Ioo R (2*R)
    · rw [indicator_of_mem hsK]
      have H:sphereIntegral f s=sphereIntegral e s:=by
        unfold sphereIntegral
        apply integral_congr_ae
        filter_upwards with w
        have hn:‖s • (w:Plane)‖=s:=by
          rw [norm_smul,unitSphere_norm,Real.norm_eq_abs,abs_of_pos hs,mul_one]
        have hw:s • (w:Plane)∈K:=by
          change _∈ball (0:Plane) (2*R) \ closedBall 0 R
          simp only [Set.mem_sdiff,mem_ball,mem_closedBall,dist_zero_right,hn]
          exact ⟨hsK.2,not_le.mpr hsK.1⟩
        exact indicator_of_mem hw _
      rw [H]
    · rw [indicator_of_notMem hsK]
      have H:sphereIntegral f s=0:=by
        unfold sphereIntegral
        have hf:(fun w:UnitSphere 2=>f (s • (w:Plane)))=fun _=>0:=by
          funext w
          have hn:‖s • (w:Plane)‖=s:=by
            rw [norm_smul,unitSphere_norm,Real.norm_eq_abs,abs_of_pos hs,mul_one]
          apply indicator_of_notMem
          intro hw
          apply hsK
          change s • (w:Plane)∈ball (0:Plane) (2*R) \ closedBall 0 R at hw
          simp only [Set.mem_sdiff,mem_ball,mem_closedBall,dist_zero_right,hn] at hw
          exact ⟨lt_of_not_ge hw.2,hw.1⟩
        rw [hf]
        simp
      rw [H,mul_zero]
  · rw [indicator_of_notMem (show s∉Ioi (0:ℝ) from hs),
      indicator_of_notMem (fun h:s∈Ioo R (2*R)=>hs (hR.trans h.1))]

private theorem angular_circle_surjective (w:UnitSphere 2):
    ∃θ∈Icc 0 (2*Real.pi),unitCirclePoint θ=w:=by
  obtain ⟨v,hv⟩:=exists_polarSphere_latitude 0 w
  let θ:=sphereLatitude 0 w
  have hθ₀:0≤θ:=Real.arccos_nonneg _
  have hθ₁:θ≤Real.pi:=Real.arccos_le_pi _
  rcases s0_cases v with h | h
  · subst v
    exact ⟨θ,⟨hθ₀,by linarith [Real.pi_pos]⟩,hv⟩
  · subst v
    refine ⟨2*Real.pi-θ,⟨by linarith [Real.pi_pos],by linarith⟩,?_⟩
    exact (unitCirclePoint_reflect θ).symm.trans hv

private theorem angular_surface_integral {e:Plane→ℝ}(he:Continuous e)(s:ℝ):
    (∫ θ in 0..2*Real.pi,e (s • (unitCirclePoint θ).1))=
      (2*Real.pi/surfaceMass)*sphereIntegral e s:=by
  let F:UnitSphere 2→ℝ:=fun w=>e (s • (w:Plane))
  have hF:Continuous F:=he.comp (show Continuous (fun w:UnitSphere 2=>s • (w:Plane)) by fun_prop)
  have hNorm:(∫ w,F w ∂uniformSphere Plane)=surfaceMass⁻¹*sphereIntegral e s:=by
    rw [uniformSphere,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv]
    rfl
  have H:=integral_uniformCircle hF
  rw [hNorm] at H
  change surfaceMass⁻¹*sphereIntegral e s=(∫ θ in 0..2*Real.pi,e (s • (unitCirclePoint θ).1))/(2*Real.pi) at H
  have hh:2*Real.pi≠0:=by positivity
  have h:surfaceMass⁻¹*sphereIntegral e s*(2*Real.pi)=_ :=(eq_div_iff hh).mp H
  rw [← h]
  ring

private theorem origin_circle_uniform_bound {R N:ℝ}(hR:0<R)(hN:0≤N):
    let L:=2*Real.pi
    let A:=(L/surfaceMass)*(N/R^2+1)
    ∀u:Plane→ℝ,ContDiff ℝ ∞ u→
      (∫ z in ball (0:Plane) (2*R) \ closedBall 0 R,
        u z^2+‖fderiv ℝ u z‖^2)≤N→
      ∃s∈Ioo R (2*R),∀z∈sphere (0:Plane) s,
        |u z|≤A/L+2+(2*R)*(L+A):=by
  dsimp only
  intro u hu hMass
  let L:=2*Real.pi
  let M:=N/R^2+1
  let A:=(L/surfaceMass)*M
  have hL:0<L:=by dsimp [L]; positivity
  have hM:0≤M:=by dsimp [M]; positivity
  have hA:0≤A:=by have H:=surfaceMass_pos; dsimp [A]; positivity
  let e:=fun z:Plane=>u z^2+‖fderiv ℝ u z‖^2
  have he:Continuous e:=(hu.continuous.pow 2).add ((hu.continuous_fderiv (by simp)).norm.pow 2)
  have he₀(z:Plane):0≤e z:=add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hPolar:=annulus_polar_integral he hR
  have hInt:(∫ s in R..2*R,s*sphereIntegral e s)≤N:=hPolar.symm.trans_le hMass
  have hsc:=continuous_sphereIntegral he
  obtain ⟨s,hs,hsE⟩:∃s∈Ioo R (2*R),sphereIntegral e s≤M:=by
    by_contra! H
    have hLow:(∫ t in R..2*R, R*M)≤∫t in R..2*R,t*sphereIntegral e t:=by
      apply intervalIntegral.integral_mono_on_of_le_Ioo (show R≤2*R by linarith)
        (continuous_const.intervalIntegrable _ _) ((continuous_id.mul hsc).intervalIntegrable _ _)
      intro t ht
      exact mul_le_mul ht.1.le (H t ht).le hM (hR.le.trans ht.1.le)
    rw [intervalIntegral.integral_const] at hLow
    simp only [smul_eq_mul] at hLow
    have hMR:R^2*M=N+R^2:=by
      dsimp [M]
      field_simp [hR.ne']
    have HH:(2*R-R)*(R*M)=R^2*M:=by ring
    rw [HH,hMR] at hLow
    nlinarith only [hLow,hInt,sq_pos_of_pos hR]
  let p:ℝ→Plane:=fun t=>s • (unitCirclePoint t).1
  let v:ℝ→ℝ:=fun t=>u (p t)
  let F:ℝ→ℝ:=fun t=>e (p t)
  have hp₀:Continuous (fun t:ℝ=>(unitCirclePoint t).1):=continuous_subtype_val.comp continuous_unitCirclePoint
  have hp:Continuous p:=by
    dsimp [p]
    fun_prop
  have hF:Continuous F:=he.comp hp
  have hF₀(t:ℝ):0≤F t:=he₀ _
  have hv:Continuous v:=hu.continuous.comp hp
  have hFmass:(∫t in 0..L,F t)≤A:=by
    rw [show (∫t in 0..L,F t)=(L/surfaceMass)*sphereIntegral e s from angular_surface_integral he s]
    exact mul_le_mul_of_nonneg_left hsE (div_nonneg hL.le surfaceMass_pos.le)
  obtain ⟨t₀,ht₀,htv⟩:∃t∈Ioo 0 L,v t^2≤A/L+1:=by
    by_contra! H
    have hlow:(∫ t in 0..L,A/L+1)≤∫t in 0..L,F t:=by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hL.le
        (continuous_const.intervalIntegrable _ _) (hF.intervalIntegrable _ _)
      intro t ht
      exact (H t ht).le.trans (by dsimp [F,e,v]; exact le_add_of_nonneg_right (sq_nonneg _))
    rw [intervalIntegral.integral_const] at hlow
    simp only [sub_zero,smul_eq_mul] at hlow
    rw [show L*(A/L+1)=A+L by field_simp [hL.ne'] ] at hlow
    linarith
  have htBound:|v t₀|≤A/L+2:=by
    have H:(|v t₀|)^2=(v t₀)^2:=sq_abs _
    nlinarith only [htv,H,sq_nonneg (|v t₀|-1)]
  let W:ℝ→Plane:=fun t=>polarRadialVector 1 t (e0 1)
  have hW:Continuous W:=(continuous_polarRadialVector 1).comp (continuous_id.prodMk continuous_const)
  have hWnorm(t:ℝ):‖W t‖=1:=by
    have H:=norm_sq_joinCoord 1 (-Real.sin t) (Real.cos t • e0 1)
    rw [norm_smul,Real.norm_eq_abs,norm_e0,mul_one,sq_abs,neg_sq] at H
    change ‖W t‖^2=Real.sin t^2+Real.cos t^2 at H
    rw [Real.sin_sq_add_cos_sq] at H
    nlinarith [norm_nonneg (W t)]
  let D:ℝ→ℝ:=fun t=> fderiv ℝ u (p t) (s • W t)
  have hWs:Continuous (fun t:ℝ=>s • W t):=by fun_prop
  have hDc:Continuous D:=((hu.continuous_fderiv (by simp)).comp hp).clm_apply hWs
  have hD(t:ℝ):HasDerivAt v (D t) t:=by
    have hP:HasDerivAt p (s • W t) t:=(hasDerivAt_polarPoint 1 t (e0 1)).const_smul s
    exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hP
  have hDle(t:ℝ):|D t|≤(2*R)*(1+F t):=by
    have hs₀:0<s:=hR.trans hs.1
    have HH:= (fderiv ℝ u (p t)).le_opNorm (s • W t)
    rw [norm_smul,Real.norm_eq_abs] at HH
    rw [show ‖s‖=s by rw [Real.norm_eq_abs,abs_of_pos hs₀],hWnorm,mul_one] at HH
    change |D t|≤‖fderiv ℝ u (p t)‖*s at HH
    have H:‖fderiv ℝ u (p t)‖≤1+F t:=by
      dsimp [F,e]
      nlinarith [sq_nonneg (‖fderiv ℝ u (p t)‖-1),sq_nonneg (u (p t))]
    exact HH.trans (by rw [mul_comm]; exact mul_le_mul hs.2.le H (norm_nonneg _) (by positivity))
  have hDint:(∫ t in Icc (0:ℝ) L,|D t|)≤(2*R)*(L+A):=by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hL.le]
    calc
      _≤∫t in 0..L,(2*R)*(1+F t):=
        intervalIntegral.integral_mono_on hL.le (hDc.abs.intervalIntegrable _ _)
          ((continuous_const.mul (continuous_const.add hF)).intervalIntegrable _ _) (fun t _=>hDle t)
      _=(2*R)*(L+∫t in 0..L,F t):=by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
          (continuous_const.intervalIntegrable _ _) (hF.intervalIntegrable _ _),
          intervalIntegral.integral_const]
        simp
      _≤_:=mul_le_mul_of_nonneg_left (add_le_add_right hFmass _) (by positivity)
  refine ⟨s,hs,?_⟩
  intro z hz
  have hs₀:0<s:=hR.trans hs.1
  have hzn:‖z‖=s:=by simpa only [mem_sphere,dist_zero_right] using hz
  let w:UnitSphere 2:=⟨s⁻¹ • z,by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs₀),
      hzn,inv_mul_cancel₀ hs₀.ne']⟩
  obtain ⟨t,ht,hteq⟩:=angular_circle_surjective w
  have hpz:p t=z:=by
    change s • (unitCirclePoint t).1=z
    rw [hteq]
    change s • (s⁻¹ • z)=z
    rw [smul_smul,mul_inv_cancel₀ hs₀.ne',one_smul]
  have hosc:=line_oscillation hDc hD ht ⟨ht₀.1.le,ht₀.2.le⟩
  have huBound:|v t|≤A/L+2+(2*R)*(L+A):=by
    have H:|v t|≤|v t-v t₀|+|v t₀|:=by
      simpa only [sub_add_cancel] using abs_add_le (v t-v t₀) (v t₀)
    linarith [H,hosc,hDint,htBound]
  change |u z|≤_
  simpa only [v,hpz] using huBound

/-- Selection of a true circle of intermediate radius with a
uniform scalar bound from an ordinary annular H1 energy bound. -/
theorem exists_circle_uniform_bound_of_annular_H1 {R N:ℝ}(hR:0<R)(hN:0≤N):
    ∃C≥0,∀(c:Plane)(h:Plane→ℝ),
      ContDiffOn ℝ ∞ h (ball c (3*R))→
      IntegrableOn (fun z=>h z^2+‖fderiv ℝ h z‖^2) (ball c (2*R) \ closedBall c R)→
      (∫z in ball c (2*R) \ closedBall c R,h z^2+‖fderiv ℝ h z‖^2)≤N→
      ∃s∈Ioo R (2*R),∀z∈sphere c s,|h z|≤C:=by
  let L:=2*Real.pi
  let A:=(L/surfaceMass)*(N/R^2+1)
  let C:=A/L+2+(2*R)*(L+A)
  have hL:0<L:=by dsimp [L]; positivity
  have hA:0≤A:=by have H:=surfaceMass_pos; dsimp [A]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro c h hh _hhi hMass
  obtain ⟨g,hg,_,hgerm⟩:=exists_compact_smooth_extension (isCompact_closedBall c (2*R))
    isOpen_ball (closedBall_subset_ball (show 2*R<3*R by linarith))
    (fun z hz=>hh.contDiffAt (isOpen_ball.mem_nhds hz))
  let u:Plane→ℝ:=fun z=>g (z+c)
  have hu:ContDiff ℝ ∞ u:=hg.comp (contDiff_id.add contDiff_const)
  let f:Plane→ℝ:=fun z=>h z^2+‖fderiv ℝ h z‖^2
  let K:=ball c (2*R) \ closedBall c R
  let K₀:=ball (0:Plane) (2*R) \ closedBall 0 R
  have hKm:MeasurableSet K:=measurableSet_ball.diff isClosed_closedBall.measurableSet
  have hK₀m:MeasurableSet K₀:=measurableSet_ball.diff isClosed_closedBall.measurableSet
  have hTrans(z:Plane):z∈K₀↔z+c∈K:=by
    simp [K₀,K,mem_ball,mem_closedBall,dist_eq_norm]
  have hfd(z:Plane):fderiv ℝ u z=fderiv ℝ g (z+c):=fderiv_comp_add_right (f:=g) (x:=z) c
  have hMass₀:(∫ z in K₀,u z^2+‖fderiv ℝ u z‖^2)≤N:=by
    calc
      _=∫z in K₀,f (z+c):=by
        apply setIntegral_congr_fun hK₀m
        intro z hz
        have he:=hgerm (z+c) (ball_subset_closedBall ((hTrans z).mp hz).1)
        dsimp [u,f]
        rw [hfd,he.fderiv_eq,he.self_of_nhds]
      _=∫z in K,f z:=by
        rw [←integral_indicator hK₀m,←integral_indicator hKm]
        have H:=(measurePreserving_add_right (volume:Measure Plane) c).integral_comp
          (Homeomorph.addRight c).measurableEmbedding (K.indicator f)
        convert H using 1
        apply integral_congr_ae
        filter_upwards with z
        by_cases hz:z∈K₀
        · rw [indicator_of_mem hz,indicator_of_mem ((hTrans z).mp hz)]
        · rw [indicator_of_notMem hz,indicator_of_notMem (fun h=>(hz ((hTrans z).mpr h)))]
      _≤N:=hMass
  obtain ⟨s,hs,H⟩:=origin_circle_uniform_bound hR hN u hu hMass₀
  refine ⟨s,hs,?_⟩
  intro z hz
  have hz':z-c∈sphere (0:Plane) s:=by
    rw [mem_sphere,dist_zero_right]
    exact hz
  have hx:z∈closedBall c (2*R):=by
    simp only [mem_closedBall]
    rw [mem_sphere] at hz
    rw [hz]
    exact hs.2.le
  have hU:u (z-c)=h z:=by
    change g (z-c+c)=h z
    rw [sub_add_cancel,(hgerm z hx).self_of_nhds]
  have hbound:=H (z-c) hz'
  rw [hU] at hbound
  exact hbound

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
