/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfFluxDiameter

/-! # Actual upper half-disk divergence theorem

Apply the existing genuine full-ball flux identity to the smooth
half-plane cutoff times the field. The two cutoff terms converge to
the bulk divergence and the outward semicircle flux. The additional
normal derivative term converges to the actual diameter integral.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Interval BigOperators
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Topology.BrouwerDegree
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The genuine divergence theorem on the open upper half-disk, with
the outward semicircular flux and the negative normal diameter flux.
The boundary terms are the radial surface measure and ordinary
Lebesgue length, not arbitrary boundary functionals. -/
theorem integral_halfDisk_div_eq_flux (F:Plane→Plane)(hF:ContDiff ℝ ∞ F)
    {r:ℝ}(hr:0<r):
    (∫ z in ball (0:Plane) r ∩ {z|0<z 1},divergence F z)=
      r*(∫ w:UnitSphere 2 in {w|0<w.val 1},
        ∑ i:Fin 2,F (r • (w:Plane)) i*w.val i ∂surfaceMeasure 2)-
        ∫ t in -r..r,F (microscopicEuclidean (t,0)) 1:=by
  let μ:Measure Plane:=volume.restrict (ball (0:Plane) r)
  let v:UnitSphere 2→Plane:=fun w=>r • (w:Plane)
  let g:UnitSphere 2→ℝ:=fun w=>∑ i:Fin 2,F (r • (w:Plane)) i*w.val i
  have hv:Continuous v:=(show Continuous (fun _ : UnitSphere 2=>r) from continuous_const).smul (continuous_subtype_val : Continuous (fun w:UnitSphere 2=>(w:Plane)))
  have hg:Continuous g:=continuous_finsetSum _ fun i _=>
    (((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp (hF.continuous.comp hv))).mul
      ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp continuous_subtype_val)
  have hgi:Integrable g (surfaceMeasure 2):=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiv:=halfFlux_continuous_divergence hF
  have hdi:Integrable (divergence F) μ:=
    (hdiv.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hD:=tendsto_halfCutoff_integral μ id measurable_id (divergence F) hdi
  change Tendsto (fun n=>∫ z in ball (0:Plane) r,halfCutoff n z*divergence F z) atTop
    (𝓝 (∫ z in {z:Plane|0<z 1},divergence F z ∂μ)) at hD
  have hmeas:MeasurableSet {z:Plane|0<z 1}:=
    measurableSet_lt measurable_const (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.measurable
  rw [show (∫ z in {z:Plane|0<z 1},divergence F z ∂μ)=
    ∫ z in ball (0:Plane) r ∩ {z|0<z 1},divergence F z by
      dsimp [μ]
      rw [Measure.restrict_restrict hmeas,inter_comm] ] at hD
  have hS:=tendsto_halfCutoff_integral (surfaceMeasure 2) v hv.measurable g hgi
  have hsset:{w:UnitSphere 2|0<v w 1}={w|0<w.val 1}:=by
    ext w
    change 0<r*w.val 1 ↔ 0<w.val 1
    exact mul_pos_iff_of_pos_left hr
  rw [hsset] at hS
  have hR:=tendsto_halfCutoffRate_integral F hF.continuous hr
  have hEq (n:ℕ):
      (∫ z in ball (0:Plane) r,halfCutoff n z*divergence F z)+
      (∫ z in ball (0:Plane) r,halfCutoffRate n z*F z 1)=
        r*∫ w:UnitSphere 2,halfCutoff n (v w)*g w ∂surfaceMeasure 2:=by
    have hi₁:IntegrableOn (fun z=>halfCutoff n z*divergence F z) (ball (0:Plane) r):=
      (((halfCutoff_smooth n).continuous.mul hdiv).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hi₂:IntegrableOn (fun z=>halfCutoffRate n z*F z 1) (ball (0:Plane) r):=
      (((halfCutoffRate_continuous n).mul ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.comp hF.continuous)).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have h : (∫ z in ball (0:Plane) r,divergence (fun w=>halfCutoff n w • F w) z)=
        sphereFlux (fun w=>halfCutoff n w • F w) r :=
      integral_ball_div_eq_flux (n:=2) (by decide) ((halfCutoff_smooth n).smul hF) hr
    simp_rw [halfCutoff_divergence F hF n] at h
    rw [integral_add hi₁ hi₂] at h
    unfold sphereFlux at h
    simp only [Nat.reduceSubDiff,pow_one] at h
    rw [h]
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    unfold v g
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (halfCutoff n (r • (w:Plane))*F (r • (w:Plane)) i)*w.val i=_
    ring
  have hL:=hD.add hR
  have hright:Tendsto (fun n=>r*∫ w:UnitSphere 2,halfCutoff n (v w)*g w ∂surfaceMeasure 2) atTop
      (𝓝 (r*∫ w:UnitSphere 2 in {w|0<w.val 1},g w ∂surfaceMeasure 2)):=
    tendsto_const_nhds.mul hS
  have hright' := hright.congr' (Filter.Eventually.of_forall fun n=>(hEq n).symm)
  have hfinal:=tendsto_nhds_unique hL hright'
  dsimp [g] at hfinal
  linarith

/-- The same flux identity for a field smooth only on a larger disk.
A genuine smooth bump gives a global extension agreeing on the
closed smaller disk and hence on both boundary pieces. -/
theorem integral_halfDisk_div_eq_flux_local {F:Plane→Plane}{r R:ℝ}
    (hr:0<r)(hrR:r<R)(hF:ContDiffOn ℝ ∞ F (ball 0 R)):
    (∫ z in ball (0:Plane) r ∩ {z|0<z 1},divergence F z)=
      r*(∫ w:UnitSphere 2 in {w|0<w.val 1},
        ∑ i:Fin 2,F (r • (w:Plane)) i*w.val i ∂surfaceMeasure 2)-
        ∫ t in -r..r,F (microscopicEuclidean (t,0)) 1:=by
  let χ:ContDiffBump (0:Plane):=⟨r,(r+R)/2,hr,by linarith⟩
  let W:Plane→Plane:=fun z=>χ z • F z
  have he:EqOn W F (closedBall 0 r):=by
    intro z hz
    simp [W,χ.one_of_mem_closedBall (show z∈closedBall 0 χ.rIn from hz)]
  have hw:ContDiff ℝ ∞ W:=by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz:z∈ball (0:Plane) R
    · exact χ.contDiffAt.smul (hF.contDiffAt (isOpen_ball.mem_nhds hz))
    · have hnot:z∉tsupport χ:=by
        rw [χ.tsupport_eq]
        exact fun h=>hz (mem_ball.mpr ((mem_closedBall.mp h).trans_lt (by dsimp [χ]; linarith)))
      apply (contDiffAt_const (c:=(0:Plane))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with w hw
      have hχ:χ w=0:=by
        by_contra hn
        exact hw (subset_tsupport (χ:Plane→ℝ) hn)
      simp [W,hχ]
  have hd:EqOn (divergence W) (divergence F) (ball 0 r):=by
    intro z hz
    have h:W=ᶠ[𝓝 z]F:=by
      filter_upwards [isOpen_ball.mem_nhds hz] with t ht
      exact he (ball_subset_closedBall ht)
    unfold divergence
    rw [h.fderiv_eq]
  have hbulk:(∫ z in ball (0:Plane) r ∩ {z|0<z 1},divergence W z)=
      ∫ z in ball (0:Plane) r ∩ {z|0<z 1},divergence F z:=by
    apply setIntegral_congr_fun (measurableSet_ball.inter (measurableSet_lt measurable_const
      (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.measurable))
    exact fun z hz=>hd hz.1
  have hsem:(∫ w:UnitSphere 2 in {w|0<w.val 1},
      ∑ i:Fin 2,W (r • (w:Plane)) i*w.val i ∂surfaceMeasure 2)=
      ∫ w:UnitSphere 2 in {w|0<w.val 1},
      ∑ i:Fin 2,F (r • (w:Plane)) i*w.val i ∂surfaceMeasure 2:=by
    apply setIntegral_congr_fun (measurableSet_lt measurable_const
      ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.comp continuous_subtype_val).measurable)
    intro w _
    have hn:‖(w:Plane)‖=1:=by simpa only [mem_sphere,dist_zero_right] using w.property
    change (∑ i:Fin 2,W (r•(w:Plane)) i*w.val i)=
      ∑ i:Fin 2,F (r•(w:Plane)) i*w.val i
    rw [he (show r • (w:Plane)∈closedBall 0 r by
      rw [mem_closedBall,dist_zero_right,norm_smul,hn,Real.norm_eq_abs,abs_of_pos hr,mul_one])]
  have hdiam:(∫ t in -r..r,W (microscopicEuclidean (t,0)) 1)=
      ∫ t in -r..r,F (microscopicEuclidean (t,0)) 1:=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : -r≤r)] at ht
    have hn:‖microscopicEuclidean (t,0)‖=|t|:=by
      rw [PiLp.norm_eq_of_L2]
      simp [microscopicEuclidean,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs]
    change W (microscopicEuclidean (t,0)) 1=F (microscopicEuclidean (t,0)) 1
    rw [he (show microscopicEuclidean (t,0)∈closedBall 0 r by
      rw [mem_closedBall,dist_zero_right,hn]
      exact abs_le.mpr ht)]
  have h:=integral_halfDisk_div_eq_flux W hw hr
  rw [hbulk,hsem,hdiam] at h
  exact h

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
