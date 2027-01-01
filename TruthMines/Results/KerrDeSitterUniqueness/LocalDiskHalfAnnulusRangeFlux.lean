/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfAnnulusFlux
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfAnnulusFlux
import Mathlib.Tactic

/-! # Actual normal flux on arbitrary radial ranges

This is the same polar Fubini radius-selection and half-disk
divergence argument as the dyadic half-annulus theorem. The lower
and upper radii are independent, so the bound uses the actual
width of the annulus. The selected radius and fixed smaller
diameter are genuine ordinary line integrals.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Interval BigOperators
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity.Frequency (unitSphere_norm)
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Topology.BrouwerDegree
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def upperHalfAnnulusRange (A B:ℝ):Set Plane :=
  (ball 0 B \ closedBall 0 A)∩{z|0<z 1}

theorem upper_halfAnnulus_range_polar {e:Plane→ℝ}(he:Continuous e) {A B:ℝ}(hA:0<A)(hAB:A<B) :
    (∫z in upperHalfAnnulusRange A B,e z)=
      ∫r in A..B,r*(∫w:UnitSphere 2 in {w|0<w.val 1},
        e (r • (w:Plane)) ∂surfaceMeasure 2) := by
  let K:=upperHalfAnnulusRange A B
  let U:={w:UnitSphere 2|0<w.val 1}
  let f:=K.indicator e
  have hK:MeasurableSet K:=(measurableSet_ball.diff isClosed_closedBall.measurableSet).inter upperHalf_measurable
  have hi:Integrable f:=(integrable_indicator_iff hK).mpr
    ((he.continuousOn.integrableOn_compact (isCompact_closedBall (0:Plane) B)).mono_set
      (fun _ hz=>ball_subset_closedBall hz.1.1))
  change (∫z in K,e z)=_
  rw [←integral_indicator hK,integral_polar (n:=2) (by decide) hi]
  simp only [Nat.reduceSubDiff,pow_one]
  rw [intervalIntegral.integral_of_le (hAB.le),
    ←setIntegral_congr_set Ioo_ae_eq_Ioc,←integral_indicator measurableSet_Ioo,
    ←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs:0<s
  · rw [indicator_of_mem (show s∈Ioi (0:ℝ) from hs)]
    by_cases hsK:s∈Ioo A B
    · rw [indicator_of_mem hsK]
      congr 1
      change sphereIntegral f s=∫w in U,e (s • (w:Plane)) ∂surfaceMeasure 2
      rw [←integral_indicator upperSphere_measurable]
      unfold sphereIntegral
      apply integral_congr_ae
      filter_upwards with w
      have hn:‖s • (w:Plane)‖=s:=by
        rw [norm_smul,unitSphere_norm,Real.norm_eq_abs,abs_of_pos hs,mul_one]
      have heq : s • (w:Plane)∈K ↔ w∈U := by
        change ((s • (w:Plane)∈ball (0:Plane) B \ closedBall 0 A) ∧
          0<s*w.val 1) ↔ 0<w.val 1
        simp only [Set.mem_sdiff,mem_ball,mem_closedBall,dist_zero_right,hn]
        rw [mul_pos_iff_of_pos_left hs]
        exact ⟨fun h=>h.2,fun h=>⟨⟨hsK.2,not_le.mpr hsK.1⟩,h⟩⟩
      by_cases hw:w∈U
      · rw [show f (s • (w:Plane))=e (s • (w:Plane)) from indicator_of_mem (heq.mpr hw) _,
          indicator_of_mem hw]
      · rw [show f (s • (w:Plane))=0 from indicator_of_notMem (fun h=>hw (heq.mp h)) _,
          indicator_of_notMem hw]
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
          have H:s • (w:Plane)∈ball (0:Plane) B \ closedBall 0 A:=hw.1
          simp only [Set.mem_sdiff,mem_ball,mem_closedBall,dist_zero_right,hn] at H
          exact ⟨lt_of_not_ge H.2,H.1⟩
        rw [hf]
        simp
      rw [H,mul_zero]
  · rw [indicator_of_notMem (show s∉Ioi (0:ℝ) from hs),
      indicator_of_notMem (fun h:s∈Ioo A B=>hs (hA.trans h.1))]

theorem upper_halfAnnulus_range_select_radius {A B ε M:ℝ}(hA:0<A)(hAB:A<B)(hε:0<ε)(_hM:0≤M)
    (F:Plane→Plane)(hF:ContDiffOn ℝ ∞ F (ball 0 (B+ε)))
    (hMass:IntegrableOn (fun z=>‖F z‖) (upperHalfAnnulusRange A B) volume ∧
      (∫z in upperHalfAnnulusRange A B,‖F z‖)≤M) :
    ∃r∈Ioo A B,r*(∫w:UnitSphere 2 in {w|0<w.val 1},‖F (r • (w:Plane))‖ ∂surfaceMeasure 2)≤M/(B-A)+1 := by
  obtain ⟨W,hW,_,hEq⟩:=exists_compact_smooth_extension (isCompact_closedBall (0:Plane) B)
    isOpen_ball (closedBall_subset_ball (show B<B+ε by linarith))
    (fun z hz=>hF.contDiffAt (isOpen_ball.mem_nhds hz))
  have hMassW:(∫z in upperHalfAnnulusRange A B,‖W z‖)≤M:=by
    refine (setIntegral_congr_fun ((measurableSet_ball.diff isClosed_closedBall.measurableSet).inter
      upperHalf_measurable) (fun z hz=>congrArg norm ((hEq z (ball_subset_closedBall hz.1.1)).eq_of_nhds))).trans_le hMass.2
  let e:=fun z=>‖W z‖
  let g:=fun r:ℝ=>r*(∫w:UnitSphere 2 in {w|0<w.val 1},e (r • (w:Plane)) ∂surfaceMeasure 2)
  have hG:Continuous g:=continuous_id.mul (upper_sphere_integral_continuous hW.continuous.norm)
  have hInt:(∫r in A..B,g r)≤M:=(upper_halfAnnulus_range_polar hW.continuous.norm hA hAB).symm.trans_le hMassW
  obtain ⟨r,hr,hb⟩:∃r∈Ioo A B,g r≤M/(B-A)+1:=by
    by_contra! H
    have hlow:(∫r in A..B,M/(B-A)+1)≤∫r in A..B,g r:=
      intervalIntegral.integral_mono_on_of_le_Ioo (by linarith)
        (continuous_const.intervalIntegrable _ _) (hG.intervalIntegrable _ _)
        (fun _ hz=>(H _ hz).le)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hlow
    have hE:(B-A)*(M/(B-A)+1)=M+(B-A):=by field_simp [(sub_pos.mpr hAB).ne']
    rw [hE] at hlow
    linarith
  refine ⟨r,hr,?_⟩
  have hE:(∫w:UnitSphere 2 in {w|0<w.val 1},‖F (r • (w:Plane))‖ ∂surfaceMeasure 2)=
      ∫w:UnitSphere 2 in {w|0<w.val 1},‖W (r • (w:Plane))‖ ∂surfaceMeasure 2:=by
    apply setIntegral_congr_fun upperSphere_measurable
    intro w _
    have hn:‖r • (w:Plane)‖=r:=by
      rw [norm_smul,unitSphere_norm,Real.norm_eq_abs,abs_of_pos (hA.trans hr.1),mul_one]
    exact congrArg norm ((hEq _ (mem_closedBall.mpr (by rw [dist_zero_right,hn];exact hr.2.le))).eq_of_nhds).symm
  rw [hE]
  exact hb

private theorem halfDisk_normal_flux_range_bounds {R A B ε M:ℝ}(_hR:0<R)(hRA:R≤A)
    (hA:0<A)(hAB:A<B)(hε:0<ε)(hM:0≤M)
    (F:Plane→Plane)(hF:ContDiffOn ℝ ∞ F (ball 0 (B+ε)))
    (hdiv:∀z∈ball (0:Plane) B,0<z 1 → divergence F z=0)
    (hsign:∀t∈Icc (-B) B,0≤F (microscopicEuclidean (t,0)) 1)
    (hMass:IntegrableOn (fun z=>‖F z‖) (upperHalfAnnulusRange A B) volume ∧
      (∫z in upperHalfAnnulusRange A B,‖F z‖)≤M) :
    (IntegrableOn (fun t=>F (microscopicEuclidean (t,0)) 1) (Icc (-R) R) volume ∧
      (∫t in Icc (-R) R,F (microscopicEuclidean (t,0)) 1)≤M/(B-A)+1) ∧
    ∃r∈Ioo A B,IntegrableOn (fun t=>|F (microscopicEuclidean (t,0)) 1|) (Icc (-r) r) volume ∧
      (∫t in Icc (-r) r,|F (microscopicEuclidean (t,0)) 1|)≤M/(B-A)+1 := by
  obtain ⟨r,hr,hb⟩:=upper_halfAnnulus_range_select_radius hA hAB hε hM F hF hMass
  have hrp:0<r:=hA.trans hr.1
  have hr3:r<B+ε:=hr.2.trans (by linarith)
  have hflux:=integral_halfDisk_div_eq_flux_local hrp hr3 hF
  have hzero:(∫z in ball (0:Plane) r∩{z|0<z 1},divergence F z)=0:=by
    rw [show (∫z in ball (0:Plane) r∩{z|0<z 1},divergence F z)=
      ∫z in ball (0:Plane) r∩{z|0<z 1},(0:ℝ) from
      setIntegral_congr_fun (measurableSet_ball.inter upperHalf_measurable)
        (fun z hz=>hdiv z (ball_subset_ball hr.2.le hz.1) hz.2)]
    simp
  rw [hzero] at hflux
  obtain ⟨W,hW,_,hEq⟩:=exists_compact_smooth_extension (isCompact_closedBall (0:Plane) B)
    isOpen_ball (closedBall_subset_ball (show B<B+ε by linarith))
    (fun z hz=>hF.contDiffAt (isOpen_ball.mem_nhds hz))
  let U:={w:UnitSphere 2|0<w.val 1}
  let f:=fun w:UnitSphere 2=>∑ i:Fin 2,F (r • (w:Plane)) i*w.val i
  let g:=fun w:UnitSphere 2=>‖F (r • (w:Plane))‖
  have he (w:UnitSphere 2):W (r • (w:Plane))=F (r • (w:Plane)):=by
    apply (hEq _ _).eq_of_nhds
    rw [mem_closedBall,dist_zero_right,norm_smul,unitSphere_norm,Real.norm_eq_abs,abs_of_pos hrp,mul_one]
    exact hr.2.le
  have hv:Continuous (fun w:UnitSphere 2=>r • (w:Plane)) :=
    (show Continuous (fun _ : UnitSphere 2=>r) from continuous_const).smul
      (continuous_subtype_val : Continuous (fun w:UnitSphere 2=>(w:Plane)))
  have hfc:Continuous f:=by
    have E:f=(fun w:UnitSphere 2=>∑i:Fin 2,W (r • (w:Plane)) i*w.val i):=by funext w;simp [f,he w]
    rw [E]
    exact continuous_finsetSum _ fun i _=>
      ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp
        (hW.continuous.comp hv)).mul
          ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp continuous_subtype_val)
  have hgc:Continuous g:=by
    have E:g=(fun w:UnitSphere 2=>‖W (r • (w:Plane))‖):=by funext w;simp [g,he w]
    rw [E]
    exact (hW.continuous.comp hv).norm
  have if' : IntegrableOn f U (surfaceMeasure 2):=
    (hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have ig' : IntegrableOn g U (surfaceMeasure 2):=
    (hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hm:(∫w in U,f w ∂surfaceMeasure 2)≤∫w in U,g w ∂surfaceMeasure 2:=by
    refine setIntegral_mono_on if' ig' upperSphere_measurable (fun w _=>?_ )
    have H:=real_inner_le_norm (w:Plane) (F (r • (w:Plane)))
    rw [unitSphere_norm,one_mul,EuclideanSpace.inner_eq_star_dotProduct] at H
    simpa only [dotProduct,star_trivial,mul_comm,f,g] using H
  let d:=fun t:ℝ=>F (microscopicEuclidean (t,0)) 1
  have idall:IntegrableOn d (Icc (-B) B) volume:=by
    have hC:Continuous (fun t:ℝ=>W (microscopicEuclidean (t,0)) 1):=
      (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.comp
        (hW.continuous.comp (microscopicEuclidean_smooth.continuous.comp (continuous_id.prodMk continuous_const)))
    refine (hC.continuousOn.integrableOn_compact isCompact_Icc).congr_fun (fun t ht=>?_ ) measurableSet_Icc
    have hnorm:‖microscopicEuclidean (t,0)‖=|t|:=by
      rw [←Real.sqrt_sq (norm_nonneg _),EuclideanSpace.norm_sq_eq]
      simp [microscopicEuclidean,Fin.sum_univ_two,Real.sqrt_sq_eq_abs]
    have hle:‖microscopicEuclidean (t,0)‖≤B:=by rw [hnorm];exact abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
    exact congrArg (fun z:Plane=>z 1) ((hEq _ (mem_closedBall.mpr (by simpa only [dist_zero_right] using hle))).eq_of_nhds)
  have hlarge:Icc (-r) r⊆Icc (-B) B:=Icc_subset_Icc (by linarith [hr.2]) hr.2.le
  have hsmall:Icc (-R) R⊆Icc (-r) r:=Icc_subset_Icc (by linarith [hr.1]) (hRA.trans hr.1.le)
  have idr:IntegrableOn d (Icc (-r) r) volume:=idall.mono_set hlarge
  have hmono:(∫t in Icc (-R) R,d t)≤∫t in Icc (-r) r,d t:=
    setIntegral_mono_set idr ((ae_restrict_mem measurableSet_Icc).mono fun t ht=>hsign t (hlarge ht))
      hsmall.eventuallySubset
  have hd:(∫t in Icc (-r) r,d t)=r*(∫w in U,f w ∂surfaceMeasure 2):=by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith: -r≤r)]
    change (∫t in -r..r,F (microscopicEuclidean (t,0)) 1)=_
    exact (sub_eq_zero.mp hflux.symm).symm
  have hlast : (∫t in Icc (-r) r,d t)≤M/(B-A)+1 := hd.trans_le ((mul_le_mul_of_nonneg_left hm hrp.le).trans hb)
  refine ⟨⟨idr.mono_set hsmall,hmono.trans hlast⟩,r,hr,?_⟩
  refine ⟨idr.abs,?_⟩
  exact (setIntegral_congr_fun measurableSet_Icc (fun t ht=>abs_of_nonneg (hsign t (hlarge ht)))).trans_le hlast

/-- The nonnegative fixed smaller-diameter integral, controlled by
the actual arbitrary-range annular norm mass. -/
theorem halfDisk_normal_flux_le_annular_range_mass {R A B ε M:ℝ}
    (hR:0<R)(hRA:R≤A)(hA:0<A)(hAB:A<B)(hε:0<ε)(hM:0≤M)
    (F:Plane→Plane)(hF:ContDiffOn ℝ ∞ F (ball 0 (B+ε)))
    (hdiv:∀z∈ball (0:Plane) B,0<z 1 → divergence F z=0)
    (hsign:∀t∈Icc (-B) B,0≤F (microscopicEuclidean (t,0)) 1)
    (hMass:IntegrableOn (fun z=>‖F z‖) (upperHalfAnnulusRange A B) volume ∧
      (∫z in upperHalfAnnulusRange A B,‖F z‖)≤M):
    IntegrableOn (fun t=>F (microscopicEuclidean (t,0)) 1) (Icc (-R) R) volume ∧
      (∫t in Icc (-R) R,F (microscopicEuclidean (t,0)) 1)≤M/(B-A)+1:=
  (halfDisk_normal_flux_range_bounds hR hRA hA hAB hε hM F hF hdiv hsign hMass).1

/-- The selected genuine radius with absolute normal line mass
on its own diameter, with the actual annular width in the constant. -/
theorem exists_halfDisk_diameter_flux_bound_of_annular_range_L1 {A B ε M:ℝ}
    (hA:0<A)(hAB:A<B)(hε:0<ε)(hM:0≤M)
    (F:Plane→Plane)(hF:ContDiffOn ℝ ∞ F (ball 0 (B+ε)))
    (hdiv:∀z∈ball (0:Plane) B,0<z 1 → divergence F z=0)
    (hsign:∀t∈Icc (-B) B,0≤F (microscopicEuclidean (t,0)) 1)
    (hMass:IntegrableOn (fun z=>‖F z‖) (upperHalfAnnulusRange A B) volume ∧
      (∫z in upperHalfAnnulusRange A B,‖F z‖)≤M):
    ∃r∈Ioo A B,IntegrableOn (fun t=>|F (microscopicEuclidean (t,0)) 1|) (Icc (-r) r) volume ∧
      (∫t in Icc (-r) r,|F (microscopicEuclidean (t,0)) 1|)≤M/(B-A)+1:=
  (halfDisk_normal_flux_range_bounds hA le_rfl hA hAB hε hM F hF hdiv hsign hMass).2

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
