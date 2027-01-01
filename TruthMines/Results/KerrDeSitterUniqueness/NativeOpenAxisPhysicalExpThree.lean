/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisMatchedAllOrders
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalizedWindows
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisSigmaUpper
import Mathlib.Tactic

/-! # Uniform physical cubic conformal mass in ordinary-axis unit strips

The fixed-radius raw conformal moment in the actual signed ordinary
axis chart covers a narrow strip by a uniformly finite physical grid.
The remaining angular portion is strictly away from both axes and
uses the genuine fixed-spin scalar estimate. No corner or horizon
coverage is asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff ENNReal BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The true physical rectangle in the Euclidean plane. -/
def nativeOpenAxisPhysicalPackedRect (north:Bool)(δ a b:ℝ):Set E₂ :=
  euclideanPlane ⁻¹' nativeOpenAxisPhysicalRect north δ a b

private theorem axisPackedRect_compact (north:Bool)(δ a b:ℝ):
    IsCompact (nativeOpenAxisPhysicalPackedRect north δ a b):=by
  have h:nativeOpenAxisPhysicalPackedRect north δ a b=
      microscopicEuclidean '' nativeOpenAxisPhysicalRect north δ a b:=by
    ext z
    constructor
    · intro hz
      exact ⟨euclideanPlane z,hz,microscopicEuclidean_leftInv z⟩
    · rintro ⟨p,hp,rfl⟩
      change euclideanPlane (microscopicEuclidean p)∈nativeOpenAxisPhysicalRect north δ a b
      rwa [microscopicEuclidean_plane]
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image microscopicEuclidean_smooth.continuous

private theorem axisPackedRect_volume (north:Bool){δ a b:ℝ}(hδ:0≤δ)(hab:a≤b):
    (volume:Measure E₂).real (nativeOpenAxisPhysicalPackedRect north δ a b)=(b-a)*δ:=by
  have hm:MeasurableSet (nativeOpenAxisPhysicalRect north δ a b):=
    measurableSet_Icc.prod measurableSet_Icc
  have hd:relativeAxisCollarUpper north δ-relativeAxisCollarLower north δ=δ:=by
    cases north <;> simp [relativeAxisCollarLower,relativeAxisCollarUpper]
  unfold nativeOpenAxisPhysicalPackedRect
  rw [measureReal_def,euclideanPlane_measurePreserving.measure_preimage hm.nullMeasurableSet]
  unfold nativeOpenAxisPhysicalRect
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hab),hd,ENNReal.toReal_ofReal hδ]

/-- The fixed-radius ordinary-axis estimate is a genuine integral on
the affine image of the signed disk in physical coordinates. -/
private theorem axisAffine_expThree_disk (S:Space)(north:Bool)(c r C:ℝ)
    (hi:IntegrableOn (fun z=>Real.exp (3*nativeOpenAxisReflectedSigma S north c z)) (ball 0 r))
    (hb:(∫z in ball 0 r,Real.exp (3*nativeOpenAxisReflectedSigma S north c z))≤C):
    let F:=fun z:E₂=>Real.exp (3*S.a (physicalTargetPoint S z))
    let D:=nativeOpenAxisAffine north c '' ball 0 r
    IntegrableOn F D volume∧(∫z in D,F z)≤C:=by
  intro F D
  let b:=if north then 0 else Real.pi
  let flip:= !north
  have hp:polarAffine c b flip ⁻¹' D=ball 0 r:=by
    ext z
    constructor
    · rintro ⟨w,hw,h⟩
      have he:w=z:=(polarAffineEquiv c b flip).injective h
      rwa [←he]
    · intro hz
      exact ⟨z,hz,rfl⟩
  have hcomp:IntegrableOn (fun z=>F (polarAffine c b flip z)) (ball 0 r) volume:=hi
  have hI:IntegrableOn F D volume:=by
    apply ((polarAffine_preserving c b flip).integrableOn_comp_preimage
      (polarAffineEquiv c b flip).measurableEmbedding).mp
    rwa [hp]
  refine ⟨hI,?_⟩
  rw [←polarAffine_preimage_integral c b flip F D,hp]
  exact hb

private def axisInwardDistance (north:Bool)(z:E₂):ℝ :=
  if north then z 1 else Real.pi-z 1

private theorem axisInwardDistance_continuous (north:Bool):
    Continuous (axisInwardDistance north):=by
  cases north
  · exact continuous_const.sub (EuclideanSpace.proj (1:Fin 2)).continuous
  · exact (EuclideanSpace.proj (1:Fin 2)).continuous

private theorem axisPackedRect_distance (north:Bool){δ a b:ℝ}{z:E₂}
    (hz:z∈nativeOpenAxisPhysicalPackedRect north δ a b):
    axisInwardDistance north z∈Icc 0 δ:=by
  have hy:z 1∈Icc (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ):=hz.2
  cases north
  · change z 1∈Icc (Real.pi-δ) Real.pi at hy
    exact ⟨by dsimp [axisInwardDistance];linarith [hy.2],by dsimp [axisInwardDistance];linarith [hy.1]⟩
  · exact hy

private theorem axisAffine_disk_contains (north:Bool){c r:ℝ}{z:E₂}
    (hnorm:|z 0-c|+|axisInwardDistance north z|<r):
    z∈nativeOpenAxisAffine north c '' ball 0 r:=by
  let w:=microscopicEuclidean (z 0-c,axisInwardDistance north z)
  refine ⟨w,mem_ball_zero_iff.mpr ((microscopicEuclidean_norm_le _).trans_lt hnorm),?_⟩
  have H:=polarAffine_coords c (if north then 0 else Real.pi) (!north) w
  ext i
  fin_cases i
  · change nativeOpenAxisAffine north c w 0=z 0
    unfold nativeOpenAxisAffine
    rw [H.1]
    change c+(z 0-c)=z 0
    ring
  · change nativeOpenAxisAffine north c w 1=z 1
    unfold nativeOpenAxisAffine
    rw [H.2]
    cases north <;> simp [w,axisInwardDistance,microscopicEuclidean,stdBasis]

/-- Each central physical horizontal interval of width at most one
has bounded raw cubic conformal mass in either fixed ordinary collar.
The auxiliary collar width is at most π/2, so the away-narrow part
never meets the opposite axis. -/
theorem nativeOpenAxis_physical_unit_interval_expThree_bound {Λ J A r0 δ B Mmax δ0:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax)
    (hδ0:0<δ0)(_hδ0δ:δ0≤δ)(hδ0π:δ0≤Real.pi/2):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ → T.J=J →
      S.horizonAreaLeft≤A → S.horizonAreaRight≤A → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B (r0/4)≤Mmax →
      ∀(north:Bool)(a b:ℝ),r0/4≤a → a≤b → b≤S.μ*Real.pi-r0/4 → b-a≤1 →
      let F:=fun z:E₂=>Real.exp (3*S.a (physicalTargetPoint S z))
      let P:=nativeOpenAxisPhysicalPackedRect north δ0 a b
      IntegrableOn F P volume∧(∫z in P,F z)≤C:=by
  obtain ⟨r,hrr,Cr,hCr,Hr⟩:=nativeOpenAxis_matched_all_orders_uniform
    (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax (k:=3) (by norm_num)
  let η:=min (r/4) (δ0/2)
  have hη:0<η:=lt_min (by linarith [hrr.1]) (by positivity)
  have hηr:η≤r/4:=min_le_left _ _
  have hηδ:η≤δ0/2:=min_le_right _ _
  have hηπ:η<Real.pi/2:=by linarith [Real.pi_pos]
  obtain ⟨U,hU,HU⟩:=fixedSpin_awayAxis_sigma_bounds (A:=A) hΛ hJ hη hηπ
  let e:=r/4
  have he:0<e:=by dsimp [e];linarith [hrr.1]
  obtain ⟨N,hN⟩:=exists_nat_gt (1/e)
  let C:=(N:ℝ)*Cr+δ0*Real.exp (3*U)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro S T hS hJ' hAl hAr hrx htw hM north a b ha hab hb hw F P
  have hPc:IsCompact P:=axisPackedRect_compact _ _ _ _
  have hFI:IntegrableOn F P volume:=
    (Real.continuous_exp.comp (continuous_const.mul
      (S.a_smooth.continuous.comp (physicalTargetPoint_smooth S).continuous))).continuousOn.integrableOn_compact hPc
  have hF0(z:E₂):0≤F z:=Real.exp_nonneg _
  let c:=fun i:Fin N=>min b (a+(i.val:ℝ)*e)
  have hc(i:Fin N):c i∈Icc a b:=by
    exact ⟨le_min hab (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) he.le]),min_le_left _ _⟩
  let D:=fun i:Fin N=>nativeOpenAxisAffine north (c i) '' ball (0:E₂) r
  have hDi(i:Fin N):IntegrableOn F (D i) volume∧(∫z in D i,F z)≤Cr:=by
    have had:nativeOpenAxisAdmissible Λ J A r0 δ B Mmax S T (c i):=
      ⟨hS,hJ',hAl,hAr,hrx,ha.trans (hc i).1,(hc i).2.trans hb,htw,hM⟩
    have H:=Hr S T north (c i) had
    exact axisAffine_expThree_disk S north (c i) r Cr H.1 H.2.1
  let E:=P∩{z:E₂|η≤axisInwardDistance north z}
  have hEm:MeasurableSet E:=hPc.measurableSet.inter
    ((axisInwardDistance_continuous north).measurable measurableSet_Ici)
  have hcover:P⊆E∪⋃i,D i:=by
    intro z hz
    by_cases hfar:η≤axisInwardDistance north z
    · exact Or.inl ⟨hz,hfar⟩
    · apply Or.inr
      have hx:z 0∈Icc a b:=hz.1
      have hy:=axisPackedRect_distance north hz
      let j:=⌊(z 0-a)/e⌋₊
      have hj₁:(j:ℝ)≤(z 0-a)/e:=Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) he.le)
      have hj₂:(z 0-a)/e<(j:ℝ)+1:=Nat.lt_floor_add_one _
      have hjN:j<N:=by
        exact_mod_cast (hj₁.trans (div_le_div_of_nonneg_right (by linarith [hx.2]) he.le)).trans_lt hN
      let i:Fin N:=⟨j,hjN⟩
      have hleft:a+(j:ℝ)*e≤z 0:=by
        have H:=(le_div_iff₀ he).1 hj₁
        linarith
      have hright:z 0<a+(j:ℝ)*e+e:=by
        have H:=(div_lt_iff₀ he).1 hj₂
        nlinarith
      have hci:c i=a+(j:ℝ)*e:=min_eq_right (hleft.trans hx.2)
      apply mem_iUnion.mpr
      refine ⟨i,axisAffine_disk_contains north ?_⟩
      rw [hci,abs_of_nonneg (sub_nonneg.mpr hleft),abs_of_nonneg hy.1]
      dsimp [e] at hright ⊢
      linarith [not_le.mp hfar,hηr,hrr.1]
  have hEpt(z:E₂)(hz:z∈E):F z≤Real.exp (3*U):=by
    have hx:z 0∈Icc a b:=hz.1.1
    have hy:=axisPackedRect_distance north hz.1
    have hxp:(physicalTargetPoint S z).1∈Icc 0 Real.pi:=by
      change z 0/S.μ∈Icc 0 Real.pi
      refine ⟨div_nonneg (by linarith [hx.1,ha]) S.μ_pos.le,(div_le_iff₀ S.μ_pos).2 ?_⟩
      linarith [hx.2,hb,hr]
    have hyp:(physicalTargetPoint S z).2∈Icc η (Real.pi-η):=by
      change z 1∈Icc η (Real.pi-η)
      have hlow:η≤axisInwardDistance north z:=hz.2
      cases north
      · dsimp [axisInwardDistance] at hlow hy
        exact ⟨by linarith [hy.2],by linarith⟩
      · dsimp [axisInwardDistance] at hlow hy
        exact ⟨hlow,by linarith [hy.2]⟩
    have H:=HU S T hS hJ' hAl hAr (physicalTargetPoint S z) ⟨hxp,hyp⟩
    apply Real.exp_le_exp.mpr
    change 3*S.a (physicalTargetPoint S z)≤3*U
    linarith [(le_abs_self _).trans H]
  have hEi:IntegrableOn F E volume:=hFI.mono_set inter_subset_left
  have hconst:IntegrableOn (fun _:E₂=>Real.exp (3*U)) P volume:=
    continuous_const.continuousOn.integrableOn_compact hPc
  have hEb:(∫z in E,F z)≤δ0*Real.exp (3*U):=by
    have H:=(setIntegral_mono_on hEi (hconst.mono_set inter_subset_left) hEm hEpt).trans
      (setIntegral_mono_set hconst (Eventually.of_forall fun _=>Real.exp_nonneg _) inter_subset_left.eventuallySubset)
    rw [integral_const,smul_eq_mul,show (volume.restrict P).real univ=volume.real P by simp [measureReal_def],
      axisPackedRect_volume north hδ0.le hab] at H
    exact H.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hw,hδ0.le]) (Real.exp_nonneg _))
  have hlinE:(∫⁻z in E,ENNReal.ofReal (F z))≤ENNReal.ofReal (δ0*Real.exp (3*U)):=by
    rw [←ofReal_integral_eq_lintegral_ofReal hEi (Eventually.of_forall hF0)]
    exact ENNReal.ofReal_le_ofReal hEb
  have hlinD(i:Fin N):(∫⁻z in D i,ENNReal.ofReal (F z))≤ENNReal.ofReal Cr:=by
    rw [←ofReal_integral_eq_lintegral_ofReal (hDi i).1 (Eventually.of_forall hF0)]
    exact ENNReal.ofReal_le_ofReal (hDi i).2
  have hlin:(∫⁻z in P,ENNReal.ofReal (F z))≤ENNReal.ofReal C:=by
    calc
      _≤∫⁻z in E∪⋃i,D i,ENNReal.ofReal (F z):=
        lintegral_mono' (Measure.restrict_mono_set volume hcover) le_rfl
      _≤(∫⁻z in E,ENNReal.ofReal (F z))+(∫⁻z in ⋃i,D i,ENNReal.ofReal (F z)):=
        lintegral_union_le _ _ _
      _≤ENNReal.ofReal (δ0*Real.exp (3*U))+∑'i:Fin N,ENNReal.ofReal Cr:=
        add_le_add hlinE ((lintegral_iUnion_le D _).trans (ENNReal.tsum_le_tsum hlinD))
      _=ENNReal.ofReal C:=by
        rw [tsum_fintype,Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
        dsimp [C]
        rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast,add_comm]
  rw [←ofReal_integral_eq_lintegral_ofReal hFI (Eventually.of_forall hF0)] at hlin
  exact ⟨hFI,(ENNReal.ofReal_le_ofReal_iff (by dsimp [C];positivity)).mp hlin⟩

/-- The literal clipped physical unit window, excluding both horizon
corners. Empty clipped intervals contribute zero. -/
theorem nativeOpenAxis_physical_clipped_unit_expThree_bound {Λ J A r0 δ B Mmax δ0:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax)
    (hδ0:0<δ0)(hδ0δ:δ0≤δ)(hδ0π:δ0≤Real.pi/2):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ → T.J=J →
      S.horizonAreaLeft≤A → S.horizonAreaRight≤A → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B (r0/4)≤Mmax →
      ∀(north:Bool)(x0:ℝ),
      let F:=fun z:E₂=>Real.exp (3*S.a (physicalTargetPoint S z))
      let P:=nativeOpenAxisPhysicalPackedRect north δ0
        (max x0 (r0/4)) (min (x0+1) (S.μ*Real.pi-r0/4))
      IntegrableOn F P volume∧(∫z in P,F z)≤C:=by
  obtain ⟨C,hC,H⟩:=nativeOpenAxis_physical_unit_interval_expThree_bound
    (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax hδ0 hδ0δ hδ0π
  refine ⟨C,hC,?_⟩
  intro S T hS hJ' ha hb hrx htw hM north x0 F P
  let a:=max x0 (r0/4)
  let b:=min (x0+1) (S.μ*Real.pi-r0/4)
  by_cases hab:a≤b
  · exact H S T hS hJ' ha hb hrx htw hM north a b (le_max_right _ _) hab (min_le_right _ _)
      (by dsimp [a,b];linarith [le_max_left x0 (r0/4),min_le_left (x0+1) (S.μ*Real.pi-r0/4)])
  · have hP:P=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hx:z 0∈Icc a b:=hz.1
      exact hab (hx.1.trans hx.2)
    rw [hP]
    simp [hC]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
