/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedTransverseArea
public import TruthMines.Results.KerrDeSitterUniqueness.NativePoleSquareDescent
import all TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedTransverseArea
import all TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripPoleGraph
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.GlobalSmoothMeridian
import Mathlib.Tactic

/-! Smooth pole extensions of the original transverse area profiles.
The even signed graph of the actual elapsed-area isometry, rather than
the mere smoothness of its regular meridian parameter, is what permits
descent through the quadratic pole distance. The original profiles
are retained on the whole closed area interval. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Filter Metric Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- A scalar on the true pole graph with its positive elapsed-area
factor descends to a smooth one-sided profile in normalized area. -/
private theorem poleGraph_scalar_extension {γ:ℝ→OrbitPlane}{D R2:ℝ}{H:OrbitPlane→ℝ}
    (G:InfiniteAreaPoleGraph γ D H)(hR:0<R2)
    (hH:ContDiff ℝ ∞ H)(heH:∀x y:ℝ,H (x,-y)=H (x,y))(hH0:0<H (G.X 0,0))
    (F:OrbitPlane→ℝ)(hF:ContDiff ℝ ∞ F)(heF:∀x y:ℝ,F (x,-y)=F (x,y))
    (P:ℝ→ℝ)(hP:ContinuousAt P 0)
    (hMatch:∀s∈Ioo 0 D,P (s/R2)=F (γ s)):
    ∃g:ℝ→ℝ,ContDiffAt ℝ ∞ g 0∧g 0=P 0∧g=ᶠ[𝓝[>] (0:ℝ)] P := by
  obtain ⟨K,Ks,Ke,K0,δ,δ0,δr,Kval⟩:=axis_distance_squared_factor G.r_pos hH heH
    G.X_smooth G.U_smooth G.X_even G.U_odd G.U_zero hH0 G.η_lim
    (fun y hy=>(G.graph y hy).2.2.2.2.1)
  let A:=fun y:ℝ=>K y/R2
  have As:ContDiff ℝ ∞ A:=Ks.div_const _
  have Ae:Function.Even A:=fun y=>by simp only [A,Ke y]
  have A0:0<A 0:=by unfold A;rw [K0];positivity
  let f:=fun y:ℝ=>F (G.X y,y)
  have fs:ContDiffOn ℝ ∞ f (Ioo (-G.r) G.r):=
    hF.contDiffOn.comp (G.X_smooth.prodMk contDiffOn_id) (fun _ _=>mem_univ _)
  have fe:∀y∈Ioo (-G.r) G.r,f (-y)=f y:=by
    intro y _
    simp only [f,G.X_even y,heF]
  have e:∀ᶠ y in 𝓝[>] (0:ℝ),P (y^2*A y)=f y:=by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds δ0).filter_mono nhdsWithin_le_nhds] with y hy hδ
    have yr:y∈Ioo 0 G.r:=⟨hy,hδ.trans δr⟩
    have hx:=G.graph y yr
    have q:G.η y∈Ioo 0 D:=⟨hx.1.1,hx.1.2.trans_le G.ε_le⟩
    have w:y^2*A y=G.η y/R2:=by
      rw [Kval y ⟨hy,hδ⟩]
      simp only [A]
      ring
    rw [w,hMatch _ q,hx.2.1]
  have z:ContinuousAt (fun y:ℝ=>y^2*A y) 0:=
    (continuousAt_id.pow 2).mul As.continuous.continuousAt
  have z0:(fun y:ℝ=>y^2*A y) 0=0:=by simp
  have Pc:ContinuousAt (fun y:ℝ=>P (y^2*A y)) 0:=by
    change ContinuousAt (P ∘ (fun y:ℝ=>y^2*A y)) 0
    exact hP.comp_of_eq z z0
  have Pt:Tendsto (fun y:ℝ=>P (y^2*A y)) (𝓝[>] (0:ℝ)) (𝓝 (P 0)):=by
    simpa only [z0] using Pc.tendsto.mono_left nhdsWithin_le_nhds
  have fc:ContinuousAt f 0:=
    (fs.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr G.r_pos,G.r_pos⟩)).continuousAt
  have hP0:P 0=f 0:=tendsto_nhds_unique (Pt.congr' e) (fc.tendsto.mono_left nhdsWithin_le_nhds)
  exact local_even_weighted_square_descent G.r_pos f A P fs fe As Ae A0 hP0 e

/-- Gluing the two genuine positive inward germs to a smooth open
interior profile gives a new smooth extension of the closed interval. -/
private theorem glue_pole_germs (P G₀ G₁:ℝ→ℝ)
    (hP:∀z∈Ioo (-1:ℝ) 1,ContDiffAt ℝ ∞ P z)
    (h₀:ContDiffAt ℝ ∞ G₀ 0)(h₁:ContDiffAt ℝ ∞ G₁ 0)
    (v₀:G₀ 0=P (-1))(v₁:G₁ 0=P 1)
    (e₀:G₀=ᶠ[𝓝[>] (0:ℝ)] fun s=>P (s-1))
    (e₁:G₁=ᶠ[𝓝[>] (0:ℝ)] fun s=>P (1-s)):
    ∃P':ℝ→ℝ,EqOn P' P (Icc (-1:ℝ) 1)∧∀z∈Icc (-1:ℝ) 1,ContDiffAt ℝ ∞ P' z := by
  let P':ℝ→ℝ:=fun z=>if z≤ -1 then G₀ (z+1) else if 1≤z then G₁ (1-z) else P z
  have inner(z:ℝ)(hz:z∈Ioo (-1:ℝ) 1):P' z=P z:=by
    simp [P',not_le.mpr hz.1,not_le.mpr hz.2]
  refine ⟨P',?_,?_⟩
  · intro z hz
    rcases eq_or_lt_of_le hz.1 with h|l
    · subst z
      simpa [P'] using v₀
    rcases eq_or_lt_of_le hz.2 with h|r
    · subst z
      simpa [P',show ¬(1:ℝ)≤ -1 by norm_num] using v₁
    exact inner z ⟨l,r⟩
  · intro z hz
    rcases eq_or_lt_of_le hz.1 with h|l
    · subst z
      obtain ⟨ε,hε,E⟩:=right_event_interval e₀
      have e:P'=ᶠ[𝓝 (-1:ℝ)] fun z=>G₀ (z+1):=by
        filter_upwards [eventually_lt_nhds (lt_min (show (-1:ℝ)<ε-1 by linarith)
          (show (-1:ℝ)<1 by norm_num))] with z hz
        by_cases h:z≤ -1
        · simp [P',h]
        · rw [inner z ⟨not_le.mp h,hz.trans_le (min_le_right _ _)⟩]
          have T:=E (z+1) ⟨by linarith,by linarith [hz.trans_le (min_le_left _ _)]⟩
          change G₀ (z+1)=P (z+1-1) at T
          simpa using T.symm
      exact ((show ContDiffAt ℝ ∞ G₀ ((-1:ℝ)+1) by simpa using h₀).comp (-1)
        (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq e
    rcases eq_or_lt_of_le hz.2 with h|r
    · subst z
      obtain ⟨ε,hε,E⟩:=right_event_interval e₁
      have e:P'=ᶠ[𝓝 (1:ℝ)] fun z=>G₁ (1-z):=by
        filter_upwards [eventually_gt_nhds (max_lt (show (1:ℝ)-ε<1 by linarith)
          (show (-1:ℝ)<1 by norm_num))] with z hz
        by_cases h:1≤z
        · simp [P',not_le.mpr ((le_max_right _ _).trans_lt hz),h]
        · rw [inner z ⟨(le_max_right _ _).trans_lt hz,not_le.mp h⟩]
          have T:=E (1-z) ⟨by linarith,by linarith [((le_max_left _ _).trans_lt hz)]⟩
          change G₁ (1-z)=P (1-(1-z)) at T
          simpa using T.symm
      exact ((show ContDiffAt ℝ ∞ G₁ ((1:ℝ)-1) by simpa using h₁).comp 1
        (contDiffAt_const.sub contDiffAt_id)).congr_of_eventuallyEq e
    exact (hP _ ⟨l,r⟩).congr_of_eventuallyEq
      ((show ∀ᶠ t in 𝓝 z,t∈Ioo (-1:ℝ) 1 from isOpen_Ioo.mem_nhds ⟨l,r⟩).mono inner)

namespace ActualTranslatedCylinderMinimumMeridian
variable {η Λ J a0 A δ:ℝ}(M:ActualTranslatedCylinderMinimumMeridian η Λ J a0 A)

/-- The original elapsed parameter represented by the area coordinate. -/
theorem splitPoint_elapsed {z:ℝ}(hz:z∈Ioo (-1:ℝ) 1):
    M.splitPoint z=M.γ (M.splitR2*(1+z)):=by
  unfold splitPoint
  rw [M.β_reparam _ (transverseAreaInverse_interior hz),M.meridianTime_eq,
    transverseAreaCoordinate_inverse (Ioo_subset_Icc_self hz)]

/-- Exact native two-pole graphs for this same minimizing elapsed
isometry. In particular the longitudinal graph is even and the
momentum is odd by the established pole analysis. -/
theorem actual_pole_graphs
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<(δ:ℝ))(hδπ:δ<Real.pi/2)
    (hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0):
    let Areg:=polarFoldExtension (translatedCylinderAreaFactor M.v)
    Nonempty (InfiniteAreaPoleGraph M.γ M.D (infinitePoleFactor Areg))∧
      Nonempty (InfiniteAreaPoleGraph (fun t=>verticalReflect Real.pi (M.γ (M.D-t))) M.D
        (infinitePoleFactor (Areg∘verticalReflect Real.pi))) := by
  intro Areg
  obtain ⟨_,hr,_⟩:=actualTranslatedCylinderLimitFamily_boundary hΛ hJ hδ hδπ hη hηπ ha0 M.member
  have hs:=M.member.1
  have hf:=M.member.2.1
  obtain ⟨As,Ae0,Aeπ,Apos,_,Afactor⟩:=translatedCylinder_globalAreaFactor (J:=J) hη hηπ hs hf hr
  obtain ⟨_,_,_,_,_,hk⟩:=translatedCylinder_geometry_regular (J:=J) hη hηπ hs hf hr
  have axisPos(x:ℝ):0<Areg (x,0)∧0<Areg (x,Real.pi):=
    ⟨Apos _ ⟨mem_univ _,⟨le_rfl,Real.pi_pos.le⟩⟩,Apos _ ⟨mem_univ _,⟨Real.pi_pos.le,le_rfl⟩⟩⟩
  have eπ(x y:ℝ):Areg (x,Real.pi-y)=Areg (x,Real.pi+y):=by
    have E:=Aeπ x (Real.pi+y)
    rw [show 2*Real.pi-(Real.pi+y)=Real.pi-y by ring] at E
    exact E
  have hF:ContinuousOn (completionDensity (translatedCylinderComparisonFields J M.v)) infiniteAreaStrip:=by
    apply (((Real.contDiff_sin.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : OrbitPlane→ℝ))).mul As).continuous.continuousOn).congr
    intro p hp
    exact Afactor p hp
  obtain ⟨B,hB,HB⟩:=fixedSpin_translatedLimit_weight_derivative_bound (A:=A) hΛ hJ hδ hδπ hη
  obtain ⟨_,_,Q,hQ⟩:=M.member
  have hb:=HB Q.S Q.T Q.c Q.cosmological Q.spin Q.left_ceiling Q.right_ceiling
    Q.left_escape Q.right_escape M.v hs hQ
  exact infiniteAreaStrip_isometric_pole_graphs M.c_pos (M.c_pos.trans_le M.c_le_C)
    hB M.D_pos (translatedCylinderComparisonFields J M.v) Areg As Ae0 eπ axisPos Afactor hF
    (fun p hp=>(M.density_bounds p hp).1) (fun p hp=>(M.density_bounds p hp).2)
    (fun q hq=>hb q ⟨hq.1,Ioo_subset_Icc_self hq.2⟩) hk M.γ M.γ_principal M.γ_isometric M.γ_time

/-- A genuinely smooth even scalar of the actual signed cylinder
descends to a smooth extension of its closed transverse area profile. -/
theorem splitProfile_smooth_extension
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<(δ:ℝ))(hδπ:δ<Real.pi/2)
    (hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    (F:OrbitPlane→ℝ)(hF:ContDiffOn ℝ ∞ F (translatedCylinderOrbitStrip η))
    (he:∀edge∈({0,Real.pi}:Set ℝ),∀p∈translatedCylinderOrbitStrip η,
      (p.1,2*edge-p.2)∈translatedCylinderOrbitStrip η→F (p.1,2*edge-p.2)=F p):
    ∃g:ℝ→ℝ,EqOn g (F∘M.splitPoint) (Icc (-1:ℝ) 1)∧
      ∀z∈Icc (-1:ℝ) 1,ContDiffAt ℝ ∞ g z := by
  let B:=polarFoldExtension F
  have Bs:ContDiff ℝ ∞ B:=polarFoldExtension_smooth hη hηπ F hF he
  let Areg:=polarFoldExtension (translatedCylinderAreaFactor M.v)
  obtain ⟨_,hr,_⟩:=actualTranslatedCylinderLimitFamily_boundary hΛ hJ hδ hδπ hη hηπ ha0 M.member
  obtain ⟨As,Ae0,Aeπ,Apos,_,_⟩:=translatedCylinder_globalAreaFactor (J:=J) hη hηπ M.member.1 M.member.2.1 hr
  obtain ⟨⟨G₀⟩,⟨G₁⟩⟩:=M.actual_pole_graphs hΛ hJ hδ hδπ hη hηπ ha0
  let D:=M.D
  let R2:=M.splitR2
  have hD:0<D:=M.D_pos
  have hR:0<R2:=M.splitR2_pos
  have DR:D=2*R2:=by unfold D R2 splitR2;ring
  let P:=B∘M.splitPoint
  have Pc(z:ℝ):ContinuousAt P z:=
    Bs.continuous.continuousAt.comp
      ((M.β_smooth _ (transverseAreaInverse_closed z)).continuousAt.comp transverseAreaInverse_continuous.continuousAt)
  have Ps(z:ℝ)(hz:z∈Ioo (-1:ℝ) 1):ContDiffAt ℝ ∞ P z:=
    Bs.contDiffAt.comp z (M.splitPoint_smoothAt hz)
  let P₀:=fun s:ℝ=>P (s-1)
  let P₁:=fun s:ℝ=>P (1-s)
  have Pc₀:ContinuousAt P₀ 0:=by
    change ContinuousAt (P ∘ (fun s:ℝ=>s-1)) 0
    have C:ContinuousAt (fun s:ℝ=>s-1) 0:=continuousAt_id.sub continuousAt_const
    exact (Pc (-1)).comp_of_eq C (by norm_num)
  have Pc₁:ContinuousAt P₁ 0:=by
    change ContinuousAt (P ∘ (fun s:ℝ=>1-s)) 0
    have C:ContinuousAt (fun s:ℝ=>1-s) 0:=continuousAt_const.sub continuousAt_id
    exact (Pc 1).comp_of_eq C (by norm_num)
  have srange(s:ℝ)(hs:s∈Ioo 0 D):s/R2∈Ioo 0 2:=by
    exact ⟨div_pos hs.1 hR,(div_lt_iff₀ hR).2 (by rw [←DR];exact hs.2)⟩
  have match₀(s:ℝ)(hs:s∈Ioo 0 D):P₀ (s/R2)=B (M.γ s):=by
    have hrange:=srange s hs
    have hz:s/R2-1∈Ioo (-1:ℝ) 1:=⟨by linarith [hrange.1],by linarith [hrange.2]⟩
    change B (M.splitPoint (s/R2-1))=_
    rw [M.splitPoint_elapsed hz]
    congr 2
    change R2*(1+(s/R2-1))=s
    field_simp [hR.ne']
    ring
  have H₀:0 < infinitePoleFactor Areg (G₀.X 0,0):=by
    simp only [infinitePoleFactor,signedSineAxisFactor_zero,one_mul]
    exact Apos _ ⟨mem_univ _,⟨le_rfl,Real.pi_pos.le⟩⟩
  obtain ⟨g₀,g₀s,g₀v,g₀e⟩:=poleGraph_scalar_extension G₀ hR
    (poleFactor_smooth As) (poleFactor_even Ae0) H₀ B Bs (polarFoldExtension_even0 F) P₀ Pc₀ match₀
  let Jref:=verticalReflect Real.pi
  let B₁:=B∘Jref
  let A₁:=Areg∘Jref
  have A₁s:ContDiff ℝ ∞ A₁:=As.comp (verticalReflect_smooth _)
  have A₁e(x y:ℝ):A₁ (x,-y)=A₁ (x,y):=by
    change Areg (x,Real.pi- -y)=Areg (x,Real.pi-y)
    have E:=Aeπ x (Real.pi-y)
    rw [show 2*Real.pi-(Real.pi-y)=Real.pi- -y by ring] at E
    exact E
  have B₁s:ContDiff ℝ ∞ B₁:=Bs.comp (verticalReflect_smooth _)
  have B₁e(x y:ℝ):B₁ (x,-y)=B₁ (x,y):=by
    change B (x,Real.pi- -y)=B (x,Real.pi-y)
    have E:=polarFoldExtension_evenPi F x (Real.pi-y)
    rw [show 2*Real.pi-(Real.pi-y)=Real.pi- -y by ring] at E
    exact E
  have H₁:0 < infinitePoleFactor A₁ (G₁.X 0,0):=by
    simp only [infinitePoleFactor,signedSineAxisFactor_zero,one_mul,A₁,Function.comp_apply,Jref,verticalReflect,sub_zero]
    exact Apos _ ⟨mem_univ _,⟨Real.pi_pos.le,le_rfl⟩⟩
  have match₁(s:ℝ)(hs:s∈Ioo 0 D):P₁ (s/R2)=B₁ (Jref (M.γ (D-s))):=by
    have hrange:=srange s hs
    have hz:1-s/R2∈Ioo (-1:ℝ) 1:=⟨by linarith [hrange.2],by linarith [hrange.1]⟩
    change B (M.splitPoint (1-s/R2))=B (Jref (Jref (M.γ (D-s))))
    rw [M.splitPoint_elapsed hz,show Jref (Jref (M.γ (D-s)))=M.γ (D-s) from verticalReflect_involutive _ _]
    congr 2
    change R2*(1+(1-s/R2))=D-s
    rw [DR]
    field_simp [hR.ne']
    ring
  obtain ⟨g₁,g₁s,g₁v,g₁e⟩:=poleGraph_scalar_extension G₁ hR
    (poleFactor_smooth A₁s) (poleFactor_even A₁e) H₁ B₁ B₁s B₁e P₁ Pc₁ match₁
  obtain ⟨g,gEq,gS⟩:=glue_pole_germs P g₀ g₁ Ps g₀s g₁s
    (by simpa [P₀] using g₀v) (by simpa [P₁] using g₁v) g₀e g₁e
  refine ⟨g,?_,gS⟩
  intro z hz
  have H:M.splitPoint z∈infiniteAreaStrip:=⟨mem_univ _,(M.β_image (transverseAreaInverse_closed z)).2⟩
  exact (gEq hz).trans (polarFoldExtension_principal F H)

/-- The lapse, squared axial profile and signed twist of the same
attained minimum have true smooth closed-interval extensions. The
endpoints and derivatives are those of the original area coordinate.
No product equation or separation premise is derived here. -/
theorem split_profiles_smooth_extensions
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<(δ:ℝ))(hδπ:δ<Real.pi/2)
    (hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0):
    ∃α f Y:ℝ→ℝ,
      EqOn α M.splitAlpha (Icc (-1:ℝ) 1)∧EqOn f M.splitF (Icc (-1:ℝ) 1)∧
      EqOn Y M.splitY (Icc (-1:ℝ) 1)∧
      (∀z∈Icc (-1:ℝ) 1,ContDiffAt ℝ ∞ α z∧ContDiffAt ℝ ∞ f z∧ContDiffAt ℝ ∞ Y z)∧
      (∀z∈Icc (-1:ℝ) 1,0<α z)∧
      f (-1)=0∧f 1=0∧deriv f (-1)=2∧deriv f 1= -2∧Y 1-Y (-1)= -8*J := by
  obtain ⟨_,hr,_⟩:=actualTranslatedCylinderLimitFamily_boundary hΛ hJ hδ hδπ hη hηπ ha0 M.member
  let O:=translatedCylinderOrbitStrip η
  have hE:=translatedCylinder_profile_even_on_orbitStrip hr
  have hS(i:Fin 4):ContDiffOn ℝ ∞ (M.v i∘microscopicEuclidean) O:=
    (M.member.1 i).comp microscopicEuclidean_smooth.contDiffOn (fun _ hp=>hp.2)
  let L:=M.v 0∘microscopicEuclidean
  let V:=fun p:OrbitPlane=>(M.v 1 (microscopicEuclidean p)*Real.sin p.2)^2/M.splitR2
  let W:=fun p:OrbitPlane=> -(referenceTwist J p+(Real.sin p.2)^4*M.v 3 (microscopicEuclidean p))
  have hSin:ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.sin p.2):=Real.contDiff_sin.comp contDiff_snd
  have Vreg:ContDiffOn ℝ ∞ V O:=(((hS 1).mul hSin.contDiffOn).pow 2).div_const _
  have Wreg:ContDiffOn ℝ ∞ W O:=((referenceTwist_smooth J).contDiffOn.add
    ((hSin.pow 4).contDiffOn.mul (hS 3))).neg
  have Ve:∀edge∈({0,Real.pi}:Set ℝ),∀p∈O,
      (p.1,2*edge-p.2)∈O→V (p.1,2*edge-p.2)=V p:=by
    intro edge he p hp hp'
    have E:=hE 1 edge he p hp hp'
    rcases (show edge=0∨edge=Real.pi by simpa using he) with h|h
    · subst edge
      have T:Real.sin (2*(0:ℝ)-p.2)= -Real.sin p.2:=by simp
      simp only [V,E,T,mul_neg,neg_sq]
    · subst edge
      have T:Real.sin (2*Real.pi-p.2)= -Real.sin p.2:=by simp [Real.sin_sub]
      simp only [V,E,T,mul_neg,neg_sq]
  have We:∀edge∈({0,Real.pi}:Set ℝ),∀p∈O,
      (p.1,2*edge-p.2)∈O→W (p.1,2*edge-p.2)=W p:=by
    intro edge he p hp hp'
    have E:=hE 3 edge he p hp hp'
    rcases (show edge=0∨edge=Real.pi by simpa using he) with h|h
    · subst edge
      have T:Real.sin (2*(0:ℝ)-p.2)= -Real.sin p.2:=by simp
      have C:Real.cos (2*(0:ℝ)-p.2)=Real.cos p.2:=by simp
      simp only [W,referenceTwist,E,T,C]
      rw [show (-Real.sin p.2)^4=(Real.sin p.2)^4 by ring]
    · subst edge
      have T:Real.sin (2*Real.pi-p.2)= -Real.sin p.2:=by simp [Real.sin_sub]
      have C:Real.cos (2*Real.pi-p.2)=Real.cos p.2:=by simp [Real.cos_sub]
      simp only [W,referenceTwist,E,T,C]
      rw [show (-Real.sin p.2)^4=(Real.sin p.2)^4 by ring]
  obtain ⟨α,ha,has⟩:=M.splitProfile_smooth_extension hΛ hJ hδ hδπ hη hηπ ha0 L (hS 0) (hE 0)
  obtain ⟨f,hf,hfs⟩:=M.splitProfile_smooth_extension hΛ hJ hδ hδπ hη hηπ ha0 V Vreg Ve
  obtain ⟨Y,hY,hYs⟩:=M.splitProfile_smooth_extension hΛ hJ hδ hδπ hη hηπ ha0 W Wreg We
  have ha':EqOn α M.splitAlpha (Icc (-1:ℝ) 1):=ha
  have hf':EqOn f M.splitF (Icc (-1:ℝ) 1):=hf
  have hY':EqOn Y M.splitY (Icc (-1:ℝ) 1):=by
    intro z hz
    change Y z= -(referenceTwist J (M.splitPoint z)+(Real.sin (M.splitPoint z).2)^4*
      M.v 3 (microscopicEuclidean (M.splitPoint z)))
    exact hY hz
  have hleft:(-1:ℝ)∈Icc (-1:ℝ) 1:=⟨le_rfl,by norm_num⟩
  have hright:(1:ℝ)∈Icc (-1:ℝ) 1:=⟨by norm_num,le_rfl⟩
  have hder:=M.splitF_pole_derivatives hΛ hJ hδ hδπ hη hηπ ha0
  have fder0:HasDerivWithinAt f 2 (Icc (-1:ℝ) 1) (-1):=
    hder.1.congr (fun z hz=>hf' hz) (hf' hleft)
  have fder1:HasDerivWithinAt f (-2) (Icc (-1:ℝ) 1) 1:=
    hder.2.congr (fun z hz=>hf' hz) (hf' hright)
  have uni:=uniqueDiffOn_Icc (show (-1:ℝ)<1 by norm_num)
  have d₀:deriv f (-1)=2:=by
    have H:HasDerivWithinAt f (deriv f (-1)) (Icc (-1:ℝ) 1) (-1):=
      (((hfs _ hleft).differentiableAt (by simp)).hasDerivAt).hasDerivWithinAt
    rw [←H.derivWithin (uni _ hleft),fder0.derivWithin (uni _ hleft)]
  have d₁:deriv f 1= -2:=by
    have H:HasDerivWithinAt f (deriv f 1) (Icc (-1:ℝ) 1) 1:=
      (((hfs _ hright).differentiableAt (by simp)).hasDerivAt).hasDerivWithinAt
    rw [←H.derivWithin (uni _ hright),fder1.derivWithin (uni _ hright)]
  refine ⟨α,f,Y,ha',hf',hY',fun z hz=>⟨has z hz,hfs z hz,hYs z hz⟩,?_,?_,?_,d₀,d₁,?_⟩
  · intro z hz
    rw [ha' hz]
    exact M.splitAlpha_positive z
  · rw [hf' hleft,M.splitF_pole_values.1]
  · rw [hf' hright,M.splitF_pole_values.2]
  · rw [hY' hleft,hY' hright,M.splitY_jump]

end ActualTranslatedCylinderMinimumMeridian
end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
