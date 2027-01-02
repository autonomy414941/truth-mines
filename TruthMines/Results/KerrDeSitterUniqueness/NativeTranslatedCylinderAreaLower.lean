/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderScalarSystem
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripApproximation
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMarginalHorizonAreaCompetitors
import Mathlib.Tactic

/-! Actual fixed-chain transfer of the horizon area lower bound
to a smooth translated cylinder. The same finite chain is
pulled through the true physical affine map. The nonvanishing
regular axial factor permits uniform multiplicative comparison
of the weights, including their common zeros at the axes. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff ENNReal Interval
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual limiting comparison fields in physical product
coordinates. The sign of the twist is the one in comparisonFields. -/
def translatedCylinderComparisonFields (J:ℝ)(v:Fin 4→E₂→ℝ):AreaMetric.Fields:=
  ⟨v 0∘microscopicEuclidean,translatedCylinderAxial v∘microscopicEuclidean,
    v 2∘microscopicEuclidean,fun p=>-translatedCylinderTwist J v (microscopicEuclidean p)⟩

def translatedAreaMap (μ c:ℝ)(p:OrbitPlane):OrbitPlane:=((p.1+c)/μ,p.2)

theorem translatedAreaMap_actual (S:Space)(c:ℝ)(p:OrbitPlane):
    translatedAreaMap S.μ c p=translatedCylinderPoint S c (microscopicEuclidean p):=by
  rcases p with ⟨x,y⟩
  exact (translatedCylinderPoint_packed S c x y).symm

private theorem translatedAreaMap_smooth (μ c:ℝ):ContDiff ℝ ∞ (translatedAreaMap μ c):=
  ((contDiff_fst.add contDiff_const).div_const μ).prodMk contDiff_snd

private theorem translatedAreaMap_arc_deriv (μ c:ℝ){γ:ℝ→OrbitPlane}{t:ℝ}
    (h:ContDiffAt ℝ 1 γ t):
    deriv (translatedAreaMap μ c∘γ) t=((deriv γ t).1/μ,(deriv γ t).2):=by
  have H:HasDerivAt γ (deriv γ t) t:=(h.differentiableAt (by norm_num)).hasDerivAt
  have Hx:HasDerivAt (fun s=>(γ s).1) (deriv γ t).1 t:=H.fst
  have Hy:HasDerivAt (fun s=>(γ s).2) (deriv γ t).2 t:=H.snd
  exact (((Hx.add_const c).div_const μ).prodMk Hy).deriv

/-- The true fixed chain pulls back with at most the prescribed
multiplicative weight factor. The original anisotropic metric
speed is exactly the physical Euclidean speed under this map. -/
theorem translatedAreaChain_bound {F G:AreaMetric.Fields}{D E:Set OrbitPlane}{μ c K:ℝ}
    (hμ:0<μ)(hK:0≤K)(hMap:MapsTo (translatedAreaMap μ c) D E)
    (hWeight:∀p∈D,|completionDensity G (translatedAreaMap μ c p)|≤K*|completionDensity F p|)
    {p q:OrbitPlane}{l:ℝ≥0∞}(h:HasAreaChain 1 F D p q l):
    ∃L,HasAreaChain μ G E (translatedAreaMap μ c p) (translatedAreaMap μ c q) L∧
      L≤ENNReal.ofReal K*l:=by
  let A:=translatedAreaMap μ c
  induction h with
  | stationary hp=>exact ⟨0,.stationary (hMap hp),by simp⟩
  | arc γ reg img=>
    let γ':=A∘γ
    have reg':∀t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 γ' t:=fun t ht=>
      (((translatedAreaMap_smooth μ c).of_le (by simp)).contDiffAt).comp t (reg t ht)
    have img':MapsTo γ' (Icc 0 1) E:=hMap.comp img
    refine ⟨areaArcLength μ G γ',.arc γ' reg' img',?_⟩
    have speed(t:ℝ)(ht:t∈Icc (0:ℝ) 1):
        areaSpeed μ G (γ' t) (deriv γ' t)≤K*areaSpeed 1 F (γ t) (deriv γ t):=by
      rw [show deriv γ' t=((deriv γ t).1/μ,(deriv γ t).2) from translatedAreaMap_arc_deriv μ c (reg t ht)]
      unfold areaSpeed
      simp only [one_mul]
      have hmul:μ*((deriv γ t).1/μ)=(deriv γ t).1:=by field_simp [hμ.ne']
      rw [hmul]
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (hWeight _ (img ht)) (Real.sqrt_nonneg _)
    unfold areaArcLength
    calc
      _≤∫⁻t in Icc (0:ℝ) 1,ENNReal.ofReal K*ENNReal.ofReal (areaSpeed 1 F (γ t) (deriv γ t)):=by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        rw [←ENNReal.ofReal_mul hK]
        exact ENNReal.ofReal_le_ofReal (speed t ht)
      _=_:=lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  | reverse _ ih=>
    obtain ⟨L,hL,hB⟩:=ih
    exact ⟨L,hL.reverse,hB⟩
  | join _ _ ih ij=>
    obtain ⟨L,hL,hB⟩:=ih
    obtain ⟨M,hM,hC⟩:=ij
    refine ⟨L+M,hL.join hM,?_⟩
    rw [mul_add]
    exact add_le_add hB hC

private theorem translatedArea_axis_distance_zero (S:Space)(T:GlobalTwist S)
    {x y:ℝ}(hx:x∈Icc 0 Real.pi)(hy:y=0∨y=Real.pi):
    areaDistance S.μ (comparisonFields S T) closedOrbitRect2 (0,y) (x,y)=0:=by
  let γ:ℝ→OrbitPlane:=fun t=>(t*x,y)
  have reg(t:ℝ):ContDiffAt ℝ 1 γ t:=((contDiffAt_id).mul contDiffAt_const).prodMk contDiffAt_const
  have img:MapsTo γ (Icc (0:ℝ) 1) closedOrbitRect2:=by
    intro t ht
    change (t*x,y)∈Icc 0 Real.pi×ˢIcc 0 Real.pi
    refine ⟨⟨mul_nonneg ht.1 hx.1,(mul_le_mul_of_nonneg_right ht.2 hx.1).trans ?_⟩,?_⟩
    · simpa only [one_mul] using hx.2
    · rcases hy with h|h
      · rw [h];exact ⟨le_rfl,Real.pi_pos.le⟩
      · rw [h];exact ⟨Real.pi_pos.le,le_rfl⟩
  have len:areaArcLength S.μ (comparisonFields S T) γ=0:=by
    apply areaArcLength_axis
    intro t _
    change S.V (t*x,y)=0
    rcases hy with h|h <;> simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,h]
  have H:=areaDistance_le (HasAreaChain.arc (μ:=S.μ) (F:=comparisonFields S T) γ (fun t _=>reg t) img)
  rw [len] at H
  exact le_antisymm (by simpa [γ] using H) bot_le

/-- The actual smaller horizon meridian lower bound from the
existing optical comparison, in its extended-distance form. -/
theorem actual_horizon_area_distance_lower (S:Space)(T:GlobalTwist S){a0:ℝ}
    (ha:a0≤S.horizonAreaLeft)(hb:a0≤S.horizonAreaRight):
    ENNReal.ofReal (a0/(2*Real.pi))≤
      areaDistance S.μ (comparisonFields S T) closedOrbitRect2 (0,0) (0,Real.pi):=by
  obtain ⟨Dnative,every⟩:=NativeCircular.native_comparison_points S
  have H:=optical_meridian_separation S.μ_pos
    (comparisonFields_solve S T) (comparisonFields_shift S T) every
    S.u₀_smooth S.v₀_smooth S.a_smooth (fun _=>rfl) (fun _=>rfl) rfl
    S.quotient_pos S.u₀_reflected S.v₀_reflected S.a_reflected
  have hπ:0<2*Real.pi:=by positivity
  have hmin:a0/(2*Real.pi)≤min
      (∫y in (0:ℝ)..Real.pi,completionDensity (comparisonFields S T) (0,y))
      (∫y in (0:ℝ)..Real.pi,completionDensity (comparisonFields S T) (Real.pi,y)):=by
    apply le_min
    · apply (div_le_iff₀ hπ).2
      rw [mul_comm]
      change a0≤S.horizonAreaLeft
      exact ha
    · apply (div_le_iff₀ hπ).2
      rw [mul_comm]
      change a0≤S.horizonAreaRight
      exact hb
  exact (ENNReal.ofReal_le_ofReal (hmin.trans H)).trans ENNReal.ofReal_toReal_le

/-- A fixed polar-to-polar chain in a finite physical window,
when the actual weight is multiplicatively dominated, retains
the original horizon lower bound. -/
theorem translatedAreaChain_horizon_lower (S:Space)(T:GlobalTwist S){F:AreaMetric.Fields}{c R K a0:ℝ}
    (hR:0<R)(hK:0≤K)(hleft:R≤c)(hright:c+R≤S.μ*Real.pi)
    (ha:a0≤S.horizonAreaLeft)(hb:a0≤S.horizonAreaRight)
    (hWeight:∀p∈finiteAreaStrip R,
      |completionDensity (comparisonFields S T) (translatedAreaMap S.μ c p)|≤K*|completionDensity F p|)
    {l:ℝ≥0∞}(h:HasAreaChain 1 F (finiteAreaStrip R) (0,0) (0,Real.pi) l):
    ENNReal.ofReal (a0/(2*Real.pi))≤ENNReal.ofReal K*l:=by
  let D:=closedOrbitRect2
  let C:=comparisonFields S T
  let A:=translatedAreaMap S.μ c
  have hMap:MapsTo A (finiteAreaStrip R) D:=by
    intro p hp
    change ((p.1+c)/S.μ,p.2)∈Icc 0 Real.pi×ˢIcc 0 Real.pi
    exact ⟨⟨div_nonneg (by linarith [hp.1.1]) S.μ_pos.le,
      (div_le_iff₀ S.μ_pos).mpr (by linarith [hp.1.2])⟩,hp.2⟩
  obtain ⟨L,hL,hB⟩:=translatedAreaChain_bound S.μ_pos hK hMap hWeight h
  have hc:c/S.μ∈Icc 0 Real.pi:=⟨div_nonneg (by linarith) S.μ_pos.le,
    (div_le_iff₀ S.μ_pos).mpr (by linarith)⟩
  have e0:A (0,0)=(c/S.μ,0):=by simp [A,translatedAreaMap]
  have e1:A (0,Real.pi)=(c/S.μ,Real.pi):=by simp [A,translatedAreaMap]
  have Z0:areaDistance S.μ C D (0,0) (A (0,0))=0:=by
    rw [e0]; exact translatedArea_axis_distance_zero S T hc (Or.inl rfl)
  have Z1:areaDistance S.μ C D (A (0,Real.pi)) (0,Real.pi)=0:=by
    rw [e1,areaDistance_symm]; exact translatedArea_axis_distance_zero S T hc (Or.inr rfl)
  have H0:=areaDistance_triangle S.μ C D (0,0) (A (0,0)) (0,Real.pi)
  have H1:=areaDistance_triangle S.μ C D (A (0,0)) (A (0,Real.pi)) (0,Real.pi)
  rw [Z0,zero_add] at H0
  rw [Z1,add_zero] at H1
  exact (actual_horizon_area_distance_lower S T ha hb).trans (H0.trans (H1.trans ((areaDistance_le hL).trans hB)))

/-- Compact uniform convergence of the two regular weight
profiles gives a multiplicative upper comparison of the actual
translated lengths. This uses the positive regular axial factor,
not division by the sine at a collapsed axis. -/
theorem translatedCylinder_weight_eventually_upper {J R ε:ℝ}(hε:0<ε)
    (S:ℕ→Space)(T:(n:ℕ)→GlobalTwist (S n))(c:ℕ→ℝ)
    (ψ:ℕ→ℕ)(v:Fin 4→E₂→ℝ)
    (hconv:∀i (K:Set E₂),IsCompact K→K⊆translatedCylinderPrincipal→
      TendstoUniformlyOn (fun n=>translatedCylinderProfile (S (ψ n)) (T (ψ n)) (c (ψ n)) i)
        (v i) atTop K)
    (hfloor:∀K:Set E₂,IsCompact K→K⊆translatedCylinderPrincipal→
      ∃m>0,∀z∈K,m≤v 0 z∧m≤v 1 z):
    ∀ᶠ n in atTop,∀p∈finiteAreaStrip R,
      |completionDensity (comparisonFields (S (ψ n)) (T (ψ n)))
        (translatedAreaMap (S (ψ n)).μ (c (ψ n)) p)|≤
        ((1+ε)*Real.exp ε)*|completionDensity (translatedCylinderComparisonFields J v) p|:=by
  let K:=microscopicEuclidean '' finiteAreaStrip R
  have hK:IsCompact K:=(isCompact_Icc.prod isCompact_Icc).image microscopicEuclidean_smooth.continuous
  have hKP:K⊆translatedCylinderPrincipal:=by
    rintro _ ⟨p,hp,rfl⟩
    exact hp.2
  obtain ⟨m,hm,hmK⟩:=hfloor K hK hKP
  have H1:=Metric.tendstoUniformlyOn_iff.mp (hconv 1 K hK hKP) (ε*m) (mul_pos hε hm)
  have H2:=Metric.tendstoUniformlyOn_iff.mp (hconv 2 K hK hKP) ε hε
  filter_upwards [H1,H2] with n hn1 hn2 p hp
  let z:=microscopicEuclidean p
  let w:=translatedCylinderProfile (S (ψ n)) (T (ψ n)) (c (ψ n))
  have hz:z∈K:=⟨p,hp,rfl⟩
  have hv:0<v 1 z:=hm.trans_le (hmK z hz).2
  have hs:0≤Real.sin p.2:=Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2
  have h1:|w 1 z-v 1 z|<ε*m:=by
    simpa only [Real.dist_eq,abs_sub_comm] using hn1 z hz
  have h2:|w 2 z-v 2 z|<ε:=by
    simpa only [Real.dist_eq,abs_sub_comm] using hn2 z hz
  have hwa:|w 1 z|≤(1+ε)*v 1 z:=by
    calc
      _=|(w 1 z-v 1 z)+v 1 z|:=by ring_nf
      _≤|w 1 z-v 1 z|+|v 1 z|:=abs_add_le _ _
      _≤ε*m+v 1 z:=by rw [abs_of_pos hv];linarith [h1.le]
      _≤(1+ε)*v 1 z:=by linarith [mul_le_mul_of_nonneg_left (hmK z hz).2 hε.le]
  have hwb:Real.exp (w 2 z)≤Real.exp ε*Real.exp (v 2 z):=by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(le_abs_self _).trans h2.le])
  have hV:completionDensity (comparisonFields (S (ψ n)) (T (ψ n)))
      (translatedAreaMap (S (ψ n)).μ (c (ψ n)) p)=w 1 z*Real.sin p.2*Real.exp (w 2 z):=by
    rw [translatedAreaMap_actual]
    change (S (ψ n)).V (translatedCylinderPoint (S (ψ n)) (c (ψ n)) z)*
      Real.exp ((S (ψ n)).a (translatedCylinderPoint (S (ψ n)) (c (ψ n)) z))=_
    rw [←translatedCylinderAxial_actual (S (ψ n)) (T (ψ n)) (c (ψ n)) z]
    rfl
  have hF:completionDensity (translatedCylinderComparisonFields J v) p=
      v 1 z*Real.sin p.2*Real.exp (v 2 z):=rfl
  rw [hV,hF,abs_mul,abs_mul,abs_of_nonneg hs,abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by positivity:v 1 z*Real.sin p.2*Real.exp (v 2 z)≥0)]
  calc
    _≤((1+ε)*v 1 z*Real.sin p.2)*(Real.exp ε*Real.exp (v 2 z)):=
      mul_le_mul (mul_le_mul_of_nonneg_right hwa hs) hwb (Real.exp_pos _).le (by positivity)
    _=_:=by ring

/-- Every finite chain in the genuine infinite strip inherits the
original smaller horizon lower bound. The actual finite-window
chain is held fixed; no lower semicontinuity for varying chains
or attainment of a global minimum is needed. -/
theorem translatedCylinder_infiniteAreaDistance_lower {η J a0:ℝ}(hη:0<η)(ha0:0≤a0)
    (S:ℕ→Space)(T:(n:ℕ)→GlobalTwist (S n))(c:ℕ→ℝ)
    (hleft:Tendsto c atTop atTop)
    (hright:Tendsto (fun n=>(S n).μ*Real.pi-c n) atTop atTop)
    (hArea:∀n,a0≤(S n).horizonAreaLeft∧a0≤(S n).horizonAreaRight)
    (ψ:ℕ→ℕ)(hψ:StrictMono ψ)(v:Fin 4→E₂→ℝ)
    (hv:∀i,ContDiffOn ℝ ∞ (v i) (nativeCornerStrip (-η) (Real.pi+η)))
    (hconv:∀i (K:Set E₂),IsCompact K→K⊆translatedCylinderPrincipal→
      TendstoUniformlyOn (fun n=>translatedCylinderProfile (S (ψ n)) (T (ψ n)) (c (ψ n)) i)
        (v i) atTop K)
    (hfloor:∀K:Set E₂,IsCompact K→K⊆translatedCylinderPrincipal→
      ∃m>0,∀z∈K,m≤v 0 z∧m≤v 1 z):
    a0/(2*Real.pi)≤finiteAreaDistance 1 (translatedCylinderComparisonFields J v) infiniteAreaStrip (0,0) (0,Real.pi):=by
  let F:=translatedCylinderComparisonFields J v
  let A:=a0/(2*Real.pi)
  have hA:0≤A:=by dsimp [A]; positivity
  have hF:ContinuousOn (completionDensity F) infiniteAreaStrip:=by
    have hMap:MapsTo microscopicEuclidean infiniteAreaStrip (nativeCornerStrip (-η) (Real.pi+η)):=by
      intro p hp
      have h0:0≤(microscopicEuclidean p) 1:=hp.2.1
      have h1:(microscopicEuclidean p) 1≤Real.pi:=hp.2.2
      exact ⟨by linarith,by linarith⟩
    have hs:ContinuousOn (fun p:OrbitPlane=>Real.sin p.2) infiniteAreaStrip:=
      (Real.continuous_sin.comp continuous_snd).continuousOn
    change ContinuousOn (fun p:OrbitPlane=>v 1 (microscopicEuclidean p)*Real.sin p.2*
      Real.exp (v 2 (microscopicEuclidean p))) infiniteAreaStrip
    exact (((hv 1).continuousOn.comp microscopicEuclidean_smooth.continuous.continuousOn hMap).mul hs).mul
      (Real.continuous_exp.comp_continuousOn ((hv 2).continuousOn.comp
        microscopicEuclidean_smooth.continuous.continuousOn hMap))
  have hChain(l:ℝ≥0∞)(chain:HasAreaChain 1 F infiniteAreaStrip (0,0) (0,Real.pi) l):ENNReal.ofReal A≤l:=by
    obtain ⟨R,hR,chainR⟩:=chain.finite_strip
    by_cases hl:l=⊤
    · rw [hl];exact le_top
    have hB(e:ℝ)(he:0<e):A≤((1+e)*Real.exp e)*l.toReal:=by
      have hC:0≤(1+e)*Real.exp e:=by positivity
      have hW:=translatedCylinder_weight_eventually_upper (J:=J) (R:=R) he S T c ψ v hconv hfloor
      have hL:∀ᶠ n in atTop,R≤c (ψ n):=(hleft.comp hψ.tendsto_atTop).eventually (eventually_ge_atTop R)
      have hRt:∀ᶠ n in atTop,R≤(S (ψ n)).μ*Real.pi-c (ψ n):=
        (hright.comp hψ.tendsto_atTop).eventually (eventually_ge_atTop R)
      obtain ⟨n,hnW,hnL,hnR⟩:∃n:ℕ,(∀p∈finiteAreaStrip R,
        |completionDensity (comparisonFields (S (ψ n)) (T (ψ n)))
          (translatedAreaMap (S (ψ n)).μ (c (ψ n)) p)|≤
          ((1+e)*Real.exp e)*|completionDensity F p|)∧R≤c (ψ n)∧
          R≤(S (ψ n)).μ*Real.pi-c (ψ n):=(hW.and (hL.and hRt)).exists
      have H:=translatedAreaChain_horizon_lower (S (ψ n)) (T (ψ n)) hR hC hnL
        (show c (ψ n)+R≤(S (ψ n)).μ*Real.pi by linarith)
        (hArea (ψ n)).1 (hArea (ψ n)).2 hnW chainR
      have H':=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hl) H
      rwa [ENNReal.toReal_ofReal hA,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC] at H'
    have he0:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
    have ht:Tendsto (fun n:ℕ=>((1+1/((n:ℝ)+1))*Real.exp (1/((n:ℝ)+1)))*l.toReal) atTop
        (𝓝 l.toReal):=by
      simpa only [add_zero,Real.exp_zero,mul_one,one_mul,Function.comp_apply] using
        (((he0.const_add 1).mul (Real.continuous_exp.continuousAt.tendsto.comp he0)).mul_const l.toReal)
    have hreal:A≤l.toReal:=ge_of_tendsto ht (Eventually.of_forall fun n=>hB _ (by positivity))
    rw [←ENNReal.ofReal_toReal hl]
    exact ENNReal.ofReal_le_ofReal hreal
  have hLower:ENNReal.ofReal A≤areaDistance 1 F infiniteAreaStrip (0,0) (0,Real.pi):=
    le_iInf fun l=>hChain l.val l.property
  have hfin:areaDistance 1 F infiniteAreaStrip (0,0) (0,Real.pi)≠⊤:=
    (infiniteAreaStrip_finite_approximation hF (show (0:ℝ)<1 by norm_num)).1
  have H:=ENNReal.toReal_mono hfin hLower
  rw [ENNReal.toReal_ofReal hA] at H
  exact H


end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
