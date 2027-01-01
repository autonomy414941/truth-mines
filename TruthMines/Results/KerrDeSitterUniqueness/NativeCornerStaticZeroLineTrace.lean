/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticGlobalLogSource
public import TruthMines.Results.KerrDeSitterUniqueness.NativeZeroTraceOddPoisson
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0EdgeSliceLimit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0EdgeSliceLimit
import Mathlib.Tactic

/-! # Zero ordinary L¹ trace of the actual static regular plus conformal field minus log density

The true interior slice modulus is compared with the genuine C¹
logarithmic density coefficient on the signed strip. This is only
a line-trace conclusion; no boundary smoothness of the regular
plus conformal field, equation for the difference, or reflected
regularity is claimed.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem staticZeroTrace_chart_zero (p:OrbitPlane):
    cornerProductChart 0 p=microscopicEuclidean p:=by
  ext i
  fin_cases i
  · exact (cornerProductChart_coords 0 p).1
  · change (cornerProductChart 0 p) 1=p.2
    simpa only [zero_add] using (cornerProductChart_coords 0 p).2

private theorem staticZeroTrace_normal_bound {ρ r D:ℝ}(hr:0<r)(hrρ:r≤ρ/2)
    (G:E₂→ℝ)(hG:ContDiffOn ℝ 1 G (nativeCornerStrip (-ρ) ρ))
    (hDG:∀z:E₂,|z 1|≤ρ→‖fderiv ℝ G z‖≤D)
    (s y:ℝ)(hy:y∈Ioo 0 r):
    |G (microscopicEuclidean (s,y))-G (microscopicEuclidean (s,0))|≤D*y:=by
  let o:=microscopicEuclidean (s,0)
  let x:=microscopicEuclidean (s,y)
  have hxsub:x-o=microscopicEuclidean (0,y):=by
    ext i
    fin_cases i <;> simp [x,o,microscopicEuclidean]
  have hxnorm:‖x-o‖≤y:=by
    rw [hxsub]
    simpa [abs_of_pos hy.1] using microscopicEuclidean_norm_le (0,y)
  have hx:x∈closedBall o y:=by simpa only [mem_closedBall,dist_eq_norm] using hxnorm
  have ho:o∈closedBall o y:=mem_closedBall_self hy.1.le
  have hcoord(z:E₂)(hz:z∈closedBall o y):|z 1|≤y:=by
    have J:=microscopic_coordinate_abs_le (z-o) 1
    have J':‖z-o‖≤y:=by simpa only [mem_closedBall,dist_eq_norm] using hz
    have E:(z-o) 1=z 1:=by simp [o,microscopicEuclidean]
    rw [E] at J
    exact J.trans J'
  have hSub:closedBall o y⊆nativeCornerStrip (-ρ) ρ:=by
    intro z hz
    have E:=abs_le.mp (hcoord z hz)
    change -ρ<z 1∧z 1<ρ
    exact ⟨by linarith [E.1,hy.2],by linarith [E.2,hy.2]⟩
  have hD:0≤D:=(norm_nonneg _).trans (hDG o (by change |(0:ℝ)|≤ρ; simp;linarith))
  have H:‖G x-G o‖≤D*‖x-o‖:=
    (convex_closedBall o y).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz=>(hG.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds (hSub hz))).differentiableAt one_ne_zero)
      (fun z hz=>hDG z ((hcoord z hz).trans (by linarith [hy.2]))) ho hx
  simpa only [Real.norm_eq_abs,x,o] using H.trans (mul_le_mul_of_nonneg_left hxnorm hD)

/-- A true slice modulus with a C¹ comparison field on a signed
strip gives the ordinary zero L¹ trace of the difference. -/
theorem zeroLineL1Trace_of_comparison_slice_modulus {ρ r D:ℝ}
    (hr:0<r)(hrρ:r≤ρ/2)(W G:E₂→ℝ)
    (hG:ContDiffOn ℝ 1 G (nativeCornerStrip (-ρ) ρ))
    (hDG:∀z:E₂,|z 1|≤ρ→‖fderiv ℝ G z‖≤D)
    (hW:∀y∈Ioo 0 r,Continuous (fun s:ℝ=>W (microscopicEuclidean (s,y))))
    (hmod:∀a b:ℝ,a<b→∃N≥0,∀y∈Ioo 0 r,
      IntegrableOn (fun s=>|W (microscopicEuclidean (s,y))-G (microscopicEuclidean (s,0))|) (Icc a b)∧
      (∫s in Icc a b,|W (microscopicEuclidean (s,y))-G (microscopicEuclidean (s,0))|)≤
        ((b-a)*y)^(1/3:ℝ)*N^(2/3:ℝ)):
    ZeroLineL1Trace r (fun z=>W z-G z):=by
  intro a b hab ε hε
  by_cases heq:a=b
  · subst b
    refine ⟨r,hr,le_rfl,?_⟩
    intro y _
    simp [hε.le]
  have hab':a<b:=lt_of_le_of_ne hab heq
  obtain ⟨N,_,HN⟩:=hmod a b hab'
  let F:=fun y:ℝ=>((b-a)*y)^(1/3:ℝ)*N^(2/3:ℝ)+(b-a)*(D*y)
  have hFc:Continuous F:=by
    dsimp [F]
    exact (((Real.continuous_rpow_const (q:=1/3) (by norm_num)).comp
      (continuous_const.mul continuous_id)).mul continuous_const).add
        (continuous_const.mul (continuous_const.mul continuous_id))
  have hF0:F 0=0:=by simp [F]
  obtain ⟨η,hη,hηF⟩:=Metric.continuousAt_iff.mp (hFc.continuousAt (x:=0)) ε hε
  refine ⟨min r η,lt_min hr hη,min_le_left _ _,?_⟩
  intro y hy
  have hyr:y∈Ioo 0 r:=⟨hy.1,hy.2.trans_le (min_le_left _ _)⟩
  have hFlt:F y<ε:=by
    have H:=hηF (show dist y 0<η by simpa [Real.dist_eq,abs_of_pos hy.1] using hy.2.trans_le (min_le_right r η))
    rw [hF0,Real.dist_eq,sub_zero] at H
    exact (le_abs_self _).trans_lt H
  have hGy:Continuous (fun s:ℝ=>G (microscopicEuclidean (s,y))):=by
    have hmap:MapsTo (fun s:ℝ=>microscopicEuclidean (s,y)) univ (nativeCornerStrip (-ρ) ρ):=by
      intro s _
      change -ρ<y∧y<ρ
      constructor <;> linarith [hy.1,hyr.2]
    simpa only [continuousOn_univ,Function.comp_def,id_eq] using hG.continuousOn.comp
      ((microscopicEuclidean_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn) hmap
  have hI:IntegrableOn (fun s=>|W (microscopicEuclidean (s,y))-G (microscopicEuclidean (s,y))|) (Icc a b):=
    ((hW y hyr).sub hGy).abs.continuousOn.integrableOn_compact isCompact_Icc
  obtain ⟨hT,hTbound⟩:=HN y hyr
  have hC:IntegrableOn (fun _:ℝ=>D*y) (Icc a b):=integrableOn_const measure_Icc_lt_top.ne
  have H:=setIntegral_mono_on hI (hT.add hC) measurableSet_Icc (fun s _=>by
    change |W (microscopicEuclidean (s,y))-G (microscopicEuclidean (s,y))|≤
      |W (microscopicEuclidean (s,y))-G (microscopicEuclidean (s,0))|+D*y
    calc
      _≤|W (microscopicEuclidean (s,y))-G (microscopicEuclidean (s,0))|+
          |G (microscopicEuclidean (s,y))-G (microscopicEuclidean (s,0))|:=by
        have J:=abs_sub (W (microscopicEuclidean (s,y))-G (microscopicEuclidean (s,0)))
          (G (microscopicEuclidean (s,y))-G (microscopicEuclidean (s,0)))
        rw [show W (microscopicEuclidean (s,y))-G (microscopicEuclidean (s,0))-
          (G (microscopicEuclidean (s,y))-G (microscopicEuclidean (s,0)))=
          W (microscopicEuclidean (s,y))-G (microscopicEuclidean (s,y)) by ring] at J
        exact J
      _≤_:=add_le_add le_rfl (staticZeroTrace_normal_bound hr hrρ G hG hDG s y hyr))
  change (∫s in Icc a b,|W (microscopicEuclidean (s,y))-G (microscopicEuclidean (s,y))|)≤
    ∫s in Icc a b,|W (microscopicEuclidean (s,y))-G (microscopicEuclidean (s,0))|+D*y at H
  rw [integral_add hT hC,setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hab] at H
  simp only [staticZeroTrace_chart_zero]
  exact H.trans ((add_le_add hTbound (le_refl ((b-a)*(D*y)))).trans hFlt.le)

/-- The actual positive static limit, in the chosen inward chart,
has zero ordinary L¹ trace after subtracting the true signed log
density. The supplied regular extension is identified on the
positive strip only; neither its existence nor its regularity is
inferred by this theorem. -/
theorem staticCorner_zeroLineL1Trace_sigma_regular_minus_log_density
    {Λ r0 δ B d Mmax Dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hDstar:0<Dstar)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 Dstar))
    (v p σ:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hp:ContinuousOn p (nativeCornerStrip 0 (Real.pi/2)))(hσ:ContinuousOn σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hlimq:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
      TendstoUniformlyOn q v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) (fderiv ℝ v) atTop K)
    (hlimp:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)) p atTop K∧
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)) σ atTop K)
    {m:ℝ}(hm:0<m)(hInward:∀s:ℝ,∀upper:Bool,m≤cornerInwardDerivative v upper s)
    (upper:Bool){ρ δ0 D:ℝ}(hδ0:0<δ0)(hδρ:δ0≤ρ/2)(hδπ':δ0≤Real.pi/8)
    (hG:ContDiffOn ℝ 1 (staticEdgeGlobalLogDensity v upper) (nativeCornerStrip (-ρ) ρ))
    (hDG:∀z:E₂,|z 1|≤ρ→‖fderiv ℝ (staticEdgeGlobalLogDensity v upper) z‖≤D)
    (haxis:∀s:ℝ,staticEdgeGlobalLogDensity v upper (microscopicEuclidean (s,0))=
      Real.log (cornerInwardDerivative v upper s))
    (h_ext:E₂→ℝ)
    (hext:∀z∈nativeCornerStrip 0 δ0,
      h_ext z=cornerStaticRegularField v p upper (polarAffine 0 (cornerNormalOffset upper) upper z)):
    ZeroLineL1Trace δ0 (fun z=>σ (polarAffine 0 (cornerNormalOffset upper) upper z)+
      h_ext z-staticEdgeGlobalLogDensity v upper z):=by
  let W:=fun z=>σ (polarAffine 0 (cornerNormalOffset upper) upper z)+h_ext z
  let G:=staticEdgeGlobalLogDensity v upper
  have heq(s y:ℝ)(hy:y∈Ioo 0 δ0):W (microscopicEuclidean (s,y))=cornerStaticEdgeSlice v p σ upper s y:=by
    have E:polarAffine 0 (cornerNormalOffset upper) upper (microscopicEuclidean (s,y))=cornerEdgeSlicePoint upper s y:=by
      have H:=polarAffine_coords 0 (cornerNormalOffset upper) upper (microscopicEuclidean (s,y))
      ext i
      fin_cases i
      · simpa [cornerEdgeSlicePoint,microscopicEuclidean] using H.1
      · change (polarAffine 0 (cornerNormalOffset upper) upper (microscopicEuclidean (s,y))) 1=
          (cornerEdgeSlicePoint upper s y) 1
        rw [H.2]
        cases upper <;> simp [cornerEdgeSlicePoint,cornerNormalSign,microscopicEuclidean]
    have H:microscopicEuclidean (s,y)∈nativeCornerStrip 0 δ0:=by exact hy
    change σ (polarAffine 0 (cornerNormalOffset upper) upper (microscopicEuclidean (s,y)))+
      h_ext (microscopicEuclidean (s,y))=cornerStaticEdgeSlice v p σ upper s y
    rw [hext _ H,E]
    cases upper <;> rfl
  apply zeroLineL1Trace_of_comparison_slice_modulus hδ0 hδρ W G hG hDG
  · intro y hy
    let U:=nativeCornerStrip 0 (Real.pi/2)
    let z:=fun s:ℝ=>cornerEdgeSlicePoint upper s y
    have hmap:MapsTo z univ U:=fun s _=>cornerEdgeSlicePoint_interior upper s ⟨hy.1,hy.2.le.trans hδπ'⟩
    have hzc:Continuous z:=microscopicEuclidean_smooth.continuous.comp (continuous_id.prodMk continuous_const)
    have hUV:U⊆nativeCornerStrip (-(Real.pi/2)) Real.pi:=by
      intro x hx
      change -(Real.pi/2)<x 1∧x 1<Real.pi
      exact ⟨by linarith [hx.1,Real.pi_pos],by linarith [hx.2,Real.pi_pos]⟩
    have hv₁:=((hv.continuousOn.mono hUV).log fun x hx=>(hpos x hx).ne').comp hzc.continuousOn hmap
    have hp₁:=hp.comp hzc.continuousOn hmap
    have hσ₁:=hσ.comp hzc.continuousOn hmap
    have H:ContinuousOn (fun s=>cornerStaticEdgeSlice v p σ upper s y) univ:=by
      cases upper
      · exact hσ₁.add (hv₁.sub hp₁)
      · exact hσ₁.add hp₁
    rw [show (fun s:ℝ=>W (microscopicEuclidean (s,y)))=fun s=>cornerStaticEdgeSlice v p σ upper s y by
      funext s;exact heq s y hy]
    exact continuousOn_univ.mp H
  · intro a b hab
    obtain ⟨N,hN,HN⟩:=nativeCornerD0Normalized_static_edge_slice_L1 hΛ hr hry hrδ hδ hδπ hB hd hMmax hDstar
      left north S T t ht hclass hD v p σ hv hp hσ hpos hlimq hlimp hm hInward hab upper
    refine ⟨N,hN,?_⟩
    intro y hy
    have H:=HN y ⟨hy.1,hy.2.le.trans hδπ'⟩
    simpa only [heq _ y hy, G, haxis] using H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
