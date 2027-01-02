module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeWarpedIndexSegment
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NearestAxisGeodesic
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ScalarAxialLower
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ScalarAxialUpper
import Mathlib.Tactic

/-! # Axial-radius comparison on a genuine nearest-axis geodesic.
The target gradient and all index tests are obtained from native geometric
identities. The only additional endpoint input is the strut-free axis
normalization, proved separately for either rod. -/
@[expose] public noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Interval
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Bochner Optical Prolate
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

theorem log_axial_speed_bound {μ s:ℝ}(hm:μ≠0)(s0:0<s){F:Fields}{q:Plane}{T:Plane}
    (V0:0<F.axial q)(Vd:DifferentiableAt ℝ F.axial q)
    (unit:areaMetric μ F q T T=1)
    (E:s^2*energy μ F q≤24):
    |directional T (logRadius F) q|≤Real.sqrt 12/s := by
  have U:=direction_metric_dot hm unit (logRadius F) (logRadius F)
  rw [←sq,←sq] at U
  have scale_eq:Bochner.scale F.k q=(areaScale F q)⁻¹:=by
    unfold Bochner.scale areaScale
    rw [show (-2:ℝ)*F.k q=-(2*F.k q) by ring,Real.exp_neg]
  have G:gradSq μ F.k (logRadius F) q=
      (directional T (logRadius F) q)^2+(directional (rotateTangent μ T) (logRadius F) q)^2:=by
    unfold gradSq
    rw [scale_eq,←div_eq_inv_mul,←U]
  have J:0≤spinSq μ F q:=by
    unfold spinSq rotationSq
    have H:0≤conformalDot μ F.twist F.twist q:=by simp only [dot_forms,dot,←sq];positivity
    exact mul_nonneg (Real.exp_nonneg _) (div_nonneg H (by positivity))
  have H:=energy_eq_components μ F Vd V0
  rw [G] at H
  have W:2*(directional T (logRadius F) q)^2≤energy μ F q:=by
    linarith only [H,J,sq_nonneg (directional (rotateTangent μ T) (logRadius F) q)]
  have I:2*(directional T (logRadius F) q)^2*s^2≤24:=by
    have H:=mul_le_mul_of_nonneg_right W (sq_nonneg s)
    nlinarith only [H,E]
  apply (sq_le_sq₀ (abs_nonneg _) (div_nonneg (Real.sqrt_nonneg _) s0.le)).mp
  rw [sq_abs,div_pow,Real.sq_sqrt (by norm_num:(0:ℝ)≤12)]
  exact (le_div_iff₀ (sq_pos_of_pos s0)).mpr (by linarith only [I])

theorem native_axial_bounds_along_nearest {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift:Plane→ℝ}
    {μ Λ L:ℝ}(hm:0<μ)(Λ0:0<Λ)(L0:0<L)
    (S:F.Solves μ Λ Ωπ)(shiftEq:F.IsShift μ shift Ωπ)
    (every:∀z∈Ωπ,∃p:X,proj (c p)=z∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ωπ Λ))
    (hF:ContinuousOn (completionDensity F) Dπ)
    (hk:ContDiffOn ℝ ∞ F.k Ωπ)(hρ:ContDiffOn ℝ ∞ (orbitRadius F) Ωπ)
    (hV:ContDiffOn ℝ ∞ F.axial Ωπ)
    (E:∀z∈Ωπ,(nearestRodDistance μ F z)^2*energy μ F z≤24)
    {γ:ℝ→Plane}{p:Plane}(hp:p∈Ωπ)(ep:γ L=p)
    (cont:ContinuousOn γ (Ioc 0 L))
    (reg:∀t∈Ioo 0 L,ContDiffAt ℝ ∞ γ t)
    (img:MapsTo γ (Ioo 0 L) Ωπ)
    (nearest:∀t∈Ioo 0 L,nearestRodDistance μ F (γ t)=t)
    (unit:∀t∈Ioo 0 L,areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1)
    (acc:∀t∈Ioo 0 L,HasDerivAt (deriv γ) (conformalAcceleration μ F.k (γ t) (deriv γ t)) t)
    (minim:∀ (l r:ℝ), l∈Ioo 0 L → r∈Ioo 0 L → l≤r → finiteAreaDistance μ F Dπ (γ l) (γ r)=r-l)
    (axis:Tendsto (fun t:ℝ=>(F.axial (γ t))^2/(2*t)) (𝓝[>] (0:ℝ)) (𝓝 1)):
    (0.0296:ℝ)*Real.sqrt Λ*L≤F.axial p∧(F.axial p)^2≤2156*L ∧
      F.axial p≤(2156/(0.0296:ℝ))/Real.sqrt Λ := by
  let V:=fun t:ℝ=>F.axial (γ t)
  let w:=fun t:ℝ=>Real.log (V t)
  have Oj:IsOpen Ωπ:=isOpen_Ioo.prod isOpen_Ioo
  have OD:Ωπ⊆Dπ:=fun z hz=>⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have imc:MapsTo γ (Ioc 0 L) Ωπ:=by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with h|h
    · exact img ⟨ht.1,h⟩
    · rw [h,ep];exact hp
  have Vc:ContinuousOn V (Ioc 0 L):=hV.continuousOn.comp cont imc
  have Vp(t:ℝ)(ht:t∈Ioc 0 L):0<V t:=(S.positive _ (imc ht)).2
  have Vs(t:ℝ)(ht:t∈Ioo 0 L):ContDiffAt ℝ ∞ V t:=(hV.contDiffAt (Oj.mem_nhds (img ht))).comp t (reg t ht)
  have grad(t:ℝ)(ht:t∈Ioo 0 L):|deriv w t|≤Real.sqrt 12/t:=by
    have P:0<F.axial (γ t):=(S.positive _ (img ht)).2
    have Vd: DifferentiableAt ℝ F.axial (γ t):=(hV.contDiffAt (Oj.mem_nhds (img ht))).differentiableAt (by simp)
    have dw:DifferentiableAt ℝ (logRadius F) (γ t):=Vd.log P.ne'
    have Q:HasDerivAt w (directional (deriv γ t) (logRadius F) (γ t)) t:=
      dw.hasFDerivAt.comp_hasDerivAt t ((reg t ht).differentiableAt (by simp)).hasDerivAt
    have H:=E _ (img ht)
    rw [nearest t ht] at H
    rw [Q.deriv]
    exact log_axial_speed_bound hm.ne' ht.1 P Vd (unit t ht) H
  have idx(l r:ℝ)(l0:0<l)(lr:l≤r)(rL:r<L)(φ:ℝ→ℝ)(φs:ContDiffOn ℝ ∞ φ (Ioo 0 L))(φl:φ l=0)(φr:φ r=0):
      (∫t in l..r,((deriv w t)^2+Λ/(V t)^2)*φ t^2)≤∫t in l..r,(deriv φ t)^2 :=
    actual_warped_index_segment hm l0 lr rL Oj OD S shiftEq every hF hk hρ hV
      (fun t ht=>(reg t ht).contDiffWithinAt) φs img unit acc
      (minim _ _ ⟨l0,lr.trans_lt rL⟩ ⟨l0.trans_le lr,rL⟩ lr) φl φr
  have idx0(l r:ℝ)(l0:0<l)(lr:l≤r)(rL:r<L)(φ:ℝ→ℝ)(φs:ContDiffOn ℝ ∞ φ (Ioo 0 L))(φl:φ l=0)(φr:φ r=0):
      (∫t in l..r,(deriv w t)^2*φ t^2)≤∫t in l..r,(deriv φ t)^2:=by
    have I:=idx l r l0 lr rL φ φs φl φr
    have inc:Icc l r⊆Ioo 0 L:=fun t ht=>⟨l0.trans_le ht.1,ht.2.trans_lt rL⟩
    have WC:ContinuousOn (deriv w) (Icc l r):=fun t ht=>
      (((Vs t (inc ht)).log (Vp _ ⟨(inc ht).1,(inc ht).2.le⟩).ne').derivWithin (m:=∞) (by simp)).continuousAt.continuousWithinAt
    have VC:ContinuousOn V (Icc l r):=fun t ht=>(Vs t (inc ht)).continuousAt.continuousWithinAt
    have φC:ContinuousOn φ (Icc l r):=φs.continuousOn.mono inc
    refine (intervalIntegral.integral_mono_on lr (((WC.pow 2).mul (φC.pow 2)).intervalIntegrable_of_Icc lr)
      ((((WC.pow 2).add (continuousOn_const.div (VC.pow 2)
        (fun t ht=>pow_ne_zero _ (Vp _ ⟨(inc ht).1,(inc ht).2.le⟩).ne'))).mul (φC.pow 2)).intervalIntegrable_of_Icc lr) ?_).trans I
    intro t ht
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (div_nonneg Λ0.le (sq_nonneg _))) (sq_nonneg _)
  have lower:=axial_lower_bound_from_index L0 Λ0 Vp Vs Vc grad idx
  have upper:=axial_upper_bound_from_index (fun t ht=>Vp _ ⟨ht.1,ht.2.le⟩) Vs axis grad idx0
  have lim:Tendsto (fun s=>V s^2-2156*s) (𝓝[<] L) (𝓝 (V L^2-2156*L)):=by
    have A:ContinuousWithinAt (fun s=>V s^2-2156*s) (Ioc 0 L) L:=
      ((Vc.pow 2).sub (continuousOn_const.mul continuous_id.continuousOn)) L ⟨L0,le_rfl⟩
    have eq:𝓝[<] L≤𝓝[Ioc 0 L] L:=by
      apply le_inf nhdsWithin_le_nhds
      apply le_principal_iff.mpr
      filter_upwards [(eventually_gt_nhds L0).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs h
      exact ⟨hs,le_of_lt h⟩
    exact A.mono_left eq
  have Uev:∀ᶠ s in 𝓝[<] L,V s^2-2156*s≤0:=by
    filter_upwards [(eventually_gt_nhds L0).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs h
    exact sub_nonpos.mpr (upper s ⟨hs,h⟩)
  have U:=sub_nonpos.mp (le_of_tendsto lim Uev)
  have VE:V L=F.axial p:=by unfold V;rw [ep]
  rw [VE] at lower U
  refine ⟨lower,U,?_⟩
  have V0:0<F.axial p:=(S.positive _ hp).2
  have sqΛ:0<Real.sqrt Λ:=Real.sqrt_pos.2 Λ0
  apply (le_div_iff₀ sqΛ).mpr
  apply (le_div_iff₀ (by norm_num:(0:ℝ)<0.0296)).mpr
  have H:=mul_le_mul_of_nonneg_right lower (by norm_num:(0:ℝ)≤2156)
  have UC:=mul_le_mul_of_nonneg_right U (mul_nonneg sqΛ.le (by norm_num:(0:ℝ)≤0.0296))
  by_contra! bad
  nlinarith only [UC,H,mul_pos (sub_pos.mpr bad) V0]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
