module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NoCorner
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ConformalGeodesicEquation
import Mathlib.Tactic

/-! # Genuine smoothness of regular metric geodesics

The two unit rays of a distance-realizing parametrization are antipodal.
They therefore assemble into a single actual normal exponential curve,
not a smoothness assumption on the distance-realizing map. Its
ordinary affine acceleration is that of the native Levi-Civita
connection. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "I₂" => 𝓘(ℝ,Plane)

namespace ConformalNormalChart
variable {μ : ℝ} {a : Plane→ℝ} {p : Plane} {hm : μ≠0} {ha : ContDiff ℝ ∞ a}
variable (N : ConformalNormalChart hm a ha p)

theorem locally_normal_isometric_path (hμ:0<μ) {F:Fields} {D O:Set Plane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    (hO:IsOpen O) (hpO:p∈O∩D)
    (positive:∀z∈O∩D,0<F.axial z) (same:EqOn a F.k O)
    (localDist:∀q∈O∩D,HasLocalRadialDistance hm ha F D q)
    {I:Set ℝ} (hI:IsOpen I) {γ:ℝ→Plane} (image:MapsTo γ I D)
    (isom:∀s∈I,∀t∈I,finiteAreaDistance μ F D (γ s) (γ t)=|s-t|)
    {t:ℝ}(ht:t∈I) (center:γ t=p) :
    ∃u:Plane,conformalAreaPair μ a p u u=1 ∧
      γ=ᶠ[𝓝 t] fun s=>N.exp ((s-t)•u) := by
  obtain ⟨δ,d0,u,v,hu,hv,rays⟩:=N.isometry_two_normal_rays hμ hD hK hF hO hpO positive (fun _ h=>same h.1) localDist
    hI image isom ht center
  have A:=N.isometry_two_rays_antipodal hD hF hpO.2 (positive _ hpO) (same hpO.1)
    hI image isom ht d0 hu hv rays
  have ev:v= -u:=eq_neg_of_add_eq_zero_right A
  refine ⟨u,hu,?_⟩
  filter_upwards [ball_mem_nhds t d0] with s hs
  have H:|s-t|<δ := by simpa only [mem_ball,Real.dist_eq] using hs
  rcases lt_trichotomy t s with le|eq|le
  · have sI:s-t∈Ioo (0:ℝ) δ:=⟨sub_pos.mpr le,by rwa [abs_of_pos (sub_pos.mpr le)] at H⟩
    simpa only [add_sub_cancel] using (rays (s-t) sI).1
  · subst s;rw [sub_self,zero_smul,N.base];exact center
  · have sI:t-s∈Ioo (0:ℝ) δ:=⟨sub_pos.mpr le,by rwa [abs_sub_comm,abs_of_pos (sub_pos.mpr le)] at H⟩
    have E:t-(t-s)=s:=by ring
    calc γ s=γ (t-(t-s)):=congrArg γ E.symm
         _=N.exp ((t-s)•v):=(rays (t-s) sI).2
         _=N.exp ((s-t)•u):=by rw [ev];congr 1;module

include N

/-- At every regular interior point the original distance-realizing path
is smooth, unit-speed, and obeys the ordinary geodesic equation of the
actual smooth affine metric. -/
theorem isometric_path_regular_acceleration (hμ:0<μ) {F:Fields} {D O:Set Plane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    (hO:IsOpen O) (hpO:p∈O∩D)
    (positive:∀z∈O∩D,0<F.axial z) (same:EqOn a F.k O)
    (localDist:∀q∈O∩D,HasLocalRadialDistance hm ha F D q)
    {I:Set ℝ} (hI:IsOpen I) {γ:ℝ→Plane} (image:MapsTo γ I D)
    (isom:∀s∈I,∀t∈I,finiteAreaDistance μ F D (γ s) (γ t)=|s-t|)
    {t:ℝ}(ht:t∈I) (center:γ t=p) :
    ContDiffAt ℝ ∞ γ t ∧
      areaMetric μ F p (deriv γ t) (deriv γ t)=1 ∧
      HasDerivAt (deriv γ)
        (-(2*directional (deriv γ t) F.k p)•deriv γ t+
          (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)•
          (μ⁻¹^2*orbitD 0 F.k p,orbitD 1 F.k p)) t := by
  obtain ⟨u,hu,E⟩:=N.locally_normal_isometric_path hμ hD hK hF hO hpO positive same localDist
    hI image isom ht center
  have zS:(0:Plane)∈N.exp.source:=by rw [N.source];exact mem_ball_self N.positive
  have hE:ContDiffAt ℝ ∞ N.exp 0:=N.smooth.contDiffAt (N.exp.open_source.mem_nhds zS)
  let β:=fun s:ℝ=>N.exp ((s-t)•u)
  have hβ:ContDiffAt ℝ ∞ β t:=by
    have hA:ContDiffAt ℝ ∞ (fun s:ℝ=>(s-t)•u) t:=(contDiffAt_id.sub contDiffAt_const).smul contDiffAt_const
    have h0:((t-t)•u:Plane)=0:=by simp
    exact ((h0.symm ▸ hE).comp t hA)
  have sm:ContDiffAt ℝ ∞ γ t:=hβ.congr_of_eventuallyEq E
  have vβ:HasDerivAt β u t:=by
    have hA:HasDerivAt (fun s:ℝ=>(s-t)•u) u t:=by simpa using ((hasDerivAt_id t).sub_const t).smul_const u
    have h0:((t-t)•u:Plane)=0:=by simp
    have dd:HasFDerivAt N.exp (ContinuousLinearMap.id ℝ Plane) ((t-t)•u) := by
      rw [h0,←N.derivative];exact (hE.differentiableAt (by simp)).hasFDerivAt
    exact (dd.comp_hasDerivAt t hA)
  have v:HasDerivAt γ u t:=vβ.congr_of_eventuallyEq E
  have un:areaMetric μ F p (deriv γ t) (deriv γ t)=1:=by
    rw [v.deriv]
    rwa [pair_eval,same hpO.1] at hu
  let b:=N.r/(‖u‖+1)/2
  have b0:0<b:=div_pos (div_pos N.positive (by positivity)) (by norm_num)
  have bS:b•u∈N.exp.source:=by
    rw [N.source,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos b0]
    dsimp [b]
    have H:0<‖u‖+1:=by positivity
    rw [show N.r/(‖u‖+1)/2*‖u‖=(N.r/(‖u‖+1)*‖u‖)/2 by ring]
    apply (div_lt_iff₀ (by norm_num:0<(2:ℝ))).2
    have L : N.r/(‖u‖+1)*‖u‖<N.r := by
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ H).2 (by nlinarith only [N.positive])
    linarith only [L,N.positive]
  obtain ⟨η,geo,η0,ηv,η1,ray⟩:=N.radial (b•u) bS
  let α:=fun s:ℝ=>η ((s-t)/b)
  have evt:α=ᶠ[𝓝 t] β := by
    have hI':∀ᶠ s in 𝓝 t,(s-t)/b∈Icc (-1:ℝ) 1 := by
      have C:ContinuousAt (fun s:ℝ=>(s-t)/b) t:=(continuous_id.sub continuous_const).continuousAt.div_const b
      have N0:Icc (-1:ℝ) 1∈𝓝 ((t-t)/b) := by
        rw [sub_self,zero_div]
        exact Icc_mem_nhds (by norm_num) zero_lt_one
      exact C.tendsto.eventually N0
    filter_upwards [hI'] with s hs
    change η ((s-t)/b)=N.exp ((s-t)•u)
    rw [ray _ hs,smul_smul,div_mul_cancel₀ _ b0.ne']
  have va:deriv α=ᶠ[𝓝 t] deriv γ := (evt.trans E.symm).deriv
  have hηder:=native_conformal_geodesic_acceleration hm a ha N.D N.compatible N.torsionFree geo
    (show (0:ℝ)∈Ioo (-2:ℝ) 2 by norm_num)
  have vη0:deriv η 0=b•u:=by
    unfold curveVelocity at ηv
    rw [mfderiv_eq_fderiv] at ηv
    change deriv η 0=b•u at ηv
    exact ηv
  have hηsmooth:ContDiffAt ℝ ∞ η 0:=
    (geo.1.contMDiffAt (isOpen_Ioo.mem_nhds (show (0:ℝ)∈Ioo (-2:ℝ) 2 by norm_num))).contDiffAt
  have aa:deriv α=ᶠ[𝓝 t] fun s=>b⁻¹•deriv η ((s-t)/b) := by
    have near:∀ᶠ s in 𝓝 t,ContDiffAt ℝ 1 η ((s-t)/b) :=
      ((continuous_id.sub continuous_const).continuousAt.div_const b).tendsto.eventually
        (by simpa using (hηsmooth.of_le (by simp : (1:ℕ∞ω)≤∞)).eventually (by norm_num))
    filter_upwards [near] with s hs
    have H:HasDerivAt (fun s:ℝ=>(s-t)/b) b⁻¹ s:=by simpa [div_eq_mul_inv] using (hasDerivAt_id s).sub_const t |>.div_const b
    exact (((hs.differentiableAt (by norm_num)).hasDerivAt).scomp s H).deriv
  have B:HasDerivAt (fun s:ℝ=>(s-t)/b) b⁻¹ t:=by simpa [div_eq_mul_inv] using (hasDerivAt_id t).sub_const t |>.div_const b
  dsimp only at hηder
  rw [η0,vη0] at hηder
  have h0:((t-t)/b)=0:=by simp
  have DD:=((h0.symm ▸ hηder).scomp t B).const_smul b⁻¹
  have slope (w:Plane):directional (b•w) a p=b*directional w a p:=by unfold directional;rw [map_smul];rfl
  rw [slope] at DD
  have nearEq:a=ᶠ[𝓝 p] F.k := Filter.Eventually.mono (show ∀ᶠ x in 𝓝 p, x∈O from hO.mem_nhds hpO.1) same
  have eqD(w:Plane):directional w a p=directional w F.k p:=directional_congr _ nearEq
  have eqOrbit(i:OrbitSlot):orbitD i a p=orbitD i F.k p:=eqD _
  rw [eqD,eqOrbit,eqOrbit] at DD
  have DDa:=DD.congr_of_eventuallyEq (va.symm.trans aa)
  refine ⟨sm,un,?_⟩
  rw [v.deriv]
  convert DDa using 1
  apply Prod.ext <;> simp [smul_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp [b0.ne'] <;> ring

end ConformalNormalChart
end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
