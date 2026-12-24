module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Exponential
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.Whitehead
public import TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.CompactEscape
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.ClusterPt
import Mathlib.Tactic.Ring

/-! # Extension of actual affine geodesics at a finite endpoint

A maximal geodesic that converges to an event of the original
manifold at a finite affine endpoint admits a genuine extension
through that event. The proof uses Whitehead's existing joint
convex normal interpolation and uniqueness among all confined
geodesic segments: the initial displacement of the normalized
segment is exactly affine parameter difference times its original
velocity. Continuity of the existing endpoint inverse identifies
the limiting segment and its actual initial vector. Maximality of
the genuine geodesic flow then gives an extension. This works at
both ends, without any metric signature or positivity assumption.
-/

@[expose] public noncomputable section
open Set Filter Bundle Metric
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem affine_preimage_interval {J : Set ℝ} (ord : J.OrdConnected) (a b : ℝ) :
    ((fun s : ℝ => a*s+b) ⁻¹' J).OrdConnected := by
  by_cases ap : 0 ≤ a
  · exact ord.preimage_mono (fun x y h => by linarith [mul_le_mul_of_nonneg_left h ap])
  · exact ord.preimage_anti (fun x y h => by linarith [mul_le_mul_of_nonpos_left h (le_of_lt (lt_of_not_ge ap))])

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)

omit [T2Space M] in
/-- A normalized affine restriction of any geodesic confined to a
Whitehead region has the same initial displacement as the genuine
normal endpoint inverse. This includes arbitrary affine slopes.
-/
theorem confined_segment_displacement (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) {B : Set E}
    (C : ConvexNormalFamily D c B) {γ : ℝ → M} {J : Set ℝ}
    (geo : IsGeodesicOn D γ J) (oJ : IsOpen J) (ord : J.OrdConnected)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (into : ∀ a ∈ Icc (0:ℝ) 1,
      γ ((t-s)*a+s) ∈ c.source ∧ c (γ ((t-s)*a+s)) ∈ B) :
    (t-s) • chartVelocity c γ s = (C.endpoints.symm (c (γ s),c (γ t))).2 := by
  let φ : ℝ → ℝ := fun a => (t-s)*a+s
  let K := φ ⁻¹' J
  let η := γ ∘ φ
  have oK : IsOpen K := oJ.preimage ((continuous_const.mul continuous_id).add continuous_const)
  have ordK : K.OrdConnected := affine_preimage_interval ord (t-s) s
  have z : φ 0 = s := by simp [φ]
  have one : φ 1 = t := by dsimp [φ]; ring
  have hz : (0:ℝ) ∈ K := by change φ 0 ∈ J; rw [z]; exact hs
  have ho : (1:ℝ) ∈ K := by change φ 1 ∈ J; rw [one]; exact ht
  obtain ⟨l,r,hl,hr,sub⟩ := ManifoldFlow.common_interval oK ordK hz ho
  have gη : IsGeodesicOn D η (Ioo l r) :=
    geo.affine_comp oJ isOpen_Ioo (t-s) s (fun _ h => sub h)
  have hstart : γ s ∈ c.source ∧ c (γ s) ∈ B := by
    have h := into 0 (by simp)
    simpa using h
  have hend : γ t ∈ c.source ∧ c (γ t) ∈ B := by
    have h := into 1 (by simp)
    change γ (φ 1) ∈ c.source ∧ c (γ (φ 1)) ∈ B at h
    rwa [one] at h
  let ψ : ℝ → M := fun a => c.symm (C.interpolation (a,(c (γ s),c (γ t))))
  obtain ⟨gψ,p0,p1,v0,_,uniq⟩ := C.segment _ hstart.2 _ hend.2
  change ψ 0 = _ at p0
  change ψ 1 = _ at p1
  change chartVelocity c ψ 0 = _ at v0
  change IsGeodesicOn D ψ (Ioo (-2:ℝ) 2) at gψ
  have e0 : η 0 = c.symm (c (γ s)) := by
    change γ (φ 0) = _
    rw [z,c.left_inv hstart.1]
  have e1 : η 1 = c.symm (c (γ t)) := by
    change γ (φ 1) = _
    rw [one,c.left_inv hend.1]
  have same : EqOn η ψ (Icc (0:ℝ) 1) := uniq l r hl.1 hr.2 η gη e0 e1 into
  have hη0 : η 0 ∈ c.source := by rw [e0,c.left_inv hstart.1]; exact hstart.1
  have hψ0 : ψ 0 ∈ c.source := by rw [p0,c.left_inv hstart.1]; exact hstart.1
  have dη := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hη0)
    (gη.1.contMDiffAt (isOpen_Ioo.mem_nhds hl))
  have dψ := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hψ0)
    (gψ.1.contMDiffAt (isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-2:ℝ) 2 by norm_num)))
  have sameChart : EqOn (c ∘ η) (c ∘ ψ) (Icc (0:ℝ) 1) :=
    fun a ha => congrArg c (same ha)
  have dη' : HasDerivWithinAt (c ∘ ψ) (chartVelocity c η 0) (Icc (0:ℝ) 1) 0 :=
    dη.hasDerivWithinAt.congr_of_mem (fun a ha => (sameChart ha).symm) (by simp)
  have ud := (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)).uniqueDiffWithinAt
    (by simp : (0:ℝ) ∈ Icc (0:ℝ) 1)
  have vEq := (dη'.derivWithin ud).symm.trans (dψ.hasDerivWithinAt.derivWithin ud)
  have hγ := (geo.1.contMDiffAt (oJ.mem_nhds hs)).mdifferentiableAt (by simp)
  have rate := chartVelocity_affine_comp c (a := t-s) (b := s) (t := 0)
    (show MDifferentiableAt 𝓘(ℝ,ℝ) I₀ γ ((t-s)*0+s) by simpa using hγ)
  rw [show (t-s)*0+s = s by simp] at rate
  change chartVelocity c η 0 = _ at rate
  exact rate.symm.trans (vEq.trans v0)

/-- A finite closure time of the true maximal geodesic domain is
in that domain if its base curve has an actual limit event there.
Thus an in-domain finite endpoint is not an obstruction, and a
missing finite endpoint has no continuous extension in the original
manifold. This is the genuine geodesic extension criterion, not a
claim requiring bounded velocities as an extra hypothesis. -/
theorem geodesic_endpoint_mem (u : TM) {b : ℝ} {q : M}
    (hcl : b ∈ closure (geodesicTimeDomain D hreg u))
    (lim : Tendsto (maximalGeodesic D hreg u) (𝓝[geodesicTimeDomain D hreg u] b) (𝓝 q)) :
    b ∈ geodesicTimeDomain D hreg u := by
  let J := geodesicTimeDomain D hreg u
  let γ := maximalGeodesic D hreg u
  let : (𝓝[J] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have oJ := geodesicTimeDomain_open D hreg u
  have ordJ := geodesicTimeDomain_interval D hreg u
  have geo := (maximalGeodesic_spec D hreg u).1
  by_contra missing
  obtain ⟨c,r,hc,qc,rp,Bsub,oW,qW,_,⟨C⟩⟩ :=
    whitehead_convex_normal_neighborhood D hreg q isOpen_univ (mem_univ q)
  let B := ball (c q) r
  let W := c.symm '' B
  have coord : ∀ x ∈ W, x ∈ c.source ∧ c x ∈ B := by
    rintro x ⟨y,hy,rfl⟩
    exact ⟨c.map_target (Bsub hy),by rwa [c.right_inv (Bsub hy)]⟩
  have qB := (coord q qW).2
  have evW : ∀ᶠ t in 𝓝[J] b, γ t ∈ W := lim.eventually (oW.mem_nhds qW)
  obtain ⟨δ,δp,near⟩ := Metric.mem_nhdsWithin_iff.1 evW
  have ev : ∀ᶠ t in 𝓝[J] b, t ∈ ball b δ ∩ J :=
    Metric.mem_nhdsWithin_iff.2 ⟨δ,δp,Subset.refl _⟩
  obtain ⟨s,hs⟩ := ev.exists
  have hsW := coord (γ s) (near hs)
  have hsJ : s ∈ J := hs.2
  have inside (t : ℝ) (ht : t ∈ ball b δ ∩ J) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
      γ ((t-s)*a+s) ∈ c.source ∧ c (γ ((t-s)*a+s)) ∈ B := by
    have conv : Convex ℝ (ball b δ ∩ J) :=
      (convex_ball b δ).inter (convex_iff_ordConnected.2 ordJ)
    have h := conv hs ht (sub_nonneg.mpr ha.2) ha.1 (by ring : 1-a+a=1)
    have mem : (t-s)*a+s ∈ ball b δ ∩ J := by
      convert h using 1
      simp only [smul_eq_mul]
      ring
    exact coord _ (near mem)
  have evEq : (fun t => (t-s) • chartVelocity c γ s) =ᶠ[𝓝[J] b]
      fun t => (C.endpoints.symm (c (γ s),c (γ t))).2 := by
    filter_upwards [ev] with t ht
    exact confined_segment_displacement D c hc C geo oJ ordJ hsJ ht.2 (inside t ht)
  have lA : Tendsto (fun t : ℝ => (t-s) • chartVelocity c γ s) (𝓝[J] b)
      (𝓝 ((b-s) • chartVelocity c γ s)) :=
    ((continuous_id.sub continuous_const).smul continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have lC : Tendsto (fun t => c (γ t)) (𝓝[J] b) (𝓝 (c q)) :=
    (c.continuousAt qc).tendsto.comp lim
  have lPair : Tendsto (fun t => (c (γ s),c (γ t))) (𝓝[J] b) (𝓝 (c (γ s),c q)) :=
    tendsto_const_nhds.prodMk_nhds lC
  have htgt : (c (γ s),c q) ∈ C.endpoints.target := by rw [C.target_eq]; exact ⟨hsW.2,qB⟩
  have lI := (C.endpoints.continuousAt_symm htgt).tendsto.comp lPair
  have lB : Tendsto (fun t => (C.endpoints.symm (c (γ s),c (γ t))).2)
      (𝓝[J] b) (𝓝 (C.endpoints.symm (c (γ s),c q)).2) :=
    continuous_snd.continuousAt.tendsto.comp lI
  have disp := tendsto_nhds_unique_of_eventuallyEq lA lB evEq
  let ψ : ℝ → M := fun t => c.symm (C.interpolation (t,(c (γ s),c q)))
  obtain ⟨gψ,p0,_,v0,_,_⟩ := C.segment _ hsW.2 _ qB
  change ψ 0 = _ at p0
  change chartVelocity c ψ 0 = _ at v0
  change IsGeodesicOn D ψ (Ioo (-2:ℝ) 2) at gψ
  let a := (b-s)⁻¹
  have nz : b-s ≠ 0 := sub_ne_zero.mpr (fun e => missing (e ▸ hsJ))
  let φ : ℝ → ℝ := fun t => a*t+0
  let L := φ ⁻¹' Ioo (-2:ℝ) 2
  let η := ψ ∘ φ
  have oL : IsOpen L := isOpen_Ioo.preimage ((continuous_const.mul continuous_id).add continuous_const)
  have ordL : L.OrdConnected := affine_preimage_interval ordConnected_Ioo a 0
  have z : (0:ℝ) ∈ L := by
    change a*0+0 ∈ Ioo (-2:ℝ) 2
    norm_num
  have endL : b-s ∈ L := by
    change (b-s)⁻¹*(b-s)+0 ∈ Ioo (-2:ℝ) 2
    rw [inv_mul_cancel₀ nz,add_zero]
    norm_num
  have gη : IsGeodesicOn D η L := gψ.affine_comp isOpen_Ioo oL a 0 (fun _ h => h)
  have pEq : η 0 = γ s := by
    change ψ (a*0+0) = _
    rw [mul_zero,add_zero,p0,c.left_inv hsW.1]
  have smψ := (gψ.1.contMDiffAt (isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-2:ℝ) 2 by norm_num))).mdifferentiableAt (by simp)
  have vEq : chartVelocity c η 0 = chartVelocity c γ s := by
    have rate := chartVelocity_affine_comp c (a := a) (b := 0) (t := 0)
      (show MDifferentiableAt 𝓘(ℝ,ℝ) I₀ ψ (a*0+0) by simpa using smψ)
    rw [show a*0+0 = (0:ℝ) by simp] at rate
    change chartVelocity c η 0 = _ at rate
    rw [rate,v0,←disp,smul_smul,show a*(b-s)=1 from inv_mul_cancel₀ nz,one_smul]
  have realVel : (curveVelocity (I := I₀) η 0 : E) = curveVelocity (I := I₀) γ s := by
    apply (AtlasConnection.mvfderiv_chart_isInvertible c hc hsW.1).injective
    unfold chartVelocity at vEq
    rw [pEq] at vEq
    exact vEq
  have liftEq : tangentLift (E := E) η 0 = tangentLift (E := E) γ s := by
    refine TotalSpace.ext pEq ?_
    exact heq_of_eq realVel
  have init : tangentLift (E := E) η 0 = (maximalGeodesicFlow D hreg).flow s u :=
    liftEq.trans ((maximalGeodesic_spec D hreg u).2 hsJ)
  have dom := (maximalGeodesic_maximal D hreg ((maximalGeodesicFlow D hreg).flow s u)
    oL ordL z gη init).1 endL
  have ext := ((maximalGeodesicFlow D hreg).add_domain hsJ).1 dom
  rw [show s+(b-s)=b by ring] at ext
  exact missing ext

/-- At every missing finite affine time the genuine phase orbit
eventually escapes each compact set of the actual tangent bundle. -/
theorem geodesic_phase_escape (u : TM) {b : ℝ} (hb : b ∉ geodesicTimeDomain D hreg u)
    {K : Set TM} (hK : IsCompact K) :
    ∀ᶠ t in 𝓝[geodesicTimeDomain D hreg u] b,
      (maximalGeodesicFlow D hreg).flow t u ∉ K :=
  (maximalGeodesicFlow D hreg).eventually_escape_compact hb hK

end TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
