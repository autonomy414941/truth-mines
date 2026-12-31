module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AreaRiemannian
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Exponential
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Tactic

/-! # Genuine uniform short normal flow of a compact regular arc

The family is the actual maximal affine geodesic flow on the
positive conformal metric. Compactness gives a single time window
around the entire initial meridian, not independent local
wave-front germs or a prescribed curvature evolution. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter Metric
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "I₂" => 𝓘(ℝ,Plane)
local notation "I₄" => 𝓘(ℝ,Plane×Plane)
local notation "TB" => TangentBundle I₂ Plane
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable (D : CovariantDerivative I₂ Plane (TangentSpace I₂ : Plane→Type))
variable (hreg:∀U:Set Plane,IsOpen U→ContMDiffCovariantDerivativeOn Plane ∞ D.toFun U)

def planeTangent (p v:Plane):TB:=TotalSpace.mk' Plane p v

private theorem planeTangent_smooth :
    ContMDiff I₄ I₄ ∞ (fun z:Plane×Plane=>planeTangent z.1 z.2) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_tangentBundleModelSpaceHomeomorph_symm

/-- Exponential in the true tangent coordinate on the real model
plane; no global completeness of the metric is imposed. -/
def exponentialPlaneDomain:Set (Plane×Plane):=
  (fun z=>planeTangent z.1 z.2)⁻¹' exponentialDomain D hreg

def exponentialPlane (z:Plane×Plane):Plane:=
  exponential D hreg (planeTangent z.1 z.2)

theorem exponentialPlaneDomain_open:IsOpen (exponentialPlaneDomain D hreg):=
  (exponentialDomain_open D hreg).preimage planeTangent_smooth.continuous

theorem exponentialPlane_smooth :
    ContDiffOn ℝ ∞ (exponentialPlane D hreg) (exponentialPlaneDomain D hreg) := by
  exact ((exponential_smooth D hreg).comp planeTangent_smooth.contMDiffOn
    (fun z hz=>hz)).contDiffOn

theorem exponentialPlane_zero (p:Plane):
    (p,0)∈exponentialPlaneDomain D hreg ∧ exponentialPlane D hreg (p,0)=p := by
  exact ⟨exponential_zero_mem D hreg p,(exponential_zero_and_derivative D hreg p).1⟩

def geodesicNormalFamily (q n:ℝ→Plane)(z:ℝ×ℝ):Plane:=
  exponentialPlane D hreg (q z.1,z.2•n z.1)

def geodesicFamilyDomain (q n:ℝ→Plane):Set (ℝ×ℝ):=
  (fun z:ℝ×ℝ=>(q z.1,z.2•n z.1))⁻¹' exponentialPlaneDomain D hreg

/-- The family exists on a genuine open strip containing the whole
compact arc and a common nonzero time interval; its regularity is
joint in arc parameter and affine normal time. -/
theorem compact_normal_family {q n:ℝ→Plane} {J:Set ℝ} (hJ:IsOpen J) {l r:ℝ}
    (sub:Icc l r⊆J)
    (hq:ContDiffOn ℝ 3 q J) (hn:ContDiffOn ℝ 3 n J) :
    ∃(U:Set ℝ)(ε:ℝ),IsOpen U ∧ Icc l r⊆U ∧ U⊆J ∧ 0<ε ∧
      U×ˢIoo (-ε) ε⊆geodesicFamilyDomain D hreg q n ∧
      ContDiffOn ℝ 3 (geodesicNormalFamily D hreg q n) (U×ˢIoo (-ε) ε) := by
  let ψ:=fun z:ℝ×ℝ=>(q z.1,z.2•n z.1)
  have ψs:ContDiffOn ℝ 3 ψ (J×ˢ(univ:Set ℝ)) :=
    (hq.comp contDiffOn_fst (fun z hz=>hz.1)).prodMk
      (contDiffOn_snd.smul (hn.comp contDiffOn_fst (fun z hz=>hz.1)))
  let W:=(J×ˢ(univ:Set ℝ))∩ψ⁻¹' exponentialPlaneDomain D hreg
  have hW:IsOpen W:=ψs.continuousOn.isOpen_inter_preimage (hJ.prod isOpen_univ) (exponentialPlaneDomain_open D hreg)
  have K:Icc l r×ˢ({0}:Set ℝ)⊆W:=by
    intro z hz
    have e:z.2=0:=hz.2
    refine ⟨⟨sub hz.1,mem_univ _⟩,?_⟩
    change (q z.1,z.2•n z.1)∈exponentialPlaneDomain D hreg
    rw [e,zero_smul]
    exact (exponentialPlane_zero D hreg _).1
  obtain ⟨V,T,Vo,To,KV,zeroT,prodW⟩:=generalized_tube_lemma isCompact_Icc isCompact_singleton hW K
  obtain ⟨ε,e0,εT⟩:=Metric.mem_nhds_iff.mp (To.mem_nhds (zeroT (mem_singleton 0)))
  let U:=V∩J
  have Uo:IsOpen U:=Vo.inter hJ
  have inc:U×ˢIoo (-ε) ε⊆W:=by
    intro z hz
    apply prodW
    refine ⟨hz.1.1,εT ?_⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact hz.2
  refine ⟨U,ε,Uo,fun z hz=>⟨KV hz,sub hz⟩,inter_subset_right,e0,fun z hz=>(inc hz).2,?_⟩
  exact ((exponentialPlane_smooth D hreg).of_le (by norm_num)).comp (ψs.mono fun z hz=>(inc hz).1) (fun z hz=>(inc hz).2)

/-- The actual radial flow agrees on every admissible affine time
with the native maximal geodesic of the corresponding initial data. -/
theorem family_radial (q n:ℝ→Plane) {z:ℝ×ℝ}
    (hz:z∈geodesicFamilyDomain D hreg q n) :
    z.2∈geodesicTimeDomain D hreg (planeTangent (q z.1) (n z.1)) ∧
    geodesicNormalFamily D hreg q n z=
      maximalGeodesic D hreg (planeTangent (q z.1) (n z.1)) z.2 := by
  let u:=planeTangent (q z.1) (n z.1)
  have h:scaleVector z.2 u∈exponentialDomain D hreg:=hz
  have t: z.2∈geodesicTimeDomain D hreg u:=(exponentialDomain_scale_iff D hreg u z.2).1 h
  exact ⟨t,(exponential_radial D hreg u t).2⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
