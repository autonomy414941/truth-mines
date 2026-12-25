module

public import TruthMines.Core.Geometry.Lorentzian.GaussianNormal.Intrinsic
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.ShortGeodesic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Local normal geodesic maps with intrinsic spatial parameter

The local Gaussian coordinates become maps on the actual product with
the marked hypersurface. These maps have compatible geodesic germs at
the entire common initial slice.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian
open GeodesicExponential
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Iₜ" => 𝓘(ℝ,ℝ)
local notation "Iₚ" => 𝓘(ℝ,ℝ × X)
local notation "Iₛₜ" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,X))
local notation "Conn" => CovariantDerivative Iₘ V (TangentSpace Iₘ : M → Type _)

namespace SpacelikeMarking

/-- One Gaussian patch for the fixed connection, in a genuine spatial chart. -/
structure GaussianPatch (m : SpacelikeMarking G X S) (D : Conn) where
  u : OpenPartialHomeomorph S X
  u_atlas : u ∈ IsManifold.maximalAtlas Iₛ ∞ S
  e : OpenPartialHomeomorph M (ℝ × X)
  δ : ℝ
  W : Set X
  pos : 0 < δ
  target : e.target = Ioo (-δ) δ ×ˢ W
  adapted : m.NormalCoordinatesOn u e W
  geodesics : ∀ y ∈ W, IsGeodesicOn (E := V) (M := M) D (fun t => e.symm (t,y)) (Ioo (-δ) δ)
  gaussian : G.GaussianMetricForm e

namespace GaussianPatch
variable {m : SpacelikeMarking G X S} {D : CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : M → Type _)}
variable (A : GaussianPatch (X := X) (V := V) (S := S) (M := M) (G := G) m D)

/-- The subset of the actual hypersurface parametrized by the patch. -/
def domain : Set S := A.u.source ∩ A.u ⁻¹' A.W

theorem open_domain : IsOpen A.domain := A.u.isOpen_inter_preimage A.adapted.spatial

/-- The spatial chart extended by the time coordinate. -/
def q : OpenPartialHomeomorph (ℝ × S) (ℝ × X) := (OpenPartialHomeomorph.refl ℝ).prod A.u

/-- The local normal geodesic map with actual spatial parameter. -/
def φ : OpenPartialHomeomorph (ℝ × S) M := A.q.trans A.e.symm

theorem φ_source : A.φ.source = Ioo (-A.δ) A.δ ×ˢ A.domain := by
  ext z
  change z ∈ A.q.source ∧ A.q z ∈ A.e.target ↔ _
  rw [A.target]
  change (True ∧ z.2 ∈ A.u.source) ∧ (z.1 ∈ Ioo (-A.δ) A.δ ∧ A.u z.2 ∈ A.W) ↔
    z.1 ∈ Ioo (-A.δ) A.δ ∧ (z.2 ∈ A.u.source ∧ A.u z.2 ∈ A.W)
  tauto

theorem slice_mem (s : S) (hs : s ∈ A.domain) : (0,s) ∈ A.φ.source :=
  A.φ_source ▸ ⟨⟨neg_lt_zero.mpr A.pos,A.pos⟩,hs⟩

theorem slice (s : S) (hs : s ∈ A.domain) : A.φ (0,s) = m.map s := by
  change A.e.symm (0,A.u s) = m.map s
  rw [(A.adapted.slice (A.u s) hs.2).2.2.1,A.u.left_inv hs.1]

theorem q_smooth (z : ℝ × S) (hz : z ∈ A.q.source) :
    ContMDiffAt Iₛₜ Iₚ ∞ A.q z := by
  apply (contMDiffAt_prod_module_iff _).2
  exact ⟨contMDiffAt_fst,
    (contMDiffAt_of_mem_maximalAtlas A.u_atlas hz.2).comp z contMDiffAt_snd⟩

theorem q_inverse_smooth (z : ℝ × X) (hz : z ∈ A.q.target) :
    ContMDiffAt Iₚ Iₛₜ ∞ A.q.symm z := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact contMDiffAt_fst.prodMk
    ((contMDiffAt_symm_of_mem_maximalAtlas A.u_atlas hz.2).comp z contMDiffAt_snd)

theorem smooth (z : ℝ × S) (hz : z ∈ A.φ.source) :
    ContMDiffAt Iₛₜ Iₘ ∞ A.φ z :=
  ((A.adapted.inverse _ hz.2).contMDiffAt (A.e.open_target.mem_nhds hz.2)).comp z
    (A.q_smooth z hz.1)

theorem inverse_smooth (p : M) (hp : p ∈ A.φ.target) :
    ContMDiffAt Iₘ Iₛₜ ∞ A.φ.symm p :=
  (A.q_inverse_smooth _ hp.2).comp p
    ((A.adapted.smooth _ hp.1).contMDiffAt (A.e.open_source.mem_nhds hp.1))

theorem q_deriv (z : ℝ × S) (hz : z ∈ A.q.source) (v : ℝ × X) :
    mfderiv Iₛₜ Iₚ A.q z v = (v.1,mfderiv Iₛ Iₛ A.u z.2 v.2) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  change mfderiv Iₛₜ (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,X)) (Prod.map (id : ℝ → ℝ) (A.u : S → X)) z v = _
  rw [mfderiv_prodMap (mdifferentiableAt_id (I := Iₜ))
    ((contMDiffAt_of_mem_maximalAtlas A.u_atlas hz.2).mdifferentiableAt (by simp))]
  rw [mfderiv_id]
  rfl

theorem chart_invertible :
    A.u.MDifferentiable Iₛ Iₛ :=
  ⟨fun _ h => (contMDiffAt_of_mem_maximalAtlas A.u_atlas h).mdifferentiableAt (by simp)
      |>.mdifferentiableWithinAt,
    fun _ h => (contMDiffAt_symm_of_mem_maximalAtlas A.u_atlas h).mdifferentiableAt (by simp)
      |>.mdifferentiableWithinAt⟩

theorem φ_deriv (z : ℝ × S) (hz : z ∈ A.φ.source) (v : ℝ × X) :
    mfderiv Iₛₜ Iₘ A.φ z v =
      mfderiv Iₚ Iₘ A.e.symm (A.q z) (v.1,mfderiv Iₛ Iₛ A.u z.2 v.2) := by
  change mfderiv Iₛₜ Iₘ ((A.e.symm : ℝ × X → M) ∘ (A.q : ℝ × S → ℝ × X)) z v = _
  have chain := mfderiv_comp_apply (g := (A.e.symm : ℝ × X → M))
    (f := (A.q : ℝ × S → ℝ × X)) z
    (((A.adapted.inverse _ hz.2).contMDiffAt (A.e.open_target.mem_nhds hz.2)).mdifferentiableAt (by simp))
    ((A.q_smooth z hz.1).mdifferentiableAt (by simp)) (v : TangentSpace Iₛₜ z)
  exact chain.trans (congrArg (mfderiv Iₚ Iₘ A.e.symm (A.q z)) (A.q_deriv z hz.1 v))

theorem initial_jet (s : S) (hs : s ∈ A.domain) (v : ℝ × X) :
    mfderiv Iₛₜ Iₘ A.φ (0,s) v =
      mfderiv Iₛ Iₘ m.map s v.2 + v.1 • m.normal s := by
  rw [A.φ_deriv _ (A.slice_mem s hs)]
  change mfderiv Iₚ Iₘ A.e.symm (0,A.u s) (v.1,mfderiv Iₛ Iₛ A.u s v.2) = _
  rw [(A.adapted.slice _ hs.2).2.2.2,A.u.left_inv hs.1]
  have inv : mfderiv Iₛ Iₛ A.u.symm (A.u s) (mfderiv Iₛ Iₛ A.u s v.2) = v.2 :=
    (A.chart_invertible.mfderiv hs.1).left_inv v.2
  exact congrArg (fun w : X => mfderiv Iₛ Iₘ m.map s w + v.1 • m.normal s) inv

theorem geodesic (s : S) (hs : s ∈ A.domain) :
    IsGeodesicOn (E := V) (M := M) D (fun t => A.φ (t,s)) (Ioo (-A.δ) A.δ) :=
  A.geodesics (A.u s) hs.2

theorem initial_velocity (s : S) (hs : s ∈ A.domain) :
    curveVelocity (I := Iₘ) (fun t => A.φ (t,s)) 0 = m.normal s := by
  change mfderiv Iₜ Iₘ (fun t => A.e.symm (t,A.u s)) 0 (1:ℝ) = _
  let y := A.u s
  let f : ℝ → ℝ × X := fun t => (t,y)
  have fs : ContMDiffAt Iₜ Iₚ ∞ f 0 :=
    (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have fy : (0,y) ∈ A.e.target := (A.adapted.slice _ hs.2).2.1
  change mfderiv Iₜ Iₘ ((A.e.symm : ℝ × X → M) ∘ f) 0 (1:ℝ) = _
  rw [mfderiv_comp_apply 0
    (((A.adapted.inverse _ fy).contMDiffAt (A.e.open_target.mem_nhds fy)).mdifferentiableAt (by simp))
    (fs.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  have hder : fderiv ℝ f 0 1 = (1,0) := by
    have h := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) y)
    have hh : HasDerivAt f (1,0) 0 := h
    rw [hh.hasFDerivAt.fderiv]; simp
  change mfderiv Iₚ Iₘ A.e.symm (0,y) (fderiv ℝ f 0 1) = _
  rw [hder]
  exact (A.adapted.normal_axis hs.2).1.trans (congrArg m.normal (A.u.left_inv hs.1))

theorem metric (z : ℝ × S) (hz : z ∈ A.φ.source) (v w : ℝ × X) :
    G.form (A.φ z) (mfderiv Iₛₜ Iₘ A.φ z v) (mfderiv Iₛₜ Iₘ A.φ z w) =
      -(v.1*w.1) + G.form (A.φ z) (mfderiv Iₛₜ Iₘ A.φ z (0,v.2))
        (mfderiv Iₛₜ Iₘ A.φ z (0,w.2)) := by
  rw [A.φ_deriv z hz,A.φ_deriv z hz,A.φ_deriv z hz,A.φ_deriv z hz]
  exact (A.gaussian.2 _ hz.2).1 _ _

theorem positive (z : ℝ × S) (hz : z ∈ A.φ.source) (v : X) (hv : v ≠ 0) :
    0 < G.form (A.φ z) (mfderiv Iₛₜ Iₘ A.φ z (0,v)) (mfderiv Iₛₜ Iₘ A.φ z (0,v)) := by
  rw [A.φ_deriv z hz]
  exact (A.gaussian.2 _ hz.2).2.2 _ (fun h =>
    hv ((A.chart_invertible.mfderiv hz.1.2).injective (h.trans (map_zero _).symm)))

end GaussianPatch

/-- Select actual local Gaussian patches for one compatible torsion-free
connection on the ambient manifold. -/
theorem exists_gaussianPatch [CompleteSpace X] [FiniteDimensional ℝ X]
    [CompleteSpace V] [FiniteDimensional ℝ V] (m : SpacelikeMarking G X S)
    (dim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (D : Conn) (hmet : G.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
    (s : S) : ∃ A : GaussianPatch m D, s ∈ A.domain := by
  let u := chartAt X s
  have hu : u ∈ IsManifold.maximalAtlas Iₛ ∞ S := IsManifold.chart_mem_maximalAtlas _
  have su : s ∈ u.source := mem_chart_source X _
  obtain ⟨e,δ,W,hδ,qp,et,H,hgeo,hG⟩ :=
    m.gaussianCoordinatesOn_of_compatible_torsionFree dim u hu su D hmet htor
  exact ⟨⟨u,hu,e,δ,W,hδ,et,H,hgeo,hG⟩,⟨su,qp⟩⟩

end SpacelikeMarking
end TruthMines.Core.Geometry.Lorentzian
