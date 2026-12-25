module

public import TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Normal product coordinates on an embedded spacelike hypersurface

The product model may differ from the native model of the ambient manifold.
The inverse differential on the whole local initial slice is computed explicitly,
so that the signed normal covector and the chart time covector can be compared.
-/
@[expose] public section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
noncomputable section
set_option autoImplicit false
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Iₚ" => 𝓘(ℝ,ℝ × X)

/-- Product coordinates adapted to a genuine embedding with the complete inverse
Jacobian on the initial slice: its spatial part is the true derivative of the
marking, and its time direction is the chosen unit normal. -/
structure SpacelikeMarking.NormalCoordinatesOn (m : SpacelikeMarking G X S)
    (u : OpenPartialHomeomorph S X) (e : OpenPartialHomeomorph M (ℝ × X)) (D : Set X) : Prop where
  spatial : IsOpen D
  smooth : ContMDiffOn Iₘ Iₚ ∞ (e : M → ℝ × X) e.source
  inverse : ContMDiffOn Iₚ Iₘ ∞ (e.symm : ℝ × X → M) e.target
  slice : ∀ y ∈ D, y ∈ u.target ∧ (0,y) ∈ e.target ∧ e.symm (0,y) = m.map (u.symm y) ∧
    ∀ v : ℝ × X, mfderiv Iₚ Iₘ e.symm (0,y) v =
      mfderiv Iₛ Iₘ m.map (u.symm y) (mfderiv Iₛ Iₛ u.symm y v.2) + v.1 • m.normal (u.symm y)

omit [CompleteSpace X] [FiniteDimensional ℝ X] [CompleteSpace V] [FiniteDimensional ℝ V] in
/-- The two coordinate directions agree with the prescribed unit normal
in both directions. This specializes the full inverse Jacobian without
reconstructing the collar in each downstream coordinate model. -/
theorem SpacelikeMarking.NormalCoordinatesOn.normal_axis
    {m : SpacelikeMarking G X S} {u : OpenPartialHomeomorph S X}
    {e : OpenPartialHomeomorph M (ℝ × X)} {D : Set X} (h : m.NormalCoordinatesOn u e D)
    {y : X} (hy : y ∈ D) :
    mfderiv Iₚ Iₘ e.symm (0,y) ((1:ℝ), (0:X)) = m.normal (u.symm y) ∧
    mfderiv Iₘ Iₚ e (m.map (u.symm y)) (m.normal (u.symm y)) = ((1:ℝ), (0:X)) := by
  obtain ⟨_,ey,along,j⟩ := h.slice y hy
  let A : X →L[ℝ] V := (mfderiv Iₛ Iₘ m.map (u.symm y)).comp (mfderiv Iₛ Iₛ u.symm y)
  let n : V := m.normal (u.symm y)
  let B : (ℝ × X) →L[ℝ] V := mfderiv Iₚ Iₘ e.symm (0,y)
  have jet : B (1,0) = A 0 + (1:ℝ) • n := j (1,0)
  have back : B (1,0) = n := by simpa only [map_zero,zero_add,one_smul] using jet
  refine ⟨back,?_⟩
  have de : e.MDifferentiable Iₘ Iₚ :=
    ⟨h.smooth.mdifferentiableOn (by simp),h.inverse.mdifferentiableOn (by simp)⟩
  have inv := (de.symm.mfderiv ey).left_inv ((1:ℝ), (0:X))
  change mfderiv Iₘ Iₚ e (e.symm (0,y)) (B (1,0)) = (1,0) at inv
  rw [back] at inv
  exact (congrArg (fun q : M => mfderiv Iₘ Iₚ e q n) along).symm.trans inv

/-- Convert the true initial derivative of any smooth product chart, in
an ambient atlas member, to the intrinsic normal-coordinate interface.
This applies equally to affine collars and geodesic normal collars. -/
theorem SpacelikeMarking.normalCoordinatesOn_of_chartJet (m : SpacelikeMarking G X S)
    (u : OpenPartialHomeomorph S X) (c : OpenPartialHomeomorph M V)
    (k : OpenPartialHomeomorph (ℝ × X) V)
    (hu : u ∈ IsManifold.maximalAtlas Iₛ ∞ S) (hc : c ∈ IsManifold.maximalAtlas Iₘ ∞ M)
    {D : Set X} (oD : IsOpen D)
    (sk : ContDiffOn ℝ ∞ (k : ℝ × X → V) k.source)
    (si : ContDiffOn ℝ ∞ (k.symm : V → ℝ × X) k.target)
    (slice : ∀ y ∈ D, y ∈ u.target ∧ m.map (u.symm y) ∈ c.source ∧ (0,y) ∈ k.source ∧
      k (0,y) = m.parameter u c y ∧ fderiv ℝ k (0,y) =
        SpacelikeCollar.collarTangent (fderiv ℝ (m.parameter u c) y) (m.normalCoordinates u c y)) :
    m.NormalCoordinatesOn u (c.trans k.symm) D := by
  let e := c.trans k.symm
  refine ⟨oD,?_,?_,?_⟩
  · intro x hx
    have hx1 : x ∈ c.source := hx.1
    have hx2 : c x ∈ k.target := hx.2
    exact (((si.contDiffAt (k.open_target.mem_nhds hx2)).contMDiffAt).comp x
      (contMDiffAt_of_mem_maximalAtlas hc hx1)).contMDiffWithinAt
  · intro z hz
    have hz1 : z ∈ k.source := hz.1
    have hz2 : k z ∈ c.target := hz.2
    exact ((contMDiffAt_symm_of_mem_maximalAtlas hc hz2).comp z
      (sk.contDiffAt (k.open_source.mem_nhds hz1)).contMDiffAt).contMDiffWithinAt
  intro y hy
  obtain ⟨uy,mc,yk,ky',j⟩ := slice y hy
  have ky : k (0,y) = c (m.map (u.symm y)) := ky'
  have cy : k (0,y) ∈ c.target := ky ▸ c.map_source mc
  refine ⟨uy,⟨yk,cy⟩,?_,?_⟩
  · change c.symm (k (0,y)) = _
    rw [ky,c.left_inv mc]
  intro v
  let z := m.map (u.symm y)
  let d := mvfderiv Iₘ c z
  let b := mfderiv Iₛ Iₘ m.map (u.symm y) (mfderiv Iₛ Iₛ u.symm y v.2)
  let n := m.normal (u.symm y)
  have kk : mfderiv Iₚ Iₘ k (0,y) v = d b + v.1 • d n := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ k (0,y) v = d b + v.1 • d n
    rw [j]
    change fderiv ℝ (m.parameter u c) y v.2 + v.1 • m.normalCoordinates u c y = _
    rw [(m.coordinates_smooth u c hu hc uy mc).2.2]
    rfl
  have cc : c.MDifferentiable Iₘ Iₘ :=
    ⟨fun q hq => (contMDiffAt_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt,
      fun q hq => (contMDiffAt_symm_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt⟩
  have cancel (w : TangentSpace Iₘ z) : mfderiv Iₘ Iₘ c.symm (c z) (d w) = w :=
    (cc.mfderiv mc).left_inv w
  have chain := mfderiv_comp_apply (g := (c.symm : V → M)) (f := (k : ℝ × X → V)) (0,y)
    ((contMDiffAt_symm_of_mem_maximalAtlas hc cy).mdifferentiableAt (by simp))
    ((sk.contDiffAt (k.open_source.mem_nhds yk)).differentiableAt (by simp)).mdifferentiableAt v
  change mfderiv Iₚ Iₘ ((c.symm : V → M) ∘ (k : ℝ × X → V)) (0,y) v = b + v.1 • n
  let back : V →L[ℝ] V := mfderiv Iₘ Iₘ c.symm (c z)
  rw [chain,kk,ky]
  change back (d b + v.1 • d n) = _
  rw [map_add,map_smul]
  exact congrArg₂ (· + ·) (cancel b) (congrArg (v.1 • ·) (cancel n))

/-- Construct adapted coordinates from the genuine spacelike collar, without
assuming Gaussian coordinates, a temporal function or a prescribed light speed. -/
theorem SpacelikeMarking.exists_normalCoordinatesOn (m : SpacelikeMarking G X S)
    (dim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (u : OpenPartialHomeomorph S X) (hu : u ∈ IsManifold.maximalAtlas Iₛ ∞ S)
    {p : S} (hp : p ∈ u.source) :
    ∃ (e : OpenPartialHomeomorph M (ℝ × X)) (D : Set X), u p ∈ D ∧ m.NormalCoordinatesOn u e D := by
  let c := chartAt V (m.map p)
  have hc : c ∈ IsManifold.maximalAtlas Iₘ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have pc : m.map p ∈ c.source := mem_chart_source V (m.map p)
  obtain ⟨W,k,oW,py,bounds,_,k0,_,_,sk,si,j⟩ := m.local_collar dim u c hu hc hp pc
  let e := c.trans k.symm
  let D := W ∩ (fun y : X => ((0:ℝ),y)) ⁻¹' k.source
  refine ⟨e,D,⟨py,k0⟩,m.normalCoordinatesOn_of_chartJet u c k hu hc
    (oW.inter (k.open_source.preimage (continuous_const.prodMk continuous_id))) sk si ?_⟩
  intro y hy
  exact ⟨(bounds y hy.1).1,(bounds y hy.1).2,hy.2,(j y hy.1).1,(j y hy.1).2⟩

end
end TruthMines.Core.Geometry.Lorentzian
