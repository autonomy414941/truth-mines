module

public import TruthMines.VacuumTrappedSurfaces.IsometryGermRigidity

/-!
# Metric and Levi-Civita frames in charts transported by a local isometry

The arbitrary target chart is pulled back by an actual smooth local
isometry of Lorentzian four-manifolds. This proves the connection-frame
naturality needed to transport the *signed* second form of a hypersurface;
equality of its first fundamental form alone would not suffice.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology ContDiff Manifold
open TruthMines.BlackHoleUniqueness TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness.ManifoldConnection
namespace TruthMines.VacuumTrappedSurfaces.IsometryGerm
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]
  {G : LorentzianMetric I₄ M} {H : LorentzianMetric I₄ N} {F : OpenPartialHomeomorph M N}

theorem isometric_chart_maximal (iso : G.IsLocalIsometry H F)
    (d : OpenPartialHomeomorph N Vec4) (hd : d ∈ IsManifold.maximalAtlas I₄ ∞ N) :
    F.trans d ∈ IsManifold.maximalAtlas I₄ ∞ M := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro q hq
    exact ((contMDiffAt_of_mem_maximalAtlas hd hq.2).comp q
      (iso.1.contMDiffAt (F.open_source.mem_nhds hq.1))).contMDiffWithinAt
  · intro z hz
    exact ((iso.2.1.contMDiffAt (F.open_target.mem_nhds hz.2)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas hd hz.1)).contMDiffWithinAt

theorem isometric_chart_field (iso : G.IsLocalIsometry H F)
    (d : OpenPartialHomeomorph N Vec4) (hd : d ∈ IsManifold.maximalAtlas I₄ ∞ N)
    {x : M} (hx : x ∈ (F.trans d).source) (w : Vec4) :
    mfderiv I₄ I₄ (F : M → N) x (AtlasChart.field (F.trans d) w x) = AtlasChart.field d w (F x) := by
  let a := F.trans d
  have fd := (iso.1.contMDiffAt (F.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp)
  have dd := (contMDiffAt_of_mem_maximalAtlas hd hx.2).mdifferentiableAt (by simp)
  apply (AtlasConnection.mvfderiv_chart_isInvertible d hd (show F x ∈ d.source from hx.2)).injective
  rw [←mvfderiv_comp_apply (g := (d : N → Vec4)) (f := (F : M → N)) x dd fd]
  exact (AtlasChart.push_field a (isometric_chart_maximal iso d hd) w hx).trans (AtlasChart.push_field d hd w hx.2).symm

theorem isometric_chart_components (iso : G.IsLocalIsometry H F)
    (d : OpenPartialHomeomorph N Vec4) (hd : d ∈ IsManifold.maximalAtlas I₄ ∞ N) :
    EqOn (metricInChart4 G.toPseudoRiemannianMetric (F.trans d))
      (metricInChart4 H.toPseudoRiemannianMetric d) (F.trans d).target := by
  let a := F.trans d
  intro z hz
  let x := a.symm z
  have hx : x ∈ a.source := a.map_target hz
  have p : F x = d.symm z := F.right_inv hz.2
  ext i j
  have eq := iso.2.2 x hx.1 (AtlasChart.field a (basisVec4 i) x) (AtlasChart.field a (basisVec4 j) x)
  rw [isometric_chart_field iso d hd hx,isometric_chart_field iso d hd hx] at eq
  change G.form x (AtlasChart.field a (basisVec4 i) x) (AtlasChart.field a (basisVec4 j) x) = _
  rw [←eq,p]
  rfl

/-- Transport of the actual covariant derivative of a coordinate field,
with no assumed equality of connections. -/
theorem isometric_chart_covariant (iso : G.IsLocalIsometry H F)
    (d : OpenPartialHomeomorph N Vec4) (hd : d ∈ IsManifold.maximalAtlas I₄ ∞ N)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (D' : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : N → Type _))
    (cg : G.toPseudoRiemannianMetric.Compatible D) (tg : D.torsion = 0)
    (ch : H.toPseudoRiemannianMetric.Compatible D') (th : D'.torsion = 0)
    {x : M} (hx : x ∈ (F.trans d).source) (i j : Fin 4) :
    let a := F.trans d
    mfderiv I₄ I₄ (F : M → N) x
      (D (AtlasChart.field a (basisVec4 j)) x (AtlasChart.field a (basisVec4 i) x)) =
      D' (AtlasChart.field d (basisVec4 j)) (F x) (AtlasChart.field d (basisVec4 i) (F x)) := by
  let a := F.trans d
  let v := D (AtlasChart.field a (basisVec4 j)) x (AtlasChart.field a (basisVec4 i) x)
  have ha := isometric_chart_maximal iso d hd
  have fd := (iso.1.contMDiffAt (F.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp)
  have dd := (contMDiffAt_of_mem_maximalAtlas hd hx.2).mdifferentiableAt (by simp)
  apply (AtlasConnection.mvfderiv_chart_isInvertible d hd (show F x ∈ d.source from hx.2)).injective
  rw [←mvfderiv_comp_apply (g := (d : N → Vec4)) (f := (F : M → N)) x dd fd]
  apply WithLp.ofLp_injective
  funext l
  change connectionComponent4 D a x l i j = connectionComponent4 D' d (F x) l i j
  rw [connectionComponent4_eq_christoffel4 _ _ cg tg a ha hx,
      connectionComponent4_eq_christoffel4 _ _ ch th d hd (show F x ∈ d.source from hx.2)]
  exact christoffel4_congr_open a.open_target (isometric_chart_components iso d hd)
    (a.map_source hx) l i j

end TruthMines.VacuumTrappedSurfaces.IsometryGerm
