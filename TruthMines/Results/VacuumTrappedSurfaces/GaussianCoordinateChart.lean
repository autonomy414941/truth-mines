module

public import TruthMines.Results.VacuumTrappedSurfaces.CoordinateGaussian
public import TruthMines.Results.VacuumTrappedSurfaces.MarkedVacuumGerm
public import TruthMines.Results.BlackHoleUniqueness.ChartPullback4

/-! # A native Gaussian collar as an actual four-dimensional coordinate change -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Finset Bundle Topology Matrix
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel
open TruthMines.VacuumTrappedSurfaces.GaussianData
open TruthMines.VacuumTrappedSurfaces.WaveCoordinates
namespace TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "Iₚ" => 𝓘(ℝ,ℝ × Vec3)
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

/-- The genuine four-dimensional coordinate map of a Gaussian collar,
expressed in the original open Euclidean spacetime. -/
def collarChart {U : TopologicalSpace.Opens Vec4} (q : U)
    (e : OpenPartialHomeomorph U (ℝ × Vec3)) : OpenPartialHomeomorph Vec4 Vec4 :=
  splitChart.toHomeomorph.toOpenPartialHomeomorph.trans (e.symm.trans (chartAt Vec4 q))

@[simp] theorem collarChart_source {U : TopologicalSpace.Opens Vec4} (q : U)
    (e : OpenPartialHomeomorph U (ℝ × Vec3)) :
    (collarChart q e).source = splitChart ⁻¹' e.target := by
  ext z
  change (z ∈ (Set.univ : Set Vec4) ∧ splitChart z ∈ e.target ∧
    e.symm (splitChart z) ∈ (chartAt Vec4 q).source) ↔ _
  simp only [mem_univ, true_and, Set.mem_preimage]
  exact ⟨And.left, fun h => ⟨h,by rw [TopologicalSpace.Opens.chartAt_eq,OpenPartialHomeomorph.subtypeRestr_source,chartAt_self_eq]; trivial⟩⟩

@[simp] theorem collarChart_apply {U : TopologicalSpace.Opens Vec4} (q : U)
    (e : OpenPartialHomeomorph U (ℝ × Vec3)) (z : Vec4) :
    collarChart q e z = (e.symm (splitChart z) : Vec4) := rfl

/-- Smoothness of the coordinate map follows from that of the native collar. -/
theorem collarChart_smooth {U : TopologicalSpace.Opens Vec4} (q : U)
    (e : OpenPartialHomeomorph U (ℝ × Vec3))
    (se : ContMDiffOn I₄ Iₚ ∞ (e : U → ℝ × Vec3) e.source)
    (si : ContMDiffOn Iₚ I₄ ∞ (e.symm : ℝ × Vec3 → U) e.target) :
    ContDiffOn ℝ ∞ (collarChart q e : Vec4 → Vec4) (collarChart q e).source ∧
    ContDiffOn ℝ ∞ ((collarChart q e).symm : Vec4 → Vec4) (collarChart q e).target := by
  let A := collarChart q e
  let a := chartAt Vec4 q
  have ha : a ∈ IsManifold.maximalAtlas I₄ ∞ U := IsManifold.chart_mem_maximalAtlas _
  have sub : ContMDiff I₄ I₄ ∞ (Subtype.val : U → Vec4) := contMDiff_subtype_val
  refine ⟨?_,?_⟩
  · intro z hz
    have he : splitChart z ∈ e.target := by simpa only [A,collarChart_source,Set.mem_preimage] using hz
    have lin : ContMDiffAt I₄ Iₚ ∞ (splitChart : Vec4 → ℝ × Vec3) z := splitChart.contDiff.contDiffAt.contMDiffAt
    have H := (sub.contMDiffAt (x := e.symm (splitChart z))).comp z
      ((si.contMDiffAt (e.open_target.mem_nhds he)).comp z lin)
    exact H.contDiffAt.contDiffWithinAt
  · intro z hz
    have haZ : z ∈ a.target := hz.1.1
    have hzE : a.symm z ∈ e.source := hz.1.2
    have lin : ContMDiffAt Iₚ I₄ ∞ (splitChart.symm : ℝ × Vec3 → Vec4) (e (a.symm z)) := splitChart.symm.contDiff.contDiffAt.contMDiffAt
    have H := lin.comp z
      ((se.contMDiffAt (e.open_source.mem_nhds hzE)).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas ha haZ))
    exact H.contDiffAt.contDiffWithinAt

/-- The differential is the actual native inverse-chart derivative followed
by the fixed linear splitting, with no assumed coordinate Jacobian. -/
theorem collarChart_derivative {U : TopologicalSpace.Opens Vec4} (q : U)
    (e : OpenPartialHomeomorph U (ℝ × Vec3))
    (si : ContMDiffOn Iₚ I₄ ∞ (e.symm : ℝ × Vec3 → U) e.target)
    {z : Vec4} (hz : z ∈ (collarChart q e).source) (v : Vec4) :
    fderiv ℝ (collarChart q e : Vec4 → Vec4) z v =
      mfderiv Iₚ I₄ e.symm (splitChart z) (splitChart v) := by
  have he : splitChart z ∈ e.target := by simpa only [collarChart_source,Set.mem_preimage] using hz
  have sub : ContMDiff I₄ I₄ ∞ (Subtype.val : U → Vec4) := contMDiff_subtype_val
  have hE := (si.contMDiffAt (e.open_target.mem_nhds he)).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt I₄ Iₚ (splitChart : Vec4 → ℝ × Vec3) z := splitChart.differentiableAt.mdifferentiableAt
  have h := mfderiv_comp_apply (g := (Subtype.val : U → Vec4))
    (f := (e.symm : ℝ × Vec3 → U) ∘ splitChart) z
    (sub.contMDiffAt.mdifferentiableAt (by simp)) (hE.comp z hL) v
  change mfderiv I₄ I₄ (collarChart q e : Vec4 → Vec4) z v =
    mfderiv I₄ I₄ (Subtype.val : U → Vec4) (e.symm (splitChart z))
      (mfderiv I₄ I₄ ((e.symm : ℝ × Vec3 → U) ∘ splitChart) z v) at h
  have Id : mfderiv I₄ I₄ (Subtype.val : U → Vec4) (e.symm (splitChart z)) = ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := e.symm (splitChart z))
  rw [Id,mfderiv_comp_apply z hE hL] at h
  change mfderiv I₄ I₄ (collarChart q e : Vec4 → Vec4) z v = mfderiv Iₚ I₄ e.symm (splitChart z)
    (mfderiv I₄ Iₚ (splitChart : Vec4 → ℝ × Vec3) z v) at h
  rw [mfderiv_eq_fderiv,mfderiv_eq_fderiv,splitChart.fderiv] at h
  exact h

/-- A normalized marking has identity first jet after passing to its
Gaussian collar in the same spatial coordinates. -/
theorem collarChart_initial_jet (Ω : Set Vec3) (oΩ : IsOpen Ω) (U : TopologicalSpace.Opens Vec4)
    (G : LorentzianMetric I₄ U) (g k : Sym2Field3)
    (pos : ∀ y∈Ω,(g y).PosDef)
    (ini : ∀ y∈Ω,∀ hy : initialSlice y∈U,HasInitialFormsAt G ⟨initialSlice y,hy⟩ (g y) (k y))
    (p : initialDomain Ω oΩ U) (e : OpenPartialHomeomorph U (ℝ × Vec3)) (W : Set Vec3)
    (H : (coordinateMarking Ω oΩ U G g k pos ini).NormalCoordinatesOn (chartAt Vec3 p) e W)
    {y : Vec3} (hy : y∈W) :
    y∈Ω ∧ initialSlice y∈(collarChart (initialMap Ω oΩ U p) e).source ∧
    collarChart (initialMap Ω oΩ U p) e (initialSlice y) = initialSlice y ∧
    jacobianMat4 (collarChart (initialMap Ω oΩ U p) e) (initialSlice y) = 1 := by
  let D := initialDomain Ω oΩ U
  let u := chartAt Vec3 p
  let q := initialMap Ω oΩ U p
  let A := collarChart q e
  obtain ⟨uy,ey,along,jet⟩ := H.slice y hy
  have yp : ((u.symm y : D) : Vec3) = y := u.right_inv uy
  have Dmem : y∈D := yp ▸ (u.symm y).property
  have src : initialSlice y∈A.source := by simpa only [A,collarChart_source,Set.mem_preimage,split_initial] using ey
  refine ⟨Dmem.1,src,?_,?_⟩
  · rw [collarChart_apply,split_initial,along]
    change initialSlice ((u.symm y : D) : Vec3) = initialSlice y
    rw [yp]
  have hu : u ∈ IsManifold.maximalAtlas I₃ ∞ D := IsManifold.chart_mem_maximalAtlas _
  have ujet (v : Vec3) : mfderiv I₃ I₃ u.symm y v = v := by
    have inv := inverse_chart_derivative u hu uy v
    change mfderiv I₃ I₃ (Subtype.val : D → Vec3) (u.symm y) (mfderiv I₃ I₃ u.symm y v) = v at inv
    have id : mfderiv I₃ I₃ (Subtype.val : D → Vec3) (u.symm y) = ContinuousLinearMap.id ℝ Vec3 :=
      mfderiv_extChartAt_self (I := I₃) (x := u.symm y)
    rw [id] at inv
    exact inv
  have deriva (v : Vec4) : fderiv ℝ (A : Vec4 → Vec4) (initialSlice y) v = v := by
    rw [collarChart_derivative q e H.inverse src,split_initial,jet]
    rw [ujet]
    simp only [coordinateMarking]
    rw [initialMap_derivative Ω oΩ U ((chartAt Vec3 p).symm y) (splitChart v).2]
    change splitChart.symm (0,(splitChart v).2) + (splitChart v).1 • basisVec4 0 = v
    apply splitChart.injective
    rw [map_add,map_smul,splitChart.apply_symm_apply,basisVec4,split_time_axis]
    ext <;> simp
  have sd := (collarChart_smooth q e H.smooth H.inverse).1
  ext i j
  rw [jacobianMat4_eq_fderiv_apply ((sd.contDiffAt (A.open_source.mem_nhds src)).differentiableAt (by simp)),deriva]
  simp [basisVec4_apply,Matrix.one_apply]

end TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
