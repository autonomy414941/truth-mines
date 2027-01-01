module

public import TruthMines.Results.VacuumTrappedSurfaces.InitialDataChart
public import TruthMines.Results.VacuumTrappedSurfaces.LocalVacuumDevelopment
public import TruthMines.Core.Geometry.Lorentzian.GaussianNormal.Intrinsic

/-! # Genuine Gaussian normal gauges for local vacuum developments

The already-proved harmonic-coordinate solution determines an actual
spacelike marked embedding. The existing native geodesic-coordinate
theorem can be applied to that embedding, rather than assuming Gaussian
coordinates or solving another Einstein equation.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Finset Bundle Topology Matrix
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization
open TruthMines.VacuumTrappedSurfaces.GaussianData
namespace TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "Iₚ" => 𝓘(ℝ,ℝ × Vec3)
local notation "β" => InitialDataChart.basis3

/-- The part of the coordinate initial domain genuinely inside the
local spacetime's open set. -/
def initialDomain (Ω : Set Vec3) (oΩ : IsOpen Ω) (U : TopologicalSpace.Opens Vec4) :
    TopologicalSpace.Opens Vec3 :=
  ⟨Ω ∩ initialSlice ⁻¹' U,oΩ.inter (U.isOpen.preimage initialSlice_smooth.continuous)⟩

/-- Inclusion of the actual initial slice into the open spacetime. -/
def initialMap (Ω : Set Vec3) (oΩ : IsOpen Ω) (U : TopologicalSpace.Opens Vec4)
    (q : initialDomain Ω oΩ U) : U := ⟨initialSlice q.1,q.2.2⟩

private theorem slice_split (y : Vec3) : initialSlice y = splitChart.symm (0,y) :=
  splitChart.injective ((split_initial y).trans (splitChart.apply_symm_apply (0,y)).symm)

private theorem initialMap_embedding (Ω : Set Vec3) (oΩ : IsOpen Ω) (U : TopologicalSpace.Opens Vec4) :
    IsEmbedding (initialMap Ω oΩ U) := by
  have h : IsEmbedding initialSlice := by
    have eq : initialSlice = splitChart.symm ∘ Prod.mk (0:ℝ) := funext slice_split
    rw [eq]
    exact splitChart.symm.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkRight (0:ℝ))
  apply (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : U → Vec4))).mp
  exact h.comp IsEmbedding.subtypeVal

/-- The actual coordinate slice inclusion is a smooth embedding with
normal complement the one-dimensional time factor. -/
theorem initialMap_smoothEmbedding (Ω : Set Vec3) (oΩ : IsOpen Ω) (U : TopologicalSpace.Opens Vec4) :
    Manifold.IsSmoothEmbedding I₃ I₄ ∞ (initialMap Ω oΩ U) := by
  let f := initialMap Ω oΩ U
  have he := initialMap_embedding Ω oΩ U
  have hi : Manifold.IsImmersionOfComplement ℝ I₃ I₄ ∞ f := by
    intro q
    let L := (ContinuousLinearEquiv.prodComm ℝ Vec3 ℝ).trans splitChart.symm
    apply Manifold.IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
      he.continuous.continuousAt L
    intro y hy
    have e := (extChartAt I₃ q).right_inv hy
    change ((extChartAt I₃ q).symm y : Vec3) = y at e
    change initialSlice ((extChartAt I₃ q).symm y : Vec3) = splitChart.symm (0,y)
    rw [e]
    exact slice_split y
  exact ⟨hi.isImmersion,he⟩

/-- The derivative of the marked hypersurface is the actual spatial
linear slice. -/
theorem initialMap_derivative (Ω : Set Vec3) (oΩ : IsOpen Ω) (U : TopologicalSpace.Opens Vec4)
    (q : initialDomain Ω oΩ U) (v : Vec3) :
    mfderiv I₃ I₄ (initialMap Ω oΩ U) q v = splitChart.symm (0,v) := by
  let D := initialDomain Ω oΩ U
  let f := initialMap Ω oΩ U
  let L : Vec3 →L[ℝ] Vec4 := splitChart.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Vec3)
  have eq : initialSlice = (L : Vec3 → Vec4) := funext slice_split
  have hU : ContMDiff I₄ I₄ ∞ (Subtype.val : U → Vec4) := contMDiff_subtype_val
  have hD : ContMDiff I₃ I₃ ∞ (Subtype.val : D → Vec3) := contMDiff_subtype_val
  have hf := (initialMap_smoothEmbedding Ω oΩ U).contMDiff
  have chain := mfderiv_comp_apply (g := (Subtype.val : U → Vec4)) (f := f) q
    (hU.contMDiffAt.mdifferentiableAt (by simp)) (hf.contMDiffAt.mdifferentiableAt (by simp)) v
  have Uid : mfderiv I₄ I₄ (Subtype.val : U → Vec4) (f q) = ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := f q)
  have Did : mfderiv I₃ I₃ (Subtype.val : D → Vec3) q = ContinuousLinearMap.id ℝ Vec3 :=
    mfderiv_extChartAt_self (I := I₃) (x := q)
  rw [Uid] at chain
  change mfderiv I₃ I₄ (initialSlice ∘ (Subtype.val : D → Vec3)) q v = mfderiv I₃ I₄ f q v at chain
  rw [eq,mfderiv_comp_apply q L.differentiableAt.mdifferentiableAt
    (hD.contMDiffAt.mdifferentiableAt (by simp)),Did] at chain
  change mfderiv I₃ I₄ (L : Vec3 → Vec4) (q : Vec3) v = mfderiv I₃ I₄ f q v at chain
  rw [mfderiv_eq_fderiv,L.fderiv] at chain
  exact chain.symm

theorem spatial_expansion (v : Vec3) :
    splitChart.symm (0,v) = ∑ i : Fin 3, v i • basisVec4 i.succ := by
  let L : Vec3 →L[ℝ] Vec4 := splitChart.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Vec3)
  have h (i : Fin 3) : L (β i) = basisVec4 i.succ := by
    apply splitChart.injective
    change splitChart (splitChart.symm (0,β i)) = _
    rw [splitChart.apply_symm_apply,basisVec4,split_spatial_axis]
    exact congrArg (Prod.mk (0:ℝ)) (EuclideanSpace.basisFun_apply (Fin 3) ℝ i)
  have rep (i : Fin 3) : InitialDataChart.basis3.repr v i = v i := by
    rw [OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]
  change L v = _
  calc
    L v = L (∑ i, (InitialDataChart.basis3.repr v i) • β i) := congrArg L (InitialDataChart.basis3.sum_repr v).symm
    _ = _ := by simp only [map_sum,map_smul,h,rep]

/-- A normalized local vacuum initial slice is a genuine spacelike
marking, with the coordinate time vector as its actual unit normal. -/
def coordinateMarking (Ω : Set Vec3) (oΩ : IsOpen Ω) (U : TopologicalSpace.Opens Vec4)
    (G : LorentzianMetric I₄ U) (g k : Sym2Field3)
    (pos : ∀ y∈Ω, (g y).PosDef)
    (ini : ∀ y∈Ω, ∀ hy : initialSlice y∈U, HasInitialFormsAt G ⟨initialSlice y,hy⟩ (g y) (k y)) :
    SpacelikeMarking G Vec3 (initialDomain Ω oΩ U) := by
  let f := initialMap Ω oΩ U
  have hf := (initialMap_smoothEmbedding Ω oΩ U).contMDiff
  have metric_pair (q : initialDomain Ω oΩ U) :
      G.form (f q) (basisVec4 0) (basisVec4 0) = -1 ∧
      (∀ i : Fin 3, G.form (f q) (basisVec4 0) (basisVec4 i.succ) = 0) ∧
      ∀ i j : Fin 3, G.form (f q) (basisVec4 i.succ) (basisVec4 j.succ) = g q.1 i j := by
    have h := ini q.1 q.2.1 q.2.2
    change G.form ⟨initialSlice q.1,q.2.2⟩ (basisVec4 0) (basisVec4 0) = -1 ∧
      (∀ i : Fin 3, G.form ⟨initialSlice q.1,q.2.2⟩ (basisVec4 0) (basisVec4 i.succ) = 0) ∧
      ∀ i j : Fin 3, G.form ⟨initialSlice q.1,q.2.2⟩ (basisVec4 i.succ) (basisVec4 j.succ) = g q.1 i j
    simpa only [HasInitialFormsAt,open_frame] using And.intro h.1 (And.intro h.2.1 h.2.2.1)
  refine
    { map := f
      embedded := initialMap_smoothEmbedding Ω oΩ U
      normal := fun _ => basisVec4 0
      smoothNormal := ?_
      unit := fun q => (metric_pair q).1
      orth := ?_
      spacelike := ?_ }
  · intro q
    let a := chartAt Vec4 (f q)
    have ha : a ∈ IsManifold.maximalAtlas I₄ ∞ U := IsManifold.chart_mem_maximalAtlas _
    have hv := (AtlasChart.field_smooth a ha (basisVec4 0) (mem_chart_source Vec4 (f q))).comp q hf.contMDiffAt
    simpa only [a,open_frame,Function.comp_def] using hv
  · intro q v
    rw [initialMap_derivative,spatial_expansion]
    simp only [map_sum,map_smul,smul_eq_mul,(metric_pair q).2.1,mul_zero,Finset.sum_const_zero]
  · intro q v₀ hv
    let v : Vec3 := v₀
    change v ≠ 0 at hv
    change 0 < G.form (f q) (mfderiv I₃ I₄ f q v) (mfderiv I₃ I₄ f q v)
    rw [initialMap_derivative,spatial_expansion]
    have nv : v.ofLp ≠ 0 := by
      intro h
      apply hv
      exact (WithLp.equiv 2 (Fin 3 → ℝ)).injective h
    have eq : G.form (f q) (∑ i : Fin 3, v i • basisVec4 i.succ)
        (∑ j : Fin 3, v j • basisVec4 j.succ) = star v.ofLp ⬝ᵥ (g q.1 *ᵥ v.ofLp) := by
      simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,(metric_pair q).2.2,
        Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [eq]
    exact (pos q.1 q.2.1).dotProduct_mulVec_pos nv

end TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
