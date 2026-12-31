module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.BundleSplitting
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Invariance of the native bundle Chern character under smooth isomorphisms

An actual smooth fiberwise complex-linear isomorphism between Mathlib bundles
produces smooth rectangular inverse maps in their finite trivial
presentations. The resulting equality is in the existing de Rham quotient.
-/

@[expose] public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace TruthMines.Core.AlgebraicGeometry.Hodge

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {κ η : Type*} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
  {V W : M → Type*}
  [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℝ (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E)]
  [TopologicalSpace (TotalSpace (η → ℂ) W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommMonoid (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
  [FiberBundle (η → ℂ) W] [VectorBundle ℝ (η → ℂ) W] [VectorBundle ℂ (η → ℂ) W]
  [ContMDiffVectorBundle ∞ (η → ℂ) W 𝓘(ℝ,E)]

local notation "I₀" => 𝓘(ℝ,E)
local notation "Iᵥ" => (ModelWithCorners.prod I₀ 𝓘(ℝ,κ → ℂ))
local notation "I𝓌" => (ModelWithCorners.prod I₀ 𝓘(ℝ,η → ℂ))

/-- The ordinary total-space map of a fiberwise complex-linear bundle map. -/
def complexBundleMapTotal (φ : ∀ x, V x →ₗ[ℂ] W x) :
    TotalSpace (κ → ℂ) V → TotalSpace (η → ℂ) W :=
  fun p => ⟨p.proj,φ p.proj p.snd⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [DecidableEq η] in
private theorem contMDiffAt_bundleMapEntry (φ : ∀ x, V x →ₗ[ℂ] W x)
    (hφ : ContMDiff Iᵥ I𝓌 ∞ (complexBundleMapTotal (κ := κ) (η := η) φ))
    (e : Trivialization (κ → ℂ) (π (κ → ℂ) V)) [MemTrivializationAtlas e]
    (f : Trivialization (η → ℂ) (π (η → ℂ) W)) [MemTrivializationAtlas f]
    {x : M} (he : x ∈ e.baseSet) (hf : x ∈ f.baseSet) (a : η) (b : κ) :
    ContMDiffAt I₀ 𝓘(ℝ,ℂ) ∞ (fun y =>
      (f.continuousLinearMapAt ℂ y (φ y (e.symmL ℂ y (Pi.single b 1)))) a) x := by
  let v : κ → ℂ := Pi.single b 1
  let s (y : M) := e.toOpenPartialHomeomorph.symm (y,v)
  let t (y : M) := complexBundleMapTotal (κ := κ) (η := η) φ (s y)
  have hsFrame (y : M) (hy : y ∈ e.baseSet) :
      s y = TotalSpace.mk' (κ → ℂ) y (e.symmL ℂ y v) := by
    rw [e.symmL_apply hy]
    exact (e.mk_symm hy _).symm
  have hTarget : (x,v) ∈ e.target := by
    rw [e.target_eq]
    exact ⟨he,mem_univ _⟩
  have heSmooth := (e.contMDiffOn_symm (IB := I₀) (n := ∞)).contMDiffAt (e.open_target.mem_nhds hTarget)
  have hconst : ContMDiffAt I₀ 𝓘(ℝ,κ → ℂ) ∞
      (fun _ : M => v) x := contMDiffAt_const
  have hPair : ContMDiffAt I₀ Iᵥ ∞ (fun y : M => (y,v)) x :=
    contMDiffAt_id.prodMk hconst
  have hs : ContMDiffAt I₀ Iᵥ ∞ s x := heSmooth.comp x hPair
  have ht : ContMDiffAt I₀ I𝓌 ∞ t x := hφ.contMDiffAt.comp x hs
  have htSource : t x ∈ f.source := by
    apply f.mem_source.mpr
    change (s x).proj ∈ f.baseSet
    rw [hsFrame x he]
    exact hf
  have hF := (f.contMDiffOn (IB := I₀) (n := ∞)).contMDiffAt (f.open_source.mem_nhds htSource)
  have hrow : ContMDiffAt I₀ 𝓘(ℝ,η → ℂ) ∞ (fun y => (f (t y)).2) x :=
    contMDiff_snd.contMDiffAt.comp x (hF.comp x ht)
  have hentry := (ContinuousLinearMap.proj (R := ℝ) a).contMDiff.contMDiffAt.comp x hrow
  apply hentry.congr_of_eventuallyEq
  filter_upwards [(e.open_baseSet.inter f.open_baseSet).mem_nhds ⟨he,hf⟩] with y hy
  change (f.continuousLinearMapAt ℂ y (φ y (e.symmL ℂ y (Pi.single b 1)))) a =
    (f (t y)).2 a
  unfold t complexBundleMapTotal
  rw [hsFrame y hy.1]
  exact congrFun (f.continuousLinearMapAt_apply_of_mem ℂ hy.2 _) a

namespace WeightedBundleCharts

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  (c : WeightedBundleCharts (E := E) (κ := κ) V ι)
  (d : WeightedBundleCharts (E := E) (κ := η) W ι')

private def bundleMapAt (φ : ∀ x, V x →ₗ[ℂ] W x) (x : M) :
    Matrix (ι' × η) (ι × κ) ℂ :=
  LinearMap.toMatrix' ((d.inclusion x).comp ((φ x).comp (c.retraction x)))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [DecidableEq η]
  [Fintype ι'] [DecidableEq ι'] in
private theorem bundleMapAt_smooth (φ : ∀ x, V x →ₗ[ℂ] W x)
    (hφ : ContMDiff Iᵥ I𝓌 ∞ (complexBundleMapTotal (κ := κ) (η := η) φ))
    (i : ι' × η) (j : ι × κ) :
    ContMDiff I₀ 𝓘(ℝ,ℂ) ∞ (fun x => bundleMapAt c d φ x i j) := by
  let D (x : M) := ∑ k, c.weight k x ^ 2
  have hD : ContMDiff I₀ 𝓘(ℝ) ∞ D := (partition_square_sum c.weight).1
  have hD₀ (x : M) : D x ≠ 0 := ((partition_square_sum c.weight).2 x).ne'
  let g (x : M) := ((d.triv i.1).continuousLinearMapAt ℂ x
      (φ x ((c.triv j.1).symmL ℂ x (Pi.single j.2 1)))) i.2
  have hg (x : M) (hx : x ∈ tsupport (c.weight j.1)) (hy : x ∈ tsupport (d.weight i.1)) :
      ContMDiffAt I₀ 𝓘(ℝ,ℂ) ∞ g x :=
    contMDiffAt_bundleMapEntry φ hφ (c.triv j.1) (d.triv i.1)
      (c.subordinate j.1 hx) (d.subordinate i.1 hy) i.2 j.2
  have heq : (fun x => bundleMapAt c d φ x i j) = fun x => (d.weight i.1 x * c.weight j.1 x / D x) • g x := by
    funext x
    rcases i with ⟨i, a⟩
    rcases j with ⟨j, b⟩
    have he : bundleMapAt c d φ x (i, a) (j, b) =
        (d.weight i x : ℂ) * ((c.weight j x / D x : ℝ) : ℂ) * g x :=
      weightedBundleMap_entry c d x (φ x) (i,a) (j,b)
    rw [he]
    change (d.weight i x : ℂ) * ((c.weight j x / D x : ℝ) : ℂ) * g x =
      ((d.weight i x * c.weight j x / D x : ℝ) : ℂ) * g x
    rw [← Complex.ofReal_mul]
    congr 2
    rw [mul_div_assoc]
  rw [heq]
  exact contMDiff_weighted_transition c.weight d.weight i.1 j.1 D hD hD₀ g hg

private def bundleMapMatrix (φ : ∀ x, V x →ₗ[ℂ] W x)
    (hφ : ContMDiff Iᵥ I𝓌 ∞ (complexBundleMapTotal (κ := κ) (η := η) φ)) :
    Matrix (ι' × η) (ι × κ) (SmoothForm E M 0) :=
  Matrix.of fun i j => smoothZeroFormOfFunction (fun x => bundleMapAt c d φ x i j)
    (bundleMapAt_smooth c d φ hφ i j)

omit [FiniteDimensional ℝ E] [DecidableEq η] [Fintype ι'] [DecidableEq ι'] in
private theorem bundleMapMatrix_eval (φ : ∀ x, V x →ₗ[ℂ] W x)
    (hφ : ContMDiff Iᵥ I𝓌 ∞ (complexBundleMapTotal (κ := κ) (η := η) φ)) (x : M) :
    (bundleMapMatrix c d φ hφ).map (evalDegreeZero x) = bundleMapAt c d φ x := by
  ext1 i j
  simp only [Matrix.map_apply, bundleMapMatrix, Matrix.of_apply, evalDegreeZero_apply,
    smoothZeroFormOfFunction_apply]

omit [FiniteDimensional ℝ E] in
private theorem projector_eval_matrix (x : M) :
    c.projector.map (evalDegreeZero x) = LinearMap.toMatrix' ((c.inclusion x).comp (c.retraction x)) := by
  ext1 i j
  exact (evalDegreeZero_apply x (c.projector i j)).trans (c.projector_apply_eval x i j)

/-- The atlas-level Chern character depends only on the genuine smooth
complex bundle up to isomorphism, including different coordinate fibres. -/
theorem chernComponent_eq_of_smoothIso
    (φ : ∀ x, V x ≃ₗ[ℂ] W x)
    (hφ : ContMDiff Iᵥ I𝓌 ∞ (complexBundleMapTotal (κ := κ) (η := η) (fun x => (φ x).toLinearMap)))
    (hψ : ContMDiff I𝓌 Iᵥ ∞ (complexBundleMapTotal (κ := η) (η := κ) (fun x => (φ x).symm.toLinearMap)))
    (n : ℕ) : c.chernComponent n = d.chernComponent n := by
  let U := bundleMapMatrix c d (fun x => (φ x).toLinearMap) hφ
  let V' := bundleMapMatrix d c (fun x => (φ x).symm.toLinearMap) hψ
  rw [c.chernComponent_eq_projector, d.chernComponent_eq_projector]
  refine SmoothFormMatrix.projectorChernClass_of_isomorphic_images c.isProjector d.isProjector U V'
    ?_ ?_ ?_ ?_ ?_ ?_ n
  all_goals
    apply SmoothFormMatrix.matrix_eval_injective
    intro x
    simp only [SmoothFormMatrix.matrix_eval_wedge,U,V',bundleMapMatrix_eval,projector_eval_matrix,bundleMapAt]
    rw [← LinearMap.toMatrix'_comp]
    apply congrArg LinearMap.toMatrix'
    apply LinearMap.ext
    intro v
    have hV (z : V x) : c.retraction x (c.inclusion x z) = z :=
      DFunLike.congr_fun (c.retraction_inclusion x) z
    have hW (z : W x) : d.retraction x (d.inclusion x z) = z :=
      DFunLike.congr_fun (d.retraction_inclusion x) z
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,hV,hW,
      LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ E] in
private theorem fiberTrace_weighted_projector (x : M) :
    Matrix.trace (c.projector.map (evalDegreeZero x)) = (Fintype.card κ : ℂ) := by
  obtain ⟨i,hi⟩ := c.weight.exists_pos_of_mem (mem_univ x)
  have hx := c.subordinate i (subset_tsupport _ hi.ne')
  let e := ((c.triv i).continuousLinearEquivAt ℂ x hx).toLinearEquiv
  let A := (c.inclusion x).comp e.symm.toLinearMap
  let B := e.toLinearMap.comp (c.retraction x)
  have hAB : A.comp B = (c.inclusion x).comp (c.retraction x) := by
    apply LinearMap.ext
    intro v
    change c.inclusion x (e.symm (e (c.retraction x v))) = c.inclusion x (c.retraction x v)
    rw [e.symm_apply_apply]
  have hBA : B.comp A = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change e (c.retraction x (c.inclusion x (e.symm v))) = v
    have h := DFunLike.congr_fun (c.retraction_inclusion x) (e.symm v)
    change c.retraction x (c.inclusion x (e.symm v)) = e.symm v at h
    rw [h,e.apply_symm_apply]
  rw [projector_eval_matrix c x, ← hAB, LinearMap.toMatrix'_comp, Matrix.trace_mul_comm,
    ← LinearMap.toMatrix'_comp, hBA, LinearMap.toMatrix'_id, Matrix.trace_one]

/-- The degree-zero component of a native bundle presentation is its rank. -/
theorem chernComponent_zero_eq_rank :
    c.chernComponent 0 = deRhamClass (closedConstantZeroForm (E := E) (M := M) (Fintype.card κ)) := by
  rw [chernComponent_eq_projector,SmoothFormMatrix.projectorChernClass_eq]
  apply congrArg (deRhamClass (E := E) (M := M) (k := 0))
  apply Subtype.ext
  rw [SmoothFormMatrix.projectorChernClosedForm_zero,closedConstantZeroForm_val]
  apply SmoothForm.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = Fin.elim0 := by funext i; exact Fin.elim0 i
  rw [hv,constantZeroForm_apply,← evalDegreeZero_apply]
  simpa only [Matrix.trace,Matrix.diag,Matrix.map_apply,map_sum] using fiberTrace_weighted_projector c x


end WeightedBundleCharts

/-- The degreewise native de Rham Chern character is an invariant of the
actual smooth complex bundle, not of the model fibre or choice of atlas. -/
theorem bundleChernCharacterComponent_eq_of_smoothIso [T2Space M] [CompactSpace M]
    (φ : ∀ x, V x ≃ₗ[ℂ] W x)
    (hφ : ContMDiff Iᵥ I𝓌 ∞ (complexBundleMapTotal (κ := κ) (η := η) (fun x => (φ x).toLinearMap)))
    (hψ : ContMDiff I𝓌 Iᵥ ∞ (complexBundleMapTotal (κ := η) (η := κ) (fun x => (φ x).symm.toLinearMap)))
    (n : ℕ) :
    bundleChernCharacterComponent (E := E) (κ := κ) (V := V) n =
      bundleChernCharacterComponent (E := E) (κ := η) (V := W) n := by
  classical
  let c := (chosenWeightedBundleCharts (E := E) (κ := κ) (V := V)).2
  let d := (chosenWeightedBundleCharts (E := E) (κ := η) (V := W)).2
  rw [bundleChernCharacterComponent_eq c,bundleChernCharacterComponent_eq d]
  exact c.chernComponent_eq_of_smoothIso d φ hφ hψ n


/-- The degree-zero native Chern character is the constant complex
de Rham class of the bundle's rank. -/
theorem bundleChernCharacterComponent_zero_eq_rank [T2Space M] [CompactSpace M] :
    bundleChernCharacterComponent (E := E) (κ := κ) (V := V) 0 =
      deRhamClass (closedConstantZeroForm (E := E) (M := M) (Fintype.card κ)) := by
  classical
  let c := (chosenWeightedBundleCharts (E := E) (κ := κ) (V := V)).2
  rw [bundleChernCharacterComponent_eq c]
  exact c.chernComponent_zero_eq_rank

end
end TruthMines.Core.AlgebraicGeometry.Hodge
