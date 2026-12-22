module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TruthMines.Core.Geometry.Hodge.ChernWeil.ProjectorHomotopy
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Smooth finite projector presentations of complex vector bundles

Subordinate smooth partitions of unity for native Mathlib trivializations
give actual smooth idempotents and fiberwise split embeddings into finite
trivial powers. The underlying real smooth bundle structure controls the
complex transition entries. Rectangular maps between weighted presentations
identify their Chern-character components.
-/

namespace TruthMines.Core.Geometry.Hodge

open Bundle Set
open scoped ContDiff Manifold Topology
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A native manifold-smooth complex scalar function is a smooth zero-form. -/
public def smoothZeroFormOfFunction (f : M → ℂ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) :
    SmoothForm E M 0 := by
  let α : FormField E M 0 :=
    fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin 0) (f x)
  refine ⟨α, ?_⟩
  intro x
  have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E x).symm (chartAt E x).target :=
    contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := x)
  have hs : ContDiffOn ℝ ∞ (f ∘ (chartAt E x).symm) (chartAt E x).target :=
    contMDiffOn_iff_contDiffOn.mp ((hf.contMDiffOn (s := Set.univ)).comp hc (fun _ _ => Set.mem_univ _))
  let L : ℂ →L[ℝ] (E [⋀^Fin 0]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : chartForm α x = L ∘ (f ∘ (chartAt E x).symm) := by
    funext y
    exact ContinuousAlternatingMap.ext (fun _ => rfl)
  rw [hL]
  exact (L.contDiff.contDiffOn (s := Set.univ)).comp hs (fun _ _ => Set.mem_univ _)

omit [FiniteDimensional ℝ E] in
@[simp] public theorem smoothZeroFormOfFunction_apply (f : M → ℂ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (x : M) (v : Fin 0 → TangentSpace 𝓘(ℝ, E) x) :
    (smoothZeroFormOfFunction f hf).field x v = f x := by
  unfold smoothZeroFormOfFunction
  rfl

section FiniteCover

variable [T2Space M] [CompactSpace M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

omit [NormedSpace ℂ F] in
/-- A compact smooth base has a smooth partition subordinate to finitely
many of its actual Mathlib bundle charts. -/
theorem exists_finite_subordinate_trivializations :
    ∃ s : Finset M, ∃ ρ : SmoothPartitionOfUnity ↥s 𝓘(ℝ, E) M (univ : Set M),
      ρ.IsSubordinate (fun i => (trivializationAt F V i.val).baseSet) := by
  classical
  let U (i : M) := (trivializationAt F V i).baseSet
  have hopen (i : M) : IsOpen (U i) := (trivializationAt F V i).open_baseSet
  have hcov : (univ : Set M) ⊆ ⋃ i, U i := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt F V x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hopen hcov
  refine ⟨s, ?_⟩
  have hfin : (univ : Set M) ⊆ ⋃ i : ↥s, U i.val := by
    intro x hx
    obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx'⟩
  exact SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, E)) isClosed_univ
    (fun i : ↥s => U i.val) (fun i => hopen i.val) hfin

end FiniteCover
end
end TruthMines.Core.Geometry.Hodge

namespace TruthMines.Core.Geometry.Hodge

noncomputable section

variable {W W' : Type*} [AddCommMonoid W] [Module ℂ W] [AddCommMonoid W'] [Module ℂ W']
variable {ι κ ι' κ' : Type*} [Fintype ι]

/-- The square-weight normalizing denominator of a finite bundle cover. -/
public def squareWeightSum (w : ι → ℝ) : ℝ := ∑ i, w i ^ 2

/-- The squared-weight normalization is the finite sum of the squared weights. -/
public theorem squareWeightSum_eq_sum (w : ι → ℝ) : squareWeightSum w = ∑ i, w i ^ 2 := by
  unfold squareWeightSum
  rfl

theorem squareWeightSum_pos (w : ι → ℝ) (hw : ∃ i, w i ≠ 0) :
    0 < squareWeightSum w := by
  obtain ⟨i, hi⟩ := hw
  exact Finset.sum_pos' (fun j _ => sq_nonneg (w j))
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

omit [Fintype ι] in
/-- The inclusion into the finite trivial power, obtained by weighting each local chart. -/
def weightedInclusion (w : ι → ℝ) (chart : ι → W →ₗ[ℂ] (κ → ℂ)) :
    W →ₗ[ℂ] ((ι × κ) → ℂ) where
  toFun x i := (w i.1 : ℂ) * (chart i.1 x) i.2
  map_add' x y := by ext1 i; simp [mul_add]
  map_smul' c x := by ext1 i; simp [smul_eq_mul, mul_left_comm]

private def projectBlock (i : ι) : ((ι × κ) → ℂ) →ₗ[ℂ] (κ → ℂ) where
  toFun x j := x (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The retraction induced by the inverse charts and their normalized weights. -/
def weightedRetraction (w : ι → ℝ) (inv : ι → (κ → ℂ) →ₗ[ℂ] W) :
    ((ι × κ) → ℂ) →ₗ[ℂ] W :=
  ∑ i, ((w i / squareWeightSum w : ℝ) : ℂ) • (inv i).comp (projectBlock i)

@[simp] theorem weightedRetraction_apply (w : ι → ℝ)
    (inv : ι → (κ → ℂ) →ₗ[ℂ] W) (x : (ι × κ) → ℂ) :
    weightedRetraction w inv x =
      ∑ i, ((w i / squareWeightSum w : ℝ) : ℂ) • inv i (fun j => x (i, j)) := by
  simp [weightedRetraction, LinearMap.sum_apply, projectBlock]

/-- The weighted inverse charts split the inclusion wherever each chart
with nonzero weight is a genuine local inverse. -/
theorem weightedRetraction_comp_inclusion (w : ι → ℝ)
    (chart : ι → W →ₗ[ℂ] (κ → ℂ)) (inv : ι → (κ → ℂ) →ₗ[ℂ] W)
    (hw : ∃ i, w i ≠ 0) (hlocal : ∀ i, w i ≠ 0 → ∀ x, inv i (chart i x) = x) :
    (weightedRetraction w inv).comp (weightedInclusion w chart) = LinearMap.id := by
  ext x
  change weightedRetraction w inv (weightedInclusion w chart x) = x
  rw [weightedRetraction_apply]
  calc
    _ = ∑ i, (((w i ^ 2 / squareWeightSum w : ℝ) : ℂ) • x) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : w i = 0
      · simp [hi]
      · have hX : (fun j => weightedInclusion w chart x (i, j)) = (w i : ℂ) • chart i x := rfl
        rw [hX, map_smul, hlocal i hi, smul_smul]
        congr 1
        rw [← Complex.ofReal_mul]
        congr 1
        simp only [div_eq_mul_inv, pow_two]
        ring
    _ = ((∑ i, w i ^ 2 / squareWeightSum w : ℝ) : ℂ) • x := by
      rw [Complex.ofReal_sum, Finset.sum_smul]
    _ = x := by
      have h : (∑ i, w i ^ 2 / squareWeightSum w) = 1 := by
        calc
          _ = (∑ i, w i ^ 2) * (squareWeightSum w)⁻¹ := by
            simp only [div_eq_mul_inv, Finset.sum_mul]
          _ = 1 := mul_inv_cancel₀ (squareWeightSum_pos w hw).ne'
      rw [h, Complex.ofReal_one, one_smul]

section MatrixEntries

variable [DecidableEq ι] [DecidableEq κ] [Fintype κ] [Fintype ι'] [Fintype κ']
  [DecidableEq ι'] [DecidableEq κ']

omit [Fintype ι'] [Fintype κ'] [DecidableEq ι'] [DecidableEq κ'] in
/-- The entries of a weighted bundle map between two split presentations.
The middle map may be the identity or a genuine isomorphism of fibers. -/
theorem weightedCoordinateMap_entry
    (w : ι → ℝ) (w' : ι' → ℝ)
    (inv : ι → (κ → ℂ) →ₗ[ℂ] W) (chart' : ι' → W' →ₗ[ℂ] (κ' → ℂ))
    (φ : W →ₗ[ℂ] W') (i : ι') (a : κ') (j : ι) (b : κ) :
    LinearMap.toMatrix' ((weightedInclusion w' chart').comp
      (φ.comp (weightedRetraction w inv))) (i, a) (j, b) =
      (w' i : ℂ) * ((w j / squareWeightSum w : ℝ) : ℂ) *
        (chart' i (φ (inv j (Pi.single b 1)))) a := by
  rw [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearMap.comp_apply, weightedRetraction_apply]
  have hrow (k : ι) : (fun a : κ => (Pi.single (j, b) 1 : (ι × κ) → ℂ) (k, a)) =
      if k = j then Pi.single b 1 else 0 := by
    funext a
    by_cases h : k = j
    · subst k
      simp [Pi.single_apply]
    · simp [h]
  simp only [hrow]
  rw [Finset.sum_eq_single j]
  · simp [weightedInclusion, smul_eq_mul, mul_assoc]
    ring
  · intro k _ hk
    simp [hk]
  · simp

end MatrixEntries
end
end TruthMines.Core.Geometry.Hodge

namespace TruthMines.Core.Geometry.Hodge

open Bundle Set Filter
open scoped ContDiff Manifold Topology
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ, E) ∞ M]

section WeightSmoothness

variable {ι ι' : Type*}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The squared-weight denominator is smooth and strictly positive everywhere
for a finite smooth partition of unity. -/
public theorem partition_square_sum [Fintype ι]
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M (univ : Set M)) :
    (ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => ∑ i, ρ i x ^ 2)) ∧
    ∀ x, 0 < ∑ i, ρ i x ^ 2 := by
  constructor
  · exact contMDiff_finsetSum fun i _ => (ρ i).contMDiff.pow 2
  · intro x
    obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ x)
    exact Finset.sum_pos' (fun j _ => sq_nonneg (ρ j x))
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi.ne'⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Weighting a transition entry extends it smoothly across the complement
of the two charts; only its actual smoothness on the intersection of the
supports is needed. -/
theorem contMDiff_weighted_transition
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M (univ : Set M))
    (σ : SmoothPartitionOfUnity ι' 𝓘(ℝ, E) M (univ : Set M))
    (i : ι') (j : ι) (D : M → ℝ) (hD : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ D)
    (hD₀ : ∀ x, D x ≠ 0) (g : M → ℂ)
    (hg : ∀ x ∈ tsupport (ρ j), x ∈ tsupport (σ i) →
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g x) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x => (σ i x * ρ j x / D x) • g x) := by
  have hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => σ i x * ρ j x / D x) :=
    ((σ i).contMDiff.mul (ρ j).contMDiff).div₀ hD hD₀
  refine contMDiff_of_tsupport fun x hx => ?_
  have hx' : x ∈ tsupport (fun y => σ i y * ρ j y / D y) := tsupport_smul_subset_left _ _ hx
  have hm : x ∈ tsupport (fun y => σ i y * ρ j y * (D y)⁻¹) := by
    simpa only [div_eq_mul_inv] using hx'
  have hs : x ∈ tsupport (fun y => σ i y * ρ j y) := tsupport_mul_subset_left hm
  exact hw.contMDiffAt.smul (hg x (tsupport_mul_subset_right hs) (tsupport_mul_subset_left hs))

end WeightSmoothness

section NativeBundle

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  {V : M → Type*} [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℝ (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ, E)]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Actual complex-linear chart maps have smooth entries on an overlap, by
the native manifold-smooth structure on the underlying real vector bundle. -/
public theorem contMDiffAt_native_crossChart
    (e e' : Trivialization (κ → ℂ) (π (κ → ℂ) V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    {x : M} (he : x ∈ e.baseSet) (he' : x ∈ e'.baseSet) (a b : κ) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun y => (e'.continuousLinearMapAt ℂ y (e.symmL ℂ y (Pi.single b 1))) a) x := by
  let L : ((κ → ℂ) →L[ℝ] (κ → ℂ)) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) a).comp
      (ContinuousLinearMap.apply ℝ (κ → ℂ) (Pi.single b 1))
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, (κ → ℂ) →L[ℝ] (κ → ℂ)) ∞
      (fun y => (e.coordChangeL ℝ e' y : (κ → ℂ) →L[ℝ] (κ → ℂ))) x :=
    contMDiffAt_coordChangeL he he'
  have h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun y => (e.coordChangeL ℝ e' y (Pi.single b 1)) a) x :=
    L.contMDiff.contMDiffAt.comp x hc
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds he, e'.open_baseSet.mem_nhds he'] with y hy hy'
  rw [e'.continuousLinearMapAt_apply_of_mem ℂ hy', e.symmL_apply hy,
    e.coordChangeL_apply' e' ⟨hy, hy'⟩, e.mk_symm hy]

end NativeBundle
end
end TruthMines.Core.Geometry.Hodge

namespace TruthMines.Core.Geometry.Hodge

open Bundle Set
open scoped ContDiff Manifold
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  {V : M → Type*} [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℝ (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ, E)]

/-- A finite selection of native Mathlib trivializations and a smooth
partition subordinate to their bases. This data merely chooses a cover
of a genuine vector bundle. -/
public structure WeightedBundleCharts (V : M → Type*) [TopologicalSpace (TotalSpace (κ → ℂ) V)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle (κ → ℂ) V] (ι : Type*) where
  triv : ι → Trivialization (κ → ℂ) (π (κ → ℂ) V)
  memAtlas : ∀ i, MemTrivializationAtlas (triv i)
  weight : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M (univ : Set M)
  subordinate : weight.IsSubordinate (fun i => (triv i).baseSet)

variable {ι ι' ι'' : Type*} [Fintype ι] [Fintype ι'] [Fintype ι'']
  [DecidableEq ι] [DecidableEq ι'] [DecidableEq ι'']

namespace WeightedBundleCharts

local notation "Charts" => WeightedBundleCharts (E := E) (κ := κ) V

public instance instMemTrivializationAtlas (c : Charts ι) (i : ι) :
    MemTrivializationAtlas (c.triv i) := c.memAtlas i

public def inclusion (c : Charts ι) (x : M) : V x →ₗ[ℂ] ((ι × κ) → ℂ) :=
  weightedInclusion (fun i => c.weight i x)
    (fun i => ((c.triv i).continuousLinearMapAt ℂ x).toLinearMap)

public def retraction (c : Charts ι) (x : M) : ((ι × κ) → ℂ) →ₗ[ℂ] V x :=
  weightedRetraction (fun i => c.weight i x) (fun i => ((c.triv i).symmL ℂ x).toLinearMap)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [DecidableEq κ] [∀ x : M, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ, E)] [Fintype ι] [DecidableEq ι] in
/-- Each inclusion coordinate is the chart coordinate times its weight. -/
public theorem inclusion_apply (c : Charts ι) (x : M) (v : V x) (i : ι × κ) :
    c.inclusion x v i = (c.weight i.1 x : ℂ) * ((c.triv i.1).continuousLinearMapAt ℂ x v) i.2 := by
  unfold inclusion weightedInclusion
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [DecidableEq κ] [∀ x : M, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ, E)] [DecidableEq ι] in
/-- The retraction is the sum of the normalized weighted inverse charts. -/
public theorem retraction_apply (c : Charts ι) (x : M) (v : (ι × κ) → ℂ) :
    c.retraction x v = ∑ i, ((c.weight i x / squareWeightSum (fun j => c.weight j x) : ℝ) : ℂ) •
      ((c.triv i).symmL ℂ x (fun j => v (i,j))) := by
  unfold retraction
  exact weightedRetraction_apply _ _ _

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [DecidableEq κ] [∀ x : M, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ, E)] [DecidableEq ι] in
public theorem retraction_inclusion (c : Charts ι) (x : M) :
    (c.retraction x).comp (c.inclusion x) = LinearMap.id := by
  unfold retraction inclusion
  apply weightedRetraction_comp_inclusion
  · obtain ⟨i, hi⟩ := c.weight.exists_pos_of_mem (mem_univ x)
    exact ⟨i, hi.ne'⟩
  · intro i hi v
    have hx : x ∈ (c.triv i).baseSet :=
      c.subordinate i (subset_tsupport _ hi)
    exact (c.triv i).symmL_continuousLinearMapAt hx v

/-- Each complex fiber is canonically linearly equivalent to the image
of its weighted projector in the finite trivial power. -/
public def fiberEquivProjectorRange (c : Charts ι) (x : M) :
    V x ≃ₗ[ℂ] LinearMap.range ((c.inclusion x).comp (c.retraction x)) := by
  have hsplit (v : V x) : c.retraction x (c.inclusion x v) = v :=
    congrArg (fun T : V x →ₗ[ℂ] V x => T v) (c.retraction_inclusion x)
  have hinj : Function.Injective (c.inclusion x) := Function.LeftInverse.injective hsplit
  have hr : LinearMap.range ((c.inclusion x).comp (c.retraction x)) =
      LinearMap.range (c.inclusion x) := by
    ext v
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨c.retraction x w, hw⟩
    · rintro ⟨w, hw⟩
      refine ⟨c.inclusion x w, ?_⟩
      change c.inclusion x (c.retraction x (c.inclusion x w)) = v
      rw [hsplit, hw]
  exact (LinearEquiv.ofInjective (c.inclusion x) hinj).trans (LinearEquiv.ofEq _ _ hr.symm)

private def crossAt (c : Charts ι) (d : Charts ι') (x : M) :
    Matrix (ι' × κ) (ι × κ) ℂ :=
  LinearMap.toMatrix' ((d.inclusion x).comp (c.retraction x))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [Fintype ι'] [DecidableEq ι'] in
private theorem crossAt_entry_smooth (c : Charts ι) (d : Charts ι') (i : ι' × κ) (j : ι × κ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x => c.crossAt d x i j) := by
  let D (x : M) := squareWeightSum (fun k => c.weight k x)
  have hD : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ D := (partition_square_sum c.weight).1
  have hD₀ (x : M) : D x ≠ 0 := ((partition_square_sum c.weight).2 x).ne'
  let g (x : M) := ((d.triv i.1).continuousLinearMapAt ℂ x
      ((c.triv j.1).symmL ℂ x (Pi.single j.2 1))) i.2
  have hg (x : M) (hx : x ∈ tsupport (c.weight j.1)) (hy : x ∈ tsupport (d.weight i.1)) :
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g x :=
    contMDiffAt_native_crossChart (c.triv j.1) (d.triv i.1)
      (c.subordinate j.1 hx) (d.subordinate i.1 hy) i.2 j.2
  have heq : (fun x => c.crossAt d x i j) = fun x => (d.weight i.1 x * c.weight j.1 x / D x) • g x := by
    funext x
    rcases i with ⟨i, a⟩
    rcases j with ⟨j, b⟩
    have hentry := weightedCoordinateMap_entry
      (fun k => c.weight k x) (fun k => d.weight k x)
      (fun k => ((c.triv k).symmL ℂ x).toLinearMap)
      (fun k => ((d.triv k).continuousLinearMapAt ℂ x).toLinearMap)
      (LinearMap.id : V x →ₗ[ℂ] V x) i a j b
    have he : c.crossAt d x (i, a) (j, b) =
        (d.weight i x : ℂ) * ((c.weight j x / D x : ℝ) : ℂ) * g x := by
      simpa only [crossAt, inclusion, retraction, D, g, LinearMap.id_comp, LinearMap.id_apply,
        ContinuousLinearMap.coe_coe] using hentry
    rw [he]
    change (d.weight i x : ℂ) * ((c.weight j x / D x : ℝ) : ℂ) * g x =
      ((d.weight i x * c.weight j x / D x : ℝ) : ℂ) * g x
    have hReal : d.weight i x * (c.weight j x / D x) = d.weight i x * c.weight j x / D x := by
      simp only [div_eq_mul_inv, mul_assoc]
    rw [← Complex.ofReal_mul, hReal]
  rw [heq]
  exact contMDiff_weighted_transition c.weight d.weight i.1 j.1 D hD hD₀ g hg

/-- The actual matrix of smooth zero-forms identifying two weighted
finite presentations of the same smooth bundle. -/
public def crossMatrix (c : Charts ι) (d : Charts ι') : Matrix (ι' × κ) (ι × κ) (SmoothForm E M 0) :=
  Matrix.of fun i j => smoothZeroFormOfFunction (fun x => c.crossAt d x i j) (c.crossAt_entry_smooth d i j)

/-- Evaluate a genuine smooth zero-form at a point of the base. -/
public def evalDegreeZero (x : M) : SmoothForm E M 0 →+ ℂ where
  toFun a := a.field x Fin.elim0
  map_zero' := rfl
  map_add' _ _ := rfl

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] in
@[simp] public theorem evalDegreeZero_apply (x : M) (a : SmoothForm E M 0) :
    evalDegreeZero x a = a.field x Fin.elim0 := by
  unfold evalDegreeZero
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The exterior product of zero-forms is multiplication of their values. -/
public theorem evalDegreeZero_wedge (x : M) (a b : SmoothForm E M 0) :
    evalDegreeZero x (a.wedge b) = evalDegreeZero x a * evalDegreeZero x b := by
  have h := wedgeCovector_degreeZero_eval (a.field x) (b.field x) (Fin.elim0 : Fin 0 → TangentSpace 𝓘(ℝ, E) x)
  have hv : (Fin.elim0 : Fin 0 → TangentSpace 𝓘(ℝ, E) x) ∘ finCongr (Nat.zero_add 0) =
      (Fin.elim0 : Fin 0 → TangentSpace 𝓘(ℝ, E) x) := by
    funext i
    exact Fin.elim0 (show Fin 0 from i)
  rw [hv] at h
  change (a.wedge b).field x Fin.elim0 = _
  rw [SmoothForm.wedge_field]
  exact h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Genuine zero-form matrices agree if their scalar evaluations agree at every point. -/
public theorem matrix_eval_injective {m n : Type*} {P Q : Matrix m n (SmoothForm E M 0)}
    (h : ∀ x : M, P.map (evalDegreeZero x) = Q.map (evalDegreeZero x)) : P = Q := by
  apply Matrix.ext
  intro i j
  apply SmoothForm.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro u
  rw [show u = Fin.elim0 from Subsingleton.elim _ _]
  exact congrArg (fun R => R i j) (h x)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem matrix_eval_wedge {l m n : Type*} [Fintype m] (x : M)
    (A : Matrix l m (SmoothForm E M 0)) (B : Matrix m n (SmoothForm E M 0)) :
    (SmoothFormMatrix.wedge A B).map (evalDegreeZero x) = A.map (evalDegreeZero x) * B.map (evalDegreeZero x) := by
  ext1 i j
  simp only [Matrix.map_apply, SmoothFormMatrix.wedge_apply, Matrix.mul_apply, map_sum, evalDegreeZero_wedge]

omit [FiniteDimensional ℝ E] [Fintype ι'] [DecidableEq ι'] in
private theorem crossMatrix_eval (c : Charts ι) (d : Charts ι') (x : M) :
    (c.crossMatrix d).map (evalDegreeZero x) = c.crossAt d x := by
  ext1 i j
  change (smoothZeroFormOfFunction (fun y => c.crossAt d y i j) (c.crossAt_entry_smooth d i j)).field x
    Fin.elim0 = _
  exact smoothZeroFormOfFunction_apply _ _ _ _

omit [Fintype ι''] [DecidableEq ι''] in
/-- Switching between weighted presentations composes as the actual
smooth fiber maps do, in degree-zero exterior multiplication. -/
public theorem wedge_crossMatrix (c : Charts ι) (d : Charts ι') (e : Charts ι'') :
    SmoothFormMatrix.wedge (d.crossMatrix e) (c.crossMatrix d) = c.crossMatrix e := by
  apply matrix_eval_injective
  intro x
  rw [matrix_eval_wedge, crossMatrix_eval, crossMatrix_eval, crossMatrix_eval]
  unfold crossAt
  rw [← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro v
  change e.inclusion x (d.retraction x (d.inclusion x (c.retraction x v))) =
    e.inclusion x (c.retraction x v)
  exact congrArg (e.inclusion x)
    (congrArg (fun A : V x →ₗ[ℂ] V x => A (c.retraction x v)) (d.retraction_inclusion x))

/-- The genuine smooth projector in the finite trivial power. -/
public def projector (c : Charts ι) : Matrix (ι × κ) (ι × κ) (SmoothForm E M 0) := c.crossMatrix c

omit [FiniteDimensional ℝ E] in
/-- The chart projector is the cross matrix from the weighted atlas to itself. -/
public theorem projector_eq_crossMatrix (c : Charts ι) : c.projector = c.crossMatrix c := by
  unfold projector
  rfl

omit [FiniteDimensional ℝ E] in
/-- The actual projector matrix in each fiber is inclusion composed
with retraction, expressed in Mathlib's matrix coordinates. -/
public theorem projector_apply_eval (c : Charts ι) (x : M) (i j : ι × κ) :
    (c.projector i j).field x Fin.elim0 =
      LinearMap.toMatrix' ((c.inclusion x).comp (c.retraction x)) i j := by
  unfold projector
  exact congrArg (fun X => X i j) (crossMatrix_eval c c x)

omit [FiniteDimensional ℝ E] in
/-- The chartwise matrix entry is the actual coordinate transition,
multiplied by the two weights and divided by the squared-weight sum. -/
public theorem projector_apply_weighted (c : Charts ι) (x : M) (i j : ι × κ) :
    evalDegreeZero x (c.projector i j) =
      (c.weight i.1 x : ℂ) * ((c.weight j.1 x / squareWeightSum (fun k => c.weight k x) : ℝ) : ℂ) *
        ((c.triv i.1).continuousLinearMapAt ℂ x ((c.triv j.1).symmL ℂ x (Pi.single j.2 1))) i.2 := by
  rw [evalDegreeZero_apply, projector_apply_eval]
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  have h := weightedCoordinateMap_entry
    (fun k => c.weight k x) (fun k => c.weight k x)
    (fun k => ((c.triv k).symmL ℂ x).toLinearMap)
    (fun k => ((c.triv k).continuousLinearMapAt ℂ x).toLinearMap)
    (LinearMap.id : V x →ₗ[ℂ] V x) i a j b
  simpa only [inclusion, retraction, LinearMap.id_comp, LinearMap.id_apply,
    ContinuousLinearMap.coe_coe] using h

public theorem isProjector (c : Charts ι) :
    SmoothFormMatrix.wedge c.projector c.projector = c.projector := c.wedge_crossMatrix c c

/-- The degree-`2n` component of the Chern character of the actual bundle,
computed from an arbitrary finite weighted atlas. -/
public def chernComponent (c : Charts ι) (n : ℕ) : SmoothDeRhamCohomology (E := E) (M := M) (2 * n) :=
  SmoothFormMatrix.projectorChernClass c.projector c.isProjector n

/-- The chart-based character is computed by its genuine smooth projector. -/
public theorem chernComponent_eq_projector (c : Charts ι) (n : ℕ) :
    c.chernComponent n = SmoothFormMatrix.projectorChernClass c.projector c.isProjector n := by
  unfold chernComponent
  rfl

/-- The smooth Chern character is independent of the finite trivializing
cover and of the subordinate partition of unity. -/
public theorem chernComponent_eq (c : Charts ι) (d : Charts ι') (n : ℕ) :
    c.chernComponent n = d.chernComponent n :=
  SmoothFormMatrix.projectorChernClass_of_isomorphic_images c.isProjector d.isProjector
    (c.crossMatrix d) (d.crossMatrix c)
    (c.wedge_crossMatrix c d) (c.wedge_crossMatrix d d) (d.wedge_crossMatrix c c)
    (d.wedge_crossMatrix d c) (d.wedge_crossMatrix c d) (c.wedge_crossMatrix d c) n


end WeightedBundleCharts

omit [DecidableEq κ] [∀ x : M, AddCommMonoid (V x)] [∀ x : M, Module ℝ (V x)] [∀ x : M, Module ℂ (V x)]
  [VectorBundle ℝ (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ, E)] in
public theorem exists_weightedBundleCharts [T2Space M] [CompactSpace M] :
    ∃ s : Finset M, Nonempty (WeightedBundleCharts (E := E) (κ := κ) V ↥s) := by
  obtain ⟨s, ρ, hρ⟩ := exists_finite_subordinate_trivializations (E := E) (F := κ → ℂ) V
  exact ⟨s, ⟨⟨fun i => trivializationAt (κ → ℂ) V i.val, fun _ => inferInstance, ρ, hρ⟩⟩⟩

/-- Choose one finite subordinate weighted atlas for a compact base. -/
public def chosenWeightedBundleCharts [T2Space M] [CompactSpace M] :
    Σ s : Finset M, WeightedBundleCharts (E := E) (κ := κ) V ↥s := by
  classical
  let h := exists_weightedBundleCharts (E := E) (κ := κ) (V := V)
  exact ⟨Classical.choose h, Classical.choice (Classical.choose_spec h)⟩

/-- The degree-`2n` Chern-character component of a genuine smooth complex
bundle over a compact real smooth manifold with Hausdorff topology. -/
public def bundleChernCharacterComponent [T2Space M] [CompactSpace M] (n : ℕ) :
    SmoothDeRhamCohomology (E := E) (M := M) (2 * n) := by
  classical
  exact (chosenWeightedBundleCharts (E := E) (κ := κ) (V := V)).2.chernComponent n

/-- Any finite subordinate chart presentation computes the same component
of the actual bundle Chern character. -/
public theorem bundleChernCharacterComponent_eq [T2Space M] [CompactSpace M]
    (c : WeightedBundleCharts (E := E) (κ := κ) V ι) (n : ℕ) :
    bundleChernCharacterComponent (E := E) (κ := κ) (V := V) n = c.chernComponent n := by
  classical
  unfold bundleChernCharacterComponent
  exact WeightedBundleCharts.chernComponent_eq _ c n


end
end TruthMines.Core.Geometry.Hodge
