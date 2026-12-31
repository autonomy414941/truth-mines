module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.BundleSplitting
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernGramMetric
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# The weighted smooth projector in an actual complex bundle frame

The inclusion and retraction of the existing native bundle splitting give
rectangular matrices in each Mathlib trivialization. Their identities are
the actual identities of the splitting and the transition operators,
including when the rank is zero.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.WeightedBundleCharts

open Bundle Filter IsManifold Set
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {V : M → Type*} [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]

local notation "Charts" => WeightedBundleCharts (E := E) (κ := κ) V
local notation "Frame" => Trivialization (κ → ℂ) (π (κ → ℂ) V)

/-- The genuine weighted inclusion, written in the given frame. -/
def frameInclusion (c : Charts ι) (e : Frame) [MemTrivializationAtlas e] (x : M) :
    Matrix (ι × κ) κ ℂ :=
  LinearMap.toMatrix' ((c.inclusion x).comp (e.symmL ℂ x).toLinearMap)

/-- The genuine weighted retraction, written in the given frame. -/
def frameRetraction (c : Charts ι) (e : Frame) [MemTrivializationAtlas e] (x : M) :
    Matrix κ (ι × κ) ℂ :=
  LinearMap.toMatrix' ((e.continuousLinearMapAt ℂ x).toLinearMap.comp (c.retraction x))

/-- The actual transition matrix from the coordinates in `e'` to
the coordinates in `e`. -/
def frameChange (e e' : Frame) [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    (x : M) : Matrix κ κ ℂ :=
  LinearMap.toMatrix' ((e.continuousLinearMapAt ℂ x).toLinearMap.comp (e'.symmL ℂ x).toLinearMap)

omit [Fintype ι] [DecidableEq ι] in
theorem frameInclusion_entry (c : Charts ι) (e : Frame) [MemTrivializationAtlas e]
    (x : M) (i : ι × κ) (j : κ) :
    c.frameInclusion e x i j =
      (c.weight i.1 x : ℂ) *
        (c.triv i.1).continuousLinearMapAt ℂ x (e.symmL ℂ x (Pi.single j 1)) i.2 := by
  rw [frameInclusion, LinearMap.toMatrix'_apply, LinearMap.comp_apply, inclusion_apply]
  rfl

theorem frameRetraction_entry (c : Charts ι) (e : Frame) [MemTrivializationAtlas e]
    (x : M) (i : κ) (j : ι × κ) :
    c.frameRetraction e x i j =
      ((c.weight j.1 x / (∑ a, c.weight a x ^ 2) : ℝ) : ℂ) *
        e.continuousLinearMapAt ℂ x ((c.triv j.1).symmL ℂ x (Pi.single j.2 1)) i := by
  classical
  have row_zero (a : ι) (h : a ≠ j.1) :
      (fun b : κ => (Pi.single j (1 : ℂ) : ι × κ → ℂ) (a,b)) = 0 := by
    funext b
    have hn : (a,b) ≠ j := fun he => h (congrArg Prod.fst he)
    simp [hn]
  have row_same :
      (fun b : κ => (Pi.single j (1 : ℂ) : ι × κ → ℂ) (j.1,b)) = Pi.single j.2 1 := by
    funext b
    rcases j with ⟨j,k⟩
    simp [Pi.single_apply]
  have hsum : c.retraction x (Pi.single j 1) =
      ((c.weight j.1 x / (∑ a, c.weight a x ^ 2) : ℝ) : ℂ) •
        (c.triv j.1).symmL ℂ x (Pi.single j.2 1) := by
    rw [retraction_apply, Finset.sum_eq_single j.1, row_same]
    · rw [squareWeightSum_eq_sum]
    · intro a _ ha
      rw [row_zero a ha, map_zero, smul_zero]
    · simp
  simp only [frameRetraction, LinearMap.toMatrix'_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, hsum, map_smul]
  rfl

theorem frameRetraction_mul_frameInclusion (c : Charts ι) (e : Frame)
    [MemTrivializationAtlas e] {x : M} (hx : x ∈ e.baseSet) :
    c.frameRetraction e x * c.frameInclusion e x = 1 := by
  rw [frameRetraction, frameInclusion, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro v
  change e.continuousLinearMapAt ℂ x (c.retraction x (c.inclusion x (e.symmL ℂ x v))) = v
  have h := DFunLike.congr_fun (c.retraction_inclusion x) (e.symmL ℂ x v)
  change c.retraction x (c.inclusion x (e.symmL ℂ x v)) = e.symmL ℂ x v at h
  rw [h, e.continuousLinearMapAt_symmL hx]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E)]

omit [FiniteDimensional ℝ E] in
theorem frameInclusion_mul_frameRetraction (c : Charts ι) (e : Frame)
    [MemTrivializationAtlas e] {x : M} (hx : x ∈ e.baseSet) (i j : ι × κ) :
    (c.frameInclusion e x * c.frameRetraction e x) i j =
      (c.projector i j).field x Fin.elim0 := by
  rw [c.projector_apply_eval, frameInclusion, frameRetraction, ← LinearMap.toMatrix'_comp]
  apply congrArg (fun L : ((ι × κ) → ℂ) →ₗ[ℂ] ((ι × κ) → ℂ) => LinearMap.toMatrix' L i j)
  apply LinearMap.ext
  intro v
  change c.inclusion x (e.symmL ℂ x (e.continuousLinearMapAt ℂ x (c.retraction x v))) =
    c.inclusion x (c.retraction x v)
  rw [e.symmL_continuousLinearMapAt hx]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E)] in
theorem frameChange_eq_coordChangeL (e e' : Frame)
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {x : M}
    (hx : x ∈ e'.baseSet ∩ e.baseSet) :
    frameChange e e' x = LinearMap.toMatrix' (e'.coordChangeL ℂ e x).toLinearMap := by
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro v
  change e.continuousLinearMapAt ℂ x (e'.symmL ℂ x v) = e'.coordChangeL ℂ e x v
  rw [e.continuousLinearMapAt_apply_of_mem ℂ hx.2, e'.symmL_apply hx.1,
    e'.coordChangeL_apply' e hx, e'.mk_symm hx.1]

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E)] in
theorem frameInclusion_change (c : Charts ι) (e e' : Frame)
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {x : M} (hx : x ∈ e.baseSet) :
    c.frameInclusion e' x = c.frameInclusion e x * frameChange e e' x := by
  rw [frameInclusion, frameInclusion, frameChange, ← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro v
  change c.inclusion x (e'.symmL ℂ x v) =
    c.inclusion x (e.symmL ℂ x (e.continuousLinearMapAt ℂ x (e'.symmL ℂ x v)))
  rw [e.symmL_continuousLinearMapAt hx]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E)] in
theorem frameRetraction_change (c : Charts ι) (e e' : Frame)
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {x : M} (hx : x ∈ e.baseSet) :
    c.frameRetraction e' x = frameChange e' e x * c.frameRetraction e x := by
  rw [frameRetraction, frameRetraction, frameChange, ← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro v
  change e'.continuousLinearMapAt ℂ x (c.retraction x v) =
    e'.continuousLinearMapAt ℂ x (e.symmL ℂ x (e.continuousLinearMapAt ℂ x (c.retraction x v)))
  rw [e.symmL_continuousLinearMapAt hx]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E)] in
theorem frameChange_mul_reverse (e e' : Frame)
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {x : M}
    (hx : x ∈ e.baseSet ∩ e'.baseSet) :
    frameChange e e' x * frameChange e' e x = 1 := by
  rw [frameChange, frameChange, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro v
  change e.continuousLinearMapAt ℂ x
      (e'.symmL ℂ x (e'.continuousLinearMapAt ℂ x (e.symmL ℂ x v))) = v
  rw [e'.symmL_continuousLinearMapAt hx.2, e.continuousLinearMapAt_symmL hx.1]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [∀ x, Module ℂ (V x)] [VectorBundle ℂ (κ → ℂ) V]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E)] in
omit [∀ x, AddCommMonoid (V x)] in
private theorem smooth_weighted_entry (c : Charts ι) (a : ι) {g : M → ℂ} {x : M}
    (hg : x ∈ (c.triv a).baseSet → ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g x) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (fun y => c.weight a y • g y) x := by
  by_cases h : x ∈ tsupport (c.weight a)
  · exact (c.weight a).contMDiff.contMDiffAt.smul (hg (c.subordinate a h))
  · refine (contMDiffAt_const : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (fun _ : M => (0 : ℂ)) x)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport (c.weight a)).isOpen_compl.mem_nhds h] with y hy
    have h0 : c.weight a y = 0 := by
      by_contra hn
      exact hy (subset_tsupport _ hn)
    rw [h0, zero_smul]

section MatrixChart

variable {a b : Type*} [Fintype a] [Fintype b]

omit [FiniteDimensional ℝ E] in
private theorem contDiffAt_matrix_entries {f : E → Matrix a b ℂ} {y : E}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun t => f t i j) y) :
    ContDiffAt ℝ ∞ f y := by
  let L : (a → b → ℂ) →L[ℝ] Matrix a b ℂ :=
    ({ toFun := Matrix.of, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      (a → b → ℂ) →ₗ[ℝ] Matrix a b ℂ).toContinuousLinearMap
  have hs : ContDiffAt ℝ ∞ (fun t i j => f t i j) y :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (h i)
  exact L.contDiff.contDiffAt.comp y hs

end MatrixChart

omit [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem contDiffAt_chartFrameInclusion (c : Charts ι) (e : Frame) [MemTrivializationAtlas e]
    {z : M} {y : E} (hy : y ∈ (chartAt E z).target)
    (hx : (chartAt E z).symm y ∈ e.baseSet) :
    ContDiffAt ℝ ∞ (c.frameInclusion e ∘ (chartAt E z).symm) y := by
  apply contDiffAt_matrix_entries
  intro i j
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ((chartAt E z).symm : E → M) y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas z) hy
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (fun x => c.frameInclusion e x i j) ((chartAt E z).symm y) := by
    simp only [frameInclusion_entry, ← Complex.real_smul]
    exact c.smooth_weighted_entry i.1 fun hi => contMDiffAt_native_crossChart e (c.triv i.1) hx hi i.2 j
  exact contMDiffAt_iff_contDiffAt.mp (hi.comp y hc)

omit [FiniteDimensional ℝ E] in
theorem contDiffAt_chartFrameRetraction (c : Charts ι) (e : Frame) [MemTrivializationAtlas e]
    {z : M} {y : E} (hy : y ∈ (chartAt E z).target)
    (hx : (chartAt E z).symm y ∈ e.baseSet) :
    ContDiffAt ℝ ∞ (c.frameRetraction e ∘ (chartAt E z).symm) y := by
  apply contDiffAt_matrix_entries
  intro i j
  let x := (chartAt E z).symm y
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ((chartAt E z).symm : E → M) y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas z) hy
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (fun x => c.frameRetraction e x i j) x := by
    let D (y : M) := ∑ a, c.weight a y ^ 2
    let g (y : M) := e.continuousLinearMapAt ℂ y ((c.triv j.1).symmL ℂ y (Pi.single j.2 1)) i
    have hD : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ D := (partition_square_sum c.weight).1
    have hD₀ : D x ≠ 0 := ((partition_square_sum c.weight).2 x).ne'
    have hg := c.smooth_weighted_entry (g := g) j.1
      (fun hj => contMDiffAt_native_crossChart (c.triv j.1) e hj hx i j.2)
    apply ((hD.contMDiffAt.inv₀ hD₀).smul hg).congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro w
    calc
      c.frameRetraction e w i j = ((c.weight j.1 w / D w : ℝ) : ℂ) * g w :=
        c.frameRetraction_entry e w i j
      _ = (D w)⁻¹ • (c.weight j.1 w • g w) := by
        rw [← Complex.real_smul, smul_smul, div_eq_mul_inv, mul_comm]
  exact contMDiffAt_iff_contDiffAt.mp (hi.comp y hc)

end
end TruthMines.Core.AlgebraicGeometry.Hodge.WeightedBundleCharts
