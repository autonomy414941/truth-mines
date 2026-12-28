module

public import TruthMines.Results.WeakSemiregularityObstruction.Statement
public import TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelBundle
public import TruthMines.Core.Geometry.Hodge.Semiregularity.ChernConnection
public import TruthMines.Core.Geometry.Hodge.Semiregularity.TorusComparison
import all TruthMines.Core.Geometry.Hodge.ChernWeil.ChernConnectionGeometry
import all TruthMines.Core.Geometry.Hodge.ChernWeil.ChernConnectionLocal
import all TruthMines.Core.Geometry.Hodge.ComplexTori.DolbeaultDifferential
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Intrinsic Dolbeault semiregularity of the theta-kernel bundles

This file works with the actual endomorphism-valued forms and quotients in
the statement. In particular the canonical maps, when constructed, are
induced by the specified normalized Chern connection, not by the harmonic
contraction model alone.
-/

@[expose] public section

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Complex Set Filter
open TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff DirectSum ExteriorAlgebra Manifold Matrix Topology TensorProduct
open scoped TruthMines.Core.Geometry.Hodge.TorusHochschildShortcuts Matrix.Norms.Operator

noncomputable section

section NativeDolbeault

variable {g : ℕ} (L : Submodule ℤ (AbelianCover g)) [DiscreteTopology L]

attribute [local instance] torusChartedSpace torus_isRealManifold

local instance instTorusComplexManifoldSmoothD4 :
    IsManifold 𝓘(ℂ, AbelianCover g) ∞ (ComplexTorus L) :=
  haveI : IsManifold 𝓘(ℂ, AbelianCover g) (⊤ : ℕ∞ω) (ComplexTorus L) := torus_isManifold L
  IsManifold.of_le le_top

variable (E₀ : ComplexTorus L → Type)
  [TopologicalSpace (Bundle.TotalSpace (Fin 4 → ℂ) E₀)]
  [∀ x, TopologicalSpace (E₀ x)]
  [∀ x, AddCommGroup (E₀ x)]
  [∀ x, Module ℂ (E₀ x)]
  [∀ x, Module ℝ (E₀ x)]
  [∀ x, IsScalarTower ℝ ℂ (E₀ x)]
  [FiberBundle (Fin 4 → ℂ) E₀]
  [VectorBundle ℂ (Fin 4 → ℂ) E₀]

omit [DiscreteTopology L] in
private theorem entryAlt_add {k : ℕ} (x₀ : ComplexTorus L) (a b : Fin 4)
    (η ξ : RawEndForm L E₀ k) :
    entryAlt L E₀ x₀ a b (η + ξ) =
      entryAlt L E₀ x₀ a b η + entryAlt L E₀ x₀ a b ξ := by
  funext y
  ext v
  change (trivEntryLM L E₀ x₀ (QuotientAddGroup.mk y) a b)
      (η (QuotientAddGroup.mk y) v + ξ (QuotientAddGroup.mk y) v) = _
  rw [map_add]
  rfl

omit [DiscreteTopology L] in
private theorem entryAlt_smul {k : ℕ} (x₀ : ComplexTorus L) (a b : Fin 4)
    (c : ℂ) (η : RawEndForm L E₀ k) :
    entryAlt L E₀ x₀ a b (c • η) = c • entryAlt L E₀ x₀ a b η := by
  funext y
  ext v
  change (trivEntryLM L E₀ x₀ (QuotientAddGroup.mk y) a b)
    (c • η (QuotientAddGroup.mk y) v) = c * _ 
  dsimp only [trivEntryLM, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [LinearMap.smul_apply, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
  rfl

/-- Evaluation in a chart takes the elementary ambient matrix slot to
the corresponding product of the weighted retraction and inclusion entries.
The normalized factor is exactly the one in the frozen Chern–Atiyah map. -/
theorem weightedSlotEndLM_entry
    [VectorBundle ℝ (Fin 4 → ℂ) E₀]
    [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)]
    [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : WeightedBundleCharts (E := AbelianCover g) (M := ComplexTorus L) (κ := Fin 4) E₀ ι)
    (x₀ x : ComplexTorus L) (a b : Fin 4) (r s : ι × Fin 4) (z : ℂ) :
    trivEntryLM L E₀ x₀ x a b (weightedSlotEndLM L E₀ c x r s z) =
      (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
        c.frameRetraction (trivializationAt (Fin 4 → ℂ) E₀ x₀) x a r *
        c.frameInclusion (trivializationAt (Fin 4 → ℂ) E₀ x₀) x s b) * z := by
  classical
  let e := trivializationAt (Fin 4 → ℂ) E₀ x₀
  let u := c.inclusion x (e.symmL ℂ x (Pi.single b (1 : ℂ)))
  have hu : Matrix.toLin' (Matrix.of fun i j : ι × Fin 4 =>
      if i = r ∧ j = s then (1 : ℂ) else 0) u = u s • Pi.single r (1 : ℂ) := by
    funext i
    by_cases hi : i = r
    · subst i; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hi]
  change (e.continuousLinearMapAt ℂ x
      ((((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * z) •
        (c.retraction x).comp ((Matrix.toLin' (Matrix.of fun i j : ι × Fin 4 =>
          if i = r ∧ j = s then (1 : ℂ) else 0)).comp (c.inclusion x)))
          (e.symmL ℂ x (Pi.single b (1 : ℂ))))) a = _
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  change (e.continuousLinearMapAt ℂ x
      (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * z) •
        c.retraction x (Matrix.toLin' _ u))) a = _
  rw [hu, map_smul, map_smul, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul, WeightedBundleCharts.frameRetraction,
    WeightedBundleCharts.frameInclusion, LinearMap.toMatrix'_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, e, u]
  ring

/-- The actual Chern–Atiyah curvature is type (1,1) in all fibers.
This assertion concerns the native endomorphism form, not just its trace. -/
theorem atiyahCurvatureForm_rotation
    [VectorBundle ℝ (Fin 4 → ℂ) E₀]
    [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)]
    [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : WeightedBundleCharts (E := AbelianCover g) (M := ComplexTorus L) (κ := Fin 4) E₀ ι)
    (x : ComplexTorus L) (v : Fin 2 → AbelianCover g) (t : ℝ) :
    atiyahCurvatureForm L E₀ c x (rotateSlots v t) =
      atiyahCurvatureForm L E₀ c x v := by
  unfold atiyahCurvatureForm
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  have h := ((c.projectedChernCurvature r s).hasHodgeType_iff_rotationCharacter 1).1
    (c.projectedChernCurvature_type11 r s) x v t
  have hw : weight 2 1 = 0 := by norm_num [weight]
  rw [hw, smul_zero, Complex.exp_zero, one_mul] at h
  exact congrArg (weightedSlotEndLM L E₀ c x r s) h


section NativeSmoothness

variable [VectorBundle ℝ (Fin 4 → ℂ) E₀]
variable [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)]
variable [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)]

/-- Smoothness of a lattice-periodic chart coefficient can be checked at
the chosen representative and then translated to any covering point. -/
private theorem smoothCoverAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : AbelianCover g → W}
    (hper : ∀ d ∈ L, ∀ y, f (y + d) = f y)
    (y : AbelianCover g)
    (hsm : ContDiffAt ℝ ∞ f
      (chartAt (AbelianCover g) (QuotientAddGroup.mk y : ComplexTorus L)
        (QuotientAddGroup.mk y))) :
    ContDiffAt ℝ ∞ f y := by
  let x : ComplexTorus L := QuotientAddGroup.mk y
  let y' := chartAt (AbelianCover g) x x
  have hq : (QuotientAddGroup.mk y' : ComplexTorus L) = x :=
    (congrFun (torus_chartAt_symm L x) y').symm.trans
      ((chartAt (AbelianCover g) x).left_inv (mem_chart_source (AbelianCover g) x))
  have hd : y' - y ∈ L := QuotientAddGroup.eq_iff_sub_mem.1 hq
  have hy : y + (y' - y) = y' := by abel
  change ContDiffAt ℝ ∞ f y' at hsm
  have ht : ContDiffAt ℝ ∞ (fun z : AbelianCover g => z + (y' - y)) y :=
    contDiffAt_id.add contDiffAt_const
  have hsm' : ContDiffAt ℝ ∞ f (y + (y' - y)) := by rwa [hy]
  have hc := hsm'.comp y ht
  rwa [show f ∘ (fun z => z + (y' - y)) = f from funext (hper _ hd)] at hc

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (c : WeightedBundleCharts (E := AbelianCover g) (M := ComplexTorus L) (κ := Fin 4) E₀ ι)

omit [∀ x, IsScalarTower ℝ ℂ (E₀ x)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] [DecidableEq ι] in
private theorem frameInclusion_contDiffAt_cover (x₀ : ComplexTorus L) (y : AbelianCover g)
    (hy : (QuotientAddGroup.mk y : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet) :
    ContDiffAt ℝ ∞ (fun z : AbelianCover g =>
      c.frameInclusion (trivializationAt (Fin 4 → ℂ) E₀ x₀) (QuotientAddGroup.mk z)) y := by
  let x : ComplexTorus L := QuotientAddGroup.mk y
  let z' := chartAt (AbelianCover g) x x
  have hz' : z' ∈ (chartAt (AbelianCover g) x).target :=
    (chartAt (AbelianCover g) x).map_source (mem_chart_source (AbelianCover g) x)
  have hq : (chartAt (AbelianCover g) x).symm z' = x :=
    (chartAt (AbelianCover g) x).left_inv (mem_chart_source (AbelianCover g) x)
  have h := c.contDiffAt_chartFrameInclusion (trivializationAt (Fin 4 → ℂ) E₀ x₀)
    hz' (hq.symm ▸ hy)
  rw [torus_chartAt_symm L x] at h
  refine smoothCoverAt L (f := fun z => c.frameInclusion
    (trivializationAt (Fin 4 → ℂ) E₀ x₀) (QuotientAddGroup.mk z)) ?_ y h
  intro v hv w
  rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff v).2 hv, add_zero]

omit [∀ x, IsScalarTower ℝ ℂ (E₀ x)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] in
private theorem frameRetraction_contDiffAt_cover (x₀ : ComplexTorus L) (y : AbelianCover g)
    (hy : (QuotientAddGroup.mk y : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet) :
    ContDiffAt ℝ ∞ (fun z : AbelianCover g =>
      c.frameRetraction (trivializationAt (Fin 4 → ℂ) E₀ x₀) (QuotientAddGroup.mk z)) y := by
  let x : ComplexTorus L := QuotientAddGroup.mk y
  let z' := chartAt (AbelianCover g) x x
  have hz' : z' ∈ (chartAt (AbelianCover g) x).target :=
    (chartAt (AbelianCover g) x).map_source (mem_chart_source (AbelianCover g) x)
  have hq : (chartAt (AbelianCover g) x).symm z' = x :=
    (chartAt (AbelianCover g) x).left_inv (mem_chart_source (AbelianCover g) x)
  have h := c.contDiffAt_chartFrameRetraction (trivializationAt (Fin 4 → ℂ) E₀ x₀)
    hz' (hq.symm ▸ hy)
  rw [torus_chartAt_symm L x] at h
  refine smoothCoverAt L (f := fun z => c.frameRetraction
    (trivializationAt (Fin 4 → ℂ) E₀ x₀) (QuotientAddGroup.mk z)) ?_ y h
  intro v hv w
  rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff v).2 hv, add_zero]

/-- Smoothness and pure type of the specified normalized curvature in every
actual holomorphic trivialization. -/
theorem atiyahCurvatureForm_mem_pure :
    atiyahCurvatureForm L E₀ c ∈ BundleEndPureForm L E₀ 1 1 := by
  refine ⟨fun x₀ a b => ?_, fun x v t => ?_⟩
  · let e := trivializationAt (Fin 4 → ℂ) E₀ x₀
    let C : AbelianCover g → (ι × Fin 4) → (ι × Fin 4) → Alt 2 (AbelianCover g) :=
      fun y r s => ((c.projectedChernCurvature r s).field (QuotientAddGroup.mk y))
    let R : AbelianCover g → Fin 4 → (ι × Fin 4) → ℂ :=
      fun y => c.frameRetraction e (QuotientAddGroup.mk y)
    let U : AbelianCover g → (ι × Fin 4) → Fin 4 → ℂ :=
      fun y => c.frameInclusion e (QuotientAddGroup.mk y)
    have heq : entryAlt L E₀ x₀ a b (atiyahCurvatureForm L E₀ c) =
        fun y => ∑ r : ι × Fin 4, ∑ s : ι × Fin 4,
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * R y a r * U y s b) • C y r s := by
      funext y
      ext v
      change (trivEntryLM L E₀ x₀ (QuotientAddGroup.mk y) a b)
        ((atiyahCurvatureForm L E₀ c (QuotientAddGroup.mk y)) v) =
        (∑ r : ι × Fin 4, ∑ s : ι × Fin 4,
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * R y a r * U y s b) • C y r s) v
      unfold atiyahCurvatureForm
      simp only [sum_apply, map_sum, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      exact weightedSlotEndLM_entry L E₀ c x₀ (QuotientAddGroup.mk y) a b r s _
    rw [heq]
    intro y hy
    have hR := frameRetraction_contDiffAt_cover L E₀ c x₀ y hy
    have hU := frameInclusion_contDiffAt_cover L E₀ c x₀ y hy
    have hC (r s : ι × Fin 4) : ContDiffAt ℝ ∞ (fun z => C z r s) y := by
      let a := Semiregularity.Torus.smoothEquiv L 2 (c.projectedChernCurvature r s)
      have h := a.lift_contDiff.contDiffAt (x := y)
      have heq : a.lift = fun z => C z r s := by
        funext z
        rw [TorusSmoothForm.lift_apply]
        rfl
      rwa [heq] at h
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.sum
    intro r _
    apply ContDiffAt.sum
    intro s _
    have hr : ContDiffAt ℝ ∞ (fun z => R z a r) y := by
      change ContDiffAt ℝ ∞ (fun z =>
        c.frameRetraction e (QuotientAddGroup.mk z) a r) y
      let f : Matrix (Fin 4) (ι × Fin 4) ℂ →L[ℝ] ℂ :=
        ({toFun := fun m => m a r, map_add' := fun _ _ => rfl,
           map_smul' := fun _ _ => rfl} : Matrix (Fin 4) (ι × Fin 4) ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
      exact f.contDiff.contDiffAt.comp y hR
    have hu : ContDiffAt ℝ ∞ (fun z => U z s b) y := by
      change ContDiffAt ℝ ∞ (fun z =>
        c.frameInclusion e (QuotientAddGroup.mk z) s b) y
      let f : Matrix (ι × Fin 4) (Fin 4) ℂ →L[ℝ] ℂ :=
        ({toFun := fun m => m s b, map_add' := fun _ _ => rfl,
           map_smul' := fun _ _ => rfl} : Matrix (ι × Fin 4) (Fin 4) ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
      exact f.contDiff.contDiffAt.comp y hU
    exact ((contDiffAt_const.mul hr).mul hu).smul (hC r s)
  · rw [atiyahCurvatureForm_rotation L E₀ c]
    norm_num [weight]

end NativeSmoothness

end NativeDolbeault


section LocalDolbeaultCalculus

variable {g k : ℕ}

/-- The affine antiholomorphic differential appearing in the frozen
native-bundle operator. -/
private def chartDbar (f : AbelianCover g → Alt k (AbelianCover g))
    (x : AbelianCover g) : Alt (k + 1) (AbelianCover g) :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (DerivativeTypes.minusPart (fderiv ℝ f x))

private theorem chartDbar_congr {f h : AbelianCover g → Alt k (AbelianCover g)}
    {x : AbelianCover g} (he : f =ᶠ[𝓝 x] h) : chartDbar f x = chartDbar h x := by
  unfold chartDbar
  rw [he.fderiv_eq]

private theorem chartDbar_pure {f : AbelianCover g → Alt k (AbelianCover g)}
    {x : AbelianCover g} {p : ℕ} (hf : DifferentiableAt ℝ f x)
    (hp : ∀ y, K (f y) = weight k p • f y) :
    K (chartDbar f x) = weight (k+1) p • chartDbar f x :=
  DerivativeTypes.alternatize_minusPart_weight _ p
    (fun v => DerivativeTypes.fderiv_preserves_hodge_weight f p x v hf hp)

/-- In a smooth frame, the affine expression agrees with the weight
projection of the exterior derivative. -/
private theorem chartDbar_eq_projection {f : AbelianCover g → Alt k (AbelianCover g)}
    {x : AbelianCover g} {p : ℕ} (hf : DifferentiableAt ℝ f x) (hp : p ≤ k)
    (hK : ∀ y, K (f y) = weight k p • f y) :
    chartDbar f x = boundedWeight p (extDeriv f x) := by
  let B := fderiv ℝ f x
  let plus := ContinuousAlternatingMap.alternatizeUncurryFin (DerivativeTypes.plusPart B)
  let minus := chartDbar f x
  have hsplit : extDeriv f x = plus + minus := by
    change ContinuousAlternatingMap.alternatizeUncurryFin B =
      ContinuousAlternatingMap.alternatizeUncurryFin (DerivativeTypes.plusPart B) +
      ContinuousAlternatingMap.alternatizeUncurryFin (DerivativeTypes.minusPart B)
    rw [← ContinuousAlternatingMap.alternatizeUncurryFin_add, DerivativeTypes.sum_parts]
  have hpure : K plus = weight (k+1) (p+1) • plus :=
    DerivativeTypes.alternatize_plusPart_weight B p
      (fun v => DerivativeTypes.fderiv_preserves_hodge_weight f p x v hf hK)
  have mpure : K minus = weight (k+1) p • minus := chartDbar_pure hf hK
  rw [hsplit, _root_.map_add, boundedWeight_eq, boundedWeight_eq,
    isolateWeight_eq_of_eigen K (k+1) p (p+1) (by omega) hpure,
    isolateWeight_eq_of_eigen K (k+1) p p (by omega) mpure]
  simp [minus]

private theorem chartDbar_add (f h : AbelianCover g → Alt k (AbelianCover g))
    {x : AbelianCover g} (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    chartDbar (f+h) x = chartDbar f x + chartDbar h x := by
  unfold chartDbar
  rw [fderiv_add hf hh]
  have h' : DerivativeTypes.minusPart (fderiv ℝ f x + fderiv ℝ h x) =
      DerivativeTypes.minusPart (fderiv ℝ f x) +
      DerivativeTypes.minusPart (fderiv ℝ h x) := by
    ext u
    simp [DerivativeTypes.minusPart, smul_add]
    abel
  rw [h', ContinuousAlternatingMap.alternatizeUncurryFin_add]

private theorem chartDbar_finset_sum {I : Type*} (s : Finset I)
    (f : I → AbelianCover g → Alt k (AbelianCover g)) {x : AbelianCover g}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    chartDbar (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, chartDbar (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext v
    simp [chartDbar, DerivativeTypes.minusPart, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [show (fun y => f i y + ∑ j ∈ s, f j y) =
      f i + (fun y => ∑ j ∈ s, f j y) from rfl,
      chartDbar_add _ _ hfi (DifferentiableAt.fun_sum hfs), ih hfs]

private theorem chartDbar_smul_const (c : ℂ) {f : AbelianCover g → Alt k (AbelianCover g)}
    {x : AbelianCover g} (hf : DifferentiableAt ℝ f x) :
    chartDbar (fun y => c • f y) x = c • chartDbar f x := by
  unfold chartDbar
  change ContinuousAlternatingMap.alternatizeUncurryFin
    (DerivativeTypes.minusPart (fderiv ℝ (c • f) x)) = _
  rw [fderiv_const_smul hf]
  have h : DerivativeTypes.minusPart (c • fderiv ℝ f x) =
      c • DerivativeTypes.minusPart (fderiv ℝ f x) := by
    ext u
    simp [DerivativeTypes.minusPart, smul_add, smul_comm c]
  rw [h]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- A globally smooth pure covector field on the affine cover has exactly
the same differential as its form on the zero-lattice quotient. -/
private theorem zeroLatticeDbar_lift
    (f : AbelianCover g → Alt k (AbelianCover g)) (hf : ContDiff ℝ ∞ f)
    {p : ℕ} (hp : p ≤ k) (hK : ∀ y, K (f y) = weight k p • f y) :
    let a : TorusSmoothForm (⊥ : Submodule ℤ (AbelianCover g)) k :=
      TorusSmoothForm.ofPeriodic f hf (fun v hv y => by
        have hv' : v = 0 := by simpa using hv
        rw [hv', add_zero])
    (TorusDolbeault.dTypeMinus p a).lift = chartDbar f := by
  dsimp only
  funext x
  rw [TorusDolbeault.dTypeMinus_eq_projection, TorusDolbeault.lift_formWeightPart,
    Function.comp_apply, TorusSmoothForm.lift_exteriorD, TorusSmoothForm.lift_ofPeriodic]
  exact (chartDbar_eq_projection (hf.differentiable (by simp) x) hp hK).symm

/-- Local smooth pure germs admit globally smooth pure representatives
on the affine cover, by a scalar bump. This does not introduce a
fictitious global trivialization of the bundle. -/
private theorem exists_smooth_pure_germ
    (f : AbelianCover g → Alt k (AbelianCover g)) {p : ℕ} {x : AbelianCover g}
    {s : Set (AbelianCover g)} (hs : IsOpen s) (hx : x ∈ s)
    (hf : ContDiffOn ℝ ∞ f s) (hp : ∀ y, K (f y) = weight k p • f y) :
    ∃ h : AbelianCover g → Alt k (AbelianCover g),
      ContDiff ℝ ∞ h ∧ (∀ y, K (h y) = weight k p • h y) ∧ h =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs x hx
  let b : ContDiffBump x := ⟨r/4, r/2, by linarith, by linarith⟩
  let h : AbelianCover g → Alt k (AbelianCover g) := fun y => b y • f y
  have hsupport : tsupport (b : AbelianCover g → ℝ) ⊆ s := by
    rw [b.tsupport_eq]
    intro y hy
    apply hsub
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by change r/2 < r; linarith)
  refine ⟨h, contDiff_iff_contDiffAt.2 (fun y => ?_), fun y => ?_, ?_⟩
  · by_cases hy : y ∈ s
    · exact b.contDiffAt.smul (hf.contDiffAt (hs.mem_nhds hy))
    · have hyn : y ∉ tsupport (b : AbelianCover g → ℝ) := fun ht => hy (hsupport ht)
      have hn : (tsupport (b : AbelianCover g → ℝ))ᶜ ∈ 𝓝 y :=
        (show IsClosed (tsupport (b : AbelianCover g → ℝ)) from isClosed_closure).isOpen_compl.mem_nhds hyn
      have he : h =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hn] with z hz
        have hz' : b z = 0 := by
          by_contra h'
          exact hz (subset_tsupport _ h')
        simp [h, hz']
      exact contDiffAt_const.congr_of_eventuallyEq he
  · simp only [h, ← algebraMap_smul ℂ (b y), map_smul, hp]
    exact smul_comm _ _ _
  · filter_upwards [b.eventuallyEq_one] with y hy
    change b y = 1 at hy
    simp [h, hy]

/-- The affine antiholomorphic differential squares to zero on an
actual smooth pure germ. -/
private theorem chartDbar_squared
    (f : AbelianCover g → Alt k (AbelianCover g)) {p : ℕ} {x : AbelianCover g}
    {s : Set (AbelianCover g)} (hs : IsOpen s) (hx : x ∈ s) (hp : p ≤ k)
    (hf : ContDiffOn ℝ ∞ f s) (hK : ∀ y, K (f y) = weight k p • f y) :
    chartDbar (chartDbar f) x = 0 := by
  obtain ⟨h, hh, hKh, he⟩ := exists_smooth_pure_germ f hs hx hf hK
  have hd : chartDbar f =ᶠ[𝓝 x] chartDbar h := by
    filter_upwards [he.symm.eventuallyEq_nhds] with y hy
    exact chartDbar_congr hy
  rw [chartDbar_congr hd]
  let a : TorusSmoothForm (⊥ : Submodule ℤ (AbelianCover g)) k :=
    TorusSmoothForm.ofPeriodic h hh (fun v hv y => by
      have hv' : v = 0 := by simpa using hv
      rw [hv', add_zero])
  have heq : (TorusDolbeault.dTypeMinus p a).lift = chartDbar h :=
    zeroLatticeDbar_lift h hh hp hKh
  rw [← heq]
  have hd2 := zeroLatticeDbar_lift (TorusDolbeault.dTypeMinus p a).lift
    (TorusSmoothForm.lift_contDiff _) (p := p) (by omega)
    (TorusDolbeault.dTypeMinus_weight p a)
  let b := TorusDolbeault.dTypeMinus p a
  have hb : TorusSmoothForm.ofPeriodic b.lift b.lift_contDiff
      (fun v hv y => by
        have hv' : v = 0 := by simpa using hv
        rw [hv', add_zero]) = b := by
    apply TorusSmoothForm.ext_of_lift
    rw [TorusSmoothForm.lift_ofPeriodic]
  change (TorusDolbeault.dTypeMinus p _).lift = _ at hd2
  rw [hb] at hd2
  rw [← hd2, TorusDolbeault.dTypeMinus_squared p hp a]
  · rw [TorusSmoothForm.lift_zero]
    rfl
  · intro y
    change K (a.lift y) = _
    rw [TorusSmoothForm.lift_ofPeriodic]
    exact hKh y

/-- Local differential of the lift of an actual pure torus form. -/
private theorem chartDbar_torusLift {L : Submodule ℤ (AbelianCover g)} [DiscreteTopology L]
    (a : TorusSmoothForm L k) {p : ℕ} (hp : p ≤ k)
    (hK : ∀ y, K (a.lift y) = weight k p • a.lift y) :
    (TorusDolbeault.dTypeMinus p a).lift = chartDbar a.lift := by
  funext x
  rw [TorusDolbeault.dTypeMinus_eq_projection, TorusDolbeault.lift_formWeightPart,
    Function.comp_apply, TorusSmoothForm.lift_exteriorD]
  exact (chartDbar_eq_projection (a.lift_contDiff.differentiable (by simp) x) hp hK).symm

end LocalDolbeaultCalculus


section EntryCalculus

variable {g : ℕ} (L : Submodule ℤ (AbelianCover g)) [DiscreteTopology L]
attribute [local instance] torusChartedSpace torus_isRealManifold

variable (E₀ : ComplexTorus L → Type)
  [TopologicalSpace (Bundle.TotalSpace (Fin 4 → ℂ) E₀)]
  [∀ x, TopologicalSpace (E₀ x)]
  [∀ x, AddCommGroup (E₀ x)]
  [∀ x, Module ℂ (E₀ x)]
  [∀ x, Module ℝ (E₀ x)]
  [∀ x, IsScalarTower ℝ ℂ (E₀ x)]
  [FiberBundle (Fin 4 → ℂ) E₀]
  [VectorBundle ℂ (Fin 4 → ℂ) E₀]

/-- Matrix of the actual fiber endomorphism in the given native frame. -/
private def nativeEndMatrix (x₀ x : ComplexTorus L) (T : E₀ x →ₗ[ℂ] E₀ x) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let e := trivializationAt (Fin 4 → ℂ) E₀ x₀
  LinearMap.toMatrix' ((e.continuousLinearMapAt ℂ x).toLinearMap.comp
    (T.comp (e.symmL ℂ x).toLinearMap))

omit [DiscreteTopology L] in
private theorem nativeEndMatrix_apply (x₀ x : ComplexTorus L) (T : E₀ x →ₗ[ℂ] E₀ x)
    (a b : Fin 4) :
    nativeEndMatrix L E₀ x₀ x T a b = trivEntryLM L E₀ x₀ x a b T := by
  unfold nativeEndMatrix trivEntryLM
  rw [LinearMap.toMatrix'_apply]
  rfl

omit [DiscreteTopology L] [∀ x, Module ℝ (E₀ x)] [∀ x, IsScalarTower ℝ ℂ (E₀ x)] in
private theorem nativeEndMatrix_mul {x₀ x : ComplexTorus L}
    (hx : x ∈ (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet)
    (T S : E₀ x →ₗ[ℂ] E₀ x) :
    nativeEndMatrix L E₀ x₀ x (T*S) =
      nativeEndMatrix L E₀ x₀ x T * nativeEndMatrix L E₀ x₀ x S := by
  unfold nativeEndMatrix
  rw [← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  ext v
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Module.End.mul_apply]
  rw [(trivializationAt (Fin 4 → ℂ) E₀ x₀).symmL_continuousLinearMapAt hx]

omit [DiscreteTopology L] [∀ x, Module ℝ (E₀ x)] [∀ x, IsScalarTower ℝ ℂ (E₀ x)] in
private theorem nativeEndMatrix_id {x₀ x : ComplexTorus L}
    (hx : x ∈ (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet) :
    nativeEndMatrix L E₀ x₀ x LinearMap.id = 1 := by
  unfold nativeEndMatrix
  rw [← LinearMap.toMatrix'_id]
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply]
  exact (trivializationAt (Fin 4 → ℂ) E₀ x₀).continuousLinearMapAt_symmL (R := ℂ) hx v

omit [DiscreteTopology L] [∀ x, Module ℝ (E₀ x)] [∀ x, IsScalarTower ℝ ℂ (E₀ x)] in
private theorem nativeEndMatrix_injective {x₀ x : ComplexTorus L}
    (hx : x ∈ (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet) :
    Function.Injective (nativeEndMatrix L E₀ x₀ x) := by
  intro T S h
  unfold nativeEndMatrix at h
  have h' := LinearMap.toMatrix'.injective h
  let e := trivializationAt (Fin 4 → ℂ) E₀ x₀
  apply LinearMap.ext
  intro v
  have hval := DFunLike.congr_fun h' (e.continuousLinearMapAt ℂ x v)
  change e.continuousLinearMapAt ℂ x (T (e.symmL ℂ x
      (e.continuousLinearMapAt ℂ x v))) = e.continuousLinearMapAt ℂ x
      (S (e.symmL ℂ x (e.continuousLinearMapAt ℂ x v))) at hval
  rw [e.symmL_continuousLinearMapAt hx] at hval
  have hv := congrArg (e.symmL ℂ x) hval
  simpa only [e.symmL_continuousLinearMapAt hx] using hv

omit [DiscreteTopology L] [∀ x, Module ℝ (E₀ x)] [∀ x, IsScalarTower ℝ ℂ (E₀ x)] in
private theorem nativeEndMatrix_zero (x₀ x : ComplexTorus L) :
    nativeEndMatrix L E₀ x₀ x 0 = 0 := by
  unfold nativeEndMatrix
  simp

omit [DiscreteTopology L] in
private theorem entryAlt_scalarId {k : ℕ} (u : Alt k (AbelianCover g))
    (x₀ : ComplexTorus L) (a b : Fin 4) (y : AbelianCover g)
    (hy : (QuotientAddGroup.mk y : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet) :
    entryAlt L E₀ x₀ a b (rawScalarIdForm L E₀ u) y =
      if a = b then u else 0 := by
  classical
  ext v
  let x : ComplexTorus L := QuotientAddGroup.mk y
  let e := trivializationAt (Fin 4 → ℂ) E₀ x₀
  change (e.continuousLinearMapAt ℂ x
    ((u v) • e.symmL ℂ x (Pi.single b (1 : ℂ)))) a = _
  rw [map_smul, e.continuousLinearMapAt_symmL hy]
  by_cases hab : a=b
  · subst b
    simp
  · simp [hab]

omit [DiscreteTopology L] in
/-- Scalar invariant forms tensored with the actual identity are smooth
and pure in every native frame. -/
theorem rawScalarIdForm_mem_pure {p q : ℕ} (u : torusPureCovectors (E := AbelianCover g) p q) :
    rawScalarIdForm L E₀ u.val ∈ BundleEndPureForm L E₀ p q := by
  refine ⟨fun x₀ a b => ?_, fun x v t => ?_⟩
  · apply contDiffOn_const.congr
    intro y hy
    exact entryAlt_scalarId L E₀ u.val x₀ a b y hy
  · have hK := (mem_torusPureCovectors_iff p q u.val).1 u.property
    have h := (hodgeWeight_iff_rotationCharacter u.val p).1 hK v t
    change (u.val (rotateSlots v t)) • (LinearMap.id : E₀ x →ₗ[ℂ] E₀ x) =
      Complex.exp (t • weight (p+q) p) • ((u.val v) • LinearMap.id)
    rw [h, mul_smul]

omit [DiscreteTopology L] in
/-- Elementary slot maps are dual to native entry extraction. -/
private theorem elemEndLM_entry (x : ComplexTorus L) (a b r s : Fin 4) (z : ℂ) :
    trivEntryLM L E₀ x x a b (elemEndLM L E₀ x r s z) =
      if a=r ∧ b=s then z else 0 := by
  classical
  let e := trivializationAt (Fin 4 → ℂ) E₀ x
  have hx := mem_baseSet_trivializationAt (Fin 4 → ℂ) E₀ x
  change (e.continuousLinearMapAt ℂ x
      (z • e.symmL ℂ x
        (Matrix.toLin' (singleMatrix4 r s 1)
          (e.continuousLinearMapAt ℂ x (e.symmL ℂ x (Pi.single b 1)))))) a = _
  rw [e.continuousLinearMapAt_symmL hx, map_smul, e.continuousLinearMapAt_symmL hx]
  simp [Pi.smul_apply, Matrix.toLin'_apply, singleMatrix4,
    Matrix.of_apply, eq_comm, mul_ite]

omit [DiscreteTopology L] in
/-- The native differential in its defining frame is the scalar
antiholomorphic differential applied to each matrix entry. -/
private theorem bundleEndD_entry_center {p q : ℕ} (η : BundleEndPureForm L E₀ p q)
    (x : ComplexTorus L) (a b : Fin 4) (v : Fin ((p+q)+1) → AbelianCover g) :
    trivEntryLM L E₀ x x a b (bundleEndDolbeaultD L E₀ p q η x v) =
      chartDbar (entryAlt L E₀ x a b η.val) (Quotient.out x) v := by
  classical
  unfold bundleEndDolbeaultD chartDbar
  simp only [LinearMap.coe_mk, AddHom.coe_mk, sum_apply,
    LinearMap.compAlternatingMap_apply, map_sum, elemEndLM_entry]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

omit [DiscreteTopology L] in
private theorem bundleEndD_eq_zero_iff_center {p q : ℕ} (η : BundleEndPureForm L E₀ p q) :
    bundleEndDolbeaultD L E₀ p q η = 0 ↔
      ∀ (x : ComplexTorus L) (a b : Fin 4),
        chartDbar (entryAlt L E₀ x a b η.val) (Quotient.out x) = 0 := by
  constructor
  · intro h x a b
    ext v
    rw [← bundleEndD_entry_center L E₀ η x a b v, h]
    simp
  · intro h
    funext x
    apply AlternatingMap.ext
    intro v
    apply nativeEndMatrix_injective L E₀ (mem_baseSet_trivializationAt (Fin 4 → ℂ) E₀ x)
    ext a b
    rw [nativeEndMatrix_apply, bundleEndD_entry_center L E₀ η x a b v, h x a b]
    simp [nativeEndMatrix_apply]

theorem rawScalarIdForm_D_zero {p q : ℕ} (u : torusPureCovectors (E := AbelianCover g) p q) :
    bundleEndDolbeaultD L E₀ p q
      ⟨rawScalarIdForm L E₀ u.val, rawScalarIdForm_mem_pure L E₀ u⟩ = 0 := by
  classical
  apply (bundleEndD_eq_zero_iff_center L E₀ _).2
  intro x a b
  have h : entryAlt L E₀ x a b (rawScalarIdForm L E₀ u.val) =ᶠ[𝓝 (Quotient.out x)]
      (fun _ => if a=b then u.val else 0) := by
    have hopen : IsOpen (QuotientAddGroup.mk ⁻¹'
        (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet : Set (AbelianCover g)) :=
      (trivializationAt (Fin 4 → ℂ) E₀ x).open_baseSet.preimage QuotientAddGroup.continuous_mk
    have hmem : Quotient.out x ∈ (QuotientAddGroup.mk ⁻¹'
        (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet : Set (AbelianCover g)) := by
      have hq : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) = x :=
        Quotient.out_eq x
      rw [Set.mem_preimage, hq]
      exact mem_baseSet_trivializationAt (Fin 4 → ℂ) E₀ x
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact entryAlt_scalarId L E₀ u.val x a b y hy
  rw [chartDbar_congr h]
  ext v
  simp [chartDbar, DerivativeTypes.minusPart, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

end EntryCalculus

section CyclePotentials

/-- A prescribed coboundary on a cycle with at least one omitted edge
always has vertex potentials. We use the omitted edge to make the sum
of the completed edge data zero; no graph-theoretic classification is
needed for this step. -/
theorem cycle_vertex_potentials {n : ℕ} (hn : 0 < n) (omitEdge : Fin n)
    (a : Fin n → ℂ) :
    ∃ b : Fin n → ℂ, ∀ i : Fin n, i ≠ omitEdge →
      b ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩ - b i = a i := by
  classical
  let a' : Fin n → ℂ :=
    fun i => if i = omitEdge then -∑ j ∈ Finset.univ.erase omitEdge, a j else a i
  have hsum : ∑ i, a' i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ omitEdge)]
    have h : ∑ i ∈ Finset.univ.erase omitEdge, a' i =
        ∑ i ∈ Finset.univ.erase omitEdge, a i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [a', (Finset.mem_erase.mp hi).1]
    rw [h]
    simp [a']
  let A : ℕ → ℂ := fun j => if hj : j < n then a' ⟨j,hj⟩ else 0
  let b : Fin n → ℂ := fun i => ∑ j ∈ Finset.range i.val, A j
  refine ⟨b, fun i hi => ?_⟩
  have hAi : A i.val = a i := by simp [A, a', hi, i.isLt]
  have hsum' : ∑ j ∈ Finset.range n, A j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [A, Fin.isLt, dite_eq_left] using hsum
  by_cases hlt : i.val + 1 < n
  · simp only [b, Nat.mod_eq_of_lt hlt, Finset.sum_range_succ, add_sub_cancel_left, hAi]
  · have heq : i.val+1 = n := by omega
    have hlast : (∑ j ∈ Finset.range i.val, A j) + A i.val = 0 := by
      rwa [← Finset.sum_range_succ, heq]
    simp only [b, heq, Nat.mod_self, Finset.range_zero, Finset.sum_empty, zero_sub]
    rw [← hAi]
    exact neg_eq_of_add_eq_zero_right hlast

end CyclePotentials

end
end TruthMines.Results.WeakSemiregularityObstruction
