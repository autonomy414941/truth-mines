module

public import TruthMines.Results.WeakSemiregularityObstruction.Statement
public import TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelBundle
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVChernCharacter
public import TruthMines.Core.Geometry.Hodge.Semiregularity.ChernConnection
public import TruthMines.Core.Geometry.Hodge.Semiregularity.TorusComparison
import all TruthMines.Core.Geometry.Hodge.ChernWeil.ChernConnectionGeometry
import all TruthMines.Core.Geometry.Hodge.ChernWeil.HolomorphicChernTypes
import all TruthMines.Core.Geometry.Hodge.Semiregularity.Nonvanishing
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


private def affineSmoothForm (f : AbelianCover g → Alt k (AbelianCover g))
    (hf : ContDiff ℝ ∞ f) : TorusSmoothForm (⊥ : Submodule ℤ (AbelianCover g)) k :=
  TorusSmoothForm.ofPeriodic f hf (fun d hd y => by
    have h : d = 0 := by simpa using hd
    rw [h, add_zero])

@[simp] private theorem affineSmoothForm_lift (f : AbelianCover g → Alt k (AbelianCover g))
    (hf : ContDiff ℝ ∞ f) : (affineSmoothForm f hf).lift = f :=
  TorusSmoothForm.lift_ofPeriodic _ _ _

private theorem affineSmoothForm_pure (f : AbelianCover g → Alt k (AbelianCover g))
    (hf : ContDiff ℝ ∞ f) {p : ℕ} (hK : ∀ y, K (f y) = weight k p • f y) :
    affineSmoothForm f hf ∈ torusPureForms (⊥ : Submodule ℤ (AbelianCover g)) p := by
  apply (mem_torusPureForms_iff _ _ _).2
  intro y
  rw [affineSmoothForm_lift]
  exact hK y

/-- The local scalar Dolbeault wedge law, obtained by applying the
established global law to smooth germ representatives on the affine cover. -/
private theorem chartDbar_wedge {k l p r : ℕ}
    (f : AbelianCover g → Alt k (AbelianCover g))
    (h : AbelianCover g → Alt l (AbelianCover g)) {x : AbelianCover g}
    {s : Set (AbelianCover g)} (hs : IsOpen s) (hx : x ∈ s) (hp : p ≤ k) (hr : r ≤ l)
    (hf : ContDiffOn ℝ ∞ f s) (hh : ContDiffOn ℝ ∞ h s)
    (hKf : ∀ y, K (f y) = weight k p • f y)
    (hKh : ∀ y, K (h y) = weight l r • h y) :
    chartDbar (fun y => wedgeCovector (f y) (h y)) x =
      altDomCongr (Nat.add_right_comm k 1 l)
        (wedgeCovector (chartDbar f x) (h x)) +
      ((-1 : ℂ)^k) • altDomCongr (Nat.add_assoc k l 1).symm
        (wedgeCovector (f x) (chartDbar h x)) := by
  obtain ⟨f',hf',hKf',ef⟩ := exists_smooth_pure_germ f hs hx hf hKf
  obtain ⟨h',hh',hKh',eh⟩ := exists_smooth_pure_germ h hs hx hh hKh
  have ew : (fun y => wedgeCovector (f' y) (h' y)) =ᶠ[𝓝 x]
      (fun y => wedgeCovector (f y) (h y)) := by
    filter_upwards [ef,eh] with y hy hy'
    rw [hy,hy']
  rw [← chartDbar_congr ew, ← chartDbar_congr ef, ← chartDbar_congr eh,
    ← ef.eq_of_nhds, ← eh.eq_of_nhds]
  let a := affineSmoothForm f' hf'
  let b := affineSmoothForm h' hh'
  have ha := affineSmoothForm_pure f' hf' hKf'
  have hb := affineSmoothForm_pure h' hh' hKh'
  let ab := TorusSmoothForm.wedge (⊥ : Submodule ℤ (AbelianCover g)) a b
  have hab : ab ∈ torusPureForms (⊥ : Submodule ℤ (AbelianCover g)) (p+r) :=
    TorusSmoothForm.wedge_mem_pure _ ha hb
  have hDab := chartDbar_torusLift ab (show p+r ≤ k+l by omega)
    ((mem_torusPureForms_iff _ _ _).1 hab)
  have hDa := chartDbar_torusLift a hp ((mem_torusPureForms_iff _ _ _).1 ha)
  have hDb := chartDbar_torusLift b hr ((mem_torusPureForms_iff _ _ _).1 hb)
  have haf : a.lift = f' := affineSmoothForm_lift _ _
  have hbf : b.lift = h' := affineSmoothForm_lift _ _
  have habf : ab.lift = fun y => wedgeCovector (f' y) (h' y) := by
    funext y
    change (TorusSmoothForm.wedge _ a b).lift y = _
    rw [TorusSmoothForm.lift_wedge, haf, hbf]
  ext v
  have H := congrArg (fun z : TorusSmoothForm (⊥ : Submodule ℤ (AbelianCover g)) (k+l+1) =>
    z.lift x v) (TorusDolbeault.dTypeMinus_wedge (⊥ : Submodule ℤ (AbelianCover g)) hp hr a ha b hb)
  change (TorusDolbeault.dTypeMinus (p+r) ab).lift x v = _ at H
  rw [hDab] at H
  simp only [TorusSmoothForm.lift_add, TorusSmoothForm.lift_smul,
    TorusSmoothForm.lift_castForm_apply, TorusSmoothForm.lift_wedge, Pi.add_apply,
    Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply] at H
  rw [hDa, hDb, haf, hbf, habf] at H
  exact H

/-- Holomorphic interior anticommutes with the local Dolbeault derivative. -/
private theorem chartDbar_holoInterior {k p : ℕ}
    (f : AbelianCover g → Alt (k+1) (AbelianCover g))
    (z : AbelianCover g) {x : AbelianCover g}
    {s : Set (AbelianCover g)} (hs : IsOpen s) (hx : x ∈ s) (hp : p ≤ k)
    (hf : ContDiffOn ℝ ∞ f s)
    (hK : ∀ y, K (f y) = weight (k+1) (p+1) • f y) :
    chartDbar (fun y => holomorphicInterior z (f y)) x =
      (-1 : ℂ) • holomorphicInterior z (chartDbar f x) := by
  obtain ⟨f',hf',hKf',ef⟩ := exists_smooth_pure_germ f hs hx hf hK
  have ei : (fun y => holomorphicInterior z (f' y)) =ᶠ[𝓝 x]
      (fun y => holomorphicInterior z (f y)) := by
    filter_upwards [ef] with y hy
    rw [hy]
  rw [← chartDbar_congr ei, ← chartDbar_congr ef]
  let a := affineSmoothForm f' hf'
  have ha := affineSmoothForm_pure f' hf' hKf'
  let b := holomorphicInteriorForm (⊥ : Submodule ℤ (AbelianCover g)) z a
  have hb : b ∈ torusPureForms (⊥ : Submodule ℤ (AbelianCover g)) p :=
    holomorphicInteriorForm_mem_pure _ z ha
  have hDa := chartDbar_torusLift a (Nat.succ_le_succ hp) ((mem_torusPureForms_iff _ _ _).1 ha)
  have hDb := chartDbar_torusLift b hp ((mem_torusPureForms_iff _ _ _).1 hb)
  have haf : a.lift = f' := affineSmoothForm_lift _ _
  have hbf : b.lift = fun y => holomorphicInterior z (f' y) := by
    funext y
    change (holomorphicInteriorForm _ z a).lift y = _
    rw [lift_holomorphicInteriorForm, haf]
  have H := congrArg (fun z : TorusSmoothForm (⊥ : Submodule ℤ (AbelianCover g)) (k+1) =>
    z.lift x) (TorusDolbeault.dTypeMinus_holomorphicInteriorForm (⊥ : Submodule ℤ (AbelianCover g)) hp z a ha)
  change (TorusDolbeault.dTypeMinus p b).lift x = _ at H
  rw [hDb, TorusSmoothForm.lift_smul, Pi.smul_apply, lift_holomorphicInteriorForm, hDa,
    haf, hbf] at H
  exact H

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

omit [DiscreteTopology L] in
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


/-- Local smoothness and the circle character of a raw endomorphism
form, with the total degree left uncast. In bidegree (p,q) this is
definitionally the carrier of BundleEndPureForm. -/
private def rawEndSmoothPure {k : ℕ} (p : ℕ) (η : RawEndForm L E₀ k) : Prop :=
    (∀ (x₀ : ComplexTorus L) (a b : Fin 4),
      ContDiffOn ℝ ∞ (entryAlt L E₀ x₀ a b η)
        (QuotientAddGroup.mk ⁻¹' (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet)) ∧
    (∀ (x : ComplexTorus L) (v : Fin k → AbelianCover g) (t : ℝ),
      η x (rotateSlots v t) = Complex.exp (t • weight k p) • η x v)

private def rawEndCenterClosed {k : ℕ} (η : RawEndForm L E₀ k) : Prop :=
    ∀ (x : ComplexTorus L) (a b : Fin 4),
      chartDbar (entryAlt L E₀ x a b η) (Quotient.out x) = 0

omit [DiscreteTopology L] in
private theorem entryAlt_rawWeight {k p : ℕ} {η : RawEndForm L E₀ k}
    (hη : rawEndSmoothPure L E₀ p η)
    (x₀ : ComplexTorus L) (a b : Fin 4) (y : AbelianCover g) :
    K (entryAlt L E₀ x₀ a b η y) = weight k p • entryAlt L E₀ x₀ a b η y := by
  apply (hodgeWeight_iff_rotationCharacter _ p).2
  intro v t
  change (trivEntryLM L E₀ x₀ (QuotientAddGroup.mk y) a b)
    (η (QuotientAddGroup.mk y) (rotateSlots v t)) =
      Complex.exp (t • weight k p) * ((entryAlt L E₀ x₀ a b η y) v)
  rw [hη.2]
  dsimp only [trivEntryLM, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  rfl

omit [DiscreteTopology L] in
private theorem rawEndRotation_of_entries {k p : ℕ} (η : RawEndForm L E₀ k)
    (h : ∀ x a b, K (entryAlt L E₀ x a b η (Quotient.out x)) =
      weight k p • entryAlt L E₀ x a b η (Quotient.out x)) :
    ∀ (x : ComplexTorus L) (v : Fin k → AbelianCover g) (t : ℝ),
      η x (rotateSlots v t) = Complex.exp (t • weight k p) • η x v := by
  intro x v t
  apply nativeEndMatrix_injective L E₀ (mem_baseSet_trivializationAt (Fin 4 → ℂ) E₀ x)
  ext a b
  simp only [nativeEndMatrix_apply]
  have hx : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) = x := Quotient.out_eq x
  have H := (hodgeWeight_iff_rotationCharacter _ p).1 (h x a b) v t
  change (trivEntryLM L E₀ x (QuotientAddGroup.mk (Quotient.out x)) a b)
    (η (QuotientAddGroup.mk (Quotient.out x)) (rotateSlots v t)) =
      Complex.exp (t • weight k p) *
      (trivEntryLM L E₀ x (QuotientAddGroup.mk (Quotient.out x)) a b)
        (η (QuotientAddGroup.mk (Quotient.out x)) v) at H
  rw [hx] at H
  rw [H]
  dsimp only [trivEntryLM, LinearMap.coe_mk, AddHom.coe_mk]
  simp [LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]

omit [DiscreteTopology L] in
/-- The frozen shuffle product becomes the scalar exterior product and
matrix multiplication in the given frame. -/
private theorem entryAlt_rawEndWedge {k l : ℕ} (x₀ : ComplexTorus L)
    (a b : Fin 4) (η : RawEndForm L E₀ k) (ξ : RawEndForm L E₀ l)
    (y : AbelianCover g)
    (hy : (QuotientAddGroup.mk y : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet) :
    entryAlt L E₀ x₀ a b (rawEndWedge L E₀ η ξ) y =
      ∑ d : Fin 4, wedgeCovector (entryAlt L E₀ x₀ a d η y)
        (entryAlt L E₀ x₀ d b ξ y) := by
  classical
  let x : ComplexTorus L := QuotientAddGroup.mk y
  ext v
  change (trivEntryLM L E₀ x₀ x a b) (rawEndWedge L E₀ η ξ x v) =
    (∑ d : Fin 4, wedgeCovector (entryAlt L E₀ x₀ a d η y)
        (entryAlt L E₀ x₀ d b ξ y)) v
  rw [ContinuousAlternatingMap.sum_apply]
  change (trivEntryLM L E₀ x₀ x a b)
    ((LinearMap.mul' ℝ (E₀ x →ₗ[ℂ] E₀ x)).compAlternatingMap
      (((η x).domCoprod (ξ x)).domDomCongr finSumFinEquiv) v) =
    ∑ d : Fin 4, wedgeAlt (entryAlt L E₀ x₀ a d η y)
      (entryAlt L E₀ x₀ d b ξ y) v
  simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, sum_apply, map_sum, wedgeAlt]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  induction q using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      LinearMap.mul'_apply, map_zsmul_unit]
    rw [← Finset.smul_sum]
    apply congrArg ((Equiv.Perm.sign σ) • ·)
    rw [← nativeEndMatrix_apply, nativeEndMatrix_mul L E₀ hy, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro d _
    rw [nativeEndMatrix_apply, nativeEndMatrix_apply]
    rfl

set_option maxHeartbeats 650000 in
omit [DiscreteTopology L] in
private theorem rawEndWedge_smoothPure {k l p r : ℕ}
    {η : RawEndForm L E₀ k} {ξ : RawEndForm L E₀ l}
    (hη : rawEndSmoothPure L E₀ p η) (hξ : rawEndSmoothPure L E₀ r ξ) :
    rawEndSmoothPure L E₀ (p+r) (rawEndWedge L E₀ η ξ) := by
  refine ⟨fun x₀ a b => ?_, ?_⟩
  · let S := (QuotientAddGroup.mk : AbelianCover g → ComplexTorus L) ⁻¹'
      (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet
    have hs : ContDiffOn ℝ ∞ (fun y => ∑ d : Fin 4,
      wedgeCovector (entryAlt L E₀ x₀ a d η y) (entryAlt L E₀ x₀ d b ξ y)) S := by
      apply ContDiffOn.sum
      intro d _
      have hprod : ContDiffOn ℝ ∞ (fun y : AbelianCover g =>
        (entryAlt L E₀ x₀ a d η y, entryAlt L E₀ x₀ d b ξ y)) S :=
        (hη.1 x₀ a d).prodMk (hξ.1 x₀ d b)
      have hw := contDiff_wedgeCovector (E := AbelianCover g) k l
      have hcomp := hw.comp_contDiffOn hprod
      exact hcomp.congr (fun y _ => rfl)
    exact hs.congr (fun y hy => entryAlt_rawEndWedge L E₀ x₀ a b η ξ y hy)
  · apply rawEndRotation_of_entries L E₀
    intro x a b
    have hx : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) = x := Quotient.out_eq x
    have hy : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) ∈
        (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet :=
      hx.symm ▸ mem_baseSet_trivializationAt (Fin 4 → ℂ) E₀ x
    rw [entryAlt_rawEndWedge L E₀ x a b η ξ _ hy, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro d _
    exact Semiregularity.Forms.Filtered.wedge_eigen
      (entryAlt_rawWeight L E₀ hη x a d (Quotient.out x))
      (entryAlt_rawWeight L E₀ hξ x d b (Quotient.out x))

omit [DiscreteTopology L] in
private theorem rawEndWedge_centerClosed {k l p r : ℕ}
    {η : RawEndForm L E₀ k} {ξ : RawEndForm L E₀ l}
    (hp : p ≤ k) (hr : r ≤ l)
    (hη : rawEndSmoothPure L E₀ p η) (hξ : rawEndSmoothPure L E₀ r ξ)
    (hcη : rawEndCenterClosed L E₀ η) (hcξ : rawEndCenterClosed L E₀ ξ) :
    rawEndCenterClosed L E₀ (rawEndWedge L E₀ η ξ) := by
  intro x a b
  let S := (QuotientAddGroup.mk : AbelianCover g → ComplexTorus L) ⁻¹'
    (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet
  have hS : IsOpen S := (trivializationAt (Fin 4 → ℂ) E₀ x).open_baseSet.preimage
    QuotientAddGroup.continuous_mk
  have hx : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) = x := Quotient.out_eq x
  have hy : Quotient.out x ∈ S := by
    change (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet
    rw [hx]
    exact mem_baseSet_trivializationAt _ _ _
  have he : entryAlt L E₀ x a b (rawEndWedge L E₀ η ξ) =ᶠ[𝓝 (Quotient.out x)]
      (fun y => ∑ d : Fin 4, wedgeCovector (entryAlt L E₀ x a d η y)
        (entryAlt L E₀ x d b ξ y)) := by
    filter_upwards [hS.mem_nhds hy] with y hy'
    exact entryAlt_rawEndWedge L E₀ x a b η ξ y hy'
  rw [chartDbar_congr he, chartDbar_finset_sum]
  · apply Finset.sum_eq_zero
    intro d _
    rw [chartDbar_wedge _ _ hS hy hp hr (hη.1 x a d) (hξ.1 x d b)
      (entryAlt_rawWeight L E₀ hη x a d) (entryAlt_rawWeight L E₀ hξ x d b),
      hcη x a d, hcξ x d b]
    have h0 : wedgeCovector (0 : Alt (k+1) (AbelianCover g))
        (entryAlt L E₀ x d b ξ (Quotient.out x)) = 0 := by
      change wedgeCovectorBilinear (E := AbelianCover g) (k+1) l 0 _ = _
      rw [map_zero]
      rfl
    have h1 : wedgeCovector (entryAlt L E₀ x a d η (Quotient.out x))
        (0 : Alt (l+1) (AbelianCover g)) = 0 := by
      change wedgeCovectorBilinear (E := AbelianCover g) k (l+1) _ 0 = _
      rw [map_zero]
    rw [h0,h1]
    ext v
    change (0 : ℂ) + (-1 : ℂ)^k * 0 = 0
    simp
  · intro d _
    exact ((contDiff_wedgeCovector k l).comp_contDiffOn
      ((hη.1 x a d).prodMk (hξ.1 x d b))).contDiffAt (hS.mem_nhds hy)
      |>.differentiableAt (by simp)


omit [DiscreteTopology L] in
private theorem entryAlt_rawEndHoloInterior {k : ℕ} (x₀ : ComplexTorus L)
    (a b : Fin 4) (η : RawEndForm L E₀ (k+1)) (z y : AbelianCover g) :
    entryAlt L E₀ x₀ a b (rawEndHoloInterior L E₀ z η) y =
      holomorphicInterior z (entryAlt L E₀ x₀ a b η y) := by
  ext v
  rw [holomorphicInterior_eq]
  change (trivEntryLM L E₀ x₀ (QuotientAddGroup.mk y) a b)
    ((1/2:ℂ) • ((η (QuotientAddGroup.mk y)).curryLeft z v -
      Complex.I • (η (QuotientAddGroup.mk y)).curryLeft (Complex.I • z) v)) = _
  dsimp only [trivEntryLM, LinearMap.coe_mk, AddHom.coe_mk]
  simp [AlternatingMap.curryLeft_apply_apply, map_smul, map_sub, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  rfl

omit [DiscreteTopology L] in
private theorem rawEndHoloInterior_smoothPure {k p : ℕ}
    {η : RawEndForm L E₀ (k+1)} (hη : rawEndSmoothPure L E₀ (p+1) η)
    (z : AbelianCover g) :
    rawEndSmoothPure L E₀ p (rawEndHoloInterior L E₀ z η) := by
  refine ⟨fun x₀ a b => ?_, ?_⟩
  · have he : entryAlt L E₀ x₀ a b (rawEndHoloInterior L E₀ z η) =
      fun y => holomorphicInterior z (entryAlt L E₀ x₀ a b η y) :=
        funext (entryAlt_rawEndHoloInterior L E₀ x₀ a b η z)
    rw [he]
    have hcomp := ((holomorphicInteriorCLM k z).restrictScalars ℝ).contDiff.comp_contDiffOn
      (hη.1 x₀ a b)
    apply hcomp.congr
    intro y hy
    exact (holomorphicInteriorCLM_apply k z (entryAlt L E₀ x₀ a b η y)).symm
  · apply rawEndRotation_of_entries L E₀
    intro x a b
    rw [entryAlt_rawEndHoloInterior]
    exact holomorphicInterior_weight _ p (entryAlt_rawWeight L E₀ hη x a b _) z

omit [DiscreteTopology L] in
private theorem rawEndHoloInterior_centerClosed {k p : ℕ}
    {η : RawEndForm L E₀ (k+1)} (hη : rawEndSmoothPure L E₀ (p+1) η)
    (hcη : rawEndCenterClosed L E₀ η) (hp : p ≤ k)
    (z : AbelianCover g) :
    rawEndCenterClosed L E₀ (rawEndHoloInterior L E₀ z η) := by
  intro x a b
  let S := (QuotientAddGroup.mk : AbelianCover g → ComplexTorus L) ⁻¹'
    (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet
  have hS : IsOpen S := (trivializationAt (Fin 4 → ℂ) E₀ x).open_baseSet.preimage
    QuotientAddGroup.continuous_mk
  have hx : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) = x := Quotient.out_eq x
  have hy : Quotient.out x ∈ S := by
    change (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet
    rw [hx]
    exact mem_baseSet_trivializationAt _ _ _
  have he : entryAlt L E₀ x a b (rawEndHoloInterior L E₀ z η) =
      fun y => holomorphicInterior z (entryAlt L E₀ x a b η y) :=
    funext (entryAlt_rawEndHoloInterior L E₀ x a b η z)
  rw [he, chartDbar_holoInterior _ _ hS hy hp (hη.1 x a b)
    (entryAlt_rawWeight L E₀ hη x a b), hcη x a b]
  exact by rw [← holomorphicInteriorCLM_apply, map_zero, smul_zero]

omit [DiscreteTopology L] [∀ x, Module ℝ (E₀ x)] [∀ x, IsScalarTower ℝ ℂ (E₀ x)] in
private theorem nativeEndMatrix_trace {x₀ x : ComplexTorus L}
    (hx : x ∈ (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet)
    (T : E₀ x →ₗ[ℂ] E₀ x) :
    Matrix.trace (nativeEndMatrix L E₀ x₀ x T) =
      LinearMap.trace ℂ (E₀ x) T := by
  let e := trivializationAt (Fin 4 → ℂ) E₀ x₀
  let φ : E₀ x ≃ₗ[ℂ] (Fin 4 → ℂ) :=
    (e.continuousLinearEquivAt ℂ x hx).toLinearEquiv
  let : Module.Free ℂ (E₀ x) := Module.Free.of_basis ((Pi.basisFun ℂ (Fin 4)).map φ.symm)
  let : Module.Finite ℂ (E₀ x) := Module.Finite.of_basis ((Pi.basisFun ℂ (Fin 4)).map φ.symm)
  have h : nativeEndMatrix L E₀ x₀ x T = LinearMap.toMatrix' (φ.conj T) := by
    unfold nativeEndMatrix
    apply congrArg LinearMap.toMatrix'
    apply LinearMap.ext
    intro v
    rw [LinearEquiv.conj_apply_apply]
    change e.continuousLinearMapAt ℂ x (T (e.symmL ℂ x v)) =
      (e.continuousLinearEquivAt ℂ x hx : E₀ x → Fin 4 → ℂ)
        (T (((e.continuousLinearEquivAt ℂ x hx).symm : (Fin 4 → ℂ) → E₀ x) v))
    rw [e.coe_continuousLinearEquivAt_eq hx, e.symm_continuousLinearEquivAt_eq hx]
  rw [h, ← LinearMap.toMatrix_eq_toMatrix', ← LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 4)),
    LinearMap.trace_conj']

omit [DiscreteTopology L] in
/-- The specified trace is equal to the diagonal sum in every native
trivialization on its base set. -/
private theorem rawEndTrace_eq_entries {k : ℕ} (η : RawEndForm L E₀ k)
    (x₀ : ComplexTorus L) (y : AbelianCover g)
    (hy : (QuotientAddGroup.mk y : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet) :
    rawEndTrace L E₀ η (QuotientAddGroup.mk y) =
      ∑ a : Fin 4, entryAlt L E₀ x₀ a a η y := by
  let x : ComplexTorus L := QuotientAddGroup.mk y
  ext v
  change (∑ a : Fin 4, (trivEntryLM L E₀ x x a a).compAlternatingMap (η x)) v =
    (∑ a : Fin 4, entryAlt L E₀ x₀ a a η y) v
  simp only [sum_apply, ContinuousAlternatingMap.sum_apply]
  change (∑ a : Fin 4, (trivEntryLM L E₀ x x a a) (η x v)) =
    ∑ a : Fin 4, (trivEntryLM L E₀ x₀ x a a) (η x v)
  simp only [← nativeEndMatrix_apply]
  change Matrix.trace (nativeEndMatrix L E₀ x x (η x v)) =
    Matrix.trace (nativeEndMatrix L E₀ x₀ x (η x v))
  rw [nativeEndMatrix_trace L E₀ (mem_baseSet_trivializationAt (Fin 4 → ℂ) E₀ x),
    nativeEndMatrix_trace L E₀ hy]

omit [DiscreteTopology L] in
private theorem rawEndTrace_contDiff {k p : ℕ} {η : RawEndForm L E₀ k}
    (hη : rawEndSmoothPure L E₀ p η) :
    ContDiff ℝ ∞ (fun y : AbelianCover g => rawEndTrace L E₀ η (QuotientAddGroup.mk y)) := by
  apply contDiff_iff_contDiffAt.2
  intro y
  let x : ComplexTorus L := QuotientAddGroup.mk y
  let S : Set (AbelianCover g) := QuotientAddGroup.mk ⁻¹'
      (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet
  have hS : IsOpen S := (trivializationAt (Fin 4 → ℂ) E₀ x).open_baseSet.preimage
    QuotientAddGroup.continuous_mk
  have hy : y ∈ S := mem_baseSet_trivializationAt (Fin 4 → ℂ) E₀ x
  apply (ContDiffAt.sum (fun a (_ : a ∈ Finset.univ) =>
    (hη.1 x a a).contDiffAt (hS.mem_nhds hy))).congr_of_eventuallyEq
  filter_upwards [hS.mem_nhds hy] with z hz
  exact rawEndTrace_eq_entries L E₀ η x z hz

omit [DiscreteTopology L] in
private theorem rawEndTrace_weight {k p : ℕ} {η : RawEndForm L E₀ k}
    (hη : rawEndSmoothPure L E₀ p η) (y : AbelianCover g) :
    K (rawEndTrace L E₀ η (QuotientAddGroup.mk y)) =
      weight k p • rawEndTrace L E₀ η (QuotientAddGroup.mk y) := by
  rw [rawEndTrace_eq_entries L E₀ η (QuotientAddGroup.mk y) y
      (mem_baseSet_trivializationAt _ _ _), map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact entryAlt_rawWeight L E₀ hη _ a a y


omit [DiscreteTopology L] [TopologicalSpace (TotalSpace (Fin 4 → ℂ) E₀)] [∀ x, TopologicalSpace (E₀ x)] [FiberBundle (Fin 4 → ℂ) E₀] [VectorBundle ℂ (Fin 4 → ℂ) E₀] in
private theorem rawEndCast_refl {k : ℕ} (η : RawEndForm L E₀ k) :
    rawEndCast L E₀ rfl η = η := by
  funext x
  apply AlternatingMap.ext
  intro v
  rfl

omit [DiscreteTopology L] in
private theorem rawEndCast_smoothPure {k l p : ℕ}
    (h : k = l) {η : RawEndForm L E₀ k} (hη : rawEndSmoothPure L E₀ p η) :
    rawEndSmoothPure L E₀ p (rawEndCast L E₀ h η) := by
  subst l
  rwa [rawEndCast_refl]

omit [DiscreteTopology L] in
private theorem rawEndCast_centerClosed {k l : ℕ}
    (h : k = l) {η : RawEndForm L E₀ k} (hη : rawEndCenterClosed L E₀ η) :
    rawEndCenterClosed L E₀ (rawEndCast L E₀ h η) := by
  subst l
  rwa [rawEndCast_refl]

/-- The scalar trace as an actual smooth periodic torus form. -/
private def rawTraceTorusForm {k p : ℕ} {η : RawEndForm L E₀ k}
    (hη : rawEndSmoothPure L E₀ p η) : TorusSmoothForm L k :=
  TorusSmoothForm.ofPeriodic
    (fun y => rawEndTrace L E₀ η (QuotientAddGroup.mk y))
    (rawEndTrace_contDiff L E₀ hη)
    (fun d hd y => by
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff d).2 hd, add_zero])

private theorem rawTraceTorusForm_lift {k p : ℕ} {η : RawEndForm L E₀ k}
    (hη : rawEndSmoothPure L E₀ p η) :
    (rawTraceTorusForm L E₀ hη).lift =
      fun y => rawEndTrace L E₀ η (QuotientAddGroup.mk y) :=
  TorusSmoothForm.lift_ofPeriodic _ _ _

private theorem rawTraceTorusForm_pure {k p : ℕ} {η : RawEndForm L E₀ k}
    (hη : rawEndSmoothPure L E₀ p η) :
    rawTraceTorusForm L E₀ hη ∈ torusPureForms L p := by
  apply (mem_torusPureForms_iff _ _ _).2
  intro y
  rw [rawTraceTorusForm_lift]
  exact rawEndTrace_weight L E₀ hη y

omit [DiscreteTopology L] in
private theorem chartDbar_trace_center {k p : ℕ} {η : RawEndForm L E₀ k}
    (hη : rawEndSmoothPure L E₀ p η) (x : ComplexTorus L) :
    chartDbar (fun y => rawEndTrace L E₀ η (QuotientAddGroup.mk y)) (Quotient.out x) =
      ∑ a : Fin 4, chartDbar (entryAlt L E₀ x a a η) (Quotient.out x) := by
  let S := (QuotientAddGroup.mk : AbelianCover g → ComplexTorus L) ⁻¹'
    (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet
  have hS : IsOpen S := (trivializationAt (Fin 4 → ℂ) E₀ x).open_baseSet.preimage
    QuotientAddGroup.continuous_mk
  have hx : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) = x := Quotient.out_eq x
  have hy : Quotient.out x ∈ S := by
    change (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet
    rw [hx]
    exact mem_baseSet_trivializationAt _ _ _
  have he : (fun y => rawEndTrace L E₀ η (QuotientAddGroup.mk y)) =ᶠ[𝓝 (Quotient.out x)]
      (fun y => ∑ a : Fin 4, entryAlt L E₀ x a a η y) := by
    filter_upwards [hS.mem_nhds hy] with y hy'
    exact rawEndTrace_eq_entries L E₀ η x y hy'
  rw [chartDbar_congr he, chartDbar_finset_sum]
  intro a _
  exact ((hη.1 x a a).contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)

private theorem rawTraceTorusForm_closed {p q : ℕ} {η : RawEndForm L E₀ (p+q)}
    (hη : rawEndSmoothPure L E₀ p η) (hcl : rawEndCenterClosed L E₀ η) :
    rawTraceTorusForm L E₀ hη ∈ torusDolbeaultClosed L p q := by
  refine (mem_torusDolbeaultClosed_iff _ _ _ _).2
    ⟨rawTraceTorusForm_pure L E₀ hη, ?_⟩
  let a := rawTraceTorusForm L E₀ hη
  apply TorusSmoothForm.ext_of_lift
  rw [chartDbar_torusLift a (Nat.le_add_right p q)
    ((mem_torusPureForms_iff _ _ _).1 (rawTraceTorusForm_pure L E₀ hη)),
    TorusSmoothForm.lift_zero, show a.lift = _ from rawTraceTorusForm_lift L E₀ hη]
  funext y
  let x : ComplexTorus L := QuotientAddGroup.mk y
  let z := Quotient.out x
  have hz : (QuotientAddGroup.mk z : ComplexTorus L) = x := Quotient.out_eq x
  let d := z-y
  have hd : d ∈ L := QuotientAddGroup.eq_iff_sub_mem.1 hz
  have hper : ∀ w : AbelianCover g,
      rawEndTrace L E₀ η (QuotientAddGroup.mk (w+d)) =
      rawEndTrace L E₀ η (QuotientAddGroup.mk w) := by
    intro w
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff d).2 hd, add_zero]
  let f := fun w : AbelianCover g => rawEndTrace L E₀ η (QuotientAddGroup.mk w)
  have hfd : fderiv ℝ f (y+d) = fderiv ℝ f y := by
    rw [← fderiv_comp_add_right, show (fun w => f (w+d)) = f from funext hper]
  have he : chartDbar f (y+d) = chartDbar f y := by
    unfold chartDbar
    rw [hfd]
  have hdy : y+d=z := by dsimp [d]; abel
  rw [hdy] at he
  change chartDbar f y = 0
  rw [← he]
  change chartDbar f (Quotient.out x) = 0
  rw [chartDbar_trace_center L E₀ hη x]
  exact Finset.sum_eq_zero (fun a _ => hcl x a a)

private def closedRaw (p q : ℕ) : Submodule ℂ (RawEndForm L E₀ (p+q)) :=
  LinearMap.range ((BundleEndPureForm L E₀ p q).subtype.comp
    (bundleEndDolbeaultClosed L E₀ p q).subtype)

omit [DiscreteTopology L] in
private theorem mem_closedRaw_iff {p q : ℕ} (η : RawEndForm L E₀ (p+q)) :
    η ∈ closedRaw L E₀ p q ↔
      rawEndSmoothPure L E₀ p η ∧ rawEndCenterClosed L E₀ η := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨a.val.property, ?_⟩
    apply (bundleEndD_eq_zero_iff_center L E₀ a.val).1
    exact a.property
  · rintro ⟨hp,hc⟩
    let a : BundleEndPureForm L E₀ p q := ⟨η,hp⟩
    have hcl : a ∈ bundleEndDolbeaultClosed L E₀ p q :=
      (bundleEndD_eq_zero_iff_center L E₀ a).2 hc
    exact ⟨⟨a,hcl⟩,rfl⟩

omit [DiscreteTopology L] in
private theorem rawScalarIdForm_mem_closedRaw {p q : ℕ}
    (u : torusPureCovectors (E := AbelianCover g) p q) :
    rawScalarIdForm L E₀ u.val ∈ closedRaw L E₀ p q :=
  ⟨⟨⟨_,rawScalarIdForm_mem_pure L E₀ u⟩,rawScalarIdForm_D_zero L E₀ u⟩,rfl⟩

private def oneZeroCovector {g : ℕ} : torusPureCovectors (E := AbelianCover g) 0 0 := by
  let u : Alt 0 (AbelianCover g) :=
    ContinuousAlternatingMap.constOfIsEmpty ℝ (AbelianCover g) (Fin 0) (1 : ℂ)
  refine ⟨u, (mem_torusPureCovectors_iff 0 0 u).2 ?_⟩
  apply (hodgeWeight_iff_rotationCharacter u 0).2
  intro v t
  have h : rotateSlots v t = v := Subsingleton.elim _ _
  rw [h]
  simp [weight]

omit [DiscreteTopology L] [TopologicalSpace (TotalSpace (Fin 4 → ℂ) E₀)] [∀ x, TopologicalSpace (E₀ x)] [FiberBundle (Fin 4 → ℂ) E₀] [VectorBundle ℂ (Fin 4 → ℂ) E₀] in
private theorem rawEndPower_zero_eq_scalar (A : RawEndForm L E₀ 2) :
    rawEndPower L E₀ A 0 = rawScalarIdForm L E₀ (oneZeroCovector (g := g)).val := by
  funext x
  apply AlternatingMap.ext
  intro v
  change (LinearMap.id : E₀ x →ₗ[ℂ] E₀ x) =
    (oneZeroCovector (g := g)).val v • LinearMap.id
  simp [oneZeroCovector]

omit [DiscreteTopology L] in
private theorem rawEndPower_smoothClosed (A : RawEndForm L E₀ 2)
    (hA : rawEndSmoothPure L E₀ 1 A) (hclA : rawEndCenterClosed L E₀ A) :
    ∀ n : ℕ, rawEndSmoothPure L E₀ n (rawEndPower L E₀ A n) ∧
      rawEndCenterClosed L E₀ (rawEndPower L E₀ A n) := by
  intro n
  induction n with
  | zero =>
    rw [rawEndPower_zero_eq_scalar]
    exact (mem_closedRaw_iff L E₀ _).1
      (rawScalarIdForm_mem_closedRaw L E₀ oneZeroCovector)
  | succ n ih =>
    exact ⟨rawEndWedge_smoothPure L E₀ ih.1 hA,
      rawEndWedge_centerClosed L E₀ (by omega) (by omega) ih.1 hA ih.2 hclA⟩

end EntryCalculus


section NativeChernClosedness

variable {g : ℕ} (L : Submodule ℤ (AbelianCover g)) [DiscreteTopology L]
attribute [local instance] torusChartedSpace torus_isRealManifold

local instance instTorusComplexManifoldSmoothD4' :
    IsManifold 𝓘(ℂ, AbelianCover g) ∞ (ComplexTorus L) :=
  haveI : IsManifold 𝓘(ℂ, AbelianCover g) (⊤ : ℕ∞ω) (ComplexTorus L) := torus_isManifold L
  IsManifold.of_le le_top

local instance {a b : Type*} [Fintype a] [Fintype b] :
    NormedAddCommGroup (AbelianCover g →L[ℝ] Matrix a b ℂ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (AbelianCover g) (Matrix a b ℂ)
    _ _ _ _ _ _ (RingHom.id ℝ) _

local instance {a b : Type*} [Fintype a] [Fintype b] :
    NormedSpace ℝ (AbelianCover g →L[ℝ] Matrix a b ℂ) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (AbelianCover g) (Matrix a b ℂ)
    _ _ _ _ _ _ (RingHom.id ℝ) _ ℝ _ _ _

local instance {a b : Type*} [Fintype a] [Fintype b] :
    IsNormableSpace ℝ (Matrix a b ℂ) :=
  ⟨⟨normSeminorm ℝ (Matrix a b ℂ), norm_withSeminorms ℝ (Matrix a b ℂ)⟩⟩

variable (E₀ : ComplexTorus L → Type)
  [TopologicalSpace (Bundle.TotalSpace (Fin 4 → ℂ) E₀)]
  [∀ x, TopologicalSpace (E₀ x)]
  [∀ x, AddCommGroup (E₀ x)]
  [∀ x, Module ℂ (E₀ x)]
  [∀ x, Module ℝ (E₀ x)]
  [∀ x, IsScalarTower ℝ ℂ (E₀ x)]
  [FiberBundle (Fin 4 → ℂ) E₀]
  [VectorBundle ℂ (Fin 4 → ℂ) E₀]
  [VectorBundle ℝ (Fin 4 → ℂ) E₀]
  [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)]
  [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (c : WeightedBundleCharts (E := AbelianCover g) (M := ComplexTorus L) (κ := Fin 4) E₀ ι)

private theorem period_fderiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : AbelianCover g → W} {d : AbelianCover g} (h : ∀ y, f (y+d) = f y) (y : AbelianCover g) :
    fderiv ℝ f (y+d) = fderiv ℝ f y := by
  rw [← fderiv_comp_add_right]
  congr 1
  exact funext h

private def coverGram (x₀ : ComplexTorus L) (y : AbelianCover g) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let U := c.frameInclusion (trivializationAt (Fin 4 → ℂ) E₀ x₀) (QuotientAddGroup.mk y)
  Uᴴ * U

omit [∀ x, Module ℝ (E₀ x)] [∀ x, IsScalarTower ℝ ℂ (E₀ x)] [VectorBundle ℝ (Fin 4 → ℂ) E₀] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] [DecidableEq ι] in
private theorem coverGram_eq_chartGram (x₀ x : ComplexTorus L) :
    c.chartGram (trivializationAt (Fin 4 → ℂ) E₀ x₀) x = coverGram L E₀ c x₀ := by
  unfold WeightedBundleCharts.chartGram coverGram
  rw [torus_chartAt_symm L x]

omit [∀ x, Module ℝ (E₀ x)] [∀ x, IsScalarTower ℝ ℂ (E₀ x)] [VectorBundle ℝ (Fin 4 → ℂ) E₀] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] [DecidableEq ι] in
private theorem coverGram_period (x₀ : ComplexTorus L) (d : AbelianCover g)
    (hd : d ∈ L) (y : AbelianCover g) :
    coverGram L E₀ c x₀ (y+d) = coverGram L E₀ c x₀ y := by
  unfold coverGram
  rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff d).2 hd, add_zero]

omit [∀ x, Module ℝ (E₀ x)] [∀ x, IsScalarTower ℝ ℂ (E₀ x)] [VectorBundle ℝ (Fin 4 → ℂ) E₀] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] [DecidableEq ι] in
private theorem coverChernCoeff_period (x₀ : ComplexTorus L) (d : AbelianCover g)
    (hd : d ∈ L) (y u : AbelianCover g) :
    chernConnectionCoeff (coverGram L E₀ c x₀)
      (fun z => (coverGram L E₀ c x₀ z)⁻¹) (y+d) u =
    chernConnectionCoeff (coverGram L E₀ c x₀)
      (fun z => (coverGram L E₀ c x₀ z)⁻¹) y u := by
  unfold chernConnectionCoeff partialFDeriv
  dsimp only
  rw [coverGram_period L E₀ c x₀ d hd y,
    period_fderiv (coverGram_period L E₀ c x₀ d hd) y]

omit [∀ x, Module ℝ (E₀ x)] [∀ x, IsScalarTower ℝ ℂ (E₀ x)] [VectorBundle ℝ (Fin 4 → ℂ) E₀] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] [DecidableEq ι] in
private theorem coverChernCurvature_period (x₀ : ComplexTorus L) (d : AbelianCover g)
    (hd : d ∈ L) (y u v : AbelianCover g) :
    chernLocalCurvature (coverGram L E₀ c x₀)
      (fun z => (coverGram L E₀ c x₀ z)⁻¹) (y+d) u v =
    chernLocalCurvature (coverGram L E₀ c x₀)
      (fun z => (coverGram L E₀ c x₀ z)⁻¹) y u v := by
  unfold chernLocalCurvature
  rw [period_fderiv (fun z => coverChernCoeff_period L E₀ c x₀ d hd z v) y,
    period_fderiv (fun z => coverChernCoeff_period L E₀ c x₀ d hd z u) y,
    coverChernCoeff_period L E₀ c x₀ d hd,
    coverChernCoeff_period L E₀ c x₀ d hd]

/-- The specified normalized curvature in a native holomorphic frame is
the local Chern curvature computed from the genuine weighted metric. -/
private theorem coverChernCurvature_entry (x₀ : ComplexTorus L) (y : AbelianCover g)
    (hy : (QuotientAddGroup.mk y : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet)
    (a b : Fin 4) (u v : AbelianCover g) :
    entryAlt L E₀ x₀ a b (atiyahCurvatureForm L E₀ c) y ![u,v] =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        chernLocalCurvature (coverGram L E₀ c x₀)
          (fun z => (coverGram L E₀ c x₀ z)⁻¹) y u v a b := by
  classical
  let e := trivializationAt (Fin 4 → ℂ) E₀ x₀
  let x : ComplexTorus L := QuotientAddGroup.mk y
  let z := chartAt (AbelianCover g) x x
  have hq : (QuotientAddGroup.mk z : ComplexTorus L) = x :=
    (congrFun (torus_chartAt_symm L x) z).symm.trans
      ((chartAt (AbelianCover g) x).left_inv (mem_chart_source (AbelianCover g) x))
  have hd : z-y ∈ L := QuotientAddGroup.eq_iff_sub_mem.1 hq
  have hz : y+(z-y)=z := by abel
  have hP := c.projectedChernCurvature_eval e hy u v
  dsimp only at hP
  rw [coverGram_eq_chartGram L E₀ c x₀ x] at hP
  have hper := coverChernCurvature_period L E₀ c x₀ (z-y) hd y u v
  rw [hz] at hper
  change c.projectedChernCurvature.map (evalForm x ![u,v]) =
    c.frameInclusion e x * chernLocalCurvature (coverGram L E₀ c x₀)
      (fun w => (coverGram L E₀ c x₀ w)⁻¹) z u v * c.frameRetraction e x at hP
  rw [hper] at hP
  let F : Matrix (ι × Fin 4) (ι × Fin 4) ℂ :=
    fun r s => (c.projectedChernCurvature r s).field x ![u,v]
  let R := c.frameRetraction e x
  let U := c.frameInclusion e x
  let B := chernLocalCurvature (coverGram L E₀ c x₀)
    (fun z => (coverGram L E₀ c x₀ z)⁻¹) y u v
  have hF : F = U*B*R := hP
  have hRU : R*U=1 := c.frameRetraction_mul_frameInclusion e hy
  have he : entryAlt L E₀ x₀ a b (atiyahCurvatureForm L E₀ c) y ![u,v] =
      (2*(Real.pi:ℂ)*Complex.I)⁻¹ * (R*F*U) a b := by
    change (trivEntryLM L E₀ x₀ x a b) ((atiyahCurvatureForm L E₀ c x) ![u,v]) = _
    unfold atiyahCurvatureForm
    simp only [sum_apply, map_sum]
    rw [Matrix.mul_assoc R F U]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    change (trivEntryLM L E₀ x₀ x a b)
      (weightedSlotEndLM L E₀ c x r s (F r s)) = _
    rw [weightedSlotEndLM_entry]
    change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * R a r * U s b * F r s =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (R a r * (F r s * U s b))
    ring
  have hmat : R*F*U = B := by
    calc
      _ = (R*U)*B*(R*U) := by rw [hF]; simp only [Matrix.mul_assoc]
      _ = B := by rw [hRU, Matrix.one_mul, Matrix.mul_one]
  rw [he, hmat]

private def matrixEntryRCLM (a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] ℂ :=
  ({toFun := fun m => m a b, map_add' := fun _ _ => rfl,
    map_smul' := fun _ _ => rfl} : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap

private def coverConnectionEntry (x₀ : ComplexTorus L) (a b : Fin 4)
    (y : AbelianCover g) : Alt 1 (AbelianCover g) :=
  WeightedBundleCharts.oneCovector ((matrixEntryRCLM a b).comp
    (chernConnectionOneForm (coverGram L E₀ c x₀)
      (fun z => (coverGram L E₀ c x₀ z)⁻¹) y))

omit [∀ x, Module ℝ (E₀ x)] [∀ x, IsScalarTower ℝ ℂ (E₀ x)] [VectorBundle ℝ (Fin 4 → ℂ) E₀] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] [DecidableEq ι] in
private theorem coverConnectionEntry_apply (x₀ : ComplexTorus L) (a b : Fin 4)
    (y : AbelianCover g) (v : Fin 1 → AbelianCover g) :
    coverConnectionEntry L E₀ c x₀ a b y v =
      chernConnectionCoeff (coverGram L E₀ c x₀)
        (fun z => (coverGram L E₀ c x₀ z)⁻¹) y (v 0) a b := by
  change chernConnectionOneForm (coverGram L E₀ c x₀)
    (fun z => (coverGram L E₀ c x₀ z)⁻¹) y (v 0) a b = _
  rw [chernConnectionOneForm_apply]

omit [∀ x, Module ℝ (E₀ x)] [∀ x, IsScalarTower ℝ ℂ (E₀ x)] [VectorBundle ℝ (Fin 4 → ℂ) E₀] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] [DecidableEq ι] in
private theorem coverConnectionEntry_weight (x₀ : ComplexTorus L) (a b : Fin 4)
    (y : AbelianCover g) :
    K (coverConnectionEntry L E₀ c x₀ a b y) =
      weight 1 1 • coverConnectionEntry L E₀ c x₀ a b y := by
  apply (hodgeWeight_iff_rotationCharacter _ 1).2
  intro v t
  rw [coverConnectionEntry_apply, coverConnectionEntry_apply]
  change chernConnectionCoeff (coverGram L E₀ c x₀)
    (fun z => (coverGram L E₀ c x₀ z)⁻¹) y ((Complex.exp (t • Complex.I)) • v 0) a b = _
  unfold chernConnectionCoeff partialFDeriv
  rw [DerivativeTypes.plusPart_complex_smul, Algebra.mul_smul_comm]
  have hw : weight 1 1 = Complex.I := by norm_num [weight]
  rw [hw]
  rfl

omit [∀ x, IsScalarTower ℝ ℂ (E₀ x)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] in
private theorem coverGram_smooth (x₀ : ComplexTorus L) (y : AbelianCover g)
    (hy : (QuotientAddGroup.mk y : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet) :
    ContDiffAt ℝ ∞ (coverGram L E₀ c x₀) y ∧
      ContDiffAt ℝ ∞ (fun z => (coverGram L E₀ c x₀ z)⁻¹) y := by
  have hu := frameInclusion_contDiffAt_cover L E₀ c x₀ y hy
  exact ⟨contDiffAt_gram hu, contDiffAt_gram_inverse hu _
    (c.frameRetraction_mul_frameInclusion (trivializationAt (Fin 4 → ℂ) E₀ x₀) hy)⟩

omit [∀ x, IsScalarTower ℝ ℂ (E₀ x)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] in
private theorem coverConnectionEntry_smooth (x₀ : ComplexTorus L) (a b : Fin 4)
    (y : AbelianCover g)
    (hy : (QuotientAddGroup.mk y : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet) :
    ContDiffAt ℝ ∞ (coverConnectionEntry L E₀ c x₀ a b) y := by
  obtain ⟨hh,hhi⟩ := coverGram_smooth L E₀ c x₀ y hy
  have h := contDiffAt_chernConnectionOneForm hh hhi
  exact WeightedBundleCharts.oneCovector.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
    (contDiffAt_const.clm_comp h : ContDiffAt ℝ ∞
      (fun z => (matrixEntryRCLM a b).comp (chernConnectionOneForm (coverGram L E₀ c x₀)
        (fun z => (coverGram L E₀ c x₀ z)⁻¹) z)) y)


private theorem chartDbar_one_apply (f : AbelianCover g → Alt 1 (AbelianCover g))
    (x u v : AbelianCover g) :
    chartDbar f x ![u,v] =
      DerivativeTypes.minusPart (fderiv ℝ f x) u ![v] -
        DerivativeTypes.minusPart (fderiv ℝ f x) v ![u] := by
  have h0 : (0 : Fin 2).removeNth ![u,v] = ![v] := by
    funext i
    fin_cases i
    rfl
  have h1 : (1 : Fin 2).removeNth ![u,v] = ![u] := by
    funext i
    fin_cases i
    rfl
  simp [chartDbar, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two, h0, h1, sub_eq_add_neg]

omit [∀ x, IsScalarTower ℝ ℂ (E₀ x)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] in
/-- In a holomorphic frame, the normalized curvature is the actual
antiholomorphic differential of the local Chern connection. The
(2,0) Maurer--Cartan equation is the established one for the
genuine weighted Gram matrix. -/
private theorem coverConnectionDbar_eq (x₀ : ComplexTorus L)
    (y : AbelianCover g)
    (hy : (QuotientAddGroup.mk y : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet)
    (a b : Fin 4) (u v : AbelianCover g) :
    chartDbar (coverConnectionEntry L E₀ c x₀ a b) y ![u,v] =
      chernLocalCurvature (coverGram L E₀ c x₀)
        (fun z => (coverGram L E₀ c x₀ z)⁻¹) y u v a b := by
  let H := coverGram L E₀ c x₀
  let Hi := fun z => (H z)⁻¹
  let C := chernConnectionCoeff H Hi
  let e := trivializationAt (Fin 4 → ℂ) E₀ x₀
  let U := c.frameInclusion e ∘ (QuotientAddGroup.mk : AbelianCover g → ComplexTorus L)
  let R := c.frameRetraction e ∘ (QuotientAddGroup.mk : AbelianCover g → ComplexTorus L)
  let S := (QuotientAddGroup.mk : AbelianCover g → ComplexTorus L) ⁻¹' e.baseSet
  have hS : IsOpen S := e.open_baseSet.preimage QuotientAddGroup.continuous_mk
  have hyS : y ∈ S := hy
  obtain ⟨hH,hHi⟩ := coverGram_smooth L E₀ c x₀ y hy
  have hleft : (fun z => Hi z * H z) =ᶠ[𝓝 y] (fun _ => 1) := by
    filter_upwards [hS.mem_nhds hyS] with z hz
    exact Matrix.nonsing_inv_mul (H z) ((Matrix.isUnit_iff_isUnit_det _).mp
      (gram_isUnit_of_leftInverse (U z) (R z) (c.frameRetraction_mul_frameInclusion e hz)))
  have hright : H y * Hi y = 1 :=
    Matrix.mul_nonsing_inv (H y) ((Matrix.isUnit_iff_isUnit_det _).mp
      (gram_isUnit_of_leftInverse (U y) (R y) (c.frameRetraction_mul_frameInclusion e hy)))
  have hH₂ : ContDiffAt ℝ ∞ (fderiv ℝ H) y := hH.fderiv_right (by simp)
  have hflat := localChern_flat (H := H) (Hinv := Hi) (x := y) (u := u) (v := v)
    (hH.differentiableAt (by simp)) (hHi.differentiableAt (by simp))
    (hH₂.differentiableAt (by simp))
    (fun u v => hH.isSymmSndFDerivAt (by simp) u v) hleft hright
  have hC (w : AbelianCover g) : DifferentiableAt ℝ (fun z => C z w) y := by
    have h := contDiffAt_chernConnectionOneForm hH hHi
    have he := (ContinuousLinearMap.apply ℝ (Matrix (Fin 4) (Fin 4) ℂ) w).contDiff.contDiffAt.comp y h
    change ContDiffAt ℝ ∞ (fun z => chernConnectionOneForm H Hi z w) y at he
    simp only [chernConnectionOneForm_apply] at he
    exact he.differentiableAt (by simp)
  let f := coverConnectionEntry L E₀ c x₀ a b
  have hf := (coverConnectionEntry_smooth L E₀ c x₀ a b y hy).differentiableAt (by simp)
  have hD (w t : AbelianCover g) :
      fderiv ℝ f y w ![t] = (fderiv ℝ (fun z => C z t) y w) a b := by
    let : FiniteDimensional ℝ (Alt 1 (AbelianCover g)) := finiteCovectors 1
    let ev : Alt 1 (AbelianCover g) →L[ℝ] ℂ :=
      ({toFun := fun α => α ![t], map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl} : Alt 1 (AbelianCover g) →ₗ[ℝ] ℂ).toContinuousLinearMap
    have hev (α : Alt 1 (AbelianCover g)) : ev α = α ![t] := rfl
    have hfe : ev ∘ f = matrixEntryRCLM a b ∘ (fun z => C z t) := by
      funext z
      rw [Function.comp_apply, hev, Function.comp_apply]
      change coverConnectionEntry L E₀ c x₀ a b z ![t] = C z t a b
      rw [coverConnectionEntry_apply]
      rfl
    have h₁ := (ev.hasFDerivAt.comp y hf.hasFDerivAt).fderiv
    rw [hfe, ( (matrixEntryRCLM a b).hasFDerivAt.comp y (hC t).hasFDerivAt).fderiv] at h₁
    have h := DFunLike.congr_fun h₁ w
    change (matrixEntryRCLM a b) ((fderiv ℝ (fun z => C z t) y) w) =
      ev ((fderiv ℝ f y) w) at h
    rw [hev] at h
    exact h.symm
  have hDminus (w t : AbelianCover g) :
      DerivativeTypes.minusPart (fderiv ℝ f y) w ![t] =
        DerivativeTypes.minusPart (fderiv ℝ (fun z => C z t) y) w a b := by
    simp only [DerivativeTypes.minusPart, smul_apply,
      add_apply, ContinuousLinearMap.comp_apply, Slots.J_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
      Matrix.smul_apply, Matrix.add_apply, hD]
    rfl
  have hsum (w t : AbelianCover g) :
      partialFDeriv (fun z => C z t) y w +
        DerivativeTypes.minusPart (fderiv ℝ (fun z => C z t) y) w =
      fderiv ℝ (fun z => C z t) y w :=
    DFunLike.congr_fun (DerivativeTypes.sum_parts (fderiv ℝ (fun z => C z t) y)) w
  have hcurv : chernLocalCurvature H Hi y u v =
      DerivativeTypes.minusPart (fderiv ℝ (fun z => C z v) y) u -
        DerivativeTypes.minusPart (fderiv ℝ (fun z => C z u) y) v := by
    unfold chernLocalCurvature
    change fderiv ℝ (fun z => C z v) y u - fderiv ℝ (fun z => C z u) y v +
        (C y u * C y v - C y v * C y u) = _
    rw [← hsum u v, ← hsum v u]
    have hf' : partialFDeriv (fun z => C z v) y u -
        partialFDeriv (fun z => C z u) y v + (C y u * C y v - C y v * C y u) = 0 := hflat
    rw [show partialFDeriv (fun z => C z v) y u +
        DerivativeTypes.minusPart (fderiv ℝ (fun z => C z v) y) u -
        (partialFDeriv (fun z => C z u) y v +
          DerivativeTypes.minusPart (fderiv ℝ (fun z => C z u) y) v) +
        (C y u * C y v - C y v * C y u) =
        (partialFDeriv (fun z => C z v) y u -
          partialFDeriv (fun z => C z u) y v + (C y u * C y v - C y v * C y u)) +
        (DerivativeTypes.minusPart (fderiv ℝ (fun z => C z v) y) u -
          DerivativeTypes.minusPart (fderiv ℝ (fun z => C z u) y) v) by abel,
      hf', zero_add]
  change chartDbar f y ![u,v] = chernLocalCurvature H Hi y u v a b
  rw [chartDbar_one_apply, hDminus, hDminus, hcurv]
  rfl

/-- The actual normalized Chern-Atiyah curvature is closed for the
native endomorphism-valued Dolbeault operator in the frozen statement. -/
theorem atiyahCurvatureForm_D_zero :
    bundleEndDolbeaultD L E₀ 1 1
      ⟨atiyahCurvatureForm L E₀ c, atiyahCurvatureForm_mem_pure L E₀ c⟩ = 0 := by
  apply (bundleEndD_eq_zero_iff_center L E₀ _).2
  intro x a b
  let S := (QuotientAddGroup.mk : AbelianCover g → ComplexTorus L) ⁻¹'
    (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet
  have hS : IsOpen S := (trivializationAt (Fin 4 → ℂ) E₀ x).open_baseSet.preimage
    QuotientAddGroup.continuous_mk
  have hout : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) = x := Quotient.out_eq x
  have hx : Quotient.out x ∈ S := by
    change (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) ∈ (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet
    rw [hout]
    exact mem_baseSet_trivializationAt _ _ _
  let ν := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  let f := fun y => ν • coverConnectionEntry L E₀ c x a b y
  have hf : ContDiffOn ℝ ∞ f S := by
    intro y hy
    have hconst : ContDiffAt ℝ ∞ (fun _ : AbelianCover g => ν) y := contDiffAt_const
    exact (hconst.smul (coverConnectionEntry_smooth L E₀ c x a b y hy)).contDiffWithinAt
  have hK (y : AbelianCover g) : K (f y) = weight 1 1 • f y := by
    change K (ν • coverConnectionEntry L E₀ c x a b y) = _
    rw [map_smul, coverConnectionEntry_weight, smul_comm ν]
  have he : entryAlt L E₀ x a b (atiyahCurvatureForm L E₀ c) =ᶠ[𝓝 (Quotient.out x)]
      chartDbar f := by
    filter_upwards [hS.mem_nhds hx] with y hy
    ext v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [hv, coverChernCurvature_entry L E₀ c x y hy,
      chartDbar_smul_const ν ((coverConnectionEntry_smooth L E₀ c x a b y hy).differentiableAt (by simp))]
    rw [ContinuousAlternatingMap.smul_apply, coverConnectionDbar_eq L E₀ c x y hy]
    rfl
  rw [chartDbar_congr he]
  exact chartDbar_squared f hS hx le_rfl hf hK


private theorem tensorLift_mem_submodule {A B W : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup W] [Module ℂ W]
    (S : Submodule ℂ W) (f : A →ₗ[ℂ] B →ₗ[ℂ] W)
    (h : ∀ a b, f a b ∈ S) (t : A ⊗[ℂ] B) :
    TensorProduct.lift f t ∈ S := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact h a b
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb

private theorem exteriorLift_mem_submodule {A W : Type*} {n : ℕ}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup W] [Module ℂ W]
    (S : Submodule ℂ W) (f : A [⋀^Fin n]→ₗ[ℂ] W)
    (h : ∀ v, f v ∈ S) (t : ⋀[ℂ]^n A) :
    exteriorPower.alternatingMapLinearEquiv f t ∈ S := by
  have he : S.subtype.compAlternatingMap (f.codRestrict S h) = f := by
    ext v
    rfl
  have hw := exteriorPower.alternatingMapLinearEquiv_comp S.subtype (f.codRestrict S h)
  rw [he] at hw
  rw [hw]
  exact (exteriorPower.alternatingMapLinearEquiv (f.codRestrict S h) t).property

set_option maxHeartbeats 650000 in
omit [VectorBundle ℝ (Fin 4 → ℂ) E₀] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] in
omit [DiscreteTopology L] in
private theorem rawEndWedge_closedRaw11 (u v : RawEndForm L E₀ 1)
    (hu : u ∈ closedRaw L E₀ 0 1) (hv : v ∈ closedRaw L E₀ 0 1) :
    rawEndWedge L E₀ u v ∈ closedRaw L E₀ 0 2 := by
  obtain ⟨hsu,hcu⟩ := (mem_closedRaw_iff L E₀ (p := 0) (q := 1) u).1 hu
  obtain ⟨hsv,hcv⟩ := (mem_closedRaw_iff L E₀ (p := 0) (q := 1) v).1 hv
  apply (mem_closedRaw_iff L E₀ (p := 0) (q := 2) (rawEndWedge L E₀ u v)).2
  exact ⟨rawEndWedge_smoothPure L E₀ (k := 1) (l := 1) (p := 0) (r := 0) hsu hsv,
    rawEndWedge_centerClosed L E₀ (k := 1) (l := 1) (p := 0) (r := 0)
      (Nat.zero_le _) (Nat.zero_le _) hsu hsv hcu hcv⟩

private theorem atiyahInterior_mem_closedRaw (z : AbelianCover g) :
    rawEndHoloInterior L E₀ z (atiyahCurvatureForm L E₀ c) ∈ closedRaw L E₀ 0 1 := by
  have hA : rawEndSmoothPure L E₀ 1 (atiyahCurvatureForm L E₀ c) :=
    atiyahCurvatureForm_mem_pure L E₀ c
  have hclA : rawEndCenterClosed L E₀ (atiyahCurvatureForm L E₀ c) :=
    (bundleEndD_eq_zero_iff_center L E₀
      ⟨_,atiyahCurvatureForm_mem_pure L E₀ c⟩).1 (atiyahCurvatureForm_D_zero L E₀ c)
  exact (mem_closedRaw_iff L E₀ _).2
    ⟨rawEndHoloInterior_smoothPure L E₀ hA z,
      rawEndHoloInterior_centerClosed L E₀ hA hclA (by omega) z⟩

variable [IsZLattice ℝ L]

/-- All three HKR sectors of the specified chain-level evaluation land
in the actual native Dolbeault cycle submodule. -/
private theorem rawAtiyahHKREval_mem_closedRaw (κ : TorusHT2 L) :
    rawAtiyahHKREval L E₀ c κ ∈ closedRaw L E₀ 0 2 := by
  unfold rawAtiyahHKREval
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  refine (closedRaw L E₀ 0 2).add_mem ((closedRaw L E₀ 0 2).add_mem ?_ ?_) ?_
  · apply tensorLift_mem_submodule
    intro α u
    exact (closedRaw L E₀ 0 2).smul_mem _
      (rawScalarIdForm_mem_closedRaw L E₀ ((torusDolbeaultEquiv L 0 2).symm α))
  · apply tensorLift_mem_submodule
    intro β u
    apply exteriorLift_mem_submodule
    intro v
    change rawEndWedge L E₀
        (rawScalarIdForm L E₀ ((torusDolbeaultEquiv L 0 1).symm β).val)
        (rawEndHoloInterior L E₀ (v 0) (atiyahCurvatureForm L E₀ c)) ∈ _
    exact rawEndWedge_closedRaw11 L E₀ _ _
      (rawScalarIdForm_mem_closedRaw L E₀ ((torusDolbeaultEquiv L 0 1).symm β))
      (atiyahInterior_mem_closedRaw L E₀ c (v 0))
  · apply tensorLift_mem_submodule
    intro u₀ w
    apply (closedRaw L E₀ 0 2).smul_mem
    apply exteriorLift_mem_submodule
    intro v
    simp only [smul_apply]
    apply (closedRaw L E₀ 0 2).smul_mem
    simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
      AlternatingMap.domCoprod_apply, sum_apply, map_sum]
    apply (closedRaw L E₀ 0 2).sum_mem
    intro q _
    induction q using Quotient.inductionOn' with
    | _ σ =>
      simp only [AlternatingMap.domCoprod.summand_mk'', Units.smul_def]
      change (TensorProduct.lift (rawEndWedge L E₀)) ((↑(Equiv.Perm.sign σ) : ℤ) •
        ((rawEndHoloInterior L E₀ (v (finSumFinEquiv (σ (Sum.inl 0)))) (atiyahCurvatureForm L E₀ c))
          ⊗ₜ[ℂ]
          (rawEndHoloInterior L E₀ (v (finSumFinEquiv (σ (Sum.inr 0)))) (atiyahCurvatureForm L E₀ c)))) ∈ _
      rw [map_zsmul,TensorProduct.lift.tmul]
      apply (closedRaw L E₀ 0 2).toAddSubgroup.zsmul_mem
      exact rawEndWedge_closedRaw11 L E₀ _ _
        (atiyahInterior_mem_closedRaw L E₀ c _) (atiyahInterior_mem_closedRaw L E₀ c _)

private theorem rawAtiyahHKREval_pure (κ : TorusHT2 L) :
    rawAtiyahHKREval L E₀ c κ ∈ BundleEndPureForm L E₀ 0 2 :=
  (mem_closedRaw_iff L E₀ _).1 (rawAtiyahHKREval_mem_closedRaw L E₀ c κ) |>.1

private theorem rawAtiyahHKREval_closed (κ : TorusHT2 L) :
    (⟨rawAtiyahHKREval L E₀ c κ,rawAtiyahHKREval_pure L E₀ c κ⟩ :
      BundleEndPureForm L E₀ 0 2) ∈ bundleEndDolbeaultClosed L E₀ 0 2 :=
  (bundleEndD_eq_zero_iff_center L E₀ _).2
    ((mem_closedRaw_iff L E₀ _).1 (rawAtiyahHKREval_mem_closedRaw L E₀ c κ)).2

/-- The native Atiyah evaluation map, obtained by restricting the exact
chain map in the statement to actual cycles and then passing to the
specified quotient. -/
private def canonicalAtiyahHKR :
    TorusHT2 L →ₗ[ℂ] BundleDolbeaultExt L E₀ 2 :=
  (bundleEndDolbeaultExact L E₀ 0 2).mkQ.comp
    (((rawAtiyahHKREval L E₀ c).codRestrict (BundleEndPureForm L E₀ 0 2)
      (rawAtiyahHKREval_pure L E₀ c)).codRestrict (bundleEndDolbeaultClosed L E₀ 0 2)
      (rawAtiyahHKREval_closed L E₀ c))

private theorem canonicalAtiyahHKR_isCanonical :
    IsCanonicalAtiyahHKR L E₀ c (canonicalAtiyahHKR L E₀ c) := by
  intro κ
  exact ⟨rawAtiyahHKREval_pure L E₀ c κ,
    rawAtiyahHKREval_closed L E₀ c κ,rfl⟩



omit [VectorBundle ℝ (Fin 4 → ℂ) E₀] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] [IsZLattice ℝ L] in
private theorem rawTraceTorusForm_cast {k l p : ℕ} (h : k = l)
    {η : RawEndForm L E₀ k} (hη : rawEndSmoothPure L E₀ p η) :
    rawTraceTorusForm L E₀ (rawEndCast_smoothPure L E₀ h hη) =
      TorusSmoothForm.castForm L h (rawTraceTorusForm L E₀ hη) := by
  subst l
  apply TorusSmoothForm.ext_of_lift
  rw [TorusSmoothForm.castForm_rfl,rawTraceTorusForm_lift,rawTraceTorusForm_lift,
    rawEndCast_refl]

omit [DiscreteTopology L] [VectorBundle ℝ (Fin 4 → ℂ) E₀] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] [IsZLattice ℝ L] in
private theorem chartDbar_wedge_closed_left_center {q : ℕ}
    {A : RawEndForm L E₀ (2*q)} (hA : rawEndSmoothPure L E₀ q A)
    (hcA : rawEndCenterClosed L E₀ A) (v : BundleEndPureForm L E₀ 0 1)
    (x : ComplexTorus L) (a b : Fin 4) :
    chartDbar (entryAlt L E₀ x a b (rawEndWedge L E₀ A v.val)) (Quotient.out x) =
      entryAlt L E₀ x a b (rawEndWedge L E₀ A (bundleEndDolbeaultD L E₀ 0 1 v))
        (Quotient.out x) := by
  let S := (QuotientAddGroup.mk : AbelianCover g → ComplexTorus L) ⁻¹'
      (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet
  have hS : IsOpen S := (trivializationAt (Fin 4 → ℂ) E₀ x).open_baseSet.preimage
    QuotientAddGroup.continuous_mk
  have hx : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) = x := Quotient.out_eq x
  have hy : Quotient.out x ∈ S := by
    change (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet
    rw [hx]
    exact mem_baseSet_trivializationAt _ _ _
  have hv : rawEndSmoothPure L E₀ 0 v.val := v.property
  have he : entryAlt L E₀ x a b (rawEndWedge L E₀ A v.val) =ᶠ[𝓝 (Quotient.out x)]
      (fun y => ∑ d : Fin 4, wedgeCovector (entryAlt L E₀ x a d A y)
        (entryAlt L E₀ x d b v.val y)) := by
    filter_upwards [hS.mem_nhds hy] with y hy'
    exact entryAlt_rawEndWedge L E₀ x a b A v.val y hy'
  rw [chartDbar_congr he, chartDbar_finset_sum]
  · rw [entryAlt_rawEndWedge L E₀ x a b A (bundleEndDolbeaultD L E₀ 0 1 v) _ hy]
    apply Finset.sum_congr rfl
    intro d _
    rw [chartDbar_wedge _ _ hS hy (by omega) (by omega) (hA.1 x a d) (hv.1 x d b)
      (entryAlt_rawWeight L E₀ hA x a d) (entryAlt_rawWeight L E₀ hv x d b),
      hcA x a d]
    have h0 : wedgeCovector (0 : Alt (2*q+1) (AbelianCover g))
        (entryAlt L E₀ x d b v.val (Quotient.out x)) = 0 := by
      change wedgeCovectorBilinear (E := AbelianCover g) (2*q+1) 1 0 _ = _
      rw [map_zero]
      rfl
    rw [h0]
    have hsign : (-1 : ℂ)^(2*q) = 1 := by rw [pow_mul]; norm_num
    have hD : chartDbar (entryAlt L E₀ x d b v.val) (Quotient.out x) =
        entryAlt L E₀ x d b (bundleEndDolbeaultD L E₀ 0 1 v) (Quotient.out x) := by
      ext w
      rw [← bundleEndD_entry_center L E₀ v x d b w]
      change _ = trivEntryLM L E₀ x (QuotientAddGroup.mk (Quotient.out x)) d b
        (bundleEndDolbeaultD L E₀ 0 1 v (QuotientAddGroup.mk (Quotient.out x)) w)
      rw [hx]
    rw [hsign,hD]
    ext w
    change (0 : ℂ) + 1 * _ = _
    simp
    rfl
  · intro d _
    exact ((contDiff_wedgeCovector (2*q) 1).comp_contDiffOn
      ((hA.1 x a d).prodMk (hv.1 x d b))).contDiffAt (hS.mem_nhds hy)
      |>.differentiableAt (by simp)

omit [VectorBundle ℝ (Fin 4 → ℂ) E₀] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] [IsZLattice ℝ L] in
/-- The trace after multiplication by an even closed form commutes with the actual Dolbeault derivative. -/
private theorem traceWedge_dTypeMinus {q : ℕ}
    {A : RawEndForm L E₀ (2*q)} (hA : rawEndSmoothPure L E₀ q A)
    (hcA : rawEndCenterClosed L E₀ A) (v : BundleEndPureForm L E₀ 0 1)
    (hDv : rawEndSmoothPure L E₀ 0 (bundleEndDolbeaultD L E₀ 0 1 v)) :
    TorusDolbeault.dTypeMinus q
      (rawTraceTorusForm L E₀ (rawEndWedge_smoothPure L E₀ hA v.property)) =
      rawTraceTorusForm L E₀ (rawEndWedge_smoothPure L E₀ hA hDv) := by
  let hs := rawEndWedge_smoothPure L E₀ hA v.property
  let ht := rawEndWedge_smoothPure L E₀ hA hDv
  let a := rawTraceTorusForm L E₀ hs
  let b := rawTraceTorusForm L E₀ ht
  change TorusDolbeault.dTypeMinus q a = b
  apply TorusSmoothForm.ext_of_lift
  rw [chartDbar_torusLift a (show q ≤ 2*q+1 by omega)
    ((mem_torusPureForms_iff _ _ _).1 (rawTraceTorusForm_pure L E₀ hs)),
    show a.lift = _ from rawTraceTorusForm_lift L E₀ hs,
    show b.lift = _ from rawTraceTorusForm_lift L E₀ ht]
  funext y
  let x : ComplexTorus L := QuotientAddGroup.mk y
  let z := Quotient.out x
  have hz : (QuotientAddGroup.mk z : ComplexTorus L) = x := Quotient.out_eq x
  let d := z-y
  have hd : d ∈ L := QuotientAddGroup.eq_iff_sub_mem.1 hz
  let f := fun w : AbelianCover g => rawEndTrace L E₀ (rawEndWedge L E₀ A v.val)
    (QuotientAddGroup.mk w)
  have hper : ∀ w : AbelianCover g, f (w+d) = f w := by
    intro w
    change rawEndTrace L E₀ (rawEndWedge L E₀ A v.val) (QuotientAddGroup.mk (w+d)) =
      rawEndTrace L E₀ (rawEndWedge L E₀ A v.val) (QuotientAddGroup.mk w)
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff d).2 hd, add_zero]
  have hfd : fderiv ℝ f (y+d) = fderiv ℝ f y := by
    rw [← fderiv_comp_add_right, show (fun w => f (w+d)) = f from funext hper]
  have he : chartDbar f (y+d) = chartDbar f y := by
    unfold chartDbar
    rw [hfd]
  have hdy : y+d=z := by dsimp [d]; abel
  rw [hdy] at he
  change chartDbar f y = _
  rw [← he]
  change chartDbar f (Quotient.out x) =
    rawEndTrace L E₀ (rawEndWedge L E₀ A (bundleEndDolbeaultD L E₀ 0 1 v)) x
  rw [chartDbar_trace_center L E₀ hs x]
  have hmem : QuotientAddGroup.mk (Quotient.out x) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet := by
    rw [show (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) = x from hz]
    exact mem_baseSet_trivializationAt _ _ _
  have hh := rawEndTrace_eq_entries L E₀
    (rawEndWedge L E₀ A (bundleEndDolbeaultD L E₀ 0 1 v)) x (Quotient.out x) hmem
  rw [show (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) = x from hz] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro a _
  exact chartDbar_wedge_closed_left_center L E₀ hA hcA v x a a



omit [IsZLattice ℝ L] in
private theorem atiyahPower_good (q : ℕ) :
    rawEndSmoothPure L E₀ q (rawEndPower L E₀ (atiyahCurvatureForm L E₀ c) q) ∧
      rawEndCenterClosed L E₀ (rawEndPower L E₀ (atiyahCurvatureForm L E₀ c) q) :=
  rawEndPower_smoothClosed L E₀ _ (atiyahCurvatureForm_mem_pure L E₀ c)
    ((bundleEndD_eq_zero_iff_center L E₀
      ⟨_,atiyahCurvatureForm_mem_pure L E₀ c⟩).1 (atiyahCurvatureForm_D_zero L E₀ c)) q

private def sigmaTraceForm (q : ℕ) {s : ℕ} {u : RawEndForm L E₀ s}
    (hu : rawEndSmoothPure L E₀ 0 u) : TorusSmoothForm L (q+(q+s)) :=
  (q.factorial : ℂ)⁻¹ • rawTraceTorusForm L E₀
    (rawEndCast_smoothPure L E₀ (show 2*q+s = q+(q+s) by omega)
      (rawEndWedge_smoothPure L E₀ (atiyahPower_good L E₀ c q).1 hu))

omit [IsZLattice ℝ L] in
private theorem sigmaTraceForm_eq_cast (q : ℕ) {s : ℕ} {u : RawEndForm L E₀ s}
    (hu : rawEndSmoothPure L E₀ 0 u) :
    sigmaTraceForm L E₀ c q hu =
      (q.factorial : ℂ)⁻¹ • TorusSmoothForm.castForm L (show 2*q+s = q+(q+s) by omega)
        (rawTraceTorusForm L E₀
          (rawEndWedge_smoothPure L E₀ (atiyahPower_good L E₀ c q).1 hu)) := by
  unfold sigmaTraceForm
  rw [rawTraceTorusForm_cast]

omit [IsZLattice ℝ L] in
private theorem sigmaTraceForm_pure (q : ℕ) {s : ℕ} {u : RawEndForm L E₀ s}
    (hu : rawEndSmoothPure L E₀ 0 u) :
    sigmaTraceForm L E₀ c q hu ∈ torusPureForms L q := by
  unfold sigmaTraceForm
  exact (torusPureForms L q).smul_mem _
    (rawTraceTorusForm_pure L E₀ _)

omit [IsZLattice ℝ L] in
private theorem sigmaTraceForm_closed (q : ℕ) {u : RawEndForm L E₀ 2}
    (hu : rawEndSmoothPure L E₀ 0 u) (hcl : rawEndCenterClosed L E₀ u) :
    sigmaTraceForm L E₀ c q hu ∈ torusDolbeaultClosed L q (q+2) := by
  unfold sigmaTraceForm
  apply (torusDolbeaultClosed L q (q+2)).smul_mem
  apply rawTraceTorusForm_closed
  exact rawEndCast_centerClosed L E₀ _
    (rawEndWedge_centerClosed L E₀ (by omega) (Nat.zero_le _)
      (atiyahPower_good L E₀ c q).1 hu (atiyahPower_good L E₀ c q).2 hcl)

omit [IsZLattice ℝ L] in
private theorem sigmaTraceForm_lift (q : ℕ) {u : RawEndForm L E₀ 2}
    (hu : rawEndSmoothPure L E₀ 0 u) :
    (sigmaTraceForm L E₀ c q hu).lift =
      fun y => rawSemiregularity L E₀ c q u (QuotientAddGroup.mk y) := by
  unfold sigmaTraceForm rawSemiregularity
  rw [TorusSmoothForm.lift_smul, rawTraceTorusForm_lift]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def sigmaOnCycles (q : ℕ) :
    bundleEndDolbeaultClosed L E₀ 0 2 →ₗ[ℂ] torusDolbeaultClosed L q (q+2) where
  toFun u := ⟨sigmaTraceForm L E₀ c q u.val.property,
    sigmaTraceForm_closed L E₀ c q u.val.property
      ((bundleEndD_eq_zero_iff_center L E₀ u.val).1 u.property)⟩
  map_add' u v := by
    apply Subtype.ext
    apply TorusSmoothForm.ext_of_lift
    change (sigmaTraceForm L E₀ c q (u+v).val.property).lift =
        (sigmaTraceForm L E₀ c q u.val.property + sigmaTraceForm L E₀ c q v.val.property).lift
    rw [sigmaTraceForm_lift, TorusSmoothForm.lift_add,sigmaTraceForm_lift,sigmaTraceForm_lift]
    funext y
    change rawSemiregularity L E₀ c q (u.val.val+v.val.val) _ = _
    rw [map_add]
    rfl
  map_smul' a u := by
    apply Subtype.ext
    apply TorusSmoothForm.ext_of_lift
    change (sigmaTraceForm L E₀ c q (a • u).val.property).lift =
      (a • sigmaTraceForm L E₀ c q u.val.property).lift
    rw [sigmaTraceForm_lift, TorusSmoothForm.lift_smul,sigmaTraceForm_lift]
    funext y
    change rawSemiregularity L E₀ c q (a • u.val.val) _ = _
    rw [map_smul]
    rfl

set_option backward.isDefEq.respectTransparency false in
omit [IsZLattice ℝ L] in
private theorem sigmaOnCycles_exact (q : ℕ) (u : bundleEndDolbeaultClosed L E₀ 0 2)
    (hu : u ∈ bundleEndDolbeaultExact L E₀ 0 2) :
    sigmaOnCycles L E₀ c q u ∈ torusDolbeaultExact L q (q+2) := by
  obtain ⟨v,hv⟩ : ∃ v : BundleEndPureForm L E₀ 0 1,
      rawEndCast L E₀ (Nat.add_assoc 0 1 1).symm (bundleEndDolbeaultD L E₀ 0 1 v) =
        u.val.val := hu
  rw [rawEndCast_refl] at hv
  have hDv : rawEndSmoothPure L E₀ 0 (bundleEndDolbeaultD L E₀ 0 1 v) := hv.symm ▸ u.val.property
  refine (mem_torusDolbeaultExact_succ_iff L q (q+1) _).2
    ⟨⟨sigmaTraceForm L E₀ c q v.property,sigmaTraceForm_pure L E₀ c q v.property⟩,?_⟩
  change TorusDolbeault.dTypeMinus q (sigmaTraceForm L E₀ c q v.property) =
    sigmaTraceForm L E₀ c q u.val.property
  have he : sigmaTraceForm L E₀ c q hDv =
      sigmaTraceForm L E₀ c q u.val.property := by
    congr 1
  rw [← he, sigmaTraceForm_eq_cast, sigmaTraceForm_eq_cast]
  rw [← TorusDolbeault.differentialOnForms_apply, map_smul,
    TorusDolbeault.differentialOnForms_apply, TorusSmoothForm.dTypeMinus_castForm,
    traceWedge_dTypeMinus L E₀ (atiyahPower_good L E₀ c q).1 (atiyahPower_good L E₀ c q).2 v hDv]
  rfl

private def sigmaComponent (q : ℕ) :
    BundleDolbeaultExt L E₀ 2 →ₗ[ℂ] TorusDolbeaultCohomology L q (q+2) :=
  (bundleEndDolbeaultExact L E₀ 0 2).liftQ
    ((torusDolbeaultExact L q (q+2)).mkQ.comp (sigmaOnCycles L E₀ c q))
    (fun u hu => by
      change (torusDolbeaultExact L q (q+2)).mkQ (sigmaOnCycles L E₀ c q u) = 0
      exact Submodule.Quotient.mk_eq_zero _ |>.2 (sigmaOnCycles_exact L E₀ c q u hu))

private def canonicalSemiregularity :
    BundleDolbeaultExt L E₀ 2 →ₗ[ℂ]
    ⨁ q : Fin (g-1), TorusDolbeaultCohomology L q.val (q.val+2) :=
  ∑ q : Fin (g-1),
    (DirectSum.lof ℂ (Fin (g-1)) (fun q => TorusDolbeaultCohomology L q.val (q.val+2)) q).comp
      (sigmaComponent L E₀ c q.val)

omit [IsZLattice ℝ L] in
private theorem canonicalSemiregularity_component (u : bundleEndDolbeaultClosed L E₀ 0 2)
    (q : Fin (g-1)) :
    canonicalSemiregularity L E₀ c ((bundleEndDolbeaultExact L E₀ 0 2).mkQ u) q =
      (torusDolbeaultExact L q.val (q.val+2)).mkQ (sigmaOnCycles L E₀ c q.val u) := by
  unfold canonicalSemiregularity
  rw [LinearMap.sum_apply, DFinsupp.finsetSum_apply]
  rw [Finset.sum_eq_single q]
  · rw [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same]
    rfl
  · intro i _ hi
    rw [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi)]
  · simp

private theorem canonicalSemiregularity_isCanonical :
    IsCanonicalSemiregularity L E₀ c (canonicalSemiregularity L E₀ c) := by
  intro u q
  let a := sigmaTraceForm L E₀ c q.val u.val.property
  have hl : a.lift = fun y => rawSemiregularity L E₀ c q.val u.val.val (QuotientAddGroup.mk y) :=
    sigmaTraceForm_lift L E₀ c q.val u.val.property
  have hs : ContDiff ℝ ∞ (fun y => rawSemiregularity L E₀ c q.val u.val.val (QuotientAddGroup.mk y)) :=
    hl ▸ a.lift_contDiff
  refine ⟨hs, ?_⟩
  have ha : TorusSmoothForm.ofPeriodic
      (fun y => rawSemiregularity L E₀ c q.val u.val.val (QuotientAddGroup.mk y)) hs
      (fun v hv y => by
        have hq : (QuotientAddGroup.mk (y+v) : ComplexTorus L) = QuotientAddGroup.mk y := by
          rw [QuotientAddGroup.mk_add,(QuotientAddGroup.eq_zero_iff v).2 hv,add_zero]
        exact congrArg (rawSemiregularity L E₀ c q.val u.val.val) hq) = a := by
    apply TorusSmoothForm.ext_of_lift
    rw [TorusSmoothForm.lift_ofPeriodic,hl]
  have hcl := sigmaTraceForm_closed L E₀ c q.val u.val.property
      ((bundleEndD_eq_zero_iff_center L E₀ u.val).1 u.property)
  refine ⟨ha.symm ▸ hcl, ?_⟩
  rw [canonicalSemiregularity_component]
  congr 1
  apply Subtype.ext
  exact ha.symm

/-- The specified chain-level evaluation and trace maps induce the actual
native Dolbeault cohomology maps for every weighted holomorphic atlas. -/
theorem exists_canonicalAtiyahHKR_semiregularity :
    ∃ (ev : TorusHT2 L →ₗ[ℂ] BundleDolbeaultExt L E₀ 2)
      (σ : BundleDolbeaultExt L E₀ 2 →ₗ[ℂ]
        ⨁ q : Fin (g-1), TorusDolbeaultCohomology L q.val (q.val+2)),
      IsCanonicalAtiyahHKR L E₀ c ev ∧ IsCanonicalSemiregularity L E₀ c σ :=
  ⟨canonicalAtiyahHKR L E₀ c, canonicalSemiregularity L E₀ c,
    canonicalAtiyahHKR_isCanonical L E₀ c, canonicalSemiregularity_isCanonical L E₀ c⟩

private theorem canonicalAtiyahHKR_unique {ev : TorusHT2 L →ₗ[ℂ] BundleDolbeaultExt L E₀ 2}
    (h : IsCanonicalAtiyahHKR L E₀ c ev) : ev = canonicalAtiyahHKR L E₀ c := by
  apply LinearMap.ext
  intro κ
  obtain ⟨_,_,hk⟩ := h κ
  obtain ⟨_,_,hk'⟩ := canonicalAtiyahHKR_isCanonical L E₀ c κ
  exact hk.trans hk'.symm

private theorem canonicalSemiregularity_unique
    {σ : BundleDolbeaultExt L E₀ 2 →ₗ[ℂ]
      ⨁ q : Fin (g-1), TorusDolbeaultCohomology L q.val (q.val+2)}
    (h : IsCanonicalSemiregularity L E₀ c σ) : σ = canonicalSemiregularity L E₀ c := by
  apply LinearMap.ext
  intro w
  obtain ⟨u,rfl⟩ := (bundleEndDolbeaultExact L E₀ 0 2).mkQ_surjective w
  ext q
  obtain ⟨_,_,hq⟩ := h u q
  obtain ⟨_,_,hq'⟩ := canonicalSemiregularity_isCanonical L E₀ c u q
  exact hq.trans hq'.symm



open SmoothFormMatrix

/-- The genuine fiber endomorphism on the weighted ambient space:
multiplicative on the projector corner, not a unital enlargement of the bundle. -/
private def ambientFiberMatrix (x : ComplexTorus L) :
    (E₀ x →ₗ[ℂ] E₀ x) →ₗ[ℂ] Matrix (ι × Fin 4) (ι × Fin 4) ℂ where
  toFun T := LinearMap.toMatrix' ((c.inclusion x).comp (T.comp (c.retraction x)))
  map_add' T S := by
    ext i j
    simp [LinearMap.toMatrix'_apply]
  map_smul' z T := by
    ext i j
    simp [LinearMap.toMatrix'_apply]

omit [∀ x, IsScalarTower ℝ ℂ (E₀ x)] [VectorBundle ℝ (Fin 4 → ℂ) E₀] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] [IsZLattice ℝ L] in
private theorem ambientFiberMatrix_mul (x : ComplexTorus L) (T S : E₀ x →ₗ[ℂ] E₀ x) :
    ambientFiberMatrix L E₀ c x (T*S) =
      ambientFiberMatrix L E₀ c x T * ambientFiberMatrix L E₀ c x S := by
  change LinearMap.toMatrix' ((c.inclusion x).comp ((T*S).comp (c.retraction x))) =
    LinearMap.toMatrix' ((c.inclusion x).comp (T.comp (c.retraction x))) *
      LinearMap.toMatrix' ((c.inclusion x).comp (S.comp (c.retraction x)))
  rw [← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, Module.End.mul_apply]
  have h := DFunLike.congr_fun (c.retraction_inclusion x) (S (c.retraction x v))
  change c.retraction x (c.inclusion x (S (c.retraction x v))) = S (c.retraction x v) at h
  rw [h]

omit [∀ x, IsScalarTower ℝ ℂ (E₀ x)] [VectorBundle ℝ (Fin 4 → ℂ) E₀] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)] [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)] [IsZLattice ℝ L] in
private theorem ambientFiberMatrix_eq_frame (x : ComplexTorus L) (T : E₀ x →ₗ[ℂ] E₀ x) :
    ambientFiberMatrix L E₀ c x T =
      c.frameInclusion (trivializationAt (Fin 4 → ℂ) E₀ x) x *
        nativeEndMatrix L E₀ x x T *
          c.frameRetraction (trivializationAt (Fin 4 → ℂ) E₀ x) x := by
  unfold ambientFiberMatrix nativeEndMatrix WeightedBundleCharts.frameInclusion
    WeightedBundleCharts.frameRetraction
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [(trivializationAt (Fin 4 → ℂ) E₀ x).symmL_continuousLinearMapAt
      (mem_baseSet_trivializationAt (Fin 4 → ℂ) E₀ x),
    (trivializationAt (Fin 4 → ℂ) E₀ x).symmL_continuousLinearMapAt
      (mem_baseSet_trivializationAt (Fin 4 → ℂ) E₀ x)]

private theorem ambientFiberMatrix_trace (x : ComplexTorus L) (T : E₀ x →ₗ[ℂ] E₀ x) :
    Matrix.trace (ambientFiberMatrix L E₀ c x T) =
      Matrix.trace (nativeEndMatrix L E₀ x x T) := by
  rw [ambientFiberMatrix_eq_frame, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    c.frameRetraction_mul_frameInclusion _ (mem_baseSet_trivializationAt (Fin 4 → ℂ) E₀ x),
    Matrix.one_mul]

private theorem ambientFiberMatrix_id (x : ComplexTorus L) :
    ambientFiberMatrix L E₀ c x LinearMap.id = c.projector.map (evalForm x Fin.elim0) := by
  rw [ambientFiberMatrix_eq_frame, nativeEndMatrix_id L E₀
    (mem_baseSet_trivializationAt (Fin 4 → ℂ) E₀ x), Matrix.mul_one]
  ext r s
  exact c.frameInclusion_mul_frameRetraction _ (mem_baseSet_trivializationAt (Fin 4 → ℂ) E₀ x) r s

private theorem ambientFiberMatrix_atiyah (x : ComplexTorus L)
    (v : Fin 2 → AbelianCover g) :
    ambientFiberMatrix L E₀ c x (atiyahCurvatureForm L E₀ c x v) =
      (2*(Real.pi:ℂ)*Complex.I)⁻¹ • c.projectedChernCurvature.map (evalForm x v) := by
  classical
  let e := trivializationAt (Fin 4 → ℂ) E₀ x
  let U := c.frameInclusion e x
  let R := c.frameRetraction e x
  let B := chernLocalCurvature (c.chartGram e x)
    (fun z => (c.chartGram e x z)⁻¹) (chartAt (AbelianCover g) x x) (v 0) (v 1)
  let F := c.projectedChernCurvature.map (evalForm x v)
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  have hF : F = U * B * R := by
    dsimp [F,U,B,R]
    conv_lhs => rw [hv]
    exact c.projectedChernCurvature_eval e (mem_baseSet_trivializationAt (Fin 4 → ℂ) E₀ x) _ _
  have hRU : R*U=1 := c.frameRetraction_mul_frameInclusion e
    (mem_baseSet_trivializationAt (Fin 4 → ℂ) E₀ x)
  have h : nativeEndMatrix L E₀ x x (atiyahCurvatureForm L E₀ c x v) =
      (2*(Real.pi:ℂ)*Complex.I)⁻¹ • (R*F*U) := by
    ext a b
    rw [nativeEndMatrix_apply]
    unfold atiyahCurvatureForm
    simp only [sum_apply,map_sum]
    change _ = (2*(Real.pi:ℂ)*Complex.I)⁻¹ * (R*F*U) a b
    rw [Matrix.mul_assoc R F U]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    change trivEntryLM L E₀ x x a b (weightedSlotEndLM L E₀ c x r s (F r s)) = _
    rw [weightedSlotEndLM_entry]
    change (2*(Real.pi:ℂ)*Complex.I)⁻¹ * R a r * U s b * F r s =
      (2*(Real.pi:ℂ)*Complex.I)⁻¹ * (R a r * (F r s * U s b))
    ring
  have hB : R*F*U = B := by
    calc
      _ = (R*U)*B*(R*U) := by rw [hF]; simp only [Matrix.mul_assoc]
      _ = B := by rw [hRU,Matrix.one_mul,Matrix.mul_one]
  rw [ambientFiberMatrix_eq_frame,h,hB]
  change U*((2*(Real.pi:ℂ)*Complex.I)⁻¹ • B)*R = _
  rw [Matrix.mul_smul,Matrix.smul_mul,← hF]

set_option backward.isDefEq.respectTransparency false in
private theorem ambientFiberMatrix_wedge {k l : ℕ}
    (η : RawEndForm L E₀ k) (ξ : RawEndForm L E₀ l)
    (P : Matrix (ι × Fin 4) (ι × Fin 4) (SmoothForm (AbelianCover g) (ComplexTorus L) k))
    (Q : Matrix (ι × Fin 4) (ι × Fin 4) (SmoothForm (AbelianCover g) (ComplexTorus L) l))
    (x : ComplexTorus L) (z w : ℂ)
    (hP : ∀ v, ambientFiberMatrix L E₀ c x (η x v) = z • P.map (evalForm x v))
    (hQ : ∀ v, ambientFiberMatrix L E₀ c x (ξ x v) = w • Q.map (evalForm x v))
    (v : Fin (k+l) → AbelianCover g) :
    ambientFiberMatrix L E₀ c x (rawEndWedge L E₀ η ξ x v) =
      (z*w) • (SmoothFormMatrix.wedge P Q).map (evalForm x v) := by
  classical
  ext r s
  rw [Matrix.smul_apply,Matrix.map_apply,SmoothFormMatrix.wedge_apply,smul_eq_mul]
  change (ambientFiberMatrix L E₀ c x ((LinearMap.mul' ℝ (E₀ x →ₗ[ℂ] E₀ x)).compAlternatingMap
    (((η x).domCoprod (ξ x)).domDomCongr finSumFinEquiv) v)) r s =
      (z*w) * evalForm x v (∑ d, (P r d).wedge (Q d s))
  have hR (d : ι × Fin 4) : evalForm x v ((P r d).wedge (Q d s)) =
      ((LinearMap.mul' ℝ ℂ).compAlternatingMap
        ((((P r d).field x).toAlternatingMap.domCoprod ((Q d s).field x).toAlternatingMap).domDomCongr finSumFinEquiv)) v := rfl
  simp only [map_sum,Finset.mul_sum,hR,LinearMap.compAlternatingMap_apply,
    AlternatingMap.domDomCongr_apply, AlternatingMap.domCoprod_apply, sum_apply,Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  induction i using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'',smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, LinearMap.mul'_apply,
      map_zsmul_unit]
    rw [ambientFiberMatrix_mul]
    let u : Fin k → AbelianCover g := fun i => v (finSumFinEquiv (σ (Sum.inl i)))
    let t : Fin l → AbelianCover g := fun i => v (finSumFinEquiv (σ (Sum.inr i)))
    change (Equiv.Perm.sign σ • (ambientFiberMatrix L E₀ c x (η x u) *
      ambientFiberMatrix L E₀ c x (ξ x t))) r s =
        ∑ d, z*w*(Equiv.Perm.sign σ • ((P r d).field x u * (Q d s).field x t))
    rw [hP u,hQ t,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp only [Matrix.smul_apply,Matrix.mul_apply,Matrix.map_apply,smul_eq_mul,
      Finset.mul_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [Units.smul_def,zsmul_eq_mul,Units.smul_def,zsmul_eq_mul]
    rw [show evalForm x u (P r d) = (P r d).field x u from rfl,
      show evalForm x t (Q d s) = (Q d s).field x t from rfl]
    ring

private theorem ambientFiberMatrix_power (q : ℕ) (x : ComplexTorus L)
    (v : Fin (2*q) → AbelianCover g) :
    ambientFiberMatrix L E₀ c x (rawEndPower L E₀ (atiyahCurvatureForm L E₀ c) q x v) =
      ((2*(Real.pi:ℂ)*Complex.I)⁻¹)^q • (projectedCurvaturePowers c.projector c.projectedChernCurvature q).map (evalForm x v) := by
  induction q with
  | zero =>
    have hv : v = Fin.elim0 := by funext i; exact Fin.elim0 i
    subst v
    rw [pow_zero,one_smul]
    exact ambientFiberMatrix_id L E₀ c x
  | succ q ih =>
    rw [pow_succ]
    exact ambientFiberMatrix_wedge L E₀ c _ _ _ _ x _ _
      ih (ambientFiberMatrix_atiyah L E₀ c x) v

omit [∀ x, IsScalarTower ℝ ℂ (E₀ x)] [IsZLattice ℝ L] in
private theorem ambientChernPower_homogeneous (q : ℕ) :
    ofHomogeneous (projectedCurvaturePowers c.projector c.projectedChernCurvature q) = (c.chernConnection.pair.F^q).val := by
  induction q with
  | zero => rw [pow_zero]; rfl
  | succ q ih =>
    change ofHomogeneous (SmoothFormMatrix.wedge (projectedCurvaturePowers c.projector c.projectedChernCurvature q)
      c.projectedChernCurvature) = _
    rw [ofHomogeneous_wedge,ih,pow_succ]
    change _ = (c.chernConnection.pair.F^q).val * c.chernConnection.pair.F.val
    have hF : c.chernConnection.pair.F.val = ofHomogeneous c.projectedChernCurvature :=
      c.chernConnection.curvature_eq
    rw [hF]



private theorem rawEndTrace_power_eq (q : ℕ) (x : ComplexTorus L)
    (v : Fin (2*q) → AbelianCover g) :
    rawEndTrace L E₀ (rawEndPower L E₀ (atiyahCurvatureForm L E₀ c) q) x v =
      ((2*(Real.pi:ℂ)*Complex.I)⁻¹)^q *
        (Matrix.trace (projectedCurvaturePowers c.projector c.projectedChernCurvature q)).field x v := by
  classical
  let A := rawEndPower L E₀ (atiyahCurvatureForm L E₀ c) q
  have h : rawEndTrace L E₀ A x v = Matrix.trace (nativeEndMatrix L E₀ x x (A x v)) := by
    change (∑ a : Fin 4, (trivEntryLM L E₀ x x a a).compAlternatingMap (A x)) v = _
    simp only [sum_apply,LinearMap.compAlternatingMap_apply,← nativeEndMatrix_apply]
    rfl
  rw [h,← ambientFiberMatrix_trace L E₀ c x, ambientFiberMatrix_power]
  rw [Matrix.trace_smul]
  change ((2*(Real.pi:ℂ)*Complex.I)⁻¹)^q * Matrix.trace
    ((projectedCurvaturePowers c.projector c.projectedChernCurvature q).map (evalForm x v)) = _
  congr 1
  change ∑ r : ι × Fin 4, evalForm x v _ = evalForm x v (∑ r : ι × Fin 4, _)
  rw [map_sum]
  rfl

open scoped Semiregularity.Forms

/-- The exact Chern–Weil representative used in the normalized
endomorphism trace, together with its precise geometric de Rham class. -/
private theorem tracePower_chernRepresentative [T2Space (ComplexTorus L)] [CompactSpace (ComplexTorus L)] (q : ℕ) :
    ∃ α : ↥(closedForms (E := AbelianCover g) (M := ComplexTorus L) (2*q)),
      deRhamClass α = bundleChernCharacterComponent (E := AbelianCover g)
        (M := ComplexTorus L) (κ := Fin 4) (V := E₀) q ∧
      ∀ (x : ComplexTorus L) (v : Fin (2*q) → AbelianCover g),
        α.val.field x v = (q.factorial : ℂ)⁻¹ *
          rawEndTrace L E₀ (rawEndPower L E₀ (atiyahCurvatureForm L E₀ c) q) x v := by
  let a := Matrix.trace (projectedCurvaturePowers c.projector c.projectedChernCurvature q)
  let p := projectorCurvatureForm c.projector q
  have hp : p.exteriorDerivative = 0 := projectorCurvatureForm_closed c.isProjector q
  have ha : DirectSum.of (SmoothForm (AbelianCover g) (ComplexTorus L)) (2*q) a =
      c.chernConnection.trace.tr (c.chernConnection.pair.F^q) := by
    change DirectSum.of _ _ (Matrix.trace _) = Matrix.trace (c.chernConnection.pair.F^q).val
    rw [AddMonoidHom.map_trace]
    have hmap : (projectedCurvaturePowers c.projector c.projectedChernCurvature q).map
        (DirectSum.of (SmoothForm (AbelianCover g) (ComplexTorus L)) (2*q)) =
        ofHomogeneous (projectedCurvaturePowers c.projector c.projectedChernCurvature q) := by
      ext r s
      rw [Matrix.map_apply,ofHomogeneous_apply]
    rw [hmap,ambientChernPower_homogeneous L E₀ c q]
  obtain ⟨b,hb⟩ := c.chern_trace_exact q
  have hexact : DirectSum.of (SmoothForm (AbelianCover g) (ComplexTorus L)) (2*q) a -
      DirectSum.of (SmoothForm (AbelianCover g) (ComplexTorus L)) (2*q) p =
        smoothExteriorDifferential b := by
    rw [ha]
    exact hb
  have hclosed : a.exteriorDerivative = 0 := by
    let δ := smoothExteriorDifferential (E := AbelianCover g) (M := ComplexTorus L)
    have h := congrArg δ hexact
    dsimp only [δ] at h
    rw [map_sub,smoothExteriorDifferential_of,smoothExteriorDifferential_of,hp,map_zero,
      sub_zero,smoothExteriorDifferential_sq] at h
    exact DirectSum.of_injective (β := SmoothForm (AbelianCover g) (ComplexTorus L)) (2*q+1)
      (h.trans (map_zero _).symm)
  let ac : ↥(closedForms (E := AbelianCover g) (M := ComplexTorus L) (2*q)) :=
    ⟨a, LinearMap.mem_ker.mpr hclosed⟩
  let z := closedConstantZeroForm (E := AbelianCover g) (M := ComplexTorus L) (chernNormalization q)
  let h := Nat.zero_add (2*q)
  let α := cast (congrArg (fun j => ↥(closedForms (E := AbelianCover g) (M := ComplexTorus L) j)) h)
    (closedWedge z ac)
  refine ⟨α, ?_,?_⟩
  · let C := smoothExteriorConstants (E := AbelianCover g) (M := ComplexTorus L) (chernNormalization q)
    have hn : DirectSum.of (SmoothForm (AbelianCover g) (ComplexTorus L)) (2*q) α.val =
        C * DirectSum.of (SmoothForm (AbelianCover g) (ComplexTorus L)) (2*q) a := by
      have ofCast {j k : ℕ} (e : j = k) (u : SmoothForm (AbelianCover g) (ComplexTorus L) j) :
          DirectSum.of (SmoothForm (AbelianCover g) (ComplexTorus L)) k (cast (congrArg (SmoothForm (AbelianCover g) (ComplexTorus L)) e) u) =
            DirectSum.of (SmoothForm (AbelianCover g) (ComplexTorus L)) j u := by
        cases e
        rfl
      dsimp only [α]
      rw [cast_closedForm_val h,ofCast h,closedWedge_val,← smoothExterior_of_mul]
      rw [closedConstantZeroForm_val]
      dsimp only [C]
      rw [smoothExteriorConstants_apply]
    have hn₀ := of_projectorChernClosedForm c.projector c.isProjector q
    rw [← of_projectorCurvatureForm c.isProjector q] at hn₀
    have hd : smoothExteriorDifferential C = 0 := by
      dsimp only [C]
      rw [smoothExteriorConstants_apply,smoothExteriorDifferential_of,
        constantZeroForm_exteriorDerivative,map_zero]
    have hs : smoothExteriorParity C = C := by
      dsimp only [C]
      rw [smoothExteriorConstants_apply,smoothExteriorParity_of,pow_zero,one_smul]
    rw [bundleChernCharacterComponent_eq c,c.chernComponent_eq_projector,projectorChernClass_eq]
    apply deRhamClass_eq_of_exterior_exact _ _ (C*b)
    rw [hn,hn₀,← mul_sub,hexact,smoothExteriorDifferential_mul,hd,hs,zero_mul,zero_add]
  · intro x v
    have hnorm : chernNormalization q =
        (q.factorial : ℂ)⁻¹ * ((2*(Real.pi:ℂ)*Complex.I)⁻¹)^q := by
      rw [chernNormalization_eq,mul_inv_rev,inv_pow,mul_comm]
    change ((cast _ (closedWedge z ac) : ↥(closedForms (E := AbelianCover g)
      (M := ComplexTorus L) (2*q))).val).field x v = _
    rw [cast_closedForm_val h,closedWedge_val]
    rw [SmoothForm.cast_field_apply h (z.val.wedge ac.val) x v]
    have hh := wedge_degreeZero_field z.val ac.val x v
    rw [closedConstantZeroForm_val,constantZeroForm_apply] at hh
    rw [rawEndTrace_power_eq L E₀ c,← mul_assoc,← hnorm]
    simpa only [z,ac,closedConstantZeroForm_val] using hh



private def tracePowerTorusForm (q : ℕ) : TorusSmoothForm L (q+q) :=
  (q.factorial : ℂ)⁻¹ • rawTraceTorusForm L E₀
    (rawEndCast_smoothPure L E₀ (two_mul q) (atiyahPower_good L E₀ c q).1)

omit [IsZLattice ℝ L] in
private theorem tracePowerTorusForm_closed (q : ℕ) :
    tracePowerTorusForm L E₀ c q ∈ torusDolbeaultClosed L q q := by
  unfold tracePowerTorusForm
  apply (torusDolbeaultClosed L q q).smul_mem
  exact rawTraceTorusForm_closed L E₀ _
    (rawEndCast_centerClosed L E₀ (two_mul q) (atiyahPower_good L E₀ c q).2)

private def tracePowerDolbeaultClass (q : ℕ) : TorusDolbeaultCohomology L q q :=
  (torusDolbeaultExact L q q).mkQ
    ⟨tracePowerTorusForm L E₀ c q,tracePowerTorusForm_closed L E₀ c q⟩

private theorem torusDeRhamClass_eq_invariant_of_ChernWeil {k : ℕ}
    (α : ↥(closedForms (E := AbelianCover g) (M := ComplexTorus L) k))
    (γ : Alt k (AbelianCover g))
    (h : deRhamClass α = torusSmoothDeRhamEquiv L k γ) :
    ∃ hα : Semiregularity.Torus.smoothEquiv L k α.val ∈ torusClosedForms L k,
      (torusExactForms L k).mkQ ⟨Semiregularity.Torus.smoothEquiv L k α.val,hα⟩ =
        torusDeRhamEquiv L k γ := by
  let a := Semiregularity.Torus.smoothEquiv L k α.val
  have ha : a ∈ torusClosedForms L k := by
    apply (smoothEquiv_symm_mem_closedForms_iff L _).1
    rw [show (Semiregularity.Torus.smoothEquiv L k).symm a = α.val by simp [a]]
    exact α.property
  let a' : torusClosedForms L k := ⟨a,ha⟩
  let b' : torusClosedForms L k := ⟨TorusSmoothForm.constant L k γ,
    (LinearMap.mem_ker).2 (TorusSmoothForm.exteriorD_constant L γ)⟩
  refine ⟨ha,?_⟩
  change (torusExactForms L k).mkQ a' = _
  rw [torusDeRhamEquiv_apply,torusDeRhamClass_eq_mkQ_constant]
  change (torusExactForms L k).mkQ a' = (torusExactForms L k).mkQ b'
  apply (Submodule.Quotient.eq _).2
  apply (toChernWeil_exact_iff L (a'-b')).1
  have hsub : (⟨(Semiregularity.Torus.smoothEquiv L k).symm (a'-b').val,
      (smoothEquiv_symm_mem_closedForms_iff L _).2 (a'-b').property⟩ :
      ↥(closedForms (E := AbelianCover g) (M := ComplexTorus L) k)) =
        α - ⟨Semiregularity.Torus.invariant L γ,Semiregularity.Torus.invariant_closed L γ⟩ := by
    apply Subtype.ext
    change (Semiregularity.Torus.smoothEquiv L k).symm
        (a - TorusSmoothForm.constant L k γ) = _
    rw [map_sub]
    simp [a,Semiregularity.Torus.invariant]
  rw [hsub]
  exact (deRhamClass_eq_iff _ _).1 (h.trans (torusSmoothDeRhamEquiv_apply L γ))

private theorem torusDeRhamClass_cast {k l : ℕ} (h : k = l)
    (a : TorusSmoothForm L k) (ha : a ∈ torusClosedForms L k)
    (γ : Alt k (AbelianCover g))
    (he : (torusExactForms L k).mkQ ⟨a,ha⟩ = torusDeRhamEquiv L k γ) :
    ∃ ha' : TorusSmoothForm.castForm L h a ∈ torusClosedForms L l,
      (torusExactForms L l).mkQ ⟨TorusSmoothForm.castForm L h a,ha'⟩ =
        torusDeRhamEquiv L l (altDomCongr h γ) := by
  subst l
  have hc : altDomCongr (rfl : k = k) γ = γ := by ext v; rfl
  simp only [TorusSmoothForm.castForm_rfl,hc]
  exact (show
    ∃ ha' : a ∈ torusClosedForms L k,
      (torusExactForms L k).mkQ ⟨a,ha'⟩ = torusDeRhamEquiv L k γ from ⟨ha,he⟩)

private theorem tracePower_chernCovectorPure [T2Space (ComplexTorus L)] [CompactSpace (ComplexTorus L)]
    (q : ℕ) :
    (torusDolbeaultDeRhamEquiv L q q (tracePowerDolbeaultClass L E₀ c q)).val =
      torusDeRhamEquiv L (q+q) (chernCovectorPure L E₀ q) := by
  obtain ⟨α,hα,hfield⟩ := tracePower_chernRepresentative L E₀ c q
  let a := Semiregularity.Torus.smoothEquiv L (2*q) α.val
  let γ := (torusSmoothDeRhamEquiv L (2*q)).symm
      (bundleChernCharacterComponent (E := AbelianCover g) (M := ComplexTorus L) (κ := Fin 4) (V := E₀) q)
  have hα' : deRhamClass α = torusSmoothDeRhamEquiv L (2*q) γ := by
    simpa [γ] using hα
  obtain ⟨ha,he⟩ := torusDeRhamClass_eq_invariant_of_ChernWeil L α γ hα'
  obtain ⟨ha',he'⟩ := torusDeRhamClass_cast L (two_mul q) a ha γ he
  have hEq : tracePowerTorusForm L E₀ c q = TorusSmoothForm.castForm L (two_mul q) a := by
    unfold tracePowerTorusForm
    rw [rawTraceTorusForm_cast L E₀ (two_mul q) (atiyahPower_good L E₀ c q).1,← map_smul]
    congr 1
    apply TorusSmoothForm.ext_of_lift
    rw [TorusSmoothForm.lift_smul,rawTraceTorusForm_lift]
    funext y
    ext v
    rw [TorusSmoothForm.lift_apply]
    change (q.factorial : ℂ)⁻¹ * rawEndTrace L E₀ (rawEndPower L E₀
      (atiyahCurvatureForm L E₀ c) q) (QuotientAddGroup.mk y) v =
        α.val.field (QuotientAddGroup.mk y) v
    exact (hfield (QuotientAddGroup.mk y) v).symm
  have hpure : tracePowerTorusForm L E₀ c q ∈ torusPureForms L q :=
    ((mem_torusDolbeaultClosed_iff L q q _).1 (tracePowerTorusForm_closed L E₀ c q)).1
  have hcl : TorusSmoothForm.exteriorD L (q+q) (tracePowerTorusForm L E₀ c q) = 0 := by
    apply LinearMap.mem_ker.1
    rw [hEq]
    exact ha'
  unfold tracePowerDolbeaultClass
  have hD := torusDolbeaultDeRhamEquiv_mkQ_of_closed L q q
    (tracePowerTorusForm L E₀ c q) hpure hcl
  change _ = torusDeRhamEquiv L (q+q) (altDomCongr (two_mul q) γ)
  have hc : (⟨tracePowerTorusForm L E₀ c q,tracePowerTorusForm_closed L E₀ c q⟩ :
      torusDolbeaultClosed L q q) =
        torusClosedPureToDolbeault L q q (tracePowerTorusForm L E₀ c q) hpure hcl := Subtype.ext rfl
  rw [hc,hD]
  exact (congrArg ((torusExactForms L (q+q)).mkQ) (Subtype.ext hEq)).trans he'

end NativeChernClosedness



section ThreeCovectors

open TorusDolbeaultSymbols

/-- Three independent covectors detect any two-form by exterior
multiplication. The triangular evaluation hypothesis suffices; the
underlying real vector space need not have dimension three. -/
private theorem three_covectors_detect_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (ξ₀ ξ₁ ξ₂ : E →L[ℝ] ℂ) (v₀ v₁ v₂ : E)
    (h00 : ξ₀ v₀ = 1) (h10 : ξ₁ v₀ = 0) (h20 : ξ₂ v₀ = 0)
    (h11 : ξ₁ v₁ = 1) (h21 : ξ₂ v₁ = 0) (h22 : ξ₂ v₂ = 1)
    (H : Alt 2 E) (h0 : leftWedge ξ₀ H = 0) (h1 : leftWedge ξ₁ H = 0)
    (h2 : leftWedge ξ₂ H = 0) : H = 0 := by
  let U := H.curryLeft v₀
  let a := U.curryLeft v₁
  have h0' := leftWedge_curryLeft ξ₀ H v₀
  have h1' := leftWedge_curryLeft ξ₁ H v₀
  have h2' := leftWedge_curryLeft ξ₂ H v₀
  rw [h0,h00,one_smul] at h0'
  rw [h1,h10,zero_smul] at h1'
  rw [h2,h20,zero_smul] at h2'
  have hHU : leftWedge ξ₀ U = H := by simpa [U] using h0'
  have hU1 : leftWedge ξ₁ U = 0 := by simpa [U] using h1'
  have hU2 : leftWedge ξ₂ U = 0 := by simpa [U] using h2'
  have hu1 := leftWedge_curryLeft ξ₁ U v₁
  have hu2 := leftWedge_curryLeft ξ₂ U v₁
  rw [hU1,h11,one_smul] at hu1
  rw [hU2,h21,zero_smul] at hu2
  have hUa : leftWedge ξ₁ a = U := by simpa [a] using hu1
  have ha2 : leftWedge ξ₂ a = 0 := by simpa [a] using hu2
  have hzero := congrArg (fun B : Alt 1 E => B ![v₂]) ha2
  have ha : a = 0 := by
    ext w
    rw [Subsingleton.elim w Fin.elim0]
    have hv : (0 : Fin 1).removeNth (![v₂] : Fin 1 → E) = Fin.elim0 := Subsingleton.elim _ _
    rw [leftWedge_apply,Fin.sum_univ_one,hv] at hzero
    simpa [h22] using hzero
  have hz : ∀ (ξ : E →L[ℝ] ℂ) (k : ℕ), leftWedge ξ (0 : Alt k E) = 0 := by
    intro ξ k
    ext w
    simp [leftWedge_apply]
  rw [← hHU,← hUa,ha,hz,hz]

end ThreeCovectors



section ActiveTheta

open TorusDolbeaultSymbols TorusLefschetzWedge TorusLefschetz

private def d4ActiveHolo {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) : AbelianCover g →L[ℝ] ℂ :=
  (ppavCoordZ hg d).restrictScalars ℝ

private def d4ActiveAnti {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) : AbelianCover g →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp (d4ActiveHolo hg d)

private def d4ActiveHoloArea {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) : AbelianCover g →L[ℝ] ℂ :=
  (-Complex.I/2 : ℂ) • d4ActiveHolo hg d

private theorem d4ActiveHoloArea_I {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) (u : AbelianCover g) :
    d4ActiveHoloArea hg d (Complex.I • u) = Complex.I * d4ActiveHoloArea hg d u := by
  change (-Complex.I/2 : ℂ) * ppavCoordZ hg d (Complex.I • u) =
    Complex.I * ((-Complex.I/2 : ℂ) * ppavCoordZ hg d u)
  rw [map_smul]
  ring

private theorem d4ActiveAnti_I {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) (u : AbelianCover g) :
    d4ActiveAnti hg d (Complex.I • u) = -Complex.I * d4ActiveAnti hg d u := by
  change star (ppavCoordZ hg d (Complex.I • u)) = -Complex.I * star (ppavCoordZ hg d u)
  rw [map_smul]
  simp [smul_eq_mul]

private theorem d4Eta_covector_pair {g : ℕ} (hg : 3 ≤ g) (d : Fin 3) :
    (ppavEtaHodgeForm hg d).covector =
      leftWedge (d4ActiveHoloArea hg d) (leftWedge (d4ActiveAnti hg d) unitCov) := by
  let _ : DiscreteTopology (ppavPeriodData g).L₀ := (ppavPeriodData g).fiberDiscrete 0
  ext v
  rw [leftWedge_pair_unit]
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  nth_rw 1 [hv]
  rw [(ppavEtaHodgeForm hg d).covector_apply]
  change (((ppavCoordZ hg d (v 0)).im * (ppavCoordZ hg d (v 1)).re -
    (ppavCoordZ hg d (v 0)).re * (ppavCoordZ hg d (v 1)).im : ℝ) : ℂ) =
      ((-Complex.I/2 : ℂ) * ppavCoordZ hg d (v 0)) * star (ppavCoordZ hg d (v 1)) -
      ((-Complex.I/2 : ℂ) * ppavCoordZ hg d (v 1)) * star (ppavCoordZ hg d (v 0))
  apply Complex.ext <;> simp [div_eq_mul_inv,Complex.mul_re,Complex.mul_im] <;> ring

private def d4ActiveDual (g : ℕ) (i : Fin 3) : AbelianCover g :=
  let v : Fin 3 → ℂ := Pi.single i 1
  ppavSlicePad g ![v 0,v 1-v 0,(v 2-v 1+v 0)/2]

private theorem d4ActiveDual_coord {g : ℕ} (hg : 3 ≤ g) (i d : Fin 3) :
    ppavCoordZ hg d (d4ActiveDual g i) = if d=i then 1 else 0 := by
  unfold d4ActiveDual
  rw [ppavCoordZ_apply,ppavCoverProj_comp_slicePad,ppavZCoord_apply]
  fin_cases i <;> fin_cases d <;>
    norm_num [ppavTwoP,ppavTwoPInt,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Pi.single_apply]

set_option maxHeartbeats 800000 in
private theorem d4Theta_wedge_detects_antiTwo {g : ℕ} (hg : 3 ≤ g)
    (H : Alt 2 (AbelianCover g)) (hH : K H = weight 2 0 • H)
    (hw : wedgeCovector (ppavThetaHodgeForm hg).covector H = 0) : H = 0 := by
  let ξ := d4ActiveHoloArea hg
  let η := d4ActiveAnti hg
  have hsum : (∑ d : Fin 3, leftWedge (ξ d) (leftWedge (η d) H)) = 0 := by
    have he : ∀ d : Fin 3, wedgeCovector (ppavEtaHodgeForm hg d).covector H =
        leftWedge (ξ d) (leftWedge (η d) H) := by
      intro d
      rw [d4Eta_covector_pair]
      exact Semiregularity.Torus.wedge_pair (ξ d) (η d) H
    simp_rw [← he]
    change (∑ d, (wedgeCovectorBilinear (E := AbelianCover g) 2 2).flip H
      (ppavEtaHodgeForm hg d).covector) = 0
    rw [← map_sum, ppavEtaHodgeForm_sum_covector]
    change wedgeCovector ((2 : ℝ) • (ppavThetaHodgeForm hg).covector) H = 0
    rw [wedgeCovector_smul_left,hw]
    change (2 : ℝ) • (0 : Alt 4 (AbelianCover g)) = 0
    exact (smul_zero (A := Alt 4 (AbelianCover g)) (2 : ℝ))
  have hleft (d : Fin 3) : leftWedge (η d) H = 0 := by
    let v := d4ActiveDual g d
    have hI0 : holomorphicInterior v H = 0 := holomorphicInterior_antiholomorphic_zero H hH v
    have hI1 (j : Fin 3) : holomorphicInterior v (leftWedge (η j) H) = 0 := by
      have h := holomorphicInterior_leftWedge_anti (η j) (d4ActiveAnti_I hg j) H v
      rw [hI0] at h
      have hz : leftWedge (η j) (0 : Alt 1 (AbelianCover g)) = 0 := by
        ext w
        simp [leftWedge_apply]
      rwa [hz,add_zero] at h
    have hterm (j : Fin 3) : holomorphicInterior v (leftWedge (ξ j) (leftWedge (η j) H)) =
        (ξ j v) • leftWedge (η j) H := by
      have h := holomorphicInterior_leftWedge_holo (ξ j) (d4ActiveHoloArea_I hg j)
        (leftWedge (η j) H) v
      rw [hI1] at h
      have hz : leftWedge (ξ j) (0 : Alt 2 (AbelianCover g)) = 0 := by
        ext w
        simp [leftWedge_apply]
      rwa [hz,add_zero] at h
    have hs := congrArg (holomorphicInteriorCLM 3 v) hsum
    rw [map_sum,map_zero] at hs
    simp only [holomorphicInteriorCLM_apply,hterm] at hs
    have hval (j : Fin 3) : ξ j v = (-Complex.I/2 : ℂ) * (if j=d then 1 else 0) := by
      change (-Complex.I/2 : ℂ) * ppavCoordZ hg j (d4ActiveDual g d) = _
      rw [d4ActiveDual_coord]
    simp_rw [hval] at hs
    rw [Finset.sum_eq_single d] at hs
    · have hh : (-Complex.I/2 : ℂ) • leftWedge (η d) H = 0 := by simpa using hs
      have hne : (-Complex.I/2 : ℂ) ≠ 0 := div_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (by norm_num)
      exact (smul_eq_zero.1 hh).resolve_left hne
    · intro j _ hj
      simp [hj]
    · simp
  have hval (i j : Fin 3) : η j (d4ActiveDual g i) = if j=i then 1 else 0 := by
    change star (ppavCoordZ hg j (d4ActiveDual g i)) = _
    rw [d4ActiveDual_coord]
    split <;> simp
  refine three_covectors_detect_two (η 0) (η 1) (η 2)
    (d4ActiveDual g 0) (d4ActiveDual g 1) (d4ActiveDual g 2) ?_ ?_ ?_ ?_ ?_ ?_
    H (hleft 0) (hleft 1) (hleft 2) <;> norm_num [hval]

end ActiveTheta



section CovectorExteriorCalculus

open TorusDolbeaultSymbols TorusLefschetzWedge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- Euler's identity on alternating tensors: the sum over a real dual
frame of wedge followed by contraction is exterior degree. -/
private theorem covector_euler (k : ℕ) (a : Alt (k+1) E) :
    (∑ i, leftWedge (coordinate (Module.finBasis ℝ E) i)
      (a.curryLeft (Module.finBasis ℝ E i))) = (k+1 : ℂ) • a := by
  classical
  let b := Module.finBasis ℝ E
  ext v
  simp only [ContinuousAlternatingMap.sum_apply,leftWedge_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  have he (t : Fin (k+1)) :
      ∑ i : Fin (Module.finrank ℝ E),
        coordinate b i (v t) * a.curryLeft (b i) (t.removeNth v) =
          a.curryLeft (v t) (t.removeNth v) := by
    let F : E →ₗ[ℝ] ℂ :=
      { toFun := fun u => a.curryLeft u (t.removeNth v)
        map_add' := fun u w => a.toAlternatingMap.map_vecCons_add _ _ _
        map_smul' := fun r u => a.toAlternatingMap.map_vecCons_smul _ _ _ }
    have h := congrArg F (b.sum_repr (v t))
    simp only [map_sum,map_smul] at h
    exact h.trans (by rfl)
  have hs (t : Fin (k+1)) :
      (-1 : ℤ) ^ (t : ℕ) • a.curryLeft (v t) (t.removeNth v) = a v := by
    have hh := a.toAlternatingMap.map_insertNth t (v t) (t.removeNth v)
    rw [Fin.insertNth_removeNth] at hh
    have heq : Function.update v t (v t) = v := by
      funext i
      by_cases hi : i = t
      · subst i; simp
      · simp [Function.update_of_ne hi]
    rw [heq] at hh
    exact hh.symm
  calc
    _ = ∑ t : Fin (k+1), (-1 : ℤ)^(t : ℕ) • a.curryLeft (v t) (t.removeNth v) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.smul_sum,he]
    _ = ∑ _ : Fin (k+1), a v := Finset.sum_congr rfl (fun t _ => hs t)
    _ = _ := by simp [nsmul_eq_mul]

end CovectorExteriorCalculus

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
