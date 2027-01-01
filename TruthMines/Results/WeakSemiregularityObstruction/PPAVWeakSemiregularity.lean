module

public import TruthMines.Results.WeakSemiregularityObstruction.Statement
public import TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelBundle
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVChernCharacter
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.ChernConnection
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.TorusComparison
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernConnectionGeometry
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.HolomorphicChernTypes
import all TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Nonvanishing
import TruthMines.Core.AlgebraicGeometry.Hodge.LeftWedgeCompatibility
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernConnectionLocal
import all TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DolbeaultDifferential
import all TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DolbeaultContraction
import all TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.HochschildContraction
import all TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DolbeaultDeRham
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
open TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff DirectSum ExteriorAlgebra Manifold Matrix Topology TensorProduct
open scoped TruthMines.Core.AlgebraicGeometry.Hodge.TorusHochschildShortcuts Matrix.Norms.Operator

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

private theorem atiyahCurvatureForm_entry_D_zero (x : ComplexTorus L) (y₀ : AbelianCover g)
    (hx₀ : (QuotientAddGroup.mk y₀ : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet) (a b : Fin 4) :
    chartDbar (entryAlt L E₀ x a b (atiyahCurvatureForm L E₀ c)) y₀ = 0 := by
  let S := (QuotientAddGroup.mk : AbelianCover g → ComplexTorus L) ⁻¹'
    (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet
  have hS : IsOpen S := (trivializationAt (Fin 4 → ℂ) E₀ x).open_baseSet.preimage
    QuotientAddGroup.continuous_mk
  have hx : y₀ ∈ S := hx₀
  let ν := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  let f := fun y => ν • coverConnectionEntry L E₀ c x a b y
  have hf : ContDiffOn ℝ ∞ f S := by
    intro y hy
    have hconst : ContDiffAt ℝ ∞ (fun _ : AbelianCover g => ν) y := contDiffAt_const
    exact (hconst.smul (coverConnectionEntry_smooth L E₀ c x a b y hy)).contDiffWithinAt
  have hK (y : AbelianCover g) : K (f y) = weight 1 1 • f y := by
    change K (ν • coverConnectionEntry L E₀ c x a b y) = _
    rw [map_smul, coverConnectionEntry_weight, smul_comm ν]
  have he : entryAlt L E₀ x a b (atiyahCurvatureForm L E₀ c) =ᶠ[𝓝 y₀]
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


/-- The specified normalized intrinsic Chern–Atiyah curvature is
closed under the actual bundle Dolbeault operator. -/
theorem atiyahCurvatureForm_D_zero :
    bundleEndDolbeaultD L E₀ 1 1
      ⟨atiyahCurvatureForm L E₀ c, atiyahCurvatureForm_mem_pure L E₀ c⟩ = 0 := by
  apply (bundleEndD_eq_zero_iff_center L E₀ _).2
  intro x a b
  apply atiyahCurvatureForm_entry_D_zero L E₀ c
  rw [show (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) = x from Quotient.out_eq x]
  exact mem_baseSet_trivializationAt _ _ _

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
@[no_expose] def canonicalAtiyahHKR :
    TorusHT2 L →ₗ[ℂ] BundleDolbeaultExt L E₀ 2 :=
  (bundleEndDolbeaultExact L E₀ 0 2).mkQ.comp
    (((rawAtiyahHKREval L E₀ c).codRestrict (BundleEndPureForm L E₀ 0 2)
      (rawAtiyahHKREval_pure L E₀ c)).codRestrict (bundleEndDolbeaultClosed L E₀ 0 2)
      (rawAtiyahHKREval_closed L E₀ c))

theorem canonicalAtiyahHKR_isCanonical :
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

@[no_expose] def canonicalSemiregularity :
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

theorem canonicalSemiregularity_isCanonical :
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

theorem canonicalAtiyahHKR_unique {ev : TorusHT2 L →ₗ[ℂ] BundleDolbeaultExt L E₀ 2}
    (h : IsCanonicalAtiyahHKR L E₀ c ev) : ev = canonicalAtiyahHKR L E₀ c := by
  apply LinearMap.ext
  intro κ
  obtain ⟨_,_,hk⟩ := h κ
  obtain ⟨_,_,hk'⟩ := canonicalAtiyahHKR_isCanonical L E₀ c κ
  exact hk.trans hk'.symm

theorem canonicalSemiregularity_unique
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



/-- The global ambient Chern connection intertwines the genuine weighted
inclusion with the native connection in every covering frame. -/
private theorem coverAmbientConnection_intertwines (x₀ : ComplexTorus L) (y u : AbelianCover g)
    (hy : (QuotientAddGroup.mk y : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet) :
    let U := fun z : AbelianCover g =>
      c.frameInclusion (trivializationAt (Fin 4 → ℂ) E₀ x₀) (QuotientAddGroup.mk z)
    (c.ambientChernConnection.map (evalForm (QuotientAddGroup.mk y) (fun _ : Fin 1 => u))) * U y =
      U y * chernConnectionCoeff (coverGram L E₀ c x₀)
        (fun z => (coverGram L E₀ c x₀ z)⁻¹) y u - fderiv ℝ U y u := by
  let x : ComplexTorus L := QuotientAddGroup.mk y
  let e := trivializationAt (Fin 4 → ℂ) E₀ x₀
  let z := chartAt (AbelianCover g) x x
  let base := ((chartAt (AbelianCover g) x).symm : AbelianCover g → ComplexTorus L)
  let Uc := c.frameInclusion e ∘ base
  let Wc := c.frameRetraction e ∘ base
  let Hc := c.chartGram e x
  let U := fun w : AbelianCover g => c.frameInclusion e (QuotientAddGroup.mk w)
  let H := coverGram L E₀ c x₀
  have hz : z ∈ (chartAt (AbelianCover g) x).target :=
    (chartAt (AbelianCover g) x).map_source (mem_chart_source (AbelianCover g) x)
  have hx : base z = x := (chartAt (AbelianCover g) x).left_inv (mem_chart_source (AbelianCover g) x)
  have he : base z ∈ e.baseSet := hx.symm ▸ hy
  have hUc := c.contDiffAt_chartFrameInclusion e hz he
  have hWc := c.contDiffAt_chartFrameRetraction e hz he
  have hWU : (fun w => Wc w * Uc w) =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [nearbyFrame e hz he] with w hw
    exact c.frameRetraction_mul_frameInclusion e hw.2
  have hInt := localAmbientConnection_intertwines (H := Hc) (Hi := fun w => (Hc w)⁻¹)
    (hUc.differentiableAt (by simp)) (hWc.differentiableAt (by simp)) hWU u
  change c.localAmbientConnection e x z u * Uc z =
    Uc z * chernConnectionCoeff Hc (fun w => (Hc w)⁻¹) z u - fderiv ℝ Uc z u at hInt
  have hg : c.ambientChernConnection.map (evalForm x (fun _ : Fin 1 => u)) =
      c.localAmbientConnection e x z u := by
    have hh := c.chartAmbientChernConnection e hz he u
    rw [← hh]
    ext r s
    exact (evalChartForm_center (c.ambientChernConnection r s) x (fun _ : Fin 1 => u)).symm
  have hUEq : Uc = U := by
    dsimp [Uc,U,base]
    rw [torus_chartAt_symm L x]
    rfl
  have hHEq : Hc = H := coverGram_eq_chartGram L E₀ c x₀ x
  have hq : (QuotientAddGroup.mk z : ComplexTorus L) = x := by
    rw [← hx]
    exact (congrFun (torus_chartAt_symm L x) z).symm
  let d := z-y
  have hd : d ∈ L := QuotientAddGroup.eq_iff_sub_mem.1 hq
  have hplus : y+d=z := by dsimp [d]; abel
  have hper : ∀ w : AbelianCover g, U (w+d) = U w := by
    intro w
    change c.frameInclusion e (QuotientAddGroup.mk (w+d)) =
      c.frameInclusion e (QuotientAddGroup.mk w)
    rw [QuotientAddGroup.mk_add,(QuotientAddGroup.eq_zero_iff d).2 hd,add_zero]
  have hU := hper y
  have hUd := period_fderiv (f := U) hper y
  have hC := coverChernCoeff_period L E₀ c x₀ d hd y u
  rw [hplus] at hU hUd hC
  rw [← hg,hUEq,hHEq,hU,hC] at hInt
  change _ * U y = U y * _ - (fderiv ℝ U y) u
  have hdU := congrArg (fun F : AbelianCover g →L[ℝ] Matrix (ι × Fin 4) (Fin 4) ℂ => F u) hUd
  exact hInt.trans (congrArg (fun D => U y * chernConnectionCoeff (coverGram L E₀ c x₀)
    (fun z => (coverGram L E₀ c x₀ z)⁻¹) y u - D) hdU)



private theorem ambientFiberMatrix_eq_frame_at (x₀ x : ComplexTorus L)
    (hx : x ∈ (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet)
    (T : E₀ x →ₗ[ℂ] E₀ x) :
    ambientFiberMatrix L E₀ c x T =
      c.frameInclusion (trivializationAt (Fin 4 → ℂ) E₀ x₀) x *
        nativeEndMatrix L E₀ x₀ x T *
          c.frameRetraction (trivializationAt (Fin 4 → ℂ) E₀ x₀) x := by
  unfold ambientFiberMatrix nativeEndMatrix WeightedBundleCharts.frameInclusion
    WeightedBundleCharts.frameRetraction
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe]
  rw [(trivializationAt (Fin 4 → ℂ) E₀ x₀).symmL_continuousLinearMapAt hx,
    (trivializationAt (Fin 4 → ℂ) E₀ x₀).symmL_continuousLinearMapAt hx]

private def ambientEntryLM (x : ComplexTorus L) (r s : ι × Fin 4) :
    (E₀ x →ₗ[ℂ] E₀ x) →ₗ[ℝ] ℂ :=
  (((LinearMap.proj s).comp (LinearMap.proj r)).comp
    (ambientFiberMatrix L E₀ c x)).restrictScalars ℝ

private def ambientEntryAlt {k : ℕ} (η : RawEndForm L E₀ k) (r s : ι × Fin 4)
    (y : AbelianCover g) : Alt k (AbelianCover g) :=
  let x : ComplexTorus L := QuotientAddGroup.mk y
  altOfLinear ((ambientEntryLM L E₀ c x r s).compAlternatingMap (η x))

private theorem ambientEntryAlt_apply {k : ℕ} (η : RawEndForm L E₀ k)
    (r s : ι × Fin 4) (y : AbelianCover g) (v : Fin k → AbelianCover g) :
    ambientEntryAlt L E₀ c η r s y v =
      ambientFiberMatrix L E₀ c (QuotientAddGroup.mk y)
        (η (QuotientAddGroup.mk y) v) r s := rfl

private theorem ambientEntryAlt_period {k : ℕ} (η : RawEndForm L E₀ k)
    (r s : ι × Fin 4) (d : AbelianCover g) (hd : d ∈ L) (y : AbelianCover g) :
    ambientEntryAlt L E₀ c η r s (y+d) = ambientEntryAlt L E₀ c η r s y := by
  have hq : (QuotientAddGroup.mk (y+d) : ComplexTorus L) = QuotientAddGroup.mk y := by
    rw [QuotientAddGroup.mk_add,(QuotientAddGroup.eq_zero_iff d).2 hd,add_zero]
  exact congrArg (fun x : ComplexTorus L => altOfLinear
    ((ambientEntryLM L E₀ c x r s).compAlternatingMap (η x))) hq

private theorem ambientEntryAlt_eq_frame {k : ℕ} (η : RawEndForm L E₀ k)
    (x₀ : ComplexTorus L) (r s : ι × Fin 4) (y : AbelianCover g)
    (hy : (QuotientAddGroup.mk y : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet) :
    ambientEntryAlt L E₀ c η r s y =
      ∑ a : Fin 4, ∑ b : Fin 4,
        (c.frameInclusion (trivializationAt (Fin 4 → ℂ) E₀ x₀) (QuotientAddGroup.mk y) r a *
          c.frameRetraction (trivializationAt (Fin 4 → ℂ) E₀ x₀) (QuotientAddGroup.mk y) b s) •
          entryAlt L E₀ x₀ a b η y := by
  let x : ComplexTorus L := QuotientAddGroup.mk y
  let e := trivializationAt (Fin 4 → ℂ) E₀ x₀
  ext v
  rw [ambientEntryAlt_apply,ambientFiberMatrix_eq_frame_at L E₀ c x₀ x hy]
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Finset.mul_sum,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,nativeEndMatrix_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change c.frameInclusion e x r a * (trivEntryLM L E₀ x₀ x a b (η x v) *
    c.frameRetraction e x b s) = (c.frameInclusion e x r a * c.frameRetraction e x b s) *
      trivEntryLM L E₀ x₀ x a b (η x v)
  ring

private theorem ambientEntryAlt_contDiffOn {k p : ℕ} {η : RawEndForm L E₀ k}
    (hη : rawEndSmoothPure L E₀ p η) (x₀ : ComplexTorus L) (r s : ι × Fin 4) :
    ContDiffOn ℝ ∞ (ambientEntryAlt L E₀ c η r s)
      (QuotientAddGroup.mk ⁻¹' (trivializationAt (Fin 4 → ℂ) E₀ x₀).baseSet) := by
  let e := trivializationAt (Fin 4 → ℂ) E₀ x₀
  let S := (QuotientAddGroup.mk : AbelianCover g → ComplexTorus L) ⁻¹' e.baseSet
  have hU (a : Fin 4) : ContDiffOn ℝ ∞ (fun y =>
      c.frameInclusion e (QuotientAddGroup.mk y) r a) S := by
    intro y hy
    let f' : Matrix (ι × Fin 4) (Fin 4) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun M => M r a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let f := f'.toContinuousLinearMap
    exact (f.contDiff.contDiffAt.comp y (frameInclusion_contDiffAt_cover L E₀ c x₀ y hy)).contDiffWithinAt
  have hR (b : Fin 4) : ContDiffOn ℝ ∞ (fun y =>
      c.frameRetraction e (QuotientAddGroup.mk y) b s) S := by
    intro y hy
    let f' : Matrix (Fin 4) (ι × Fin 4) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun M => M b s, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let f := f'.toContinuousLinearMap
    exact (f.contDiff.contDiffAt.comp y (frameRetraction_contDiffAt_cover L E₀ c x₀ y hy)).contDiffWithinAt
  have hsum : ContDiffOn ℝ ∞ (fun y => ∑ a : Fin 4, ∑ b : Fin 4,
      (c.frameInclusion e (QuotientAddGroup.mk y) r a *
        c.frameRetraction e (QuotientAddGroup.mk y) b s) • entryAlt L E₀ x₀ a b η y) S := by
    apply ContDiffOn.sum
    intro a _
    apply ContDiffOn.sum
    intro b _
    exact ((hU a).mul (hR b)).smul (hη.1 x₀ a b)
  exact hsum.congr (fun y hy => ambientEntryAlt_eq_frame L E₀ c η x₀ r s y hy)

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
      simpa only [covector_cast_self] using (wedgeCovector_leftWedge_pair (ξ d) (η d) H)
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



/-- The graded exterior ring of pointwise complex-valued real
covectors; the multiplication is the same geometric wedge as in
`SmoothExteriorRing`. -/
private abbrev CovectorExterior (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ⨁ k, Alt k E

private theorem cast_covector_eval {k l : ℕ} (h : k = l) (a : Alt k E) (v : Fin l → E) :
    (cast (congrArg (fun n => Alt n E) h) a) v = a (v ∘ finCongr h) := by
  cases h
  rfl

private local instance : GradedMonoid.GOne (fun k : ℕ => Alt k E) where
  one := TorusLefschetz.unitCov

private local instance : GradedMonoid.GMul (fun k : ℕ => Alt k E) where
  mul := wedgeCovector

private local instance : GradedMonoid.GMonoid (fun k : ℕ => Alt k E) where
  one_mul a := by
    obtain ⟨k,a⟩ := a
    apply Sigma.ext (Nat.zero_add k)
    apply heq_of_cast_eq
    ext v
    rw [cast_covector_eval]
    change wedgeCovector TorusLefschetz.unitCov a (v ∘ finCongr (Nat.zero_add k)) = _
    rw [wedgeCovector_degreeZero_eval]
    simp [TorusLefschetz.unitCov]
  mul_one a := by
    obtain ⟨k,a⟩ := a
    apply Sigma.ext (Nat.add_zero k)
    apply heq_of_cast_eq
    ext v
    rw [cast_covector_eval]
    change wedgeCovector a TorusLefschetz.unitCov (v ∘ finCongr (Nat.add_zero k)) = a v
    have he := wedgeCovector_swap_eval a (TorusLefschetz.unitCov : Alt 0 E) v
    have h0 := wedgeCovector_degreeZero_eval (TorusLefschetz.unitCov : Alt 0 E) a v
    rw [Nat.mul_zero,pow_zero,one_smul] at he
    have h0' : wedgeCovector TorusLefschetz.unitCov a (v ∘ finCongr (Nat.zero_add k)) = a v := by
      simpa [TorusLefschetz.unitCov] using h0
    change wedgeCovector a TorusLefschetz.unitCov v = a v
    exact he.symm.trans h0'
  mul_assoc a b c := by
    obtain ⟨k,a⟩ := a
    obtain ⟨l,b⟩ := b
    obtain ⟨m,c⟩ := c
    apply Sigma.ext (Nat.add_assoc k l m)
    apply heq_of_cast_eq
    ext v
    rw [cast_covector_eval]
    exact wedgeCovector_assoc_eval a b c v

private local instance : DirectSum.GNonUnitalNonAssocSemiring (fun k : ℕ => Alt k E) where
  mul_zero a := (wedgeCovectorBilinear _ _ a).map_zero
  zero_mul {i j} b := by
    exact LinearMap.congr_fun (LinearMap.map_zero (wedgeCovectorBilinear (E := E) i j)) b
  mul_add a b c := (wedgeCovectorBilinear _ _ a).map_add b c
  add_mul a b c := by
    exact LinearMap.congr_fun (LinearMap.map_add (wedgeCovectorBilinear (E := E) _ _) a b) c

private local instance : DirectSum.GSemiring (fun k : ℕ => Alt k E) where
  natCast n := n • TorusLefschetz.unitCov
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul (TorusLefschetz.unitCov : Alt 0 E) n

private local instance : DirectSum.GRing (fun k : ℕ => Alt k E) where
  intCast
    | .ofNat n => n • TorusLefschetz.unitCov
    | .negSucc n => -((n+1) • TorusLefschetz.unitCov)
  intCast_ofNat _ := rfl
  intCast_negSucc_ofNat _ := rfl

private local instance : Ring (CovectorExterior E) := DirectSum.ring _

private abbrev covOf {k : ℕ} (a : Alt k E) : CovectorExterior E :=
  DirectSum.of (fun k => Alt k E) k a

private theorem covOf_wedge {k l : ℕ} (a : Alt k E) (b : Alt l E) :
    covOf (wedgeCovector a b) = covOf a * covOf b := (DirectSum.of_mul_of (A := fun n : ℕ => Alt n E) a b).symm

private theorem covOf_cast {k l : ℕ} (h : k = l) (a : Alt k E) :
    covOf (cast (congrArg (fun n => Alt n E) h) a) = covOf a := by
  cases h
  rfl

private theorem covOf_leftWedge {k : ℕ} (ξ : E →L[ℝ] ℂ) (a : Alt k E) :
    covOf (leftWedge ξ a) = covOf (leftWedge ξ TorusLefschetz.unitCov) * covOf a := by
  rw [← covOf_wedge,← covOf_cast (Nat.add_comm 1 k)]
  congr 1
  exact (wedgeCovector_leftWedge_one ξ a).symm


private def covConstants : ℂ →+* CovectorExterior E where
  toFun z := covOf (z • (TorusLefschetz.unitCov : Alt 0 E))
  map_zero' := by simp
  map_one' := by rw [one_smul]; exact (DirectSum.one_def _).symm
  map_add' z w := by rw [add_smul]; exact map_add _ _ _
  map_mul' z w := by
    rw [← covOf_wedge]
    congr 1
    ext v
    have h := wedgeCovector_degreeZero_eval (z • (TorusLefschetz.unitCov : Alt 0 E))
      (w • (TorusLefschetz.unitCov : Alt 0 E)) v
    simpa [TorusLefschetz.unitCov] using h.symm

private theorem covConstants_mul_of (z : ℂ) {k : ℕ} (a : Alt k E) :
    covConstants z * covOf a = covOf (z • a) := by
  change covOf (z • (TorusLefschetz.unitCov : Alt 0 E)) * _ = _
  rw [← covOf_wedge,← covOf_cast (Nat.zero_add k)]
  congr 1
  ext v
  rw [cast_covector_eval]
  have h := wedgeCovector_degreeZero_eval (z • (TorusLefschetz.unitCov : Alt 0 E)) a v
  simpa [TorusLefschetz.unitCov,smul_eq_mul] using h

private theorem covConstants_center (z : ℂ) (a : CovectorExterior E) :
    covConstants z * a = a * covConstants z := by
  refine DirectSum.induction_on a ?_ ?_ ?_
  · simp
  · intro k a
    change covOf (z • (TorusLefschetz.unitCov : Alt 0 E)) * covOf a =
      covOf a * covOf (z • (TorusLefschetz.unitCov : Alt 0 E))
    rw [← covOf_wedge,← covOf_wedge,← covOf_cast (Nat.add_comm k 0)]
    congr 1
    ext v
    rw [cast_covector_eval]
    have h := wedgeCovector_swap_eval (z • (TorusLefschetz.unitCov : Alt 0 E)) a v
    simpa using h.symm
  · intro x y hx hy
    rw [mul_add,add_mul,hx,hy]

private theorem covOf_smul (z : ℂ) {k : ℕ} (a : Alt k E) :
    covOf (z • a) = z • covOf a := by
  change (DirectSum.lof ℂ ℕ (fun n => Alt n E) k) (z • a) =
    z • (DirectSum.lof ℂ ℕ (fun n => Alt n E) k) a
  exact map_smul _ _ _

private theorem covConstants_smul_one (z : ℂ) :
    z • (1 : CovectorExterior E) = covConstants z := by
  rw [DirectSum.one_def]
  exact (covOf_smul z TorusLefschetz.unitCov).symm

private theorem covConstants_mul_all (z : ℂ) (a : CovectorExterior E) : covConstants z * a = z • a := by
  refine DirectSum.induction_on a ?_ ?_ ?_
  · simp
  · intro k a
    exact (covConstants_mul_of z a).trans (covOf_smul z a)
  · intro a b ha hb
    rw [mul_add,smul_add,ha,hb]

private local instance : Algebra ℂ (CovectorExterior E) :=
  Algebra.ofModule' (fun z a => (congrArg (· * a) (covConstants_smul_one z)).trans
    (covConstants_mul_all z a))
    (fun z a => (congrArg (a * ·) (covConstants_smul_one z)).trans
      ((covConstants_center z a).symm.trans (covConstants_mul_all z a)))

private def covInterior (z : E) : CovectorExterior E →+ CovectorExterior E :=
  DirectSum.toAddMonoid fun k =>
    match k with
    | 0 => 0
    | n+1 => (DirectSum.of (fun k => Alt k E) n).comp
        (holomorphicInteriorCLM n z).toLinearMap.toAddMonoidHom

private theorem covInterior_zeroDegree (z : E) (a : Alt 0 E) :
    covInterior z (covOf a) = 0 := by
  unfold covInterior
  rw [DirectSum.toAddMonoid_of]
  rfl

private theorem covInterior_succ (z : E) {k : ℕ} (a : Alt (k+1) E) :
    covInterior z (covOf a) = covOf (holomorphicInterior z a) := by
  unfold covInterior
  rw [DirectSum.toAddMonoid_of]
  change covOf (holomorphicInteriorCLM k z a) = _
  rw [holomorphicInteriorCLM_apply]

private theorem covInterior_map_smul (z : E) (s : ℂ) (a : CovectorExterior E) :
    covInterior z (s • a) = s • covInterior z a := by
  refine DirectSum.induction_on a ?_ ?_ ?_
  · simp
  · rintro (_ | k) a
    · rw [← covOf_smul,covInterior_zeroDegree,covInterior_zeroDegree,smul_zero]
    · rw [← covOf_smul,covInterior_succ,covInterior_succ,
        holomorphicInterior_smul_form,covOf_smul]
  · intro a b ha hb
    rw [smul_add,map_add,map_add,smul_add,ha,hb]

private theorem covOf_zero_scalar (a : Alt 0 E) :
    covOf a = covConstants (a Fin.elim0) := by
  change _ = covOf (_ • TorusLefschetz.unitCov)
  congr 1
  ext v
  rw [Subsingleton.elim v Fin.elim0]
  simp [TorusLefschetz.unitCov]



private theorem covInterior_generator (z : E) (ξ : E →L[ℝ] ℂ) :
    covInterior z (covOf (leftWedge ξ TorusLefschetz.unitCov)) =
      covConstants ((1/2 : ℂ) * (ξ z-Complex.I*ξ (Complex.I • z))) := by
  rw [covInterior_succ,covOf_zero_scalar]
  congr 1
  simp only [holomorphicInterior_eq,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.curryLeft_apply_apply,
    leftWedge_apply,Fin.sum_univ_one,smul_eq_mul]
  simp [TorusLefschetz.unitCov]

private theorem covInterior_gradeOne_mul (z : E) (ξ : E →L[ℝ] ℂ) (a : CovectorExterior E) :
    covInterior z (covOf (leftWedge ξ TorusLefschetz.unitCov) * a) =
      covInterior z (covOf (leftWedge ξ TorusLefschetz.unitCov)) * a -
        covOf (leftWedge ξ TorusLefschetz.unitCov) * covInterior z a := by
  refine DirectSum.induction_on a ?_ ?_ ?_
  · simp
  · rintro (_ | k) b
    · rw [covInterior_zeroDegree, mul_zero,sub_zero]
      have hb : covOf b = (b Fin.elim0) • (1 : CovectorExterior E) := by
        rw [covOf_zero_scalar,covConstants_smul_one]
      change covInterior z (covOf (leftWedge ξ TorusLefschetz.unitCov) * covOf b) =
        covInterior z (covOf (leftWedge ξ TorusLefschetz.unitCov)) * covOf b
      rw [hb,mul_smul_comm,mul_one,covInterior_map_smul,mul_smul_comm,mul_one]
    · rw [← covOf_leftWedge,covInterior_succ,covInterior_generator,covInterior_succ,
        ← covOf_leftWedge]
      have hraw :
          holomorphicInterior z (leftWedge ξ b) + leftWedge ξ (holomorphicInterior z b) =
            (((1/2 : ℂ) * (ξ z-Complex.I*ξ (Complex.I • z))) • b) := by
        rw [holomorphicInterior_leftWedge_raw,smul_smul,← sub_smul,smul_smul]
      have h := congrArg (fun a : Alt (k+1) E => covOf a) hraw
      change (DirectSum.of (fun i => Alt i E) (k+1)) (_+_) = _ at h
      rw [map_add, ← covConstants_mul_of] at h
      exact eq_sub_of_add_eq h
  · intro a b ha hb
    rw [mul_add,map_add,map_add,mul_add,mul_add,ha,hb]
    abel

/-- The actual holomorphic interior operation on homogeneous covectors
is a graded derivation; Euler's identity reduces this to the one-form
Koszul pairing rule. -/
private theorem covInterior_mul_homogeneous (z : E) (n : ℕ)
    (a : Alt n E) (b : CovectorExterior E) :
    covInterior z (covOf a * b) = covInterior z (covOf a) * b +
      (-1 : ℂ)^n • (covOf a * covInterior z b) := by
  induction n with
  | zero =>
    rw [covInterior_zeroDegree,zero_mul,zero_add,pow_zero,one_smul,covOf_zero_scalar]
    rw [covConstants_mul_all,covConstants_mul_all]
    exact covInterior_map_smul z _ _
  | succ n ih =>
    let X := fun i => covOf (a.curryLeft (Module.finBasis ℝ E i))
    let L₁ := fun i => covOf (leftWedge
      (coordinate (Module.finBasis ℝ E) i) TorusLefschetz.unitCov)
    have he := congrArg (fun w : Alt (n+1) E => covOf w) (covector_euler n a)
    change (DirectSum.of (fun i => Alt i E) (n+1)) (∑ i, _) = _ at he
    rw [map_sum,covOf_smul] at he
    have he' : (∑ i, L₁ i * X i) = (n+1 : ℂ) • covOf a := by
      rw [← he]
      apply Finset.sum_congr rfl
      intro i _
      exact (covOf_leftWedge _ _).symm
    have hA : covOf a = ((n+1 : ℂ)⁻¹) • ∑ i, L₁ i * X i := by
      rw [he',smul_smul,inv_mul_cancel₀,one_smul]
      exact_mod_cast (Nat.succ_ne_zero n)
    let P := fun x : CovectorExterior E =>
      covInterior z (x*b) = covInterior z x * b + (-1 : ℂ)^(n+1) • (x*covInterior z b)
    have hterm (i : Fin (Module.finrank ℝ E)) : P (L₁ i * X i) := by
      dsimp only [P,L₁,X]
      rw [mul_assoc,covInterior_gradeOne_mul, ih, covInterior_gradeOne_mul,
        mul_add,mul_smul_comm,sub_mul,pow_succ,mul_neg_one,neg_smul]
      simp only [mul_assoc]
      abel
    have hadd {x y : CovectorExterior E} (hx : P x) (hy : P y) : P (x+y) := by
      dsimp only [P] at *
      rw [add_mul,map_add,map_add,add_mul,add_mul,smul_add,hx,hy]
      abel
    have hzero : P 0 := by simp [P]
    have hsum : P (∑ i, L₁ i * X i) := by
      refine Finset.induction_on Finset.univ ?_ ?_
      · simpa using hzero
      · intro i s hi hs
        rw [Finset.sum_insert hi]
        exact hadd (hterm i) hs
    have hsmul (r : ℂ) {x : CovectorExterior E} (hx : P x) : P (r • x) := by
      dsimp only [P] at *
      rw [smul_mul_assoc,covInterior_map_smul,covInterior_map_smul,
        smul_mul_assoc,smul_mul_assoc,hx,smul_add]
      congr 1
      rw [smul_comm r ((-1 : ℂ)^(n+1))]
    rw [hA]
    exact hsmul _ hsum

private theorem covOf_injective (n : ℕ) :
    Function.Injective (fun a : Alt n E => covOf a) := by
  intro a b h
  exact DirectSum.of_injective (β := fun k => Alt k E) n h

private theorem covOf_swap {k l : ℕ} (a : Alt k E) (b : Alt l E) :
    covOf a * covOf b = (-1 : ℂ)^(k*l) • (covOf b * covOf a) := by
  rw [← covOf_wedge,← covOf_wedge,← covOf_smul,← covOf_cast (Nat.add_comm l k)]
  congr 1
  ext v
  rw [cast_covector_eval,ContinuousAlternatingMap.smul_apply]
  rw [wedgeCovector_swap_eval a b v,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,smul_eq_mul,← mul_assoc]
  rw [← pow_add,show k*l+k*l=2*(k*l) by ring,pow_mul]
  simp
  all_goals omega

private theorem covOf_even_comm {k : ℕ} (a : Alt (2*k) E) (b : CovectorExterior E) :
    covOf a * b = b * covOf a := by
  refine DirectSum.induction_on b ?_ ?_ ?_
  · simp
  · intro l b
    rw [covOf_swap,show 2*k*l = 2*(k*l) by ring,pow_mul]
    norm_num
  · intro u v hu hv
    rw [mul_add,add_mul,hu,hv]

private abbrev CovMatrix (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Matrix (Fin 4) (Fin 4) (CovectorExterior E)

private def matrixHomogeneous (k : ℕ) (A : CovMatrix E) : Prop :=
  ∀ i j, ∃ a : Alt k E, A i j = covOf a

private theorem matrixHomogeneous_mul {k l : ℕ} {A B : CovMatrix E}
    (hA : matrixHomogeneous k A) (hB : matrixHomogeneous l B) :
    matrixHomogeneous (k+l) (A*B) := by
  intro i j
  choose a ha using hA i
  choose b hb using fun t => hB t j
  refine ⟨∑ t, wedgeCovector (a t) (b t),?_⟩
  rw [Matrix.mul_apply]
  change _ = (DirectSum.of (fun n => Alt n E) (k+l)) (∑ t, _)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [ha t,hb t]
  exact (covOf_wedge _ _).symm

private theorem matrixHomogeneous_one : matrixHomogeneous 0 (1 : CovMatrix E) := by
  classical
  intro i j
  by_cases h : i=j
  · subst j
    exact ⟨TorusLefschetz.unitCov,by rw [Matrix.one_apply_eq,DirectSum.one_def]; rfl⟩
  · exact ⟨0,by rw [Matrix.one_apply_ne h]; exact (map_zero (DirectSum.of (fun n => Alt n E) 0)).symm⟩

private theorem matrixHomogeneous_pow {A : CovMatrix E}
    (h : matrixHomogeneous 2 A) (n : ℕ) :
    matrixHomogeneous (2*n) (A^n) := by
  induction n with
  | zero => exact matrixHomogeneous_one
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact matrixHomogeneous_mul ih h

private def matrixInterior (z : E) : CovMatrix E →+ CovMatrix E where
  toFun A := A.map (covInterior z)
  map_zero' := by apply Matrix.ext; intro i j; exact map_zero (covInterior z)
  map_add' A B := by apply Matrix.ext; intro i j; exact map_add (covInterior z) _ _

private theorem matrixInterior_mul {k : ℕ} {A : CovMatrix E}
    (z : E) (hA : matrixHomogeneous k A) (B : CovMatrix E) :
    matrixInterior z (A*B) = matrixInterior z A * B +
      (-1 : ℂ)^k • (A * matrixInterior z B) := by
  apply Matrix.ext
  intro i j
  change covInterior z (∑ t, A i t * B t j) =
    (∑ t, covInterior z (A i t) * B t j) +
      (-1 : ℂ)^k • ∑ t, A i t * covInterior z (B t j)
  rw [map_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨a,ha⟩ := hA i t
  rw [ha]
  exact covInterior_mul_homogeneous z k a (B t j)

private theorem matrixInterior_trace (z : E) (A : CovMatrix E) :
    covInterior z (Matrix.trace A) = Matrix.trace (matrixInterior z A) := by
  exact map_sum _ _ _

private theorem matrixTrace_even_cyclic {k : ℕ} {A : CovMatrix E}
    (hA : matrixHomogeneous (2*k) A) (B : CovMatrix E) :
    Matrix.trace (A*B) = Matrix.trace (B*A) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨a,ha⟩ := hA j i
  rw [ha,covOf_even_comm]

private theorem matrixInterior_one (z : E) : matrixInterior z (1 : CovMatrix E) = 0 := by
  apply Matrix.ext
  intro i j
  obtain ⟨a,ha⟩ := (matrixHomogeneous_one (E := E)) i j
  change covInterior z ((1 : CovMatrix E) i j) = 0
  rw [ha,covInterior_zeroDegree]

private theorem matrixInterior_mul_even {k : ℕ} {A : CovMatrix E}
    (z : E) (hA : matrixHomogeneous (2*k) A) (B : CovMatrix E) :
    matrixInterior z (A*B) = matrixInterior z A * B + A * matrixInterior z B := by
  rw [matrixInterior_mul z hA, pow_mul]
  norm_num

/-- Cyclic trace differentiation of an actual even-degree matrix power.
No commutation of the endomorphism entries is assumed beyond graded
scalar exterior multiplication. -/
private theorem matrixTrace_derivative_power (z : E) {A : CovMatrix E}
    (hA : matrixHomogeneous 2 A) (n m : ℕ) :
    Matrix.trace (A^m * matrixInterior z (A^(n+1))) =
      (n+1 : ℂ) • Matrix.trace (A^(m+n) * matrixInterior z A) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ A (n+1),matrixInterior_mul_even z (matrixHomogeneous_pow hA _),
      mul_add,Matrix.trace_add,← mul_assoc,← mul_assoc]
    have hc : Matrix.trace (A^m * matrixInterior z (A^(n+1)) * A) =
        Matrix.trace (A^(m+1) * matrixInterior z (A^(n+1))) := by
      rw [← matrixTrace_even_cyclic (k := 1) (A := A) (by simpa using hA),
        ← mul_assoc,← pow_succ']
    rw [hc,ih,← pow_add]
    rw [show m+1+n=m+(n+1) by omega, Nat.cast_succ,
      add_smul,one_smul]
    simp only [add_smul,one_smul]

private theorem matrixTrace_derivative (z : E) {A : CovMatrix E}
    (hA : matrixHomogeneous 2 A) (q : ℕ) :
    covInterior z (Matrix.trace (A^(q+1))) =
      (q+1 : ℂ) • Matrix.trace (A^q * matrixInterior z A) := by
  rw [matrixInterior_trace]
  simpa using matrixTrace_derivative_power z hA q 0

private theorem matrixTrace_diagonal_mul (a : CovectorExterior E) (B : CovMatrix E) :
    Matrix.trace (Matrix.diagonal (fun _ => a) * B) = a * Matrix.trace B := by
  simp [Matrix.trace,Matrix.diagonal_mul,Finset.mul_sum,Matrix.diag]

private theorem matrixTrace_mul_diagonal (a : CovectorExterior E) (B : CovMatrix E) :
    Matrix.trace (B * Matrix.diagonal (fun _ => a)) = Matrix.trace B * a := by
  simp [Matrix.trace,Matrix.mul_diagonal,Finset.sum_mul,Matrix.diag]

section RawMatrixComparison

variable {g : ℕ} (L : Submodule ℤ (AbelianCover g)) [DiscreteTopology L]
variable (E₀ : ComplexTorus L → Type)
  [TopologicalSpace (TotalSpace (Fin 4 → ℂ) E₀)]
  [∀ x, TopologicalSpace (E₀ x)] [∀ x, AddCommGroup (E₀ x)]
  [∀ x, Module ℂ (E₀ x)] [∀ x, Module ℝ (E₀ x)]
  [∀ x, IsScalarTower ℝ ℂ (E₀ x)]
  [FiberBundle (Fin 4 → ℂ) E₀] [VectorBundle ℂ (Fin 4 → ℂ) E₀]

private def rawCovMatrix {k : ℕ} (x : ComplexTorus L) (η : RawEndForm L E₀ k) :
    CovMatrix (AbelianCover g) :=
  fun a b => covOf (entryAlt L E₀ x a b η (Quotient.out x))

private theorem rawCovMatrix_homogeneous {k : ℕ} (x : ComplexTorus L) (η : RawEndForm L E₀ k) :
    matrixHomogeneous k (rawCovMatrix L E₀ x η) :=
  fun i j => ⟨_,rfl⟩

private theorem rawCovMatrix_add {k : ℕ} (x : ComplexTorus L) (η ξ : RawEndForm L E₀ k) :
    rawCovMatrix L E₀ x (η+ξ) = rawCovMatrix L E₀ x η + rawCovMatrix L E₀ x ξ := by
  apply Matrix.ext
  intro a b
  change covOf (entryAlt L E₀ x a b (η+ξ) _) =
    covOf (entryAlt L E₀ x a b η _) + covOf (entryAlt L E₀ x a b ξ _)
  rw [entryAlt_add]
  exact map_add (DirectSum.of (fun n => Alt n (AbelianCover g)) k) _ _

private theorem rawCovMatrix_smul {k : ℕ} (x : ComplexTorus L) (r : ℂ) (η : RawEndForm L E₀ k) :
    rawCovMatrix L E₀ x (r • η) = r • rawCovMatrix L E₀ x η := by
  apply Matrix.ext
  intro a b
  change covOf (entryAlt L E₀ x a b (r • η) _) = r • covOf (entryAlt L E₀ x a b η _)
  rw [entryAlt_smul,Pi.smul_apply,covOf_smul]

private theorem rawCovMatrix_wedge {k l : ℕ} (x : ComplexTorus L)
    (η : RawEndForm L E₀ k) (ξ : RawEndForm L E₀ l) :
    rawCovMatrix L E₀ x (rawEndWedge L E₀ η ξ) =
      rawCovMatrix L E₀ x η * rawCovMatrix L E₀ x ξ := by
  have hx : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) = x := Quotient.out_eq x
  have hy : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet := by rw [hx]; exact mem_baseSet_trivializationAt _ _ _
  apply Matrix.ext
  intro a b
  change covOf (entryAlt L E₀ x a b (rawEndWedge L E₀ η ξ) _) =
    ∑ i, covOf (entryAlt L E₀ x a i η _) * covOf (entryAlt L E₀ x i b ξ _)
  rw [entryAlt_rawEndWedge L E₀ x a b η ξ _ hy]
  change (DirectSum.of (fun n => Alt n (AbelianCover g)) (k+l)) (∑ i, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact covOf_wedge _ _

private theorem rawCovMatrix_cast {k l : ℕ} (h : k=l) (x : ComplexTorus L)
    (η : RawEndForm L E₀ k) :
    rawCovMatrix L E₀ x (rawEndCast L E₀ h η) = rawCovMatrix L E₀ x η := by
  subst l
  rw [rawEndCast_refl]

private theorem rawCovMatrix_interior {k : ℕ} (x : ComplexTorus L)
    (η : RawEndForm L E₀ (k+1)) (z : AbelianCover g) :
    rawCovMatrix L E₀ x (rawEndHoloInterior L E₀ z η) =
      matrixInterior z (rawCovMatrix L E₀ x η) := by
  apply Matrix.ext
  intro a b
  change covOf (entryAlt L E₀ x a b (rawEndHoloInterior L E₀ z η) _) =
    covInterior z (covOf (entryAlt L E₀ x a b η _))
  rw [entryAlt_rawEndHoloInterior,covInterior_succ]

private theorem rawCovMatrix_trace {k : ℕ} (x : ComplexTorus L)
    (η : RawEndForm L E₀ k) :
    covOf (rawEndTrace L E₀ η x) = Matrix.trace (rawCovMatrix L E₀ x η) := by
  have hx : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) = x := Quotient.out_eq x
  have hy : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet := by rw [hx]; exact mem_baseSet_trivializationAt _ _ _
  have h := rawEndTrace_eq_entries L E₀ η x (Quotient.out x) hy
  rw [hx] at h
  rw [h]
  exact map_sum (DirectSum.of (fun n => Alt n (AbelianCover g)) k) _ _

private theorem rawCovMatrix_scalar {k : ℕ} (x : ComplexTorus L) (a : Alt k (AbelianCover g)) :
    rawCovMatrix L E₀ x (rawScalarIdForm L E₀ a) =
      Matrix.diagonal (fun _ => covOf a) := by
  classical
  have hx : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) = x := Quotient.out_eq x
  have hy : (QuotientAddGroup.mk (Quotient.out x) : ComplexTorus L) ∈
      (trivializationAt (Fin 4 → ℂ) E₀ x).baseSet := by rw [hx]; exact mem_baseSet_trivializationAt _ _ _
  apply Matrix.ext
  intro i j
  change covOf (entryAlt L E₀ x i j (rawScalarIdForm L E₀ a) _) = _
  rw [entryAlt_scalarId L E₀ a x i j _ hy,Matrix.diagonal_apply]
  split <;> simp_all [covOf]

private theorem rawCovMatrix_power (x : ComplexTorus L) (A : RawEndForm L E₀ 2) (q : ℕ) :
    rawCovMatrix L E₀ x (rawEndPower L E₀ A q) = (rawCovMatrix L E₀ x A)^q := by
  induction q with
  | zero =>
    rw [rawEndPower_zero_eq_scalar,rawCovMatrix_scalar,pow_zero]
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_apply,Matrix.one_apply]
    split
    · change covOf (oneZeroCovector (g := g)).val = 1
      rw [covOf_zero_scalar,show (oneZeroCovector (g := g)).val Fin.elim0 = 1 from rfl,map_one]
    · rfl
  | succ q ih =>
    rw [rawEndPower,rawCovMatrix_wedge,ih,pow_succ]

end RawMatrixComparison

private theorem matrixEven_diagonal_comm {k : ℕ} {A : CovMatrix E}
    (hA : matrixHomogeneous (2*k) A) (a : CovectorExterior E) :
    A * Matrix.diagonal (fun _ => a) = Matrix.diagonal (fun _ => a) * A := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  obtain ⟨b,hb⟩ := hA i j
  rw [hb,covOf_even_comm]

section SmoothTraceComparison

variable {g : ℕ} (L : Submodule ℤ (AbelianCover g)) [DiscreteTopology L]
attribute [local instance] torusChartedSpace torus_isRealManifold

local instance instTorusComplexManifoldSmoothD4Trace :
    IsManifold 𝓘(ℂ, AbelianCover g) ∞ (ComplexTorus L) :=
  haveI : IsManifold 𝓘(ℂ, AbelianCover g) (⊤ : ℕ∞ω) (ComplexTorus L) := torus_isManifold L
  IsManifold.of_le le_top

variable (E₀ : ComplexTorus L → Type)
  [TopologicalSpace (TotalSpace (Fin 4 → ℂ) E₀)]
  [∀ x, TopologicalSpace (E₀ x)] [∀ x, AddCommGroup (E₀ x)]
  [∀ x, Module ℂ (E₀ x)] [∀ x, Module ℝ (E₀ x)]
  [∀ x, IsScalarTower ℝ ℂ (E₀ x)]
  [FiberBundle (Fin 4 → ℂ) E₀] [VectorBundle ℂ (Fin 4 → ℂ) E₀]
  [VectorBundle ℝ (Fin 4 → ℂ) E₀]
  [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℝ, AbelianCover g)]
  [ContMDiffVectorBundle ∞ (Fin 4 → ℂ) E₀ 𝓘(ℂ, AbelianCover g)]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [IsZLattice ℝ L]
variable (c : WeightedBundleCharts (E := AbelianCover g) (M := ComplexTorus L)
  (κ := Fin 4) E₀ ι)

private def covLift {k : ℕ} (a : TorusSmoothForm L k) (y : AbelianCover g) :
    CovectorExterior (AbelianCover g) := covOf (a.lift y)

private theorem covLift_cast {k l : ℕ} (h : k=l) (a : TorusSmoothForm L k) (y : AbelianCover g) :
    covLift L (TorusSmoothForm.castForm L h a) y = covLift L a y := by
  subst l
  rw [TorusSmoothForm.castForm_rfl]

private theorem covLift_wedge {k l : ℕ} (a : TorusSmoothForm L k) (b : TorusSmoothForm L l)
    (y : AbelianCover g) :
    covLift L (TorusSmoothForm.wedge L a b) y = covLift L a y * covLift L b y := by
  unfold covLift
  rw [TorusSmoothForm.lift_wedge,covOf_wedge]

private theorem covLift_const {k : ℕ} (a : Alt k (AbelianCover g)) (y : AbelianCover g) :
    covLift L (TorusSmoothForm.constant L k a) y = covOf a := by
  unfold covLift
  rw [TorusSmoothForm.lift_constant]

private theorem covLift_interior {k : ℕ} (a : TorusSmoothForm L (k+1)) (z y : AbelianCover g) :
    covLift L (holomorphicInteriorForm L z a) y = covInterior z (covLift L a y) := by
  unfold covLift
  rw [lift_holomorphicInteriorForm,covInterior_succ]

private theorem covLift_eq_form {k : ℕ} {a b : TorusSmoothForm L k}
    (h : ∀ y, covLift L a y = covLift L b y) : a=b := by
  apply TorusSmoothForm.ext_of_lift
  funext y
  exact (covOf_injective k) (h y)

private theorem covLift_tracePower (q : ℕ) (y : AbelianCover g) :
    covLift L (tracePowerTorusForm L E₀ c q) y =
      (q.factorial : ℂ)⁻¹ • Matrix.trace
        ((rawCovMatrix L E₀ (QuotientAddGroup.mk y) (atiyahCurvatureForm L E₀ c))^q) := by
  unfold covLift tracePowerTorusForm
  rw [TorusSmoothForm.lift_smul,Pi.smul_apply,rawTraceTorusForm_lift,covOf_smul,
    rawCovMatrix_trace,rawCovMatrix_cast,rawCovMatrix_power]

private theorem covLift_sigmaTrace (q : ℕ) {u : RawEndForm L E₀ 2}
    (hu : rawEndSmoothPure L E₀ 0 u) (y : AbelianCover g) :
    covLift L (sigmaTraceForm L E₀ c q hu) y =
      (q.factorial : ℂ)⁻¹ • Matrix.trace
        ((rawCovMatrix L E₀ (QuotientAddGroup.mk y) (atiyahCurvatureForm L E₀ c))^q *
          rawCovMatrix L E₀ (QuotientAddGroup.mk y) u) := by
  unfold covLift sigmaTraceForm
  rw [TorusSmoothForm.lift_smul,Pi.smul_apply,rawTraceTorusForm_lift,covOf_smul,
    rawCovMatrix_trace,rawCovMatrix_cast,rawCovMatrix_wedge,rawCovMatrix_power]

/-- Scalar Atiyah evaluation: the specified native trace on an identity-valued
cycle is the wedge with the actual Chern character representative. -/
private theorem sigmaTrace_scalar_form (q : ℕ)
    (β : torusPureCovectors (E := AbelianCover g) 0 2)
    (hu : rawEndSmoothPure L E₀ 0 (rawScalarIdForm L E₀ β.val)) :
    sigmaTraceForm L E₀ c q hu =
      TorusSmoothForm.castForm L (by omega)
        (torusDolbeaultClosedWedge L 0 2 q q (dolbeaultConstantClosed L 0 2 β)
          ⟨tracePowerTorusForm L E₀ c q,tracePowerTorusForm_closed L E₀ c q⟩).val := by
  apply covLift_eq_form (L := L)
  intro y
  rw [torusDolbeaultClosedWedge_val,covLift_cast,covLift_cast,covLift_wedge,
    covLift_sigmaTrace, covLift_tracePower,rawCovMatrix_scalar]
  change _ = covLift L (TorusSmoothForm.constant L 2 β.val) y * _
  rw [covLift_const]
  let A := rawCovMatrix L E₀ (QuotientAddGroup.mk y) (atiyahCurvatureForm L E₀ c)
  have hA := matrixHomogeneous_pow (A := A) (rawCovMatrix_homogeneous L E₀ _ _) q
  rw [matrixTrace_even_cyclic hA,matrixTrace_diagonal_mul,mul_smul_comm]

/-- The mixed HKR sector uses cyclic trace differentiation of the genuine
matrix-valued curvature. This is a chain-level identity, not a comparison
of ranks or a numerical substitute for the Chern character. -/
private theorem sigmaTrace_mixed_form (q : ℕ)
    (β : torusPureCovectors (E := AbelianCover g) 0 1) (z : AbelianCover g)
    (hu : rawEndSmoothPure L E₀ 0 (rawEndWedge L E₀ (rawScalarIdForm L E₀ β.val)
      (rawEndHoloInterior L E₀ z (atiyahCurvatureForm L E₀ c)))) :
    sigmaTraceForm L E₀ c q hu =
      TorusSmoothForm.castForm L (by omega)
        (torusDolbeaultClosedWedge L 0 1 q (q+1) (dolbeaultConstantClosed L 0 1 β)
          (torusDolbeaultClosedInterior L q (q+1) z
            ⟨tracePowerTorusForm L E₀ c (q+1),tracePowerTorusForm_closed L E₀ c (q+1)⟩)).val := by
  apply covLift_eq_form (L := L)
  intro y
  rw [torusDolbeaultClosedWedge_val,torusDolbeaultClosedInterior_val,covLift_cast,covLift_cast,
    covLift_wedge,covLift_interior,covLift_cast,covLift_sigmaTrace,covLift_tracePower,
    rawCovMatrix_wedge,rawCovMatrix_scalar,rawCovMatrix_interior]
  change _ = covLift L (TorusSmoothForm.constant L 1 β.val) y * _
  rw [covLift_const]
  let A := rawCovMatrix L E₀ (QuotientAddGroup.mk y) (atiyahCurvatureForm L E₀ c)
  have hA := rawCovMatrix_homogeneous L E₀ (QuotientAddGroup.mk y) (atiyahCurvatureForm L E₀ c)
  change (q.factorial : ℂ)⁻¹ • Matrix.trace
      (A^q * (Matrix.diagonal (fun _ => covOf β.val) * matrixInterior z A)) =
    covOf β.val *
      covInterior z (((q+1).factorial : ℂ)⁻¹ • Matrix.trace (A^(q+1)))
  rw [← mul_assoc,matrixEven_diagonal_comm (matrixHomogeneous_pow hA q),
    mul_assoc,matrixTrace_diagonal_mul,covInterior_map_smul,matrixTrace_derivative z hA,
    smul_smul,mul_smul_comm]
  congr 1
  have hq : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
  have hq' : (q+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

/-- Constant scalar HKR input, in the genuine (2,0) polyvector summand. -/
def d4ScalarGen (β : torusPureCovectors (E := AbelianCover g) 0 2) : TorusHT2 L :=
  DirectSum.lof ℂ {pq : ℕ × ℕ // pq.1+pq.2=2}
    (fun pq => TorusPolyvectorDolbeaultCohomology L pq.val.1 pq.val.2) ⟨(2,0),rfl⟩
    (torusPolyvectorDolbeaultTensorEquiv L 2 0
      (torusDolbeaultEquiv L 0 2 β ⊗ₜ[ℂ]
        exteriorPower.ιMulti ℂ 0 (Fin.elim0 : Fin 0 → AbelianCover g)))

/-- Constant mixed HKR input, with antiholomorphic form on the left. -/
def d4MixedGen (β : torusPureCovectors (E := AbelianCover g) 0 1) (z : AbelianCover g) :
    TorusHT2 L :=
  DirectSum.lof ℂ {pq : ℕ × ℕ // pq.1+pq.2=2}
    (fun pq => TorusPolyvectorDolbeaultCohomology L pq.val.1 pq.val.2) ⟨(1,1),rfl⟩
    (torusPolyvectorDolbeaultTensorEquiv L 1 1
      (torusDolbeaultEquiv L 0 1 β ⊗ₜ[ℂ]
        exteriorPower.ιMulti ℂ 1 (fun _ => z)))

/-- A bivector input, with the exact ordering of the frozen HKR map. -/
@[no_expose] def d4BivectorGen (v : Fin 2 → AbelianCover g) : TorusHT2 L :=
  DirectSum.lof ℂ {pq : ℕ × ℕ // pq.1+pq.2=2}
    (fun pq => TorusPolyvectorDolbeaultCohomology L pq.val.1 pq.val.2) ⟨(0,2),rfl⟩
    (torusPolyvectorDolbeaultTensorEquiv L 0 2
      (torusDolbeaultEquiv L 0 0 (oneZeroCovector (g := g)) ⊗ₜ[ℂ]
        exteriorPower.ιMulti ℂ 2 v))

set_option maxHeartbeats 500000 in
private theorem rawAtiyahHKREval_scalar_gen (β : torusPureCovectors (E := AbelianCover g) 0 2) :
    rawAtiyahHKREval L E₀ c (d4ScalarGen L β) = rawScalarIdForm L E₀ β.val := by
  unfold rawAtiyahHKREval d4ScalarGen
  simp only [LinearMap.add_apply,LinearMap.comp_apply,DirectSum.component.of,
    show ¬ (⟨(2,0),rfl⟩ : {pq : ℕ × ℕ // pq.1+pq.2=2}) = ⟨(1,1),rfl⟩ by decide,
    show ¬ (⟨(2,0),rfl⟩ : {pq : ℕ × ℕ // pq.1+pq.2=2}) = ⟨(0,2),rfl⟩ by decide,
    dite_true,dite_false,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,map_zero,add_zero,TensorProduct.lift.tmul,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,AlternatingMap.constOfIsEmpty_apply,
    one_smul]
  change (exteriorPower.alternatingMapLinearEquiv (AlternatingMap.constOfIsEmpty ℂ (AbelianCover g) (Fin 0) (1:ℂ))
      (exteriorPower.ιMulti ℂ 0 Fin.elim0)) •
      rawScalarIdForm L E₀ ((torusDolbeaultEquiv L 0 2).symm (torusDolbeaultEquiv L 0 2 β)).val = _
  simp

set_option maxHeartbeats 500000 in
private theorem rawAtiyahHKREval_mixed_gen (β : torusPureCovectors (E := AbelianCover g) 0 1)
    (z : AbelianCover g) :
    rawAtiyahHKREval L E₀ c (d4MixedGen L β z) =
      rawEndWedge L E₀ (rawScalarIdForm L E₀ β.val)
        (rawEndHoloInterior L E₀ z (atiyahCurvatureForm L E₀ c)) := by
  unfold rawAtiyahHKREval d4MixedGen
  simp only [LinearMap.add_apply,LinearMap.comp_apply,DirectSum.component.of,
    show ¬ (⟨(1,1),rfl⟩ : {pq : ℕ × ℕ // pq.1+pq.2=2}) = ⟨(2,0),rfl⟩ by decide,
    show ¬ (⟨(1,1),rfl⟩ : {pq : ℕ × ℕ // pq.1+pq.2=2}) = ⟨(0,2),rfl⟩ by decide,
    dite_true,dite_false,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,map_zero,add_zero,zero_add,
    TensorProduct.lift.tmul,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change exteriorPower.alternatingMapLinearEquiv (toFin1Alt
    ((rawEndWedge L E₀ (rawScalarIdForm L E₀ ((torusDolbeaultEquiv L 0 1).symm
      (torusDolbeaultEquiv L 0 1 β)).val)).comp ((rawEndHoloInterior L E₀).flip
        (atiyahCurvatureForm L E₀ c)))) (exteriorPower.ιMulti ℂ 1 (fun _ => z)) = _
  rw [LinearEquiv.symm_apply_apply,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private theorem canonicalComposite_component (κ : TorusHT2 L) (q : Fin (g-1)) :
    canonicalSemiregularity L E₀ c (canonicalAtiyahHKR L E₀ c κ) q =
      (torusDolbeaultExact L q.val (q.val+2)).mkQ
        (sigmaOnCycles L E₀ c q.val ⟨⟨rawAtiyahHKREval L E₀ c κ,
          rawAtiyahHKREval_pure L E₀ c κ⟩,rawAtiyahHKREval_closed L E₀ c κ⟩) := by
  rw [show canonicalAtiyahHKR L E₀ c κ =
    (bundleEndDolbeaultExact L E₀ 0 2).mkQ ⟨⟨rawAtiyahHKREval L E₀ c κ,
      rawAtiyahHKREval_pure L E₀ c κ⟩,rawAtiyahHKREval_closed L E₀ c κ⟩ from rfl]
  exact canonicalSemiregularity_component L E₀ c _ q

/-- On scalar inputs the actual composite is the genuine Dolbeault cup
product with the corresponding Chern component. -/
private theorem canonicalComposite_scalar (β : torusPureCovectors (E := AbelianCover g) 0 2)
    (q : Fin (g-1)) :
    canonicalSemiregularity L E₀ c (canonicalAtiyahHKR L E₀ c (d4ScalarGen L β)) q =
      torusDolbeaultCastEquiv L (Nat.zero_add q.val) (Nat.add_comm 2 q.val)
        (torusDolbeaultWedge L 0 2 q.val q.val
          (torusDolbeaultEquiv L 0 2 β) (tracePowerDolbeaultClass L E₀ c q.val)) := by
  rw [canonicalComposite_component,torusDolbeaultEquiv_apply,
    torusDolbeaultClass_eq_mkQ_dolbeaultConstantClosed]
  unfold tracePowerDolbeaultClass
  rw [torusDolbeaultWedge_mkQ,torusDolbeaultCastEquiv_mkQ]
  apply congrArg (torusDolbeaultExact L q.val (q.val+2)).mkQ
  apply Subtype.ext
  change sigmaTraceForm L E₀ c q.val (rawAtiyahHKREval_pure L E₀ c (d4ScalarGen L β)) = _
  have hh := rawAtiyahHKREval_scalar_gen L E₀ c β
  simp only [hh]
  exact sigmaTrace_scalar_form L E₀ c q.val β _

/-- Mixed-input Buchweitz–Flenner chain comparison, on the actual
Dolbeault quotient rather than only on harmonic representatives. -/
private theorem canonicalComposite_mixed (β : torusPureCovectors (E := AbelianCover g) 0 1)
    (z : AbelianCover g) (q : Fin (g-1)) :
    canonicalSemiregularity L E₀ c (canonicalAtiyahHKR L E₀ c (d4MixedGen L β z)) q =
      torusDolbeaultCastEquiv L (Nat.zero_add q.val) (Nat.add_comm 1 (q.val+1))
        (torusDolbeaultWedge L 0 1 q.val (q.val+1)
          (torusDolbeaultEquiv L 0 1 β)
          (torusDolbeaultInterior L q.val (q.val+1) z
            (tracePowerDolbeaultClass L E₀ c (q.val+1)))) := by
  rw [canonicalComposite_component,torusDolbeaultEquiv_apply,
    torusDolbeaultClass_eq_mkQ_dolbeaultConstantClosed]
  unfold tracePowerDolbeaultClass
  rw [torusDolbeaultInterior_mkQ,torusDolbeaultWedge_mkQ,torusDolbeaultCastEquiv_mkQ]
  apply congrArg (torusDolbeaultExact L q.val (q.val+2)).mkQ
  apply Subtype.ext
  change sigmaTraceForm L E₀ c q.val (rawAtiyahHKREval_pure L E₀ c (d4MixedGen L β z)) = _
  have hh := rawAtiyahHKREval_mixed_gen L E₀ c β z
  simp only [hh]
  exact sigmaTrace_mixed_form L E₀ c q.val β z _

private theorem totalAction_scalar_lof (β : torusPureCovectors (E := AbelianCover g) 0 2)
    (p : ℕ) (α : TorusDolbeaultCohomology L p p) :
    torusHochschildAction L (torusPolyvectorDegreeEquiv L 2 (d4ScalarGen L β)).val
      (torusTotalDolbeaultLof L p p α) =
      torusTotalDolbeaultLof L p (p+2)
        (torusDolbeaultCastEquiv L (Nat.zero_add p) (Nat.add_comm 2 p)
          (torusDolbeaultWedge L 0 2 p p (torusDolbeaultEquiv L 0 2 β) α)) := by
  unfold d4ScalarGen
  rw [torusPolyvectorDegreeEquiv_action L 2 0 _,torusPolyvectorTotalAction_lof_of_le L 2 0 p p (Nat.zero_le p),
    torusPolyvectorCap_tensorEquiv_tmul]
  simp only [exteriorPower.ιMulti_apply_coe,ExteriorAlgebra.ιMulti_zero_apply,map_one,
    Module.End.one_apply,Nat.sub_zero,torusTotalDolbeaultLof,DirectSum.component.lof_self]

private theorem totalAction_mixed_lof_zero
    (β : torusPureCovectors (E := AbelianCover g) 0 1) (z : AbelianCover g)
    (α : TorusDolbeaultCohomology L 0 0) :
    torusHochschildAction L (torusPolyvectorDegreeEquiv L 2 (d4MixedGen L β z)).val
      (torusTotalDolbeaultLof L 0 0 α) = 0 := by
  unfold d4MixedGen
  rw [torusPolyvectorDegreeEquiv_action L 1 1 _,torusPolyvectorTotalAction_lof_of_lt L 1 1 0 0 (by omega)]

set_option maxHeartbeats 700000 in
private theorem totalAction_mixed_lof_succ
    (β : torusPureCovectors (E := AbelianCover g) 0 1) (z : AbelianCover g)
    (p : ℕ) (α : TorusDolbeaultCohomology L (p+1) (p+1)) :
    torusHochschildAction L (torusPolyvectorDegreeEquiv L 2 (d4MixedGen L β z)).val
      (torusTotalDolbeaultLof L (p+1) (p+1) α) =
      torusTotalDolbeaultLof L p (p+2)
        (torusDolbeaultCastEquiv L (Nat.zero_add p) (Nat.add_comm 1 (p+1))
          (torusDolbeaultWedge L 0 1 p (p+1) (torusDolbeaultEquiv L 0 1 β)
            (torusDolbeaultInterior L p (p+1) z α))) := by
  unfold d4MixedGen
  rw [torusPolyvectorDegreeEquiv_action L 1 1 _,torusPolyvectorTotalAction_lof_of_le L 1 1 (p+1) (p+1) (by omega),
    torusPolyvectorCap_tensorEquiv_tmul]
  simp only [Nat.add_sub_cancel,exteriorPower.ιMulti_apply_coe,ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply,mul_one,ExteriorAlgebra.map_apply_ι,
    torusHochschildAction_ι,LinearMap.inl_apply,LinearMap.add_apply,
    map_zero,LinearMap.zero_apply,add_zero]
  rw [torusTotalInterior_lof_succ L z p (p+1) α]
  change torusTotalDolbeaultLof L p (p+2)
    (torusDolbeaultCastEquiv L (Nat.zero_add p) (Nat.add_comm 1 (p+1))
      (torusDolbeaultWedge L 0 1 p (p+1) (torusDolbeaultEquiv L 0 1 β)
        (DirectSum.component ℂ (ℕ × ℕ) (fun pq => TorusDolbeaultCohomology L pq.1 pq.2)
          (p,p+1) (torusTotalDolbeaultLof L p (p+1) (torusDolbeaultInterior L p (p+1) z α))))) = _
  have hc : DirectSum.component ℂ (ℕ × ℕ) (fun pq => TorusDolbeaultCohomology L pq.1 pq.2)
      (p,p+1) (torusTotalDolbeaultLof L p (p+1) (torusDolbeaultInterior L p (p+1) z α)) =
      torusDolbeaultInterior L p (p+1) z α := DirectSum.component.lof_self _ _ _
  rw [hc]

private def traceTotalChern : TorusTotalDolbeault L :=
  ∑ p : Fin (g+1), torusTotalDolbeaultLof L p.val p.val
    (tracePowerDolbeaultClass L E₀ c p.val)

private theorem traceTotalChern_scalar_action (β : torusPureCovectors (E := AbelianCover g) 0 2)
    (q : Fin (g-1)) :
    (torusHochschildAction L (torusPolyvectorDegreeEquiv L 2 (d4ScalarGen L β)).val
      (traceTotalChern L E₀ c)) (q.val,q.val+2) =
      canonicalSemiregularity L E₀ c (canonicalAtiyahHKR L E₀ c (d4ScalarGen L β)) q := by
  unfold traceTotalChern
  rw [map_sum,DFinsupp.finsetSum_apply]
  let p₀ : Fin (g+1) := ⟨q.val,by omega⟩
  rw [Finset.sum_eq_single p₀]
  · rw [totalAction_scalar_lof, canonicalComposite_scalar]
    exact DirectSum.of_eq_same _ _
  · intro p _ hp
    rw [totalAction_scalar_lof]
    unfold torusTotalDolbeaultLof
    rw [DirectSum.lof_eq_of,DirectSum.of_eq_of_ne]
    intro he
    exact hp (Fin.ext (congrArg Prod.fst he.symm))
  · simp

private theorem traceTotalChern_mixed_action
    (β : torusPureCovectors (E := AbelianCover g) 0 1) (z : AbelianCover g)
    (q : Fin (g-1)) :
    (torusHochschildAction L (torusPolyvectorDegreeEquiv L 2 (d4MixedGen L β z)).val
      (traceTotalChern L E₀ c)) (q.val,q.val+2) =
      canonicalSemiregularity L E₀ c (canonicalAtiyahHKR L E₀ c (d4MixedGen L β z)) q := by
  unfold traceTotalChern
  rw [map_sum,DFinsupp.finsetSum_apply]
  let p₀ : Fin (g+1) := ⟨q.val+1,by omega⟩
  rw [Finset.sum_eq_single p₀]
  · rw [totalAction_mixed_lof_succ,canonicalComposite_mixed]
    exact DirectSum.of_eq_same _ _
  · intro p _ hp
    obtain ⟨p,hp'⟩ := p
    cases p with
    | zero => rw [totalAction_mixed_lof_zero]; rfl
    | succ p =>
      rw [totalAction_mixed_lof_succ]
      unfold torusTotalDolbeaultLof
      rw [DirectSum.lof_eq_of,DirectSum.of_eq_of_ne]
      intro he
      apply hp
      apply Fin.ext
      change p+1=q.val+1
      exact congrArg (·+1) (congrArg Prod.fst he.symm)
  · simp

private def covHarmonic (p q : ℕ) (a : TorusDolbeaultCohomology L p q) :
    CovectorExterior (AbelianCover g) :=
  covOf ((torusDolbeaultEquiv L p q).symm a).val

private theorem covHarmonic_injective (p q : ℕ) : Function.Injective (covHarmonic L p q) := by
  intro a b h
  apply (torusDolbeaultEquiv L p q).symm.injective
  apply Subtype.ext
  exact covOf_injective (p+q) h

private theorem covHarmonic_equiv (p q : ℕ)
    (a : torusPureCovectors (E := AbelianCover g) p q) :
    covHarmonic L p q (torusDolbeaultEquiv L p q a) = covOf a.val := by
  unfold covHarmonic
  rw [LinearEquiv.symm_apply_apply]

private theorem covHarmonic_add (p q : ℕ) (a b : TorusDolbeaultCohomology L p q) :
    covHarmonic L p q (a+b) = covHarmonic L p q a + covHarmonic L p q b := by
  unfold covHarmonic
  rw [map_add,Submodule.coe_add]
  exact map_add (DirectSum.of (fun k => Alt k (AbelianCover g)) (p+q)) _ _

private theorem covHarmonic_smul (p q : ℕ) (s : ℂ) (a : TorusDolbeaultCohomology L p q) :
    covHarmonic L p q (s • a) = s • covHarmonic L p q a := by
  unfold covHarmonic
  rw [map_smul,Submodule.coe_smul,covOf_smul]

private theorem covHarmonic_zero (p q : ℕ) :
    covHarmonic L p q 0 = 0 := by
  unfold covHarmonic
  rw [LinearEquiv.map_zero,Submodule.coe_zero]
  exact map_zero (DirectSum.of (fun k => Alt k (AbelianCover g)) (p+q))

private theorem covHarmonic_cast {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁=p₂) (hq : q₁=q₂)
    (a : TorusDolbeaultCohomology L p₁ q₁) :
    covHarmonic L p₂ q₂ (torusDolbeaultCastEquiv L hp hq a) = covHarmonic L p₁ q₁ a := by
  subst p₂; subst q₂
  rfl

private theorem covHarmonic_wedge (p q r s : ℕ)
    (a : TorusDolbeaultCohomology L p q) (b : TorusDolbeaultCohomology L r s) :
    covHarmonic L (p+r) (q+s) (torusDolbeaultWedge L p q r s a b) =
      covHarmonic L p q a * covHarmonic L r s b := by
  obtain ⟨a,rfl⟩ := (torusDolbeaultEquiv L p q).surjective a
  obtain ⟨b,rfl⟩ := (torusDolbeaultEquiv L r s).surjective b
  rw [covHarmonic_equiv,covHarmonic_equiv,torusDolbeaultEquiv_apply,torusDolbeaultEquiv_apply,
    torusDolbeaultWedge_class,← torusDolbeaultEquiv_apply,covHarmonic_equiv]
  change covOf (cast (congrArg (fun n => Alt n (AbelianCover g)) (Nat.add_add_add_comm p q r s))
      (wedgeCovector a.val b.val)) = _
  rw [covOf_cast (Nat.add_add_add_comm p q r s),covOf_wedge]

private def pureInteriorCovector (p q : ℕ) (z : AbelianCover g)
    (a : torusPureCovectors (E := AbelianCover g) (p+1) q) : torusPureCovectors (E := AbelianCover g) p q :=
  ⟨holomorphicInterior z (cast (congrArg (fun n => Alt n (AbelianCover g))
      (Nat.add_right_comm p 1 q)) a.val),
    (mem_torusPureCovectors_iff p q _).2 (holomorphicInterior_weight _ p
      (K_cast (Nat.add_right_comm p 1 q) (p+1) a.val ((mem_torusPureCovectors_iff (p+1) q _).1 a.property)) z)⟩

private theorem covHarmonic_interior (p q : ℕ) (z : AbelianCover g)
    (a : TorusDolbeaultCohomology L (p+1) q) :
    covHarmonic L p q (torusDolbeaultInterior L p q z a) =
      covInterior z (covHarmonic L (p+1) q a) := by
  obtain ⟨a,rfl⟩ := (torusDolbeaultEquiv L (p+1) q).surjective a
  rw [covHarmonic_equiv,torusDolbeaultEquiv_apply,torusDolbeaultClass_eq_mkQ_dolbeaultConstantClosed,
    torusDolbeaultInterior_mkQ]
  have he : torusDolbeaultClosedInterior L p q z (dolbeaultConstantClosed L (p+1) q a) =
      dolbeaultConstantClosed L p q (pureInteriorCovector p q z a) := by
    apply Subtype.ext
    rw [torusDolbeaultClosedInterior_val,dolbeaultConstantClosed_val,dolbeaultConstantClosed_val]
    apply covLift_eq_form (L := L)
    intro y
    rw [covLift_interior,covLift_cast,covLift_const,covLift_const]
    change _ = covOf (holomorphicInterior z _)
    rw [← covInterior_succ,covOf_cast (Nat.add_right_comm p 1 q)]
  rw [he,← torusDolbeaultClass_eq_mkQ_dolbeaultConstantClosed,← torusDolbeaultEquiv_apply,
    covHarmonic_equiv]
  change covOf (holomorphicInterior z _) = _
  rw [← covInterior_succ,covOf_cast (Nat.add_right_comm p 1 q)]

private theorem covHarmonic_composite_scalar
    (β : torusPureCovectors (E := AbelianCover g) 0 2) (q : Fin (g-1)) :
    covHarmonic L q.val (q.val+2)
      (canonicalSemiregularity L E₀ c (canonicalAtiyahHKR L E₀ c (d4ScalarGen L β)) q) =
      covOf β.val * covHarmonic L q.val q.val (tracePowerDolbeaultClass L E₀ c q.val) := by
  rw [canonicalComposite_scalar,covHarmonic_cast,covHarmonic_wedge,covHarmonic_equiv]

private theorem covHarmonic_composite_mixed
    (β : torusPureCovectors (E := AbelianCover g) 0 1) (z : AbelianCover g) (q : Fin (g-1)) :
    covHarmonic L q.val (q.val+2)
      (canonicalSemiregularity L E₀ c (canonicalAtiyahHKR L E₀ c (d4MixedGen L β z)) q) =
      covOf β.val * covInterior z
        (covHarmonic L (q.val+1) (q.val+1) (tracePowerDolbeaultClass L E₀ c (q.val+1))) := by
  rw [canonicalComposite_mixed,covHarmonic_cast,covHarmonic_wedge,covHarmonic_equiv,covHarmonic_interior]

private theorem d4Bivector_action (v : Fin 2 → AbelianCover g) :
    torusHochschildAction L (torusPolyvectorDegreeEquiv L 2 (d4BivectorGen L v)).val =
      torusTotalInterior L (v 0) * torusTotalInterior L (v 1) := by
  have hu : torusDolbeaultEquiv L 0 0 (oneZeroCovector (g := g)) = torusDolbeaultUnit L := by
    rw [torusDolbeaultEquiv_apply,torusDolbeaultUnit]
    rfl
  have ha : (antiPowerToDolbeaultEquiv L 0).symm (torusDolbeaultUnit L) =
      exteriorPower.ιMulti ℂ 0 (Fin.elim0 : Fin 0 → ↥(torusPureCovectors (E := AbelianCover g) 0 1)) := by
    apply (antiPowerToDolbeaultEquiv L 0).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (antiPowerToDolbeaultEquiv_ιMulti_zero L Fin.elim0
      (ExteriorAlgebra.ιMulti_range ℂ 0 (Set.mem_range_self _))).symm
  unfold d4BivectorGen
  rw [torusPolyvectorDegreeEquiv_lof L 0 2,torusPolyvectorToHochschildEquiv_lof,
    polyvectorBidegreeToHochschildPower_tmul,hu,ha]
  simp only [exteriorPower.ιMulti_apply_coe,ExteriorAlgebra.ιMulti_zero_apply,map_one,one_mul,
    ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.map_apply_ι,map_mul,mul_one,
    Matrix.vecTail,torusHochschildAction_ι,LinearMap.inl_apply,map_zero,add_zero]
  rfl

private theorem d4Bivector_total_lof_zero (v : Fin 2 → AbelianCover g)
    (α : TorusDolbeaultCohomology L 0 0) :
    torusHochschildAction L (torusPolyvectorDegreeEquiv L 2 (d4BivectorGen L v)).val
      (torusTotalDolbeaultLof L 0 0 α) = 0 := by
  rw [d4Bivector_action,Module.End.mul_apply,torusTotalInterior_lof_zero,map_zero]

private theorem d4Bivector_total_lof_one (v : Fin 2 → AbelianCover g)
    (α : TorusDolbeaultCohomology L 1 1) :
    torusHochschildAction L (torusPolyvectorDegreeEquiv L 2 (d4BivectorGen L v)).val
      (torusTotalDolbeaultLof L 1 1 α) = 0 := by
  rw [d4Bivector_action,Module.End.mul_apply,torusTotalInterior_lof_succ L _ 0 1,
    torusTotalInterior_lof_zero]

private theorem d4Bivector_total_lof_succ (v : Fin 2 → AbelianCover g)
    (p : ℕ) (α : TorusDolbeaultCohomology L (p+2) (p+2)) :
    torusHochschildAction L (torusPolyvectorDegreeEquiv L 2 (d4BivectorGen L v)).val
      (torusTotalDolbeaultLof L (p+2) (p+2) α) =
      torusTotalDolbeaultLof L p (p+2)
        (torusDolbeaultInterior L p (p+2) (v 0)
          (torusDolbeaultInterior L (p+1) (p+2) (v 1) α)) := by
  rw [d4Bivector_action,Module.End.mul_apply,
    torusTotalInterior_lof_succ L _ (p+1) (p+2),torusTotalInterior_lof_succ L _ p (p+2)]

private theorem traceTotalChern_bivector_cov (v : Fin 2 → AbelianCover g) (q : Fin (g-1)) :
    covHarmonic L q.val (q.val+2)
      ((torusHochschildAction L (torusPolyvectorDegreeEquiv L 2 (d4BivectorGen L v)).val
        (traceTotalChern L E₀ c)) (q.val,q.val+2)) =
      covInterior (v 0) (covInterior (v 1)
        (covHarmonic L (q.val+2) (q.val+2) (tracePowerDolbeaultClass L E₀ c (q.val+2)))) := by
  unfold traceTotalChern
  rw [map_sum,DFinsupp.finsetSum_apply]
  let p₀ : Fin (g+1) := ⟨q.val+2,by omega⟩
  rw [Finset.sum_eq_single p₀]
  · rw [d4Bivector_total_lof_succ]
    change covHarmonic L q.val (q.val+2)
      ((DirectSum.of (fun pq : ℕ × ℕ => TorusDolbeaultCohomology L pq.1 pq.2)
        (q.val,q.val+2) _ ) (q.val,q.val+2)) = _
    rw [DirectSum.of_eq_same,covHarmonic_interior,covHarmonic_interior]
  · intro p _ hp
    obtain ⟨p,hp'⟩ := p
    obtain rfl | rfl | ⟨n,rfl⟩ : p=0 ∨ p=1 ∨ ∃ n, p=n+2 := by
      by_cases h0 : p=0
      · exact Or.inl h0
      by_cases h1 : p=1
      · exact Or.inr (Or.inl h1)
      exact Or.inr (Or.inr ⟨p-2,by omega⟩)
    · rw [d4Bivector_total_lof_zero]; rfl
    · rw [d4Bivector_total_lof_one]; rfl
    · rw [d4Bivector_total_lof_succ]
      unfold torusTotalDolbeaultLof
      rw [DirectSum.lof_eq_of,DirectSum.of_eq_of_ne]
      intro he
      apply hp
      apply Fin.ext
      change n+2=q.val+2
      exact congrArg (·+2) (congrArg Prod.fst he.symm)
  · simp

/-- The actual HKR degree-two space is spanned by the three families of
scalar, mixed and bivector generators, with the stated constant Dolbeault
representatives. -/
private theorem d4Generators_span (S : Submodule ℂ (TorusHT2 L))
    (hs : ∀ β, d4ScalarGen L β ∈ S)
    (hm : ∀ β z, d4MixedGen L β z ∈ S)
    (hb : ∀ v, d4BivectorGen L v ∈ S) : S = ⊤ := by
  have hg (p q : ℕ) (h : p+q=2) (β : TorusDolbeaultCohomology L 0 p)
      (v : Fin q → AbelianCover g) :
      DirectSum.lof ℂ {ij : ℕ × ℕ // ij.1+ij.2=2}
        (fun ij => TorusPolyvectorDolbeaultCohomology L ij.val.1 ij.val.2) ⟨(p,q),h⟩
        (torusPolyvectorDolbeaultTensorEquiv L p q
          (β ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ q v)) ∈ S := by
    obtain rfl | rfl | rfl : p=0 ∨ p=1 ∨ p=2 := by omega
    · have hq : q=2 := by omega
      subst q
      let b := (torusDolbeaultEquiv L 0 0).symm β
      have he : b = (b.val Fin.elim0) • oneZeroCovector (g:=g) := by
        apply Subtype.ext
        ext w
        have hw : w = Fin.elim0 := by funext i; exact Fin.elim0 i
        rw [hw]
        change b.val Fin.elim0 = b.val Fin.elim0 * (oneZeroCovector (g:=g)).val Fin.elim0
        rw [show (oneZeroCovector (g:=g)).val Fin.elim0 = 1 from rfl,mul_one]
      have hβ : β = (b.val Fin.elim0) • torusDolbeaultEquiv L 0 0 (oneZeroCovector (g:=g)) := by
        have h' := congrArg (torusDolbeaultEquiv L 0 0) he
        dsimp only [b] at h'
        rwa [LinearEquiv.apply_symm_apply,map_smul] at h'
      rw [hβ,← TensorProduct.smul_tmul',LinearEquiv.map_smul,map_smul]
      exact S.smul_mem _ (hb v)
    · have hq : q=1 := by omega
      subst q
      obtain ⟨β,rfl⟩ := (torusDolbeaultEquiv L 0 1).surjective β
      have hv : v = fun _ => v 0 := by funext j; congr; exact Subsingleton.elim j 0
      nth_rw 1 [hv]
      exact hm β (v 0)
    · have hq : q=0 := by omega
      subst q
      obtain ⟨β,rfl⟩ := (torusDolbeaultEquiv L 0 2).surjective β
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      rw [hv]
      exact hs β
  apply top_unique
  intro x hx
  clear hx
  induction x using DirectSum.induction_on with
  | zero => exact S.zero_mem
  | add a b ha hb => exact S.add_mem ha hb
  | of i x =>
    rcases i with ⟨⟨p,q⟩,h⟩
    let J := (DirectSum.lof ℂ {ij : ℕ × ℕ // ij.1+ij.2=2}
      (fun ij => TorusPolyvectorDolbeaultCohomology L ij.val.1 ij.val.2) ⟨(p,q),h⟩).comp
        (torusPolyvectorDolbeaultTensorEquiv L p q).toLinearMap
    obtain ⟨t,rfl⟩ := (torusPolyvectorDolbeaultTensorEquiv L p q).surjective x
    change J t ∈ S
    refine TensorProduct.inductionOn (motive := fun t => J t ∈ S) t ?_ ?_
    · intro β v
      let M := J.comp (TensorProduct.mk ℂ (TorusDolbeaultCohomology L 0 p)
        ↥(⋀[ℂ]^q (AbelianCover g)) β)
      have hspan : Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ q :
          (Fin q → AbelianCover g) → ↥(⋀[ℂ]^q (AbelianCover g)))) ≤ S.comap M := by
        apply Submodule.span_le.2
        rintro _ ⟨w,rfl⟩
        exact hg p q h β w
      rw [exteriorPower.ιMulti_span] at hspan
      exact hspan (show v ∈ (⊤ : Submodule ℂ ↥(⋀[ℂ]^q (AbelianCover g))) from trivial)
    · intro a b ha hb
      rw [map_add]
      exact S.add_mem ha hb

theorem d4Generators_linear_ext {X : Type} [AddCommGroup X] [Module ℂ X]
    (F G : TorusHT2 L →ₗ[ℂ] X)
    (hs : ∀ β, F (d4ScalarGen L β) = G (d4ScalarGen L β))
    (hm : ∀ β z, F (d4MixedGen L β z) = G (d4MixedGen L β z))
    (hb : ∀ v, F (d4BivectorGen L v) = G (d4BivectorGen L v)) : F=G := by
  let S := (F-G).ker
  have hS : S = ⊤ := d4Generators_span L S
    (fun β => LinearMap.mem_ker.2 (sub_eq_zero.2 (hs β)))
    (fun β z => LinearMap.mem_ker.2 (sub_eq_zero.2 (hm β z)))
    (fun v => LinearMap.mem_ker.2 (sub_eq_zero.2 (hb v)))
  apply LinearMap.ext
  intro x
  have hx : x∈S := hS.symm ▸ (show x∈(⊤ : Submodule ℂ (TorusHT2 L)) from trivial)
  exact sub_eq_zero.1 (LinearMap.mem_ker.1 hx)


private def d4OutputProjection (q : Fin (g-1)) :
    (⨁ r : Fin (g-1), TorusDolbeaultCohomology L r.val (r.val+2)) →ₗ[ℂ]
      CovectorExterior (AbelianCover g) where
  toFun u := covHarmonic L q.val (q.val+2) (u q)
  map_add' a b := by rw [DFinsupp.add_apply,covHarmonic_add]
  map_smul' s a := by rw [DFinsupp.smul_apply,covHarmonic_smul]; rfl

private def d4HochschildComponentGen (q : Fin (g-1)) :
    TorusHT2 L →ₗ[ℂ] TorusDolbeaultCohomology L q.val (q.val+2) where
  toFun κ := (torusHochschildAction L (torusPolyvectorDegreeEquiv L 2 κ).val
    (traceTotalChern L E₀ c)) (q.val,q.val+2)
  map_add' a b := by
    simp only [LinearEquiv.map_add,Submodule.coe_add,map_add,LinearMap.add_apply,DFinsupp.add_apply]
    rfl
  map_smul' s a := by
    simp only [LinearEquiv.map_smul,SetLike.val_smul,AlgHom.map_smul_of_tower,
      LinearMap.smul_apply,DFinsupp.smul_apply,RingHom.id_apply]
    rfl

end SmoothTraceComparison

private theorem covOf_altDomCongr {g k l : ℕ} (h : k=l) (a : Alt k (AbelianCover g)) :
    covOf (altDomCongr h a) = covOf a := by
  subst l
  rfl

private def d4ThetaPure {g : ℕ} (hg : 3 ≤ g) :
    torusPureCovectors (E := AbelianCover g) 1 1 := by
  refine ⟨ppavPulledThetaCovector hg,(mem_torusPureCovectors_iff 1 1 _).2 ?_⟩
  apply (hodgeWeight_iff_rotationCharacter _ 1).2
  have ht : (0:ℂ) ∈ (ppavPeriodData g).base := Metric.mem_ball_self (ppavPeriodData g).ε_pos
  intro v φ
  have hr := ppavPulledThetaCovector_gm_rotate hg ht v φ
  rw [(ppavPeriodData g).gmTransport_zero] at hr
  have hr' : ppavPulledThetaCovector hg (rotateSlots v φ) = ppavPulledThetaCovector hg v := by
    change ppavPulledThetaCovector hg (fun i =>
      (ContinuousLinearEquiv.refl ℝ (AbelianCover g)).symm (rotateSlots v φ i)) =
      ppavPulledThetaCovector hg (fun i =>
      (ContinuousLinearEquiv.refl ℝ (AbelianCover g)).symm (v i)) at hr
    simpa only [ContinuousLinearEquiv.refl_symm,ContinuousLinearEquiv.refl_apply] using hr
  have hw : weight 2 1 = 0 := by norm_num [weight]
  simpa only [hw,smul_zero,Complex.exp_zero,one_mul] using hr'

/-- The invariant antiholomorphic one-covector obtained by contracting the
actual pulled-back theta form of the witness. -/
@[no_expose] def d4ThetaInterior {g : ℕ} (hg : 3 ≤ g) (z : AbelianCover g) :
    torusPureCovectors (E := AbelianCover g) 0 1 :=
  pureInteriorCovector 0 1 z (d4ThetaPure hg)

private theorem d4ThetaInterior_cov {g : ℕ} (hg : 3 ≤ g) (z : AbelianCover g) :
    covOf (d4ThetaInterior hg z).val = covInterior z (covOf (ppavPulledThetaCovector hg)) := by
  unfold d4ThetaInterior pureInteriorCovector
  rw [← covInterior_succ,covOf_cast (Nat.add_right_comm 0 1 1)]
  rfl

private def d4ThetaRing {g : ℕ} (hg : 3 ≤ g) : CovectorExterior (AbelianCover g) :=
  covOf (ppavPulledThetaCovector hg)

private theorem d4ThetaRing_comm {g : ℕ} (hg : 3 ≤ g) (a : CovectorExterior (AbelianCover g)) :
    d4ThetaRing hg * a = a * d4ThetaRing hg :=
  covOf_even_comm (k := 1) _ _

private theorem d4ThetaRing_derivative {g : ℕ} (hg : 3 ≤ g) (z : AbelianCover g) :
    covInterior z (d4ThetaRing hg) = covOf (d4ThetaInterior hg z).val :=
  (d4ThetaInterior_cov hg z).symm

/-- Single interior acting on theta powers in the exterior algebra of
actual complex-valued alternating tensors. -/
private theorem d4ThetaRing_pow_derivative {g : ℕ} (hg : 3 ≤ g) (z : AbelianCover g) (n : ℕ) :
    covInterior z ((d4ThetaRing hg)^(n+1)) =
      (n+1 : ℂ) • (covOf (d4ThetaInterior hg z).val * (d4ThetaRing hg)^n) := by
  induction n with
  | zero => simp [d4ThetaRing_derivative]
  | succ n ih =>
    rw [pow_succ',show d4ThetaRing hg = covOf (ppavPulledThetaCovector hg) from rfl,
      covInterior_mul_homogeneous]
    change covInterior z (d4ThetaRing hg) * (d4ThetaRing hg)^(n+1) +
      (-1 : ℂ)^2 • (d4ThetaRing hg * covInterior z ((d4ThetaRing hg)^(n+1))) = _
    rw [d4ThetaRing_derivative,ih,mul_smul_comm]
    have hc : d4ThetaRing hg * (covOf (d4ThetaInterior hg z).val * (d4ThetaRing hg)^n) =
        covOf (d4ThetaInterior hg z).val * (d4ThetaRing hg)^(n+1) := by
      rw [← mul_assoc,d4ThetaRing_comm hg (covOf _),mul_assoc,← pow_succ']
    rw [hc,Nat.cast_succ]
    norm_num
    simp only [add_smul,one_smul,d4ThetaRing]
    abel

section WitnessHarmonic

variable {g : ℕ} (hg : 3 ≤ g)
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "V₀" => ppavWitnessBundle g hg
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local instance : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
local instance : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
local instance : T2Space (ComplexTorus L₀) := (ppavPeriodData g).fiberT2 0
local instance : CompactSpace (ComplexTorus L₀) := (ppavPeriodData g).fiberCompact 0
local instance : IsManifold 𝓘(ℂ, AbelianCover g) ∞ (ComplexTorus L₀) :=
  haveI : IsManifold 𝓘(ℂ, AbelianCover g) (⊤ : ℕ∞ω) (ComplexTorus L₀) := torus_isManifold L₀
  IsManifold.of_le le_top
local instance : ContMDiffVectorBundle ∞ (Fin 4 → ℂ) V₀ 𝓘(ℂ, AbelianCover g) :=
  ppavWitnessBundle_isHolomorphic g hg
local instance : VectorBundle ℝ (Fin 4 → ℂ) V₀ :=
  nativeVectorBundleRealification (F := Fin 4 → ℂ) (V := V₀)
local instance : ContMDiffVectorBundle ∞ (Fin 4 → ℂ) V₀ 𝓘(ℝ, AbelianCover g) :=
  nativeSmoothBundleRealification (E := AbelianCover g) (F := Fin 4 → ℂ) (V := V₀)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- The actual weighted charts of the witness bundle. Giving this
dependent type a named abbreviation keeps the section-variable
elaboration independent of the complex instance search. -/
abbrev d4WitnessCharts (ι : Type) : Type :=
  WeightedBundleCharts (E := AbelianCover g) (M := ComplexTorus L₀) (κ := Fin 4) V₀ ι
variable (c : d4WitnessCharts hg ι)

private def d4ChernPure (p : ℕ) : torusPureCovectors (E := AbelianCover g) p p :=
  ⟨chernCovectorPure L₀ V₀ p,(mem_torusPureCovectors_iff p p _).2 (by
    have h := (torusDeRham_type_iff_constant L₀ ⟨p,by omega⟩ _).1
      (ppavWitnessBundle_chernCovectorPure_pure hg p)
    rw [LinearEquiv.symm_apply_apply] at h
    exact h)⟩


private theorem d4TracePower_eq_class (p : ℕ) :
    tracePowerDolbeaultClass L₀ V₀ c p = torusDolbeaultEquiv L₀ p p (d4ChernPure hg p) := by
  apply (torusDolbeaultDeRhamEquiv L₀ p p).injective
  apply Subtype.ext
  rw [tracePower_chernCovectorPure,torusDolbeaultEquiv_apply,torusDolbeaultDeRhamEquiv_class]
  rfl


private theorem d4TracePower_cov (p : ℕ) :
    covHarmonic L₀ p p (tracePowerDolbeaultClass L₀ V₀ c p) =
      covOf (chernCovectorPure L₀ V₀ p) := by
  rw [d4TracePower_eq_class,covHarmonic_equiv]
  rfl

private theorem d4TracePower_cov_zero :
    covHarmonic L₀ 0 0 (tracePowerDolbeaultClass L₀ V₀ c 0) =
      (4 : ℂ) • (1 : CovectorExterior (AbelianCover g)) := by
  rw [d4TracePower_cov]
  unfold chernCovectorPure
  rw [covOf_altDomCongr]
  have h := ppavChernCovector_zero hg
  dsimp only at h
  rw [h,covOf_zero_scalar,← covConstants_smul_one]
  rfl

private theorem d4TracePower_cov_two :
    covHarmonic L₀ 2 2 (tracePowerDolbeaultClass L₀ V₀ c 2) =
      (-2 : ℂ) • (d4ThetaRing hg)^2 := by
  rw [d4TracePower_cov]
  unfold chernCovectorPure
  rw [covOf_altDomCongr]
  have h := ppavChernCovector_two hg
  dsimp only at h
  rw [h]
  let A := wedgeCovector (ppavPulledThetaCovector hg) (ppavPulledThetaCovector hg)
  change covOf ((-2 : ℝ) • A) = _
  have he : (-2 : ℝ) • A = (-2 : ℂ) • A := by
    ext v
    norm_num [ContinuousAlternatingMap.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [he,covOf_smul]
  dsimp only [A]
  rw [covOf_wedge,pow_two] <;> rfl

private theorem d4TracePower_cov_three :
    covHarmonic L₀ 3 3 (tracePowerDolbeaultClass L₀ V₀ c 3) =
      (-4/3 : ℂ) • (d4ThetaRing hg)^3 := by
  rw [d4TracePower_cov]
  unfold chernCovectorPure
  rw [covOf_altDomCongr]
  have h := ppavChernCovector_three hg
  dsimp only at h
  rw [h]
  let A := wedgeCovector (wedgeCovector (ppavPulledThetaCovector hg)
      (ppavPulledThetaCovector hg)) (ppavPulledThetaCovector hg)
  change covOf ((-4/3 : ℝ) • A) = _
  have he : (-4/3 : ℝ) • A = (-4/3 : ℂ) • A := by
    ext v
    norm_num [ContinuousAlternatingMap.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [he,covOf_smul]
  dsimp only [A]
  rw [covOf_wedge,covOf_wedge,pow_succ,pow_two] <;> rfl

private theorem d4TracePower_cov_other (p : ℕ) (hp0 : p≠0) (hp2 : p≠2) (hp3 : p≠3) :
    covHarmonic L₀ p p (tracePowerDolbeaultClass L₀ V₀ c p) = 0 := by
  rw [d4TracePower_cov]
  unfold chernCovectorPure
  rw [covOf_altDomCongr]
  have h := ppavChernCovector_eq_zero hg p hp0 hp2 hp3
  dsimp only at h
  rw [h]
  exact map_zero (DirectSum.of (fun k => Alt k (AbelianCover g)) _)


end WitnessHarmonic

section D4CoordinateBasis

open TorusLefschetz

variable {g : ℕ} (hg : 3 ≤ g)

/-- The adapted coordinate frame: the three active theta coordinates,
followed by the unchanged transverse coordinates. -/
private def d4AllHolo (i : Fin g) : AbelianCover g →L[ℂ] ℂ :=
  if h : i.val < 3 then ppavCoordZ hg ⟨i.val,h⟩ else ContinuousLinearMap.proj i

private def d4AllAnti (i : Fin g) : AbelianCover g →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp ((d4AllHolo hg i).restrictScalars ℝ)

private def d4AllDual (i : Fin g) : AbelianCover g :=
  if h : i.val < 3 then d4ActiveDual g ⟨i.val,h⟩ else Pi.single i 1

private theorem d4AllHolo_dual (i j : Fin g) :
    d4AllHolo hg i (d4AllDual j) = if i=j then 1 else 0 := by
  unfold d4AllHolo d4AllDual
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
  · simp only [hi,hj,dif_pos,d4ActiveDual_coord]
    split
    · have he : i=j := Fin.ext (congrArg (fun k : Fin 3 => k.val) ‹(⟨i.val,hi⟩ : Fin 3) = ⟨j.val,hj⟩›)
      simp [he]
    · have hne : i≠j := fun h => by subst j; contradiction
      simp [hne]
  · rw [dif_pos hi,dif_neg hj]
    have hproj : ppavCoverProj g hg (Pi.single j (1:ℂ)) = 0 := by
      funext k
      rw [ppavCoverProj_apply,Pi.single_apply]
      have hne : (⟨k.val,lt_of_lt_of_le k.isLt hg⟩ : Fin g) ≠ j := by
        intro he
        have hh := congrArg (fun k : Fin g => k.val) he
        change k.val=j.val at hh
        omega
      exact if_neg hne
    have hij : i≠j := by intro h; have := congrArg Fin.val h; omega
    rw [ppavCoordZ_apply,hproj,map_zero]
    simp [hij]
  · rw [dif_neg hi,dif_pos hj]
    change d4ActiveDual g ⟨j.val,hj⟩ i = _
    unfold d4ActiveDual
    rw [ppavSlicePad_apply,dif_neg hi]
    have hij : i≠j := by intro h; have := congrArg Fin.val h; omega
    simp [hij]
  · rw [dif_neg hi,dif_neg hj]
    change (Pi.single j (1:ℂ) : AbelianCover g) i = _
    by_cases h : i=j <;> simp [h,Pi.single_apply,Ne.symm]

private theorem d4AllAnti_dual (i j : Fin g) :
    d4AllAnti hg i (d4AllDual j) = if i=j then 1 else 0 := by
  change star (d4AllHolo hg i (d4AllDual j)) = _
  rw [d4AllHolo_dual]
  split <;> simp

private theorem d4AllAnti_I (i : Fin g) (z : AbelianCover g) :
    d4AllAnti hg i (Complex.I • z) = -Complex.I * d4AllAnti hg i z := by
  change star (d4AllHolo hg i (Complex.I • z)) = -Complex.I * star (d4AllHolo hg i z)
  rw [map_smul]
  simp [smul_eq_mul]

private def d4AntiPure (i : Fin g) : torusPureCovectors (E := AbelianCover g) 0 1 :=
  ⟨clmToOneCovector (d4AllAnti hg i),clmToOneCovector_mem_anti _ (d4AllAnti_I hg i)⟩

private theorem d4AntiPure_val (i : Fin g) (v : Fin 1 → AbelianCover g) :
    (d4AntiPure hg i).val v = d4AllAnti hg i (v 0) := rfl

private theorem d4AntiPure_active (i : Fin 3) :
    (d4AntiPure hg (Fin.castLE hg i)).val =
      leftWedge (d4ActiveAnti hg i) (TorusLefschetz.unitCov : Alt 0 (AbelianCover g)) := by
  ext v
  rw [d4AntiPure_val,leftWedge_apply,Fin.sum_univ_one]
  simp [TorusLefschetz.unitCov]
  unfold d4AllAnti d4AllHolo d4ActiveAnti d4ActiveHolo
  rw [dif_pos (show (Fin.castLE hg i).val<3 from i.isLt)]
  rfl

private abbrev D4PairIndex (g : ℕ) := Set.powersetCard (Fin g) 2

private def d4PairCoords (s : D4PairIndex g) : Fin 2 ↪o Fin g :=
  Set.powersetCard.ofFinEmbEquiv.symm s

private def d4PairCov (s : D4PairIndex g) : torusPureCovectors (E := AbelianCover g) 0 2 :=
  pureCovectorWedge 0 1 0 1
    (d4AntiPure hg (d4PairCoords s 0)) (d4AntiPure hg (d4PairCoords s 1))

private theorem d4PairCov_ring (s : D4PairIndex g) :
    covOf (d4PairCov hg s).val = covOf (d4AntiPure hg (d4PairCoords s 0)).val *
      covOf (d4AntiPure hg (d4PairCoords s 1)).val := by
  unfold d4PairCov pureCovectorWedge
  rw [covOf_cast (Nat.add_add_add_comm 0 1 0 1),covOf_wedge]

private theorem clmToOneCovector_leftWedge (ξ : AbelianCover g →L[ℝ] ℂ) :
    clmToOneCovector ξ = leftWedge ξ (TorusLefschetz.unitCov : Alt 0 (AbelianCover g)) := by
  ext v
  rw [leftWedge_apply,Fin.sum_univ_one]
  change ξ (v 0) = _
  simp [TorusLefschetz.unitCov]

private theorem d4PairCov_eval (s t : D4PairIndex g) :
    (d4PairCov hg s).val (fun i => d4AllDual (d4PairCoords t i)) =
      if s=t then 1 else 0 := by
  let i := d4PairCoords s 0
  let j := d4PairCoords s 1
  let u := d4PairCoords t 0
  let v := d4PairCoords t 1
  have hij : i<j := (d4PairCoords s).strictMono (by decide)
  have huv : u<v := (d4PairCoords t).strictMono (by decide)
  unfold d4PairCov
  rw [pureCovectorWedge_apply]
  have hw : (fun k : Fin 2 => d4AllDual (d4PairCoords t k)) ∘ finCongr
      (Nat.add_add_add_comm 0 1 0 1) = ![d4AllDual u,d4AllDual v] := by
    funext k; fin_cases k <;> rfl
  rw [hw]
  change wedgeCovector (clmToOneCovector (d4AllAnti hg i))
    (clmToOneCovector (d4AllAnti hg j)) ![d4AllDual u,d4AllDual v] = _
  rw [clmToOneCovector_leftWedge,clmToOneCovector_leftWedge,
    show wedgeCovector (leftWedge (d4AllAnti hg i) TorusLefschetz.unitCov)
        (leftWedge (d4AllAnti hg j) TorusLefschetz.unitCov) =
      leftWedge (d4AllAnti hg i) (leftWedge (d4AllAnti hg j) TorusLefschetz.unitCov) from by
        simpa only [covector_cast_self] using (wedgeCovector_leftWedge_one (d4AllAnti hg i)
          (leftWedge (d4AllAnti hg j) TorusLefschetz.unitCov)),
    leftWedge_pair_unit]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,d4AllAnti_dual]
  have heq : i=u ∧ j=v ↔ s=t := by
    constructor
    · rintro ⟨h₀,h₁⟩
      apply Set.powersetCard.ofFinEmbEquiv.symm.injective
      apply DFunLike.ext
      intro k
      change d4PairCoords s k = d4PairCoords t k
      fin_cases k
      · exact h₀
      · exact h₁
    · rintro rfl
      exact ⟨rfl,rfl⟩
  have hswap : ¬ (i=v ∧ j=u) := by
    rintro ⟨h₀,h₁⟩
    rw [h₀,h₁] at hij
    exact (not_lt_of_ge huv.le hij)
  by_cases h : s=t
  · have h' := heq.mpr h
    have hi : i≠v := by rw [h'.1]; exact ne_of_lt huv
    have hj : j≠u := by rw [h'.2]; exact ne_of_gt huv
    simp [h,h'.1,h'.2,hi,hj,ne_of_lt huv,ne_of_gt huv]
  · have h' : ¬ (i=u ∧ j=v) := fun h₀ => h (heq.mp h₀)
    by_cases hi : i=u <;> by_cases hj : j=v <;> by_cases hs : i=v <;> by_cases ht : j=u <;>
      simp_all

private theorem d4PairCov_independent : LinearIndependent ℂ (fun s : D4PairIndex g =>
    (d4PairCov hg s).val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha t
  have h := congrArg (fun w : Alt 2 (AbelianCover g) => w (fun i => d4AllDual (d4PairCoords t i))) ha
  simp only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
    d4PairCov_eval,smul_eq_mul,mul_ite,mul_one,mul_zero] at h
  simpa using h

end D4CoordinateBasis

section D4ThetaRank

variable {g : ℕ} (hg : 3 ≤ g)

private theorem d4ThetaRing_sum :
    (2 : ℂ) • d4ThetaRing hg =
      ∑ d : Fin 3, covOf (leftWedge (d4ActiveHoloArea hg d) TorusLefschetz.unitCov) *
        covOf (leftWedge (d4ActiveAnti hg d) TorusLefschetz.unitCov) := by
  have h := congrArg (fun a : Alt 2 (AbelianCover g) => covOf a) (ppavEtaHodgeForm_sum_covector hg)
  change (DirectSum.of (fun n => Alt n (AbelianCover g)) 2)
      (∑ d : Fin 3, (ppavEtaHodgeForm hg d).covector) = _ at h
  rw [map_sum] at h
  change _ = covOf ((2 : ℝ) • (ppavThetaHodgeForm hg).covector) at h
  change _ = covOf ((2 : ℂ) • (ppavThetaHodgeForm hg).covector) at h
  rw [covOf_smul,ppavThetaHodgeForm_covector] at h
  rw [d4ThetaRing,← h]
  apply Finset.sum_congr rfl
  intro d _
  rw [d4Eta_covector_pair]
  exact covOf_leftWedge _ _

private theorem d4Theta_active (i : Fin 3) :
    covInterior (d4ActiveDual g i) (d4ThetaRing hg) =
      (-Complex.I/4 : ℂ) • covOf (d4AntiPure hg (Fin.castLE hg i)).val := by
  let z := d4ActiveDual g i
  let A := fun d : Fin 3 => covOf (leftWedge (d4ActiveHoloArea hg d) TorusLefschetz.unitCov)
  let B := fun d : Fin 3 => covOf (leftWedge (d4ActiveAnti hg d) TorusLefschetz.unitCov)
  have hA (d : Fin 3) : covInterior z (A d) =
      covConstants ((-Complex.I/2 : ℂ) * (if d=i then 1 else 0)) := by
    dsimp only [A]
    rw [covInterior_generator,d4ActiveHoloArea_I]
    congr 1
    have hv : d4ActiveHoloArea hg d z = (-Complex.I/2 : ℂ) * (if d=i then 1 else 0) := by
      change _ * ppavCoordZ hg d (d4ActiveDual g i) = _
      rw [d4ActiveDual_coord]
    rw [hv]
    linear_combination (-(1/2:ℂ) * ((-Complex.I/2 : ℂ) * (if d=i then 1 else 0))) * Complex.I_sq
  have hB (d : Fin 3) : covInterior z (B d) = 0 := by
    dsimp only [B]
    rw [covInterior_generator,d4ActiveAnti_I]
    have he : (1/2:ℂ) * (d4ActiveAnti hg d z -
        Complex.I * (-Complex.I * d4ActiveAnti hg d z)) = 0 := by
      linear_combination (1/2:ℂ) * d4ActiveAnti hg d z * Complex.I_sq
    rw [he,map_zero]
  have h := congrArg (covInterior z) (d4ThetaRing_sum hg)
  rw [covInterior_map_smul,map_sum] at h
  change (2:ℂ) • covInterior z (d4ThetaRing hg) = ∑ d : Fin 3, covInterior z (A d * B d) at h
  have hterm (d : Fin 3) : covInterior z (A d * B d) =
      ((-Complex.I/2 : ℂ) * (if d=i then 1 else 0)) • B d := by
    change covInterior z (covOf (leftWedge (d4ActiveHoloArea hg d) TorusLefschetz.unitCov) * B d) = _
    rw [covInterior_gradeOne_mul]
    change covInterior z (A d) * B d - A d * covInterior z (B d) = _
    rw [hA,hB,mul_zero,sub_zero,covConstants_mul_all]
  simp_rw [hterm] at h
  rw [Finset.sum_eq_single i] at h
  · simp only [if_true,mul_one] at h
    rw [d4AntiPure_active]
    change covInterior z (d4ThetaRing hg) = (-Complex.I/4:ℂ) • B i
    apply (smul_right_injective _ (by norm_num : (2:ℂ)≠0))
    change (2:ℂ) • covInterior z (d4ThetaRing hg) = (2:ℂ) • ((-Complex.I/4:ℂ) • B i)
    rw [h,smul_smul]
    congr 1
    ring
  · intro d _ hd
    simp [hd]
  · simp

private theorem d4Theta_active_normalized (i : Fin 3) :
    covOf (d4ThetaInterior hg ((4*Complex.I : ℂ) • d4ActiveDual g i)).val =
      covOf (d4AntiPure hg (Fin.castLE hg i)).val := by
  rw [d4ThetaInterior_cov,covInterior_succ,holomorphicInterior_smul_vec,covOf_smul,
    ← covInterior_succ,show covOf (ppavPulledThetaCovector hg) = d4ThetaRing hg from rfl,
    d4Theta_active hg i,smul_smul]
  have he : (4*Complex.I : ℂ) * (-Complex.I/4) = 1 := by
    linear_combination -Complex.I_sq
  rw [he,one_smul]

private theorem covOf_degreeOne_anticomm (a b : Alt 1 (AbelianCover g)) :
    covOf a * covOf b = -(covOf b * covOf a) := by rw [covOf_swap]; norm_num

private theorem d4PairCov_ring_independent :
    LinearIndependent ℂ (fun s : D4PairIndex g => covOf (d4PairCov hg s).val) :=
  (d4PairCov_independent hg).map' (DirectSum.lof ℂ ℕ (fun n => Alt n (AbelianCover g)) 2)
    (LinearMap.ker_eq_bot.mpr (covOf_injective 2))

private theorem d4PairTheta_independent :
    LinearIndependent ℂ (fun s : D4PairIndex g => covOf (d4PairCov hg s).val * d4ThetaRing hg) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let H : torusPureCovectors (E := AbelianCover g) 0 2 := ∑ s, a s • d4PairCov hg s
  have hH : covOf H.val = ∑ s, a s • covOf (d4PairCov hg s).val := by
    unfold H
    change (DirectSum.lof ℂ ℕ (fun n => Alt n (AbelianCover g)) 2)
      ((∑ s, a s • d4PairCov hg s : torusPureCovectors (E := AbelianCover g) 0 2).val) = _
    simp only [Submodule.coe_sum,Submodule.coe_smul,map_sum,map_smul]
    rfl
  have hz : covOf H.val * d4ThetaRing hg = 0 := by
    rw [hH,Finset.sum_mul]
    simpa only [smul_mul_assoc] using ha
  have hw : wedgeCovector (ppavThetaHodgeForm hg).covector H.val = 0 := by
    apply covOf_injective 4
    change covOf (wedgeCovector (ppavThetaHodgeForm hg).covector H.val) = covOf (0 : Alt 4 (AbelianCover g))
    rw [covOf_wedge,ppavThetaHodgeForm_covector]
    change d4ThetaRing hg * covOf H.val = _
    rw [d4ThetaRing_comm,hz]
    exact (map_zero (DirectSum.of (fun n => Alt n (AbelianCover g)) 4)).symm
  have hzero := d4Theta_wedge_detects_antiTwo hg H.val
    ((mem_torusPureCovectors_iff 0 2 _).1 H.property) hw
  rw [hzero] at hH
  apply (Fintype.linearIndependent_iff.1 (d4PairCov_ring_independent hg)) a
  rw [← hH]
  exact map_zero (DirectSum.of (fun n => Alt n (AbelianCover g)) 2)

private abbrev D4MixedIndex (g : ℕ) := Σ i : Fin 3, Fin (g-i.val-1)

private def d4MixedFirst (m : D4MixedIndex g) : Fin g := Fin.castLE hg m.1
private def d4MixedSecond (_hg : 3 ≤ g) (m : D4MixedIndex g) : Fin g :=
  ⟨m.1.val+1+m.2.val,by have := m.2.isLt; have := m.1.isLt; omega⟩

private theorem d4MixedFirst_lt (m : D4MixedIndex g) : d4MixedFirst hg m < d4MixedSecond hg m := by
  change m.1.val < m.1.val+1+m.2.val
  omega

private def d4MixedPair (m : D4MixedIndex g) : D4PairIndex g :=
  Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono
    ![d4MixedFirst hg m,d4MixedSecond hg m] (by
      intro a b h
      fin_cases a <;> fin_cases b
      · contradiction
      · exact d4MixedFirst_lt hg m
      · contradiction
      · contradiction))

private theorem d4MixedPair_coords (m : D4MixedIndex g) :
    (d4PairCoords (d4MixedPair hg m) 0 = d4MixedFirst hg m) ∧
      (d4PairCoords (d4MixedPair hg m) 1 = d4MixedSecond hg m) := by
  unfold d4PairCoords d4MixedPair
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

private theorem d4MixedPair_injective : Function.Injective (d4MixedPair hg) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have h0 := congrArg (fun s : D4PairIndex g => d4PairCoords s 0) he
  have h1 := congrArg (fun s : D4PairIndex g => d4PairCoords s 1) he
  rw [(d4MixedPair_coords hg _).1,(d4MixedPair_coords hg _).1] at h0
  rw [(d4MixedPair_coords hg _).2,(d4MixedPair_coords hg _).2] at h1
  have hij : i=j := Fin.ext (by
    have h := congrArg (fun k : Fin g => k.val) h0
    exact h)
  subst j
  have hab : a=b := Fin.ext (by
    have heq := congrArg Fin.val h1
    change i.val+1+a.val=i.val+1+b.val at heq
    omega)
  subst b
  rfl

private theorem d4MixedTheta_independent :
    LinearIndependent ℂ (fun m : D4MixedIndex g => covOf (d4PairCov hg (d4MixedPair hg m)).val *
      d4ThetaRing hg) :=
  (d4PairTheta_independent hg).comp (d4MixedPair hg) (d4MixedPair_injective hg)

include hg in
private theorem d4MixedIndex_card :
    Fintype.card (D4MixedIndex g) = 3+3*(g-3) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fin.sum_univ_three]
  norm_num
  omega

end D4ThetaRank

section D4CompositeRank

variable {g : ℕ} (hg : 3 ≤ g)
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "V₀" => ppavWitnessBundle g hg
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local instance : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
local instance : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
local instance : T2Space (ComplexTorus L₀) := (ppavPeriodData g).fiberT2 0
local instance : CompactSpace (ComplexTorus L₀) := (ppavPeriodData g).fiberCompact 0
local instance : IsManifold 𝓘(ℂ, AbelianCover g) ∞ (ComplexTorus L₀) :=
  haveI : IsManifold 𝓘(ℂ, AbelianCover g) (⊤ : ℕ∞ω) (ComplexTorus L₀) := torus_isManifold L₀
  IsManifold.of_le le_top
local instance : ContMDiffVectorBundle ∞ (Fin 4 → ℂ) V₀ 𝓘(ℂ, AbelianCover g) :=
  ppavWitnessBundle_isHolomorphic g hg
local instance : VectorBundle ℝ (Fin 4 → ℂ) V₀ :=
  nativeVectorBundleRealification (F := Fin 4 → ℂ) (V := V₀)
local instance : ContMDiffVectorBundle ∞ (Fin 4 → ℂ) V₀ 𝓘(ℝ, AbelianCover g) :=
  nativeSmoothBundleRealification (E := AbelianCover g) (F := Fin 4 → ℂ) (V := V₀)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (c : d4WitnessCharts hg ι)


private def d4ScalarRankInput (s : D4PairIndex g) : TorusHT2 L₀ :=
  d4ScalarGen L₀ (d4PairCov hg s)

private def d4MixedRankInput (m : D4MixedIndex g) : TorusHT2 L₀ :=
  d4MixedGen L₀ (d4AntiPure hg (d4MixedSecond hg m))
    ((4*Complex.I : ℂ) • d4ActiveDual g m.1)

private abbrev D4RankIndex (g : ℕ) := D4PairIndex g ⊕ D4MixedIndex g

private def d4RankInput (s : D4RankIndex g) : TorusHT2 L₀ :=
  Sum.elim (d4ScalarRankInput hg) (d4MixedRankInput hg) s


private abbrev d4QZero : Fin (g-1) := ⟨0,by omega⟩
private abbrev d4QOne : Fin (g-1) := ⟨1,by omega⟩

private theorem d4RankProj_scalar_zero (s : D4PairIndex g) :
    d4OutputProjection L₀ (d4QZero hg) (((canonicalSemiregularity L₀ V₀ c).comp (canonicalAtiyahHKR L₀ V₀ c)) (d4ScalarRankInput hg s)) =
      (4 : ℂ) • covOf (d4PairCov hg s).val := by
  change covHarmonic L₀ (d4QZero hg).val ((d4QZero hg).val+2) (canonicalSemiregularity L₀ V₀ c
    (canonicalAtiyahHKR L₀ V₀ c (d4ScalarGen L₀ (d4PairCov hg s))) (d4QZero hg)) = _
  rw [covHarmonic_composite_scalar]
  change _ * covHarmonic L₀ 0 0 (tracePowerDolbeaultClass L₀ V₀ c 0) = _
  rw [d4TracePower_cov_zero,mul_smul_comm,mul_one]

private theorem d4RankProj_mixed_zero (m : D4MixedIndex g) :
    d4OutputProjection L₀ (d4QZero hg) (((canonicalSemiregularity L₀ V₀ c).comp (canonicalAtiyahHKR L₀ V₀ c)) (d4MixedRankInput hg m)) = 0 := by
  change covHarmonic L₀ (d4QZero hg).val ((d4QZero hg).val+2) (canonicalSemiregularity L₀ V₀ c
    (canonicalAtiyahHKR L₀ V₀ c (d4MixedGen L₀ (d4AntiPure hg (d4MixedSecond hg m))
      ((4*Complex.I : ℂ) • d4ActiveDual g m.1))) (d4QZero hg)) = _
  rw [covHarmonic_composite_mixed]
  change _ * covInterior _ (covHarmonic L₀ 1 1 (tracePowerDolbeaultClass L₀ V₀ c 1)) = _
  rw [d4TracePower_cov_other hg c 1 (by omega) (by omega) (by omega),map_zero,mul_zero]

private theorem d4RankProj_mixed_one (m : D4MixedIndex g) :
    d4OutputProjection L₀ (d4QOne hg) (((canonicalSemiregularity L₀ V₀ c).comp (canonicalAtiyahHKR L₀ V₀ c)) (d4MixedRankInput hg m)) =
      (4 : ℂ) • (covOf (d4PairCov hg (d4MixedPair hg m)).val * d4ThetaRing hg) := by
  let z := (4*Complex.I : ℂ) • d4ActiveDual g m.1
  let β := d4AntiPure hg (d4MixedSecond hg m)
  change covHarmonic L₀ (d4QOne hg).val ((d4QOne hg).val+2) (canonicalSemiregularity L₀ V₀ c
    (canonicalAtiyahHKR L₀ V₀ c (d4MixedGen L₀ β z)) (d4QOne hg)) = _
  rw [covHarmonic_composite_mixed]
  change covOf β.val * covInterior z (covHarmonic L₀ 2 2 (tracePowerDolbeaultClass L₀ V₀ c 2)) = _
  rw [d4TracePower_cov_two,covInterior_map_smul,d4ThetaRing_pow_derivative hg z 1,
    smul_smul,pow_one]
  rw [show covOf (d4ThetaInterior hg z).val = covOf (d4AntiPure hg (d4MixedFirst hg m)).val from
    d4Theta_active_normalized hg m.1]
  rw [mul_smul_comm,← mul_assoc,covOf_degreeOne_anticomm]
  simp only [neg_mul,smul_neg,← neg_smul,neg_neg,d4PairCov_ring,
    (d4MixedPair_coords hg m).1,(d4MixedPair_coords hg m).2,β]
  norm_num

/-- In the actual q=0 and q=1 components, the scalar two-form inputs and
the mixed inputs having at least one active theta index produce disjoint,
linearly independent families. This proves a lower bound without
identifying Ext with a finite proxy. -/
private theorem d4Composite_rank_family_independent :
    LinearIndependent ℂ (fun i : D4RankIndex g => ((canonicalSemiregularity L₀ V₀ c).comp (canonicalAtiyahHKR L₀ V₀ c)) (d4RankInput hg i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h₀ := congrArg (d4OutputProjection L₀ (d4QZero hg)) ha
  simp only [map_sum,map_add,map_smul,map_zero,Fintype.sum_sum_type,d4RankInput,Sum.elim_inl,Sum.elim_inr,
    d4RankProj_scalar_zero,d4RankProj_mixed_zero,smul_zero,Finset.sum_const_zero,add_zero] at h₀
  have hs : (4:ℂ) • ∑ s : D4PairIndex g, a (.inl s) • covOf (d4PairCov hg s).val = 0 := by
    rw [Finset.smul_sum]
    simpa only [smul_comm (4:ℂ)] using h₀
  have hS := (Fintype.linearIndependent_iff.1 (d4PairCov_ring_independent hg))
    (fun s => a (.inl s)) ((smul_eq_zero.1 hs).resolve_left (by norm_num))
  have h₁ := congrArg (d4OutputProjection L₀ (d4QOne hg)) ha
  simp only [map_sum,map_add,map_smul,map_zero,Fintype.sum_sum_type,d4RankInput,Sum.elim_inl,Sum.elim_inr,
    hS,zero_smul,Finset.sum_const_zero,zero_add,d4RankProj_mixed_one] at h₁
  have hm : (4:ℂ) • ∑ m : D4MixedIndex g, a (.inr m) •
      (covOf (d4PairCov hg (d4MixedPair hg m)).val * d4ThetaRing hg) = 0 := by
    rw [Finset.smul_sum]
    simpa only [smul_comm (4:ℂ)] using h₁
  have hM := (Fintype.linearIndependent_iff.1 (d4MixedTheta_independent hg))
    (fun m => a (.inr m)) ((smul_eq_zero.1 hm).resolve_left (by norm_num))
  intro i
  cases i with
  | inl s => exact hS s
  | inr m => exact hM m

include hg in
private theorem d4RankIndex_card :
    Fintype.card (D4RankIndex g) = 6+6*(g-3)+Nat.choose (g-3) 2 := by
  rw [Fintype.card_sum,d4MixedIndex_card hg]
  have hcard : Fintype.card (D4PairIndex g) = Nat.choose g 2 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using Set.powersetCard.card (Fin g) 2
  rw [hcard]
  have he : g = (g-3)+3 := by omega
  set n := g-3
  rw [he]
  rw [show n+3=n+2+1 by omega,Nat.choose_succ_succ' (n+2) 1,
    show n+2=n+1+1 by omega,Nat.choose_succ_succ' (n+1) 1,Nat.choose_succ_succ' n 1]
  simp only [Nat.choose_one_right,show (1+1:ℕ)=2 from rfl]
  omega

theorem d4Composite_rank_lower :
    6+6*(g-3)+Nat.choose (g-3) 2 ≤ Module.finrank ℂ (LinearMap.range (((canonicalSemiregularity L₀ V₀ c).comp (canonicalAtiyahHKR L₀ V₀ c)))) := by
  letI : Module.Finite ℂ (torusPureCovectors (E := AbelianCover g) 0 1) :=
    Module.Finite.equiv (coordAntiCovectorEquiv (Pi.basisFun ℂ (Fin g)))
  letI : Module.Finite ℂ (TorusHochschildGen (AbelianCover g)) :=
    inferInstanceAs (Module.Finite ℂ (AbelianCover g × torusPureCovectors (E := AbelianCover g) 0 1))
  letI : Module.Finite ℂ (TorusHT2 L₀) :=
    Module.Finite.equiv (torusPolyvectorDegreeEquiv L₀ 2).symm
  let v : D4RankIndex g → LinearMap.range (((canonicalSemiregularity L₀ V₀ c).comp (canonicalAtiyahHKR L₀ V₀ c))) := fun i =>
    ⟨((canonicalSemiregularity L₀ V₀ c).comp (canonicalAtiyahHKR L₀ V₀ c)) (d4RankInput hg i),⟨d4RankInput hg i,rfl⟩⟩
  have hind : LinearIndependent ℂ v :=
    LinearIndependent.of_comp (LinearMap.range (((canonicalSemiregularity L₀ V₀ c).comp (canonicalAtiyahHKR L₀ V₀ c)))).subtype
      (d4Composite_rank_family_independent hg c)
  rw [← d4RankIndex_card hg]
  exact hind.fintype_card_le_finrank


end D4CompositeRank

section D4ThetaBivectors

variable {g : ℕ} (hg : 3 ≤ g)

private theorem d4Theta_pow_four : (d4ThetaRing hg)^4 = 0 := by
  let B : Alt 2 (AbelianCover 3) :=
    -(AppellHumbert.IntegralHodgeForm.ofRiemannForm ((ppavPeriodData 3).R 0)).covector
  let P := (ppavCoverProj g hg).restrictScalars ℝ
  have h : ppavPulledThetaCovector hg = B.compContinuousLinearMap P := by
    unfold ppavPulledThetaCovector B P
    ext v
    rfl
  rw [d4ThetaRing,show (4:ℕ)=2*2 by norm_num,pow_mul,pow_two,pow_two,← covOf_wedge,← covOf_wedge,h,
    ← wedgeCovector_compContinuousLinearMap,← wedgeCovector_compContinuousLinearMap]
  rw [covector_eq_zero_of_comp_cover3 (by norm_num : 6 < 8)]
  exact map_zero (DirectSum.of (fun n => Alt n (AbelianCover g)) 8)

private theorem d4ThetaInterior_antiholo_zero (u v : AbelianCover g) :
    covInterior u (covOf (d4ThetaInterior hg v).val) = 0 := by
  rw [covInterior_succ,holomorphicInterior_antiholomorphic_zero _
    ((mem_torusPureCovectors_iff 0 1 _).1 (d4ThetaInterior hg v).property) u]
  exact map_zero (DirectSum.of (fun n => Alt n (AbelianCover g)) 0)

private theorem d4Theta_second_derivative (u v : AbelianCover g) (n : ℕ) :
    covInterior u (covInterior v ((d4ThetaRing hg)^(n+2))) =
      ((n+2 : ℂ)*(n+1 : ℂ)) •
        (covOf (d4ThetaInterior hg u).val * covOf (d4ThetaInterior hg v).val * (d4ThetaRing hg)^n) := by
  rw [show n+2=n+1+1 by omega,d4ThetaRing_pow_derivative hg v (n+1),covInterior_map_smul,
    covInterior_mul_homogeneous u 1 (d4ThetaInterior hg v).val,
    d4ThetaInterior_antiholo_zero,zero_mul,zero_add,pow_one,d4ThetaRing_pow_derivative hg u n,
    mul_smul_comm,smul_smul,smul_smul]
  rw [← mul_assoc,covOf_degreeOne_anticomm (d4ThetaInterior hg v).val (d4ThetaInterior hg u).val,
    neg_mul,smul_neg,← neg_smul]
  congr 1
  push_cast
  ring

private theorem d4Theta_two_anti_four (u v : AbelianCover g) :
    covOf (d4ThetaInterior hg u).val * covOf (d4ThetaInterior hg v).val *
        (d4ThetaRing hg)^2 = 0 := by
  have h := d4Theta_second_derivative hg u v 2
  rw [d4Theta_pow_four,map_zero,map_zero] at h
  have hne : ((2+2:ℂ)*(2+1:ℂ)) ≠ 0 := by norm_num
  exact (smul_eq_zero.1 h.symm).resolve_left hne

private theorem d4Theta_two_anti_five (u v : AbelianCover g) :
    covOf (d4ThetaInterior hg u).val * covOf (d4ThetaInterior hg v).val *
        (d4ThetaRing hg)^3 = 0 := by
  rw [pow_succ,← mul_assoc,d4Theta_two_anti_four hg u v,zero_mul]

@[no_expose] def d4ThetaPair (u v : AbelianCover g) : torusPureCovectors (E := AbelianCover g) 0 2 :=
  pureCovectorWedge 0 1 0 1 (d4ThetaInterior hg u) (d4ThetaInterior hg v)

private theorem d4ThetaPair_ring (u v : AbelianCover g) :
    covOf (d4ThetaPair hg u v).val =
      covOf (d4ThetaInterior hg u).val * covOf (d4ThetaInterior hg v).val := by
  unfold d4ThetaPair pureCovectorWedge
  rw [covOf_cast (Nat.add_add_add_comm 0 1 0 1),covOf_wedge]

end D4ThetaBivectors


section D4RankUpper

variable {g : ℕ} (hg : 3 ≤ g)
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0

private def d4ScalarLinear :
    torusPureCovectors (E := AbelianCover g) 0 2 →ₗ[ℂ] TorusHT2 L₀ where
  toFun := d4ScalarGen L₀
  map_add' a b := by
    simp only [d4ScalarGen,map_add,TensorProduct.add_tmul]
  map_smul' c a := by
    simp only [d4ScalarGen,LinearEquiv.map_smul,← TensorProduct.smul_tmul',map_smul,RingHom.id_apply]

private def d4MixedLinearB (z : AbelianCover g) :
    torusPureCovectors (E := AbelianCover g) 0 1 →ₗ[ℂ] TorusHT2 L₀ where
  toFun a := d4MixedGen L₀ a z
  map_add' a b := by
    simp only [d4MixedGen,map_add,TensorProduct.add_tmul]
  map_smul' c a := by
    simp only [d4MixedGen,LinearEquiv.map_smul,← TensorProduct.smul_tmul',map_smul,RingHom.id_apply]

private def d4MixedLinearZ (β : torusPureCovectors (E := AbelianCover g) 0 1) :
    AbelianCover g →ₗ[ℂ] TorusHT2 L₀ where
  toFun := d4MixedGen L₀ β
  map_add' u v := by
    have h : exteriorPower.ιMulti ℂ 1 (fun _ => u+v) =
        exteriorPower.ιMulti ℂ 1 (fun _ => u) + exteriorPower.ιMulti ℂ 1 (fun _ => v) := by
      apply (exteriorPower.oneEquiv ℂ (AbelianCover g)).injective
      simp only [map_add,exteriorPower.oneEquiv_ιMulti]
    simp only [d4MixedGen,h,TensorProduct.tmul_add,map_add]
  map_smul' c u := by
    have h : exteriorPower.ιMulti ℂ 1 (fun _ => c • u) =
        c • exteriorPower.ιMulti ℂ 1 (fun _ => u) := by
      apply (exteriorPower.oneEquiv ℂ (AbelianCover g)).injective
      simp only [map_smul,exteriorPower.oneEquiv_ιMulti]
    simp only [d4MixedGen,h,TensorProduct.tmul_smul,LinearEquiv.map_smul,map_smul,RingHom.id_apply]

include hg in
private theorem d4AllDual_independent :
    LinearIndependent ℂ (d4AllDual (g := g)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have h := congrArg (d4AllHolo hg j) ha
  simp only [map_sum,map_smul,map_zero,d4AllHolo_dual,smul_eq_mul,mul_ite,mul_one,mul_zero] at h
  simpa using h

private theorem d4AntiPure_independent :
    LinearIndependent ℂ (d4AntiPure hg) := by
  apply LinearIndependent.of_comp (torusPureCovectors (E := AbelianCover g) 0 1).subtype
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  change (∑ i : Fin g, a i • (d4AntiPure hg i).val) = 0 at ha
  have h := congrArg (fun w : Alt 1 (AbelianCover g) => w ![d4AllDual j]) ha
  simp only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
    d4AntiPure_val,Matrix.cons_val_zero,d4AllAnti_dual,smul_eq_mul,mul_ite,mul_one,mul_zero] at h
  simpa using h

private theorem d4Theta_active_pure (i : Fin 3) :
    d4ThetaInterior hg ((4*Complex.I : ℂ) • d4ActiveDual g i) =
      d4AntiPure hg (Fin.castLE hg i) := by
  apply Subtype.ext
  exact covOf_injective 1 (d4Theta_active_normalized hg i)

/-- The genuine evaluation image is spanned by the scalar two-form
generators and the strictly ordered mixed pairs with at least one
active tangent coordinate, once the native bundle supplies the three
relations below. The hypotheses are identities in the target of the
actual evaluation; no cohomological dimension of Ext is presumed. -/
theorem d4Composite_rank_upper_of_relations {X : Type} [AddCommGroup X] [Module ℂ X]
    (ev : TorusHT2 L₀ →ₗ[ℂ] X)
    (hb : ∀ u v : AbelianCover g,
      ev (d4BivectorGen L₀ ![u,v]) =
        ev (d4MixedGen L₀ (d4ThetaInterior hg u) v) -
        ev (d4MixedGen L₀ (d4ThetaInterior hg v) u) -
        ev (d4ScalarGen L₀ (d4ThetaPair hg u v)))
    (hsym : ∀ u v : AbelianCover g,
      ev (d4MixedGen L₀ (d4ThetaInterior hg u) v) +
        ev (d4MixedGen L₀ (d4ThetaInterior hg v) u) = 0)
    (htrans : ∀ z : AbelianCover g, ppavCoverProj g hg z = 0 →
      ∀ β : torusPureCovectors (E := AbelianCover g) 0 1, ev (d4MixedGen L₀ β z) = 0) :
    Module.finrank ℂ (LinearMap.range ev) ≤ 6+6*(g-3)+Nat.choose (g-3) 2 := by
  classical
  let S : Submodule ℂ X := Submodule.span ℂ (Set.range (fun i : D4RankIndex g => ev (d4RankInput hg i)))
  letI : Module.Finite ℂ (torusPureCovectors (E := AbelianCover g) 0 1) :=
    Module.Finite.equiv (coordAntiCovectorEquiv (Pi.basisFun ℂ (Fin g)))
  letI : Module.Finite ℂ (torusPureCovectors (E := AbelianCover g) 0 2) :=
    Module.Finite.equiv ((antiPowerToDolbeaultEquiv L₀ 2).trans (torusDolbeaultEquiv L₀ 0 2).symm)
  have hdimA : Module.finrank ℂ (torusPureCovectors (E := AbelianCover g) 0 1) = g := by
    rw [← (coordAntiCovectorEquiv (Pi.basisFun ℂ (Fin g))).finrank_eq]
    simp
  have hdimP : Module.finrank ℂ (torusPureCovectors (E := AbelianCover g) 0 2) = Nat.choose g 2 := by
    rw [(torusDolbeaultEquiv L₀ 0 2).finrank_eq,← (antiPowerToDolbeaultEquiv L₀ 2).finrank_eq,
      exteriorPower.finrank_eq,hdimA]
  have hdimZ : Module.finrank ℂ (AbelianCover g) = g := by simp [AbelianCover]
  have hcardP : Fintype.card (D4PairIndex g) = Nat.choose g 2 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using Set.powersetCard.card (Fin g) 2
  have hspanP : Submodule.span ℂ (Set.range (d4PairCov hg)) = ⊤ := by
    apply LinearIndependent.span_eq_top_of_card_eq_finrank'
    · exact LinearIndependent.of_comp (torusPureCovectors (E := AbelianCover g) 0 2).subtype
        (d4PairCov_independent hg)
    · rw [hcardP,hdimP]
  have hspanA : Submodule.span ℂ (Set.range (d4AntiPure hg)) = ⊤ :=
    (d4AntiPure_independent hg).span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin,hdimA])
  have hspanZ : Submodule.span ℂ (Set.range (d4AllDual (g := g))) = ⊤ :=
    (d4AllDual_independent hg).span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin,hdimZ])
  have hs (β : torusPureCovectors (E := AbelianCover g) 0 2) : ev (d4ScalarGen L₀ β) ∈ S := by
    let F := ev.comp (d4ScalarLinear (g := g))
    have hh : Submodule.span ℂ (Set.range (d4PairCov hg)) ≤ S.comap F := by
      apply Submodule.span_le.2
      rintro _ ⟨s,rfl⟩
      exact Submodule.subset_span (Set.mem_range_self (Sum.inl s : D4RankIndex g))
    rw [hspanP] at hh
    exact hh (show β ∈ (⊤ : Submodule ℂ _) from trivial)
  let zN := fun i : Fin 3 => (4*Complex.I : ℂ) • d4ActiveDual g i
  have htheta (i : Fin 3) : d4ThetaInterior hg (zN i) = d4AntiPure hg (Fin.castLE hg i) :=
    d4Theta_active_pure hg i
  have hgreater (i : Fin 3) (j : Fin g) (hij : i.val < j.val) :
      ev (d4MixedGen L₀ (d4AntiPure hg j) (zN i)) ∈ S := by
    let m : D4MixedIndex g := ⟨i,⟨j.val-(i.val+1),by have := j.isLt; omega⟩⟩
    have hm : d4MixedSecond hg m = j := Fin.ext (by
      change i.val+1+(j.val-(i.val+1)) = j.val
      omega)
    have h := (Submodule.subset_span (Set.mem_range_self (Sum.inr m : D4RankIndex g)) :
      ev (d4MixedRankInput hg m) ∈ S)
    change ev (d4MixedGen L₀ (d4AntiPure hg (d4MixedSecond hg m)) (zN i)) ∈ S at h
    rwa [hm] at h
  have hnorm (i : Fin 3) (j : Fin g) :
      ev (d4MixedGen L₀ (d4AntiPure hg j) (zN i)) ∈ S := by
    by_cases hij : i.val < j.val
    · exact hgreater i j hij
    by_cases he : i.val = j.val
    · have hj : j = Fin.castLE hg i := Fin.ext he.symm
      have h := hsym (zN i) (zN i)
      simp only [htheta] at h
      have hzero : ev (d4MixedGen L₀ (d4AntiPure hg (Fin.castLE hg i)) (zN i)) = 0 := by
        apply (smul_eq_zero.1 (show (2:ℂ) • ev (d4MixedGen L₀
          (d4AntiPure hg (Fin.castLE hg i)) (zN i)) = 0 by rw [two_smul,h])).resolve_left
        norm_num
      rw [hj,hzero]
      exact S.zero_mem
    · let k : Fin 3 := ⟨j.val,by have := i.isLt; omega⟩
      have hj : Fin.castLE hg k = j := Fin.ext rfl
      have hk : k.val < (Fin.castLE hg i).val := by change j.val < i.val; omega
      have h := hsym (zN i) (zN k)
      simp only [htheta,hj] at h
      have hmem := hgreater k (Fin.castLE hg i) hk
      have h' : ev (d4MixedGen L₀ (d4AntiPure hg j) (zN i)) =
          -ev (d4MixedGen L₀ (d4AntiPure hg (Fin.castLE hg i)) (zN k)) := by
        calc
          _ = ev (d4MixedGen L₀ (d4AntiPure hg j) (zN i)) -
              (ev (d4MixedGen L₀ (d4AntiPure hg (Fin.castLE hg i)) (zN k)) +
               ev (d4MixedGen L₀ (d4AntiPure hg j) (zN i))) := by rw [h,sub_zero]
          _ = _ := by abel
      rw [h']
      exact S.neg_mem hmem
  have hbasis (j k : Fin g) :
      ev (d4MixedGen L₀ (d4AntiPure hg j) (d4AllDual k)) ∈ S := by
    by_cases hk : k.val < 3
    · let i : Fin 3 := ⟨k.val,hk⟩
      have he : d4AllDual k = d4ActiveDual g i := by simp [d4AllDual,hk,i]
      let F := ev.comp (d4MixedLinearZ (g := g) (d4AntiPure hg j))
      have hm : F ((4*Complex.I : ℂ) • d4ActiveDual g i) ∈ S := hnorm i j
      have hh := S.smul_mem ((4*Complex.I : ℂ)⁻¹) hm
      rw [map_smul,smul_smul,inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero),one_smul] at hh
      rw [he]
      exact hh
    · have hz : ppavCoverProj g hg (d4AllDual k) = 0 := by
        funext t
        rw [d4AllDual,dif_neg hk,ppavCoverProj_apply,Pi.single_apply]
        have hn : (⟨t.val,lt_of_lt_of_le t.isLt hg⟩ : Fin g) ≠ k := by
          intro he
          have h := congrArg Fin.val he
          change t.val=k.val at h
          omega
        exact if_neg hn
      rw [htrans _ hz]
      exact S.zero_mem
  have hbaseZ (β : torusPureCovectors (E := AbelianCover g) 0 1) (k : Fin g) :
      ev (d4MixedGen L₀ β (d4AllDual k)) ∈ S := by
    let F := ev.comp (d4MixedLinearB (g := g) (d4AllDual k))
    have hh : Submodule.span ℂ (Set.range (d4AntiPure hg)) ≤ S.comap F := by
      apply Submodule.span_le.2
      rintro _ ⟨j,rfl⟩
      exact hbasis j k
    rw [hspanA] at hh
    exact hh (show β ∈ (⊤ : Submodule ℂ _) from trivial)
  have hm (β : torusPureCovectors (E := AbelianCover g) 0 1) (z : AbelianCover g) :
      ev (d4MixedGen L₀ β z) ∈ S := by
    let F := ev.comp (d4MixedLinearZ (g := g) β)
    have hh : Submodule.span ℂ (Set.range (d4AllDual (g := g))) ≤ S.comap F := by
      apply Submodule.span_le.2
      rintro _ ⟨k,rfl⟩
      exact hbaseZ β k
    rw [hspanZ] at hh
    exact hh (show z ∈ (⊤ : Submodule ℂ _) from trivial)
  have hv (v : Fin 2 → AbelianCover g) : ev (d4BivectorGen L₀ v) ∈ S := by
    have he : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    nth_rw 1 [he]
    rw [hb]
    exact S.sub_mem (S.sub_mem (hm _ _) (hm _ _)) (hs _)
  have hc : S.comap ev = ⊤ := d4Generators_span L₀ (S.comap ev) hs hm hv
  have hR : LinearMap.range ev = S := by
    apply le_antisymm
    · rintro _ ⟨u,rfl⟩
      have hu : u ∈ S.comap ev := hc.symm ▸ (show u ∈ (⊤ : Submodule ℂ (TorusHT2 L₀)) from trivial)
      exact hu
    · apply Submodule.span_le.2
      rintro _ ⟨i,rfl⟩
      exact ⟨d4RankInput hg i,rfl⟩
  rw [hR,← d4RankIndex_card hg]
  exact finrank_range_le_card (fun i : D4RankIndex g => ev (d4RankInput hg i))

end D4RankUpper

section D4BuchweitzFlenner

variable {g : ℕ} (hg : 3 ≤ g)
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "V₀" => ppavWitnessBundle g hg
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local instance : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
local instance : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
local instance : T2Space (ComplexTorus L₀) := (ppavPeriodData g).fiberT2 0
local instance : CompactSpace (ComplexTorus L₀) := (ppavPeriodData g).fiberCompact 0
local instance : IsManifold 𝓘(ℂ, AbelianCover g) ∞ (ComplexTorus L₀) :=
  haveI : IsManifold 𝓘(ℂ, AbelianCover g) (⊤ : ℕ∞ω) (ComplexTorus L₀) := torus_isManifold L₀
  IsManifold.of_le le_top
local instance : ContMDiffVectorBundle ∞ (Fin 4 → ℂ) V₀ 𝓘(ℂ, AbelianCover g) :=
  ppavWitnessBundle_isHolomorphic g hg
local instance : VectorBundle ℝ (Fin 4 → ℂ) V₀ :=
  nativeVectorBundleRealification (F := Fin 4 → ℂ) (V := V₀)
local instance : ContMDiffVectorBundle ∞ (Fin 4 → ℂ) V₀ 𝓘(ℝ, AbelianCover g) :=
  nativeSmoothBundleRealification (E := AbelianCover g) (F := Fin 4 → ℂ) (V := V₀)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (c : d4WitnessCharts hg ι)

local notation "H" => fun p : ℕ => covHarmonic L₀ p p (tracePowerDolbeaultClass L₀ V₀ c p)
local notation "Tθ" => d4ThetaRing hg
local notation "Bθ" => fun z : AbelianCover g => covOf (Subtype.val (d4ThetaInterior hg z))

/-- The double interior on the true harmonic Chern character is the
difference of the two mixed actions minus the theta scalar action.
In degrees beyond the displayed polynomial this uses actual nilpotence
of the pulled-back three-dimensional theta, not a formal truncation. -/
private theorem d4HarmonicPolynomial_identity (u v : AbelianCover g) (q : ℕ) :
    covInterior u (covInterior v (H (q+2))) =
      Bθ u * covInterior v (H (q+1)) - Bθ v * covInterior u (H (q+1)) -
        (Bθ u * Bθ v) * H q := by
  have hcomm : Bθ v * Bθ u = -(Bθ u * Bθ v) :=
    covOf_degreeOne_anticomm _ _
  dsimp only at hcomm
  obtain rfl | rfl | rfl | rfl | hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ 4≤q := by omega
  · change covInterior u (covInterior v (H 2)) =
      Bθ u * covInterior v (H 1) - Bθ v * covInterior u (H 1) -
        (Bθ u * Bθ v) * H 0
    dsimp only
    rw [d4TracePower_cov_two hg c,d4TracePower_cov_zero hg c,d4TracePower_cov_other hg c 1 (by omega) (by omega) (by omega),
      covInterior_map_smul,covInterior_map_smul,d4Theta_second_derivative hg u v 0,
      smul_smul,map_zero,map_zero,mul_zero,mul_zero,zero_sub,neg_zero,mul_smul_comm,mul_one,
      pow_zero,mul_one]
    norm_num
  · change covInterior u (covInterior v (H 3)) =
      Bθ u * covInterior v (H 2) - Bθ v * covInterior u (H 2) -
        (Bθ u * Bθ v) * H 1
    dsimp only
    rw [d4TracePower_cov_three hg c,d4TracePower_cov_two hg c,d4TracePower_cov_other hg c 1 (by omega) (by omega) (by omega),
      covInterior_map_smul,covInterior_map_smul,d4Theta_second_derivative hg u v 1,
      covInterior_map_smul,covInterior_map_smul,d4ThetaRing_pow_derivative hg v 1,
      d4ThetaRing_pow_derivative hg u 1,mul_zero,sub_zero,smul_smul,smul_smul,smul_smul,
      pow_one]
    simp only [mul_smul_comm,← mul_assoc,hcomm,neg_mul,smul_neg,sub_neg_eq_add,← add_smul]
    norm_num
  · change covInterior u (covInterior v (H 4)) =
      Bθ u * covInterior v (H 3) - Bθ v * covInterior u (H 3) -
        (Bθ u * Bθ v) * H 2
    dsimp only
    rw [d4TracePower_cov_other hg c 4 (by omega) (by omega) (by omega),map_zero,map_zero,
      d4TracePower_cov_three hg c,d4TracePower_cov_two hg c,covInterior_map_smul,covInterior_map_smul,
      d4ThetaRing_pow_derivative hg v 2,d4ThetaRing_pow_derivative hg u 2,
      smul_smul,smul_smul,mul_smul_comm,mul_smul_comm,mul_smul_comm,
      ← mul_assoc,← mul_assoc,hcomm,neg_mul,d4Theta_two_anti_four hg u v]
    simp
  · change covInterior u (covInterior v (H 5)) =
      Bθ u * covInterior v (H 4) - Bθ v * covInterior u (H 4) -
        (Bθ u * Bθ v) * H 3
    dsimp only
    rw [d4TracePower_cov_other hg c 5 (by omega) (by omega) (by omega),
      d4TracePower_cov_other hg c 4 (by omega) (by omega) (by omega),d4TracePower_cov_three hg c,
      map_zero,map_zero,mul_zero,mul_zero,sub_zero,mul_smul_comm,d4Theta_two_anti_five hg u v]
    simp
  · dsimp only
    rw [d4TracePower_cov_other hg c (q+2) (by omega) (by omega) (by omega),
      d4TracePower_cov_other hg c (q+1) (by omega) (by omega) (by omega),
      d4TracePower_cov_other hg c q (by omega) (by omega) (by omega)]
    simp


private theorem d4HochschildComponent_apply (q : Fin (g-1)) (κ : TorusHT2 L₀) :
    d4HochschildComponentGen L₀ V₀ c q κ =
      (torusHochschildAction L₀ (torusPolyvectorDegreeEquiv L₀ 2 κ).val
        (traceTotalChern L₀ V₀ c)) (q.val,q.val+2) := rfl

private theorem d4HochschildComponent_bivector_relation (u v : AbelianCover g) (q : Fin (g-1)) :
    d4HochschildComponentGen L₀ V₀ c q (d4BivectorGen L₀ ![u,v]) =
      d4HochschildComponentGen L₀ V₀ c q (d4MixedGen L₀ (d4ThetaInterior hg u) v) -
      d4HochschildComponentGen L₀ V₀ c q (d4MixedGen L₀ (d4ThetaInterior hg v) u) -
      d4HochschildComponentGen L₀ V₀ c q (d4ScalarGen L₀ (d4ThetaPair hg u v)) := by
  apply covHarmonic_injective (L := L₀) q.val (q.val+2)
  let F := covHarmonic L₀ q.val (q.val+2)
  have hsub (a b : TorusDolbeaultCohomology L₀ q.val (q.val+2)) :
      F (a-b) = F a - F b := by
    dsimp only [F]
    rw [sub_eq_add_neg,covHarmonic_add,← neg_one_smul ℂ b,covHarmonic_smul,neg_one_smul,sub_eq_add_neg]
  change F _ = F _
  rw [hsub,hsub]
  dsimp only [F]
  simp only [d4HochschildComponent_apply]
  rw [traceTotalChern_bivector_cov,traceTotalChern_mixed_action,traceTotalChern_mixed_action,
    traceTotalChern_scalar_action,covHarmonic_composite_mixed,covHarmonic_composite_mixed,
    covHarmonic_composite_scalar,d4ThetaPair_ring]
  exact d4HarmonicPolynomial_identity hg c u v q.val

/-- The sole bundle-specific input for the bivector sector is the actual
theta-twisted relation in the native Ext quotient. Together with the
proved scalar/mixed chain comparison this implies the frozen
Buchweitz–Flenner diagram on every HT² class. -/
theorem d4BF_of_bivector_relation
    (hb : ∀ u v : AbelianCover g,
      canonicalAtiyahHKR L₀ V₀ c (d4BivectorGen L₀ ![u,v]) =
        canonicalAtiyahHKR L₀ V₀ c (d4MixedGen L₀ (d4ThetaInterior hg u) v) -
        canonicalAtiyahHKR L₀ V₀ c (d4MixedGen L₀ (d4ThetaInterior hg v) u) -
        canonicalAtiyahHKR L₀ V₀ c (d4ScalarGen L₀ (d4ThetaPair hg u v))) :
    ObeysBuchweitzFlenner L₀ V₀ (canonicalAtiyahHKR L₀ V₀ c)
      (canonicalSemiregularity L₀ V₀ c) := by
  refine ⟨fun p => ppavWitnessBundle_chernCovectorPure_pure hg p.val,?_⟩
  dsimp only
  intro κ q
  have hch : (∑ p : Fin (g+1), torusTotalDolbeaultLof L₀ p.val p.val
      ((torusDolbeaultDeRhamEquiv L₀ p.val p.val).symm
        ⟨torusDeRhamEquiv L₀ (p.val+p.val) (chernCovectorPure L₀ V₀ p.val),
          ppavWitnessBundle_chernCovectorPure_pure hg p.val⟩)) = traceTotalChern L₀ V₀ c := by
    unfold traceTotalChern
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    apply (torusDolbeaultDeRhamEquiv L₀ p.val p.val).injective
    apply Subtype.ext
    rw [LinearEquiv.apply_symm_apply,tracePower_chernCovectorPure]
  rw [hch,← d4HochschildComponent_apply]
  let F := (DirectSum.component ℂ (Fin (g-1)) (fun r => TorusDolbeaultCohomology L₀ r.val (r.val+2)) q).comp
      ((canonicalSemiregularity L₀ V₀ c).comp (canonicalAtiyahHKR L₀ V₀ c))
  let G := d4HochschildComponentGen L₀ V₀ c q
  change F κ = G κ
  have hs : ∀ β, F (d4ScalarGen L₀ β) = G (d4ScalarGen L₀ β) := by
    intro β
    exact (traceTotalChern_scalar_action L₀ V₀ c β q).symm
  have hm : ∀ β z, F (d4MixedGen L₀ β z) = G (d4MixedGen L₀ β z) := by
    intro β z
    exact (traceTotalChern_mixed_action L₀ V₀ c β z q).symm
  have hb' : ∀ v, F (d4BivectorGen L₀ v) = G (d4BivectorGen L₀ v) := by
    intro v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    nth_rw 1 [hv]
    change canonicalSemiregularity L₀ V₀ c
      (canonicalAtiyahHKR L₀ V₀ c (d4BivectorGen L₀ ![v 0,v 1])) q = _
    rw [hb,map_sub,map_sub,DFinsupp.sub_apply,DFinsupp.sub_apply]
    change F (d4MixedGen L₀ (d4ThetaInterior hg (v 0)) (v 1)) -
      F (d4MixedGen L₀ (d4ThetaInterior hg (v 1)) (v 0)) -
      F (d4ScalarGen L₀ (d4ThetaPair hg (v 0) (v 1))) = _
    rw [hm,hm,hs]
    rw [hv]
    exact (d4HochschildComponent_bivector_relation hg c (v 0) (v 1) q).symm
  rw [d4Generators_linear_ext L₀ F G hs hm hb']

/-- Once the true bundle-complex proof gives the upper evaluation-rank
bound, the theta relation, and a nonzero semiregularity kernel, our
independent harmonic lower bound proves injectivity on the entire image
and non-surjectivity of the Atiyah evaluation. -/
theorem d4Complete_of_comparisons
    (hb : ∀ u v : AbelianCover g,
      canonicalAtiyahHKR L₀ V₀ c (d4BivectorGen L₀ ![u,v]) =
        canonicalAtiyahHKR L₀ V₀ c (d4MixedGen L₀ (d4ThetaInterior hg u) v) -
        canonicalAtiyahHKR L₀ V₀ c (d4MixedGen L₀ (d4ThetaInterior hg v) u) -
        canonicalAtiyahHKR L₀ V₀ c (d4ScalarGen L₀ (d4ThetaPair hg u v)))
    (hupper : Module.finrank ℂ (LinearMap.range (canonicalAtiyahHKR L₀ V₀ c)) ≤
      6+6*(g-3)+Nat.choose (g-3) 2)
    (hnon : ¬ Function.Injective (canonicalSemiregularity L₀ V₀ c)) :
    ObeysBuchweitzFlenner L₀ V₀ (canonicalAtiyahHKR L₀ V₀ c) (canonicalSemiregularity L₀ V₀ c) ∧
    Function.Injective ((canonicalSemiregularity L₀ V₀ c).domRestrict
      (LinearMap.range (canonicalAtiyahHKR L₀ V₀ c))) ∧
    (g=3 → Module.finrank ℂ (LinearMap.range (canonicalAtiyahHKR L₀ V₀ c)) = 6) ∧
    ¬ Function.Surjective (canonicalAtiyahHKR L₀ V₀ c) ∧
    ¬ Function.Injective (canonicalSemiregularity L₀ V₀ c) := by
  let ev := canonicalAtiyahHKR L₀ V₀ c
  let σ := canonicalSemiregularity L₀ V₀ c
  let R := LinearMap.range ev
  let T := σ.domRestrict R
  letI : Module.Finite ℂ (torusPureCovectors (E := AbelianCover g) 0 1) :=
    Module.Finite.equiv (coordAntiCovectorEquiv (Pi.basisFun ℂ (Fin g)))
  letI : Module.Finite ℂ (TorusHochschildGen (AbelianCover g)) :=
    inferInstanceAs (Module.Finite ℂ (AbelianCover g × torusPureCovectors (E := AbelianCover g) 0 1))
  letI : Module.Finite ℂ (TorusHT2 L₀) :=
    Module.Finite.equiv (torusPolyvectorDegreeEquiv L₀ 2).symm
  have he : LinearMap.range T = LinearMap.range (σ.comp ev) := by
    ext x
    constructor
    · rintro ⟨⟨y,hy⟩,rfl⟩
      obtain ⟨u,hu⟩ := hy
      exact ⟨u,congrArg σ hu⟩
    · rintro ⟨u,rfl⟩
      exact ⟨⟨ev u,⟨u,rfl⟩⟩,rfl⟩
  have hlo : 6+6*(g-3)+Nat.choose (g-3) 2 ≤ Module.finrank ℂ (LinearMap.range T) := by
    rw [he]
    exact d4Composite_rank_lower hg c
  have hle := LinearMap.finrank_range_le T
  have hup : Module.finrank ℂ R ≤ 6+6*(g-3)+Nat.choose (g-3) 2 := hupper
  have hr : Module.finrank ℂ R = 6+6*(g-3)+Nat.choose (g-3) 2 := by omega
  have hker : Module.finrank ℂ (LinearMap.ker T) = 0 := by
    have h := LinearMap.finrank_range_add_finrank_ker T
    omega
  have hInj : Function.Injective T :=
    LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 hker)
  refine ⟨d4BF_of_bivector_relation hg c hb,hInj,?_,?_,hnon⟩
  · intro hg3
    rw [hr,hg3]
    norm_num
  · intro hsurj
    apply hnon
    intro a b hab
    obtain ⟨u,rfl⟩ := hsurj a
    obtain ⟨v,rfl⟩ := hsurj b
    have heq : (⟨ev u,⟨u,rfl⟩⟩ : R) = (⟨ev v,⟨v,rfl⟩⟩ : R) := hInj hab
    exact congrArg Subtype.val heq


end D4BuchweitzFlenner

end CovectorExteriorCalculus


section D4CentralDimensions

local notation "C₀" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local instance : DiscreteTopology C₀ := (ppavPeriodData 3).fiberDiscrete 0
local instance : IsZLattice ℝ C₀ := (ppavPeriodData 3).fiberLattice 0

private local instance d4CentralDolbeaultFinite (p q : ℕ) :
    Module.Finite ℂ (TorusDolbeaultCohomology C₀ p q) :=
  Module.Finite.of_injective (torusTotalDolbeaultLof C₀ p q) (by
    intro a b h
    exact DirectSum.of_injective (p,q)
      (by simpa only [torusTotalDolbeaultLof,DirectSum.lof_eq_of] using h))

/-- If all holomorphic contractions of a pure (1,3) covector vanish,
then every slot is antiholomorphic, incompatible with its Hodge weight
unless the covector is zero. -/
private theorem d4CentralInterior_detect
    (a : torusPureCovectors (E := AbelianCover 3) 1 3)
    (h : ∀ i : Fin 3, holomorphicInterior ((Pi.basisFun ℂ (Fin 3)) i) a.val = 0) : a = 0 := by
  let F : AbelianCover 3 →ₗ[ℂ] Alt 3 (AbelianCover 3) :=
    { toFun := fun z => holomorphicInterior z a.val
      map_add' := fun x y => holomorphicInterior_add_vec x y a.val
      map_smul' := fun c x => holomorphicInterior_smul_vec c x a.val }
  have hF : F = 0 := (Pi.basisFun ℂ (Fin 3)).ext h
  have hz (z : AbelianCover 3) : holomorphicInterior z a.val = 0 :=
    LinearMap.congr_fun hF z
  have hcons (z : AbelianCover 3) (v : Fin 3 → AbelianCover 3) :
      a.val (Matrix.vecCons (Complex.I • z) v) =
        -Complex.I * a.val (Matrix.vecCons z v) := by
    have hh := congrArg (fun b : Alt 3 (AbelianCover 3) => b v) (hz z)
    simp only [holomorphicInterior_eq, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
      smul_eq_mul] at hh
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))
    change a.val (Matrix.vecCons z v) =
      Complex.I * a.val (Matrix.vecCons (Complex.I • z) v) at he
    calc
      _ = -Complex.I * (Complex.I * a.val (Matrix.vecCons (Complex.I • z) v)) := by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = _ := by rw [← he]
  have hslot (v : Fin 4 → AbelianCover 3) (i : Fin 4) :
      a.val (Function.update v i (Complex.I • v i)) = -Complex.I * a.val v := by
    rw [← Fin.insertNth_removeNth i (Complex.I • v i) v,
      a.val.map_insertNth, hcons, ← smul_eq_mul,
      smul_comm ((-1:ℤ)^(i:ℕ)) (-Complex.I), ← a.val.map_insertNth,
      Fin.insertNth_self_removeNth]
    rfl
  have hk := (mem_torusPureCovectors_iff 1 3 _).mp a.property
  apply Subtype.ext
  ext v
  have hv := congrArg (fun b : Alt 4 (AbelianCover 3) => b v) hk
  change K a.val v = (weight 4 1 • a.val) v at hv
  rw [K_apply] at hv
  simp only [TorusHodge.Slots.J_apply] at hv
  have hsum : (∑ i : Fin 4, a.val (Function.update v i (Complex.I • v i))) =
      (4:ℂ) * (-Complex.I * a.val v) := by
    calc
      _ = ∑ _ : Fin 4, -Complex.I * a.val v :=
        Finset.sum_congr rfl (fun i _ => hslot v i)
      _ = _ := by simp [nsmul_eq_mul]
  rw [hsum] at hv
  simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul,weight] at hv
  norm_num at hv
  have hm : (-2 * Complex.I) * a.val v = 0 := by
    linear_combination -hv
  exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)

/-- The constant-form comparison identifies the actual (0,q) groups
of the central three-dimensional torus with the q-th anti exterior power. -/
theorem d4CentralAnti_finrank (q : ℕ) :
    Module.finrank ℂ (TorusDolbeaultCohomology C₀ 0 q) = Nat.choose 3 q := by
  have hd : Module.finrank ℂ (torusPureCovectors (E := AbelianCover 3) 0 1) = 3 := by
    rw [← (coordAntiCovectorEquiv (Pi.basisFun ℂ (Fin 3))).finrank_eq]
    simp [Module.finrank_pi]
  letI : Module.Finite ℂ (torusPureCovectors (E := AbelianCover 3) 0 1) :=
    Module.Finite.equiv (coordAntiCovectorEquiv (Pi.basisFun ℂ (Fin 3)))
  rw [← (antiPowerToDolbeaultEquiv C₀ q).finrank_eq, exteriorPower.finrank_eq, hd]

private def d4CentralInteriorMap :
    torusPureCovectors (E := AbelianCover 3) 1 3 →ₗ[ℂ]
      (Fin 3 → torusPureCovectors (E := AbelianCover 3) 0 3) where
  toFun a i := ⟨holomorphicInterior ((Pi.basisFun ℂ (Fin 3)) i) a.val,
    (mem_torusPureCovectors_iff 0 3 _).2
      (holomorphicInterior_weight a.val 0
        ((mem_torusPureCovectors_iff 1 3 _).1 a.property) _)⟩
  map_add' a b := by
    funext i
    apply Subtype.ext
    exact holomorphicInterior_add_form _ a.val b.val
  map_smul' c a := by
    funext i
    apply Subtype.ext
    exact holomorphicInterior_smul_form _ c a.val

/-- The actual (1,3) group injects by holomorphic contraction into three
copies of the actual (0,3) group, each of dimension one. -/
theorem d4CentralMixed_finrank :
    Module.finrank ℂ (TorusDolbeaultCohomology C₀ 1 3) ≤ 3 := by
  have hdim : Module.finrank ℂ (torusPureCovectors (E := AbelianCover 3) 0 3) = 1 := by
    rw [(torusDolbeaultEquiv C₀ 0 3).finrank_eq,d4CentralAnti_finrank]
    norm_num
  letI : Module.Finite ℂ (torusPureCovectors (E := AbelianCover 3) 0 3) :=
    Module.Finite.equiv (torusDolbeaultEquiv C₀ 0 3).symm
  have hi : Function.Injective d4CentralInteriorMap :=
    (LinearMap.ker_eq_bot.1 (by
      apply (Submodule.eq_bot_iff _).mpr
      intro a ha
      have hzero : d4CentralInteriorMap a = 0 := LinearMap.mem_ker.mp ha
      exact d4CentralInterior_detect a (fun i => congrArg Subtype.val (congrFun hzero i))))
  rw [← (torusDolbeaultEquiv C₀ 1 3).finrank_eq]
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simpa [Module.finrank_pi_fintype, hdim] using h

/-- The target of the genuine central bundle's semiregularity map has
dimension at most six; no estimate on its Ext source is assumed. -/
theorem d4CentralSigma_finrank :
    Module.finrank ℂ (⨁ q : Fin (3-1), TorusDolbeaultCohomology C₀ q.val (q.val+2)) ≤ 6 := by
  rw [Module.finrank_directSum, Fin.sum_univ_two]
  change Module.finrank ℂ (TorusDolbeaultCohomology C₀ 0 2) +
    Module.finrank ℂ (TorusDolbeaultCohomology C₀ 1 3) ≤ 6
  rw [d4CentralAnti_finrank]
  have h := d4CentralMixed_finrank
  norm_num at *
  omega

end D4CentralDimensions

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
