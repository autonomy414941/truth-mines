module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SeparatedDerivative
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Order.ProjIcc

/-!
# Smooth parameter dependence of continuous paths
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Parametric


open scoped BoundedContinuousFunction


variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def evaluate (t : unitInterval) : (↥unitInterval →ᵇ F) →L[ℝ] F := BoundedContinuousFunction.evalCLM ℝ t

def assembleAt (A : (↥unitInterval →ᵇ (E →L[ℝ] F))) : E →L[ℝ] (↥unitInterval →ᵇ F) :=
  LinearMap.mkContinuous
    { toFun := fun x => BoundedContinuousFunction.mkOfCompact ⟨fun t => A t x, A.continuous.clm_apply continuous_const⟩
      map_add' := by intro x y; ext; simp
      map_smul' := by intro c x; ext; simp }
    ‖A‖ fun x =>
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t =>
        (A t).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm t) (norm_nonneg x))

def assemble : (↥unitInterval →ᵇ (E →L[ℝ] F)) →L[ℝ] E →L[ℝ] (↥unitInterval →ᵇ F) :=
  LinearMap.mkContinuous
    { toFun := fun A : (↥unitInterval →ᵇ (E →L[ℝ] F)) => assembleAt A
      map_add' := by intro A B; ext; rfl
      map_smul' := by intro c A; ext; rfl }
    1 fun A => by
      rw [one_mul]
      refine (assembleAt A).opNorm_le_bound (norm_nonneg A) ?_
      intro x
      apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
      intro t
      exact (A t).le_opNorm x |>.trans
        (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm t) (norm_nonneg x))

def compactPaths {f : E × ℝ → F} (hf : Continuous f) : C(E, C(↥unitInterval,F)) :=
  (⟨fun p : E × ↥unitInterval => f (p.1,p.2), hf.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩ :
    C(E × ↥unitInterval,F)).curry

def paths {f : E × ℝ → F} (hf : Continuous f) : E → (↥unitInterval →ᵇ F) :=
  fun x => BoundedContinuousFunction.mkOfCompact (compactPaths hf x)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma paths_continuous {f : E × ℝ → F} (hf : Continuous f) : Continuous (paths hf) :=
  (ContinuousMap.isUniformInducing_equivBoundedOfCompact ↥unitInterval F).uniformContinuous.continuous.comp
    (compactPaths hf).continuous

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[simp] lemma paths_apply {f : E × ℝ → F} (hf : Continuous f) (x : E) (t : unitInterval) :
    paths hf x t = f (x,t) := rfl

def first (f : E × ℝ → F) (q : E × ℝ) :=
  (fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ E ℝ)

lemma first_smooth {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (first f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_comp
    (contDiff_const (c := ContinuousLinearMap.inl ℝ E ℝ))

lemma first_spec {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : E) :
    HasFDerivAt (fun y => f (y,t)) (first f (x,t)) x := by
  have hp : HasFDerivAt (fun y : E => (y,t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
  exact ((hf.differentiable (by simp) (x,t)).hasFDerivAt).comp x hp

variable [CompleteSpace F]

lemma paths_strict {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) (x : E) :
    HasStrictFDerivAt (paths hf.continuous)
      (assemble (paths (first_smooth hf).continuous x)) x := by
  refine strict_of_eval (f := paths hf.continuous)
    (L := fun y => assemble (paths (first_smooth hf).continuous y))
    (fun t => evaluate (F := F) t) (fun h => BoundedContinuousFunction.ext h)
    (assemble.continuous.comp (paths_continuous _)) ?_ x
  intro y t
  exact first_spec hf t y

theorem paths_smooth {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (paths hf.continuous) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (paths_continuous _)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun x => assemble (paths (first_smooth hf).continuous x), ?_,
      fun x => (paths_strict hf x).hasFDerivAt⟩
    exact (assemble (E := E) (F := F)).contDiff.comp (ih (first_smooth hf))

end TruthMines.SubextremalKerrHorizonGluing.Parametric
