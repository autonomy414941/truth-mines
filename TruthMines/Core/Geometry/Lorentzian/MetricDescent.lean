module

public import TruthMines.Core.Geometry.Lorentzian.SmoothTensorPullback
public import TruthMines.Core.Geometry.Lorentzian.LocalIsometry
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# A Lorentzian metric locally pulled back from genuine Lorentzian metrics

Lorentzian index is not preserved by convex averages. Instead a tensor
whose germs are actual pullbacks under local diffeomorphisms is a smooth,
nondegenerate metric of the same index. The target manifolds, charts and
metrics need not be fixed globally.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.AtlasChart
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

section
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "J₀" => 𝓘(ℝ,F)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] [IsManifold J₀ ∞ N] in
theorem localDiffeomorph_of_smooth_inverse (e : OpenPartialHomeomorph M N)
    (sf : ContMDiffOn I₀ J₀ ∞ (e : M → N) e.source)
    (si : ContMDiffOn J₀ I₀ ∞ (e.symm : N → M) e.target) {p : M} (pe : p ∈ e.source) :
    IsLocalDiffeomorphAt I₀ J₀ ∞ (e : M → N) p := by
  let φ : PartialDiffeomorph I₀ J₀ M N ∞ := ⟨e.toPartialEquiv,e.open_source,e.open_target,sf,si⟩
  exact φ.isLocalDiffeomorphAt I₀ J₀ ∞ pe

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- A germ equality yields an actual native isometry after reducing the
source. Both functions themselves stay unchanged on the entire ambient
types, so their tangent maps do not require an artificial extension. -/
theorem restrict_isometry_of_pullback_germ (G : LorentzianMetric I₀ M) (H : LorentzianMetric J₀ N)
    (e : OpenPartialHomeomorph M N) {p : M} (pe : p ∈ e.source)
    (sf : ContMDiffOn I₀ J₀ ∞ (e : M → N) e.source)
    (si : ContMDiffOn J₀ I₀ ∞ (e.symm : N → M) e.target)
    (germ : ∀ᶠ q in 𝓝 p, G.form q = pullbackBilinear H.form (e : M → N) q) :
    ∃ (W : Set M) (oW : IsOpen W), p ∈ (e.restrOpen W oW).source ∧ G.IsLocalIsometry H (e.restrOpen W oW) := by
  obtain ⟨W,eq,oW,pW⟩ := mem_nhds_iff.mp germ
  refine ⟨W,oW,⟨pe,pW⟩,sf.mono inter_subset_left,si.mono inter_subset_left,?_⟩
  intro q hq v w
  exact (congrArg (fun B : TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ => B v w) (eq hq.2)).symm
end

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "J₀" => 𝓘(ℝ,F)

/-- There is no assumption of smoothness, nondegeneracy or signature for
the proposed tensor. Each of them follows from the actual local pullbacks. -/
theorem metric_of_germ_pullbacks (N : ι → Type*) [∀ i, TopologicalSpace (N i)]
    [∀ i, ChartedSpace F (N i)] [∀ i, IsManifold J₀ ∞ (N i)]
    (H : ∀ i, LorentzianMetric J₀ (N i))
    (K : (q : M) → TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ)
    (cover : ∀ p : M, ∃ (i : ι) (f : M → N i), IsLocalDiffeomorphAt I₀ J₀ ∞ f p ∧
      ∀ᶠ q in 𝓝 p, K q = pullbackBilinear (H i).form f q) :
    ∃ G : LorentzianMetric I₀ M, ∀ p, G.form p = K p := by
  classical
  choose idx f dif germ using cover
  let L (p : M) := (dif p).mfderivToContinuousLinearEquiv (by simp)
  have pair (p : M) (v w : TangentSpace I₀ p) :
      K p v w = (H (idx p)).form (f p p) (L p v) (L p w) :=
    congrArg (fun B : TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ => B v w) (germ p).self_of_nhds
  refine ⟨{form := K, smooth_form := ?_, symmetric := ?_, nondegenerate := ?_, index_one := ?_},fun _ => rfl⟩
  · intro p
    apply (pullbackBilinear_smoothAt (H (idx p)).form (f p) p ((H (idx p)).smooth_form (f p p))
      (dif p).contMDiffAt).congr_of_eventuallyEq
    filter_upwards [germ p] with q eq
    exact congrArg (fun A : TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ =>
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) (E := fun x : M => TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x →L[ℝ] ℝ) q A) eq
  · intro p v w
    rw [pair,pair]
    exact (H (idx p)).symmetric _ _ _
  · intro p v w eq
    apply (L p).injective
    apply (H (idx p)).toPseudoRiemannianMetric.eq_of_form_eq
    intro z
    obtain ⟨t,rfl⟩ := (L p).surjective z
    rw [←pair,←pair]
    exact congrArg (fun A : TangentSpace I₀ p →L[ℝ] ℝ => A t) eq
  · intro p
    obtain ⟨t,unit,pos⟩ := (H (idx p)).index_one (f p p)
    refine ⟨(L p).symm t,?_,?_⟩
    · rwa [pair,(L p).apply_symm_apply]
    · intro v htv ne
      rw [pair,(L p).apply_symm_apply] at htv
      rw [pair]
      exact pos _ htv (fun z => ne ((L p).injective (z.trans (map_zero _).symm)))

end TruthMines.Core.Geometry.Lorentzian.AtlasChart
