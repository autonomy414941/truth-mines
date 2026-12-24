module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Chart

/-!
# Smooth pullback on actual tangent spaces

The calculation uses the multilinear dependence of precomposition
on its slots. The local exterior derivative commutes with this operation.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.Core.Geometry.Hodge
open Filter IsManifold
open scoped ContDiff Manifold Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {f : M → N}


private theorem smooth_precomp [FiniteDimensional ℝ E] {k : ℕ} {y : E}
    {a : E → F [⋀^Fin k]→L[ℝ] ℂ} {b : E → E →L[ℝ] F}
    (ha : ContDiffAt ℝ ∞ a y) (hb : ContDiffAt ℝ ∞ b y) :
    ContDiffAt ℝ ∞ (fun u => (a u).compContinuousLinearMap (b u)) y := by
  let V := ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℂ
  let L : V →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin k => E) ℂ :=
    { toFun := fun a => a.toMultilinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective L (by
    intro f g e
    exact ContinuousMultilinearMap.ext (fun v => DFunLike.congr_fun e v))
  let i : (E [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] V :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  obtain ⟨p,hp⟩ := i.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ContinuousAlternatingMap.toContinuousMultilinearMap_injective)
  let j : (F [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℂ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  let D := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : Fin k => E) (fun _ => F) ℂ
  have h : ContDiffAt ℝ ∞ (fun u => fun _ : Fin k => b u) y :=
    contDiffAt_pi.mpr (fun _ => hb)
  have H := (D.contDiff.contDiffAt.comp y h).clm_apply (j.contDiff.contDiffAt.comp y ha)
  apply ((LinearMap.toContinuousLinearMap p).contDiff.contDiffAt.comp y H).congr_of_eventuallyEq
  exact Eventually.of_forall (fun u =>
    (LinearMap.congr_fun hp ((a u).compContinuousLinearMap (b u))).symm)

variable [FiniteDimensional ℝ E]

/-- Real-linear pullback of smooth forms. -/
def pull (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (k : ℕ) :
    SmoothForm F N k →ₗ[ℝ] SmoothForm E M k where
  toFun a := ⟨along f a.field, fun x y hy => by
    let z := f ((chartAt E x).symm y)
    let g := coord (E := E) (F := F) f x z
    have hg : ContDiffAt ℝ ∞ g y :=
      contMDiffAt_iff_contDiffAt.mp (coord_smooth hf hy (mem_chart_source F z))
    have hz : g y ∈ (chartAt F z).target := (chartAt F z).map_source (mem_chart_source F z)
    have hv := smooth_precomp ((a.contDiffAt_chartForm z hz).comp y hg)
      (hg.fderiv_right (by simp))
    exact (hv.congr_of_eventuallyEq (along_chart_eventually hf a.field x hy)).contDiffWithinAt⟩
  map_add' a b := SmoothForm.ext (funext fun _ => ContinuousAlternatingMap.ext (fun _ => rfl))
  map_smul' c a := SmoothForm.ext (funext fun _ => ContinuousAlternatingMap.ext (fun _ => rfl))

theorem pull_d (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) {k : ℕ} (a : SmoothForm F N k) :
    pull hf (k+1) a.exteriorDerivative = (pull hf k a).exteriorDerivative := by
  apply SmoothForm.ext
  funext x
  let y := chartAt E x x
  have hy : y ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  let z := f ((chartAt E x).symm y)
  let g := coord (E := E) (F := F) f x z
  have hg : ContDiffAt ℝ ∞ g y :=
    contMDiffAt_iff_contDiffAt.mp (coord_smooth hf hy (mem_chart_source F z))
  have hz : g y ∈ (chartAt F z).target := (chartAt F z).map_source (mem_chart_source F z)
  have hlocal := (a.contDiffAt_chartForm z hz).differentiableAt (by simp)
  have hc : chartForm (along f a.exteriorDerivative.field) x y =
      extDeriv (chartForm (along f a.field) x) y := by
    rw [(along_chart_eventually hf a.field x hy).extDeriv_eq,
      extDeriv_pullback hlocal hg (by simp), along_chart hf a.exteriorDerivative.field hy
        (mem_chart_source F z)]
    exact congrArg (fun b => b.compContinuousLinearMap (fderiv ℝ g y))
      (chartForm_exteriorDerivativeField a z hz)
  exact (pull_chartForm_center (along f a.exteriorDerivative.field) x).symm.trans
    (congrArg (fun b => b.compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x : M → E) x)) hc)

theorem pull_wedge [FiniteDimensional ℝ F] (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    {k l : ℕ} (a : SmoothForm F N k) (b : SmoothForm F N l) :
    pull hf (k+l) (a.wedge b) = (pull hf k a).wedge (pull hf l b) := by
  apply SmoothForm.ext
  funext x
  exact TorusHodgeRiemann.wedgeCovector_compContinuousLinearMap (a.field (f x)) (b.field (f x))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)

end

end TruthMines.ElevenTwist
