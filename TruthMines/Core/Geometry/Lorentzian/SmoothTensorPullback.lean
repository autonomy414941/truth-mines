module

public import TruthMines.Core.Geometry.Lorentzian.SmoothTensorPairing
public import TruthMines.Core.Geometry.Lorentzian.ConnectionRegularity
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Pullback of a smooth bilinear tensor by a genuine smooth map

The coefficient formula uses the native tangent derivative. It is meaningful
even for a map which is not a local diffeomorphism: its pullback may then be
degenerate. This local result asserts smoothness, not nondegeneracy.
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

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Smoothness of the model operator from all its smooth scalar or vector
evaluations. The base may itself be a nontrivial manifold. -/
private theorem smooth_operator_of_evaluations
    {F D : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {L : M → F →L[ℝ] D} {p : M}
    (h : ∀ v : F, ContMDiffAt I₀ 𝓘(ℝ,D) ∞ (fun q => L q v) p) :
    ContMDiffAt I₀ 𝓘(ℝ,F →L[ℝ] D) ∞ L p := by
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have pc : p ∈ c.source := mem_chart_source E p
  have d : ContDiffAt ℝ ∞ (L ∘ (c.symm : E → M)) (c p) := by
    rw [←contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro v
    have a : ContMDiffAt I₀ 𝓘(ℝ,D) ∞ (fun q => L q v) (c.symm (c p)) :=
      (c.left_inv pc).symm ▸ h v
    exact ((a.comp (c p) (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source pc))).contDiffAt).contDiffWithinAt
  have comp := d.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas hc pc)
  apply comp.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds pc] with q hq
  exact (congrArg L (c.left_inv hq)).symm

/-- Smooth pairings in the genuinely varying preferred coordinate frame
are enough for smoothness as a section of the iterated Hom bundle. -/
theorem bilinear_smooth_of_frame {K : (q : M) → TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ}
    (p : M) (h : ∀ v w : E, ContMDiffAt I₀ 𝓘(ℝ,ℝ) ∞
      (fun q => K q (field (chartAt E p) v q) (field (chartAt E p) w q)) p) :
    ContMDiffAt I₀ ((I₀).prod 𝓘(ℝ,E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q (K q)) p := by
  let c := chartAt E p
  let t := trivializationAt E (TangentSpace I₀ : M → Type _) p
  let dual := trivializationAt (E →L[ℝ] ℝ) (fun q : M => TangentSpace I₀ q →L[ℝ] ℝ) p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have pc : p ∈ c.source := mem_chart_source E p
  rw [contMDiffAt_section]
  apply smooth_operator_of_evaluations
  intro v
  apply smooth_operator_of_evaluations
  intro w
  apply (h v w).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds pc] with q qc
  have qt : q ∈ t.baseSet := qc
  have qd : q ∈ dual.baseSet := by
    change q ∈ t.baseSet ∩ Set.univ
    exact ⟨qt,mem_univ _⟩
  have frm (a : E) : t.symmL ℝ q a = field c a q := by
    apply (AtlasConnection.mvfderiv_chart_isInvertible c hc qc).injective
    rw [show mvfderiv I₀ c q (field c a q) = a from push_field c hc a qc]
    rw [AtlasConnection.mvfderiv_chart_trivialization p q qc]
    exact t.continuousLinearMapAt_symmL qt a
  rw [hom_trivializationAt_apply]
  change dual.continuousLinearMapAt ℝ q (K q (t.symmL ℝ q v)) w = _
  rw [dual.continuousLinearMapAt_apply_of_mem ℝ qd]
  rw [hom_trivializationAt_apply]
  simp [ContinuousLinearMap.inCoordinates,frm,t,c]

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "J₀" => 𝓘(ℝ,F)

/-- The genuine tensor pullback evaluated using Mathlib's tangent derivative. -/
def pullbackBilinear
    (K : (q : N) → TangentSpace J₀ q →L[ℝ] TangentSpace J₀ q →L[ℝ] ℝ)
    (f : M → N) (q : M) : TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ :=
  let A : F →L[ℝ] F →L[ℝ] ℝ := K (f q)
  let L : E →L[ℝ] F := mfderiv I₀ J₀ f q
  A.bilinearComp L L

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] [IsManifold J₀ ∞ N] in
/-- The chain rule for tensor pullbacks uses the native tangent maps, without
a global trivialization or a chosen algebraic inverse. -/
theorem pullbackBilinear_comp {D T : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace T] [ChartedSpace D T]
    (K : (x : T) → TangentSpace 𝓘(ℝ,D) x →L[ℝ] TangentSpace 𝓘(ℝ,D) x →L[ℝ] ℝ)
    {g : N → T} {f : M → N} {p : M} (dg : MDifferentiableAt J₀ 𝓘(ℝ,D) g (f p))
    (df : MDifferentiableAt I₀ J₀ f p) :
    pullbackBilinear (E := E) (F := F) (pullbackBilinear (E := F) (F := D) K g) f p =
      pullbackBilinear (E := E) (F := D) K (g ∘ f) p := by
  ext v w
  change K (g (f p)) (mfderiv J₀ 𝓘(ℝ,D) g (f p) (mfderiv I₀ J₀ f p v))
      (mfderiv J₀ 𝓘(ℝ,D) g (f p) (mfderiv I₀ J₀ f p w)) =
    K (g (f p)) (mfderiv I₀ 𝓘(ℝ,D) (g ∘ f) p v) (mfderiv I₀ 𝓘(ℝ,D) (g ∘ f) p w)
  rw [mfderiv_comp p dg df]
  rfl

theorem pullbackBilinear_smoothAt
    (K : (q : N) → TangentSpace J₀ q →L[ℝ] TangentSpace J₀ q →L[ℝ] ℝ)
    (f : M → N) (p : M)
    (sK : ContMDiffAt J₀ ((J₀).prod 𝓘(ℝ,F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun q : N => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x : N => TangentSpace J₀ x →L[ℝ] TangentSpace J₀ x →L[ℝ] ℝ) q (K q)) (f p))
    (sf : ContMDiffAt I₀ J₀ ∞ f p) :
    ContMDiffAt I₀ ((I₀).prod 𝓘(ℝ,E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x →L[ℝ] ℝ) q (pullbackBilinear K f q)) p := by
  apply bilinear_smooth_of_frame
  intro v w
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have pc : p ∈ c.source := mem_chart_source E p
  have tang (a : E) :
      ContMDiffAt I₀ (J₀).tangent ∞ (fun q =>
        TotalSpace.mk' F (f q) (mfderiv I₀ J₀ f q (field c a q))) p :=
    (sf.contMDiffAt_tangentMap (m := ∞) (X := (⟨p,field c a p⟩ : TangentBundle I₀ M)) (by simp)).comp p (field_smooth c hc a pc)
  have s : ContMDiffAt I₀ ((J₀).prod 𝓘(ℝ,ℝ)) ∞ (fun q =>
      TotalSpace.mk' ℝ (E := Bundle.Trivial N ℝ) (f q)
        (K (f q) (mfderiv I₀ J₀ f q (field c v q)) (mfderiv I₀ J₀ f q (field c w q)))) p :=
    (sK.comp p sf).clm_bundle_apply₂ (tang v) (tang w)
  exact (contMDiffAt_totalSpace.mp s).2

end TruthMines.Core.Geometry.Lorentzian.AtlasChart
