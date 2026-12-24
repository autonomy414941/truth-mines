module

public import TruthMines.Core.Geometry.Hodge.ChernWeil.WedgeLeibniz

/-!
# Chart formula for pulling back differential forms

Use the tangent map at every point. No injectivity or submersion
hypothesis on the map is needed.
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


/-- Pullback of alternating tensor fields. -/
def along (f : M → N) {k : ℕ} (a : FormField F N k) : FormField E M k :=
  fun x => (a (f x)).compContinuousLinearMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)

def coord (f : M → N) (x : M) (z : N) : E → F :=
  (chartAt F z : N → F) ∘ f ∘ ((chartAt E x).symm : E → M)

theorem coord_smooth (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    {x : M} {y : E} {z : N} (hy : y ∈ (chartAt E x).target)
    (hz : f ((chartAt E x).symm y) ∈ (chartAt F z).source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (coord (E := E) (F := F) f x z) y := by
  have hi : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ((chartAt E x).symm : E → M) y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hy
  have hc : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (chartAt F z)
      (f ((chartAt E x).symm y)) :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas z) hz
  exact hc.comp y ((hf _).comp y hi)

theorem along_chart (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    {k : ℕ} (a : FormField F N k) {x : M} {y : E} {z : N}
    (hy : y ∈ (chartAt E x).target) (hz : f ((chartAt E x).symm y) ∈ (chartAt F z).source) :
    chartForm (along f a) x y =
      (chartForm a z (coord (E := E) (F := F) f x z y)).compContinuousLinearMap (fderiv ℝ (coord (E := E) (F := F) f x z) y) := by
  let g := coord (E := E) (F := F) f x z
  let p : E → M := (chartAt E x).symm
  let q : F → N := (chartAt F z).symm
  have hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g y := coord_smooth hf hy hz
  have hp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hy
  have hq : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ q (g y) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas z) ((chartAt F z).map_source hz)
  have hu : ∀ᶠ w in 𝓝 y, f (p w) ∈ (chartAt F z).source :=
    (hf.continuous.continuousAt.comp hp.continuousAt) ((chartAt F z).open_source.mem_nhds hz)
  have he : q ∘ g =ᶠ[𝓝 y] f ∘ p := by
    filter_upwards [hu] with w hw
    exact (chartAt F z).left_inv hw
  have hv : q (g y) = f (p y) := he.eq_of_nhds
  have hd := he.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F))
  rw [mfderiv_comp y (hq.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, mfderiv_comp y ((hf _).mdifferentiableAt (by simp))
      (hp.mdifferentiableAt (by simp))] at hd
  refine ContinuousAlternatingMap.ext (fun v => ?_)
  change a (f (p y)) (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (p y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) p y (v i))) =
    a (q (g y)) (fun i => mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) q (g y) (fderiv ℝ g y (v i)))
  rw [hv]
  congr 1
  funext i
  exact (DFunLike.congr_fun hd (v i)).symm

theorem along_chart_eventually (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    {k : ℕ} (a : FormField F N k) (x : M) {y : E} (hy : y ∈ (chartAt E x).target) :
    let z := f ((chartAt E x).symm y)
    let g := coord (E := E) (F := F) f x z
    chartForm (along f a) x =ᶠ[𝓝 y] fun u =>
      (chartForm a z (g u)).compContinuousLinearMap (fderiv ℝ g u) := by
  let z := f ((chartAt E x).symm y)
  have hp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ((chartAt E x).symm : E → M) y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hy
  have hu : ∀ᶠ w in 𝓝 y, f ((chartAt E x).symm w) ∈ (chartAt F z).source :=
    (hf.continuous.continuousAt.comp hp.continuousAt)
      ((chartAt F z).open_source.mem_nhds (mem_chart_source F z))
  filter_upwards [(chartAt E x).open_target.mem_nhds hy, hu] with u hy' hz'
  exact along_chart hf a hy' hz'

end

end TruthMines.ElevenTwist
