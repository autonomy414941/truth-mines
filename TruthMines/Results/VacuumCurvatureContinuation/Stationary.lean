module

public import TruthMines.Results.VacuumCurvatureContinuation.Driven
import Mathlib.Analysis.ODE.ExistUnique

/-! # The zero shot stays fixed even for a cutoff family -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Radial

variable {g : Tensor} {E : Tetrad} {f : Family g E} {u : V}

theorem Family.stationary (hf : (initial u,shot u) ∈ f.D) (hu : shot u = 0)
    (s : ℝ) : f.Z (s,u) = initial u := by
  let S := {t : ℝ | f.Z (t,u) = initial u}
  have ht : Continuous (fun t : ℝ => f.Z (t,u)) :=
    f.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hc : IsClosed S := isClosed_eq ht continuous_const
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht'
    have he : f.Z (t,u) = initial u := ht'
    have hs : ∀ᶠ a in 𝓝 t, (f.Z (a,u),shot u) ∈ f.D :=
      (f.opens.preimage (ht.prodMk continuous_const)).mem_nhds
        (show (f.Z (t,u),shot u) ∈ f.D from he.symm ▸ hf)
    have hd : ∀ᶠ a in 𝓝 t, HasDerivAt (fun b => f.Z (b,u)) 0 a ∧ f.Z (a,u) ∈ (univ : Set State) := by
      filter_upwards [hs] with a ha
      refine ⟨?_,mem_univ _⟩
      have hz := f.rate a u ha
      rw [hu] at hz
      simpa only [spray,run,map_zero,ContinuousLinearMap.zero_comp,neg_zero,Prod.mk_zero_zero]
        using hz
    exact ODE_solution_unique_of_eventually (f := fun b => f.Z (b,u))
      (g := fun _ => initial u) (s := fun _ => univ) (v := fun _ _ => 0)
      (Eventually.of_forall fun _ => (LipschitzWith.const (0:State)).lipschitzOnWith)
      hd (Eventually.of_forall fun a => ⟨hasDerivAt_const a _,mem_univ _⟩) he
  have eq := IsClopen.eq_univ (show IsClopen S from ⟨hc,ho⟩) ⟨0,f.start u⟩
  exact (show s ∈ S by rw [eq]; trivial)

theorem launch_last (g : Tensor) (E : Tetrad) (b : ℝ) (v : Space) :
    launch g E b v b = center b := by simp [launch,remaining]

theorem shot_center (t : ℝ) : shot (center t) = 0 := by simp [shot_eq,center_eq]

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
