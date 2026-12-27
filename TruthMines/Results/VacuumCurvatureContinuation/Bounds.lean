module

public import TruthMines.Results.VacuumCurvatureContinuation.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform frame bounds from the tilt and ADM hypotheses -/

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
namespace Frame

variable {R Λ : ℝ} {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
    {Φ : V → M} {E : Tetrad}

def chartData (hR : 0 < R) (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (h : Transport (dev.pullbackMetric Φ) E R Λ) :
    Data (dev.pullbackMetric Φ) E R Λ := by
  let g := dev.pullbackMetric Φ
  let b := fun p => -dotProduct (E p 0) ((g p).mulVec (admObserverVec4 g p))
  have hb (p : V) (hp : p ∈ cone R) : b p ∈ Icc 1 Λ := h.boost p hp
  have hl : 0 < Λ := by linarith
  have he (p : V) (hp : p ∈ cone R) : 0 < b p := zero_lt_one.trans_le (hb p hp).1
  have hs (p : V) (hp : p ∈ cone R) : b p ^ 2 ≤ Λ ^ 2 :=
    pow_le_pow_left₀ (he p hp).le (hb p hp).2 _
  refine ⟨hR,hΛ,h,_,(windowAdmOpen4_props dev W).2.1,window_region dev W,?_,?_,?_⟩
  · intro p hp x
    have hu := (orthonormal_frame_coord_bounds dev hΛ W hp (ortho h hp) (he p hp)).2.2.1 x
    refine hu.1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    calc
      _ ≤ 12*Λ^3*Λ^2 := mul_le_mul_of_nonneg_left (hs p hp) (by positivity)
      _ = _ := by ring
  · intro p hp x
    have hu := (orthonormal_frame_coord_bounds dev hΛ W hp (ortho h hp) (he p hp)).2.2.1 x
    have hn : 0 ≤ dotProduct x ((metric g E p).mulVec x) := by
      rw [metric,(lorentzOrthonormalFrame_props (window_region dev W).vacuum.lorentzian
        (adm_pt W hp) (ortho h hp)).2.2.2.2.2.1 x]
      exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine hu.2.trans (mul_le_mul_of_nonneg_right ?_ hn)
    calc
      _ ≤ 16*Λ^4*Λ^2 := mul_le_mul_of_nonneg_left (hs p hp) (by positivity)
      _ = _ := by ring
  · intro p hp a i
    refine ((orthonormal_frame_coord_bounds dev hΛ W hp (ortho h hp) (he p hp)).2.2.2 a i).trans ?_
    exact (mul_le_mul_of_nonneg_left (hb p hp).2 (by positivity : 0 ≤ 4*Λ^2)).trans_eq (by ring)

end Frame

end TruthMines.Results.VacuumCurvatureContinuation
