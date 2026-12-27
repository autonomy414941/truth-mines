module

public import TruthMines.Results.VacuumCurvatureContinuation.SliceFlux
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Integrated cost of the commuted curvature terms -/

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
namespace Energy

variable {g : Tensor} {E : Tetrad} {u : V → Col} {R Λ z t : ℝ}

theorem normTwo_nn (g : Tensor) (E : Tetrad) (j : ℕ) (t : ℝ) : 0 ≤ normTwo g E j t :=
  spatial_nn _ _

theorem mixing_nn (g : Tensor) (E : Tetrad) (j : ℕ) (t : ℝ) : 0 ≤ mixing g E j t :=
  spatial_nn _ _

theorem production_cont (h : Context g E R Λ) (j : ℕ) (z : ℝ) :
    ContinuousOn (production g E j z) (cone R) :=
  (((h.toData.amp_cont j).pow 2).const_mul z).add
    ((h.toData.amp_cont j).mul (source_cont h.toData j))

theorem production_integral (h : Context g E R Λ) (ht : t ∈ Time.span R) (j : ℕ) (z : ℝ) :
    integral (production g E j z) t ≤
      z * normTwo g E j t ^ 2 + normTwo g E j t * mixing g E j t := by
  have ha := slice_cont (h.toData.amp_cont j) ht
  have hs := slice_cont (source_cont h.toData j) ht
  let a := slice (amplitude g E j) t
  let s := slice (source g E j) t
  change (body t).total (fun x => z * a x ^ 2 + a x * s x) ≤ _
  have h1 : ContinuousOn (fun x => z * a x ^ 2) (ballAt t) := (ha.pow 2).const_mul z
  have h2 : ContinuousOn (fun x => a x * s x) (ballAt t) := ha.mul hs
  rw [(body t).add h1 h2,(body t).mul,
    ← (body t).ltwo_sq]
  exact add_le_add le_rfl ((body t).cauchy ha hs)

theorem slice_rate (h : Context g E R Λ) (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Time.span R, ∀ (u : V → Col) (z : ℝ),
      usable g E u t z → ∃ d : ℝ, HasDerivAt (stored g u j) d t ∧
        d ≤ K * (z * normTwo g E j t ^ 2 + normTwo g E j t * mixing g E j t) := by
  obtain ⟨K,hk,hb⟩ := divergence_bound h j
  refine ⟨K,hk,?_⟩
  intro t ht u z f
  have hr := f.reg h ht j
  obtain ⟨d,hd,hq⟩ := hr.derivative ht.2 (f.face h ht j)
  refine ⟨d,hd,hq.trans ?_⟩
  have hc := slice_cont (production_cont h j z) ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (production_integral h ht j z) hk.le)
  rw [integral,integral,← (body t).mul]
  exact (body t).mono hr.div_cont (hc.const_mul K)
    (fun x hx => hb _ (cone_pt ht hx) _ _ (f x hx))

end Energy

end TruthMines.Results.VacuumCurvatureContinuation
