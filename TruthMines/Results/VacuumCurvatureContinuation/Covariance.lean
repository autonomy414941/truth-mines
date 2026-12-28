module

public import TruthMines.Results.VacuumCurvatureContinuation.Connection
import Mathlib.Tactic.Abel

/-! # Curvature covariance at the lateral and bottom faces -/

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

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V}

theorem Data.ordered (h : Data g E R Λ) (hp : p ∈ cone R) (μ ν : Idx) :
    let L := legs E
    let A := gauge g E
    let G := symbol g
    (L p).comp (fderiv ℝ A p (d μ) (d ν)) +
      (fderiv ℝ L p (d μ)).comp (A p (d ν)) =
    fderiv ℝ (fderiv ℝ L) p (d μ) (d ν) + ((G p (d ν)).comp (fderiv ℝ L p (d μ)) +
      (fderiv ℝ G p (d μ) (d ν)).comp (L p)) := by
  intro L A G
  have hl : DifferentiableAt ℝ L p := (h.legs_smooth hp).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ A p := (h.gauge_smooth hp).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ G p := (h.symbol_smooth hp).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ L) p :=
    ((h.legs_smooth hp).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hc := differentiableAt_const (𝕜 := ℝ) (x := p) (d ν)
  have hi := cone_deriv h.pos hp (hl.clm_comp (ha.clm_apply hc))
    ((hd.clm_apply hc).add ((hg.clm_apply hc).clm_comp hl))
    (fun _ hq => h.transform hq ν)
  have hx := congrArg (fun D : V →L[ℝ] End => D (d μ)) hi
  rw [compose_deriv hl (ha.clm_apply hc), fderiv_add (hd.clm_apply hc)
    ((hg.clm_apply hc).clm_comp hl),add_apply,compose_deriv (hg.clm_apply hc) hl,
    eval_deriv ha,eval_deriv hg,eval_deriv hd] at hx
  exact hx

theorem Data.order_apply (h : Data g E R Λ) (hp : p ∈ cone R) (μ ν : Idx) (w : Col) :
    let L := legs E
    let A := gauge g E
    let G := symbol g
    L p (fderiv ℝ A p (d μ) (d ν) w) + L p (A p (d μ) (A p (d ν) w)) =
      fderiv ℝ (fderiv ℝ L) p (d μ) (d ν) w + fderiv ℝ G p (d μ) (d ν) (L p w) +
      G p (d μ) (G p (d ν) (L p w)) +
      (G p (d ν) (fderiv ℝ L p (d μ) w) + G p (d μ) (fderiv ℝ L p (d ν) w)) := by
  intro L A G
  have he (i : Idx) (z : Col) : L p (A p (d i) z) =
      fderiv ℝ L p (d i) z + G p (d i) (L p z) := DFunLike.congr_fun (h.transform hp i) z
  have hd : L p (fderiv ℝ A p (d μ) (d ν) w) + fderiv ℝ L p (d μ) (A p (d ν) w) =
      fderiv ℝ (fderiv ℝ L) p (d μ) (d ν) w +
      (G p (d ν) (fderiv ℝ L p (d μ) w) + fderiv ℝ G p (d μ) (d ν) (L p w)) :=
    DFunLike.congr_fun (h.ordered hp μ ν) w
  rw [he μ,he ν,map_add (G p _),← add_assoc,hd]
  abel

theorem Data.covariance (h : Data g E R Λ) (hp : p ∈ cone R) (μ ν : Idx) (w : Col) :
    legs E p (field (gauge g E) p (d μ) (d ν) w) =
      field (symbol g) p (d μ) (d ν) (legs E p w) := by
  have he := congrArg₂ (fun a b : Col => a - b) (h.order_apply hp μ ν w)
    (h.order_apply hp ν μ w)
  have hs := (h.legs_smooth hp).isSymmSndFDerivAt (by simp) (d μ) (d ν)
  rw [hs] at he
  simp only [Average.field,Average.curl,add_apply,sub_apply,ContinuousLinearMap.comp_apply,map_sub,map_add]
  refine Eq.trans ?_ (he.trans ?_) <;> abel

end Frame

end TruthMines.Results.VacuumCurvatureContinuation
