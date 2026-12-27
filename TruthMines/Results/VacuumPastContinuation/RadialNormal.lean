module

public import TruthMines.Results.VacuumPastContinuation.AxisSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normal of the straightened lateral boundary -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Travel

variable {O : Optics} {S : Stage O} {G : Guard S} {x y v : Space} {s t r u : ℝ}

open Real

variable {p : ℝ × Space}

namespace Margin
variable (W : Margin G)

theorem dist0_coord (x : Space) (hx : x ≠ 0) (v : Space) :
    fderiv ℝ dist0 x v = ∑ i, x i / ‖x‖ * v i := by
  have hd := ((dist0_diff hx).hasFDerivAt.hasLineDerivAt v).pow 2
  have hh := ((differentiableAt_id (𝕜 := ℝ) (x := x)).hasFDerivAt.hasLineDerivAt v).norm_sq
  have he := hd.unique hh
  simp only [zero_smul,add_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one,dist0,
    fderiv_id,ContinuousLinearMap.id_apply, id_eq] at he
  have hi : inner ℝ x v = ∑ i, x i * v i := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply,conj_trivial,mul_comm]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div,← hi]
  apply (eq_div_iff (norm_ne_zero_iff.mpr hx)).mpr
  linarith

theorem at_side (ht : 0 < p.1) (hx : ‖p.2‖ < S.span)
    (he : p.1 = ‖W.project p‖) :
    p.2 ≠ 0 ∧ p.1 = W.graph p.2 ∧
    dist0 ∘ W.project =ᶠ[𝓝 p] W.graph ∘ Prod.snd := by
  rw [W.project_norm ht hx] at he
  obtain ⟨hne,hl,hh⟩ := W.hit ht hx he
  refine ⟨hne,hh,?_⟩
  have hs := W.scale_smooth ht hx
  have hz : ∀ᶠ z : ℝ × Space in 𝓝 p, z.2 ≠ 0 :=
    continuousAt_snd.eventually (eventually_ne_nhds hne)
  filter_upwards [hz,W.scale_boundary ht hl,hs.continuousAt.eventually
    (lt_mem_nhds (W.scale_pos ht hx))] with z hz he' hp
  change 0 < W.scale z at hp
  change ‖W.scale z • z.2‖ = W.graph z.2
  rw [norm_smul,Real.norm_of_nonneg hp.le,he',Function.comp_apply,ratio,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

theorem side_deriv (ht : 0 < p.1) (hx : ‖p.2‖ < S.span)
    (he : p.1 = ‖W.project p‖) (q : ℝ × Space) :
    (∑ i, W.project p i / ‖W.project p‖ * W.diff p q i) =
      fderiv ℝ W.graph p.2 q.2 := by
  obtain ⟨hne,_,hh⟩ := W.at_side ht hx he
  have hm : W.project p ≠ 0 := norm_pos_iff.mp (he ▸ ht)
  have hp : ContDiffAt ℝ ∞ W.project p := (W.scale_smooth ht hx).smul contDiffAt_snd
  rw [← dist0_coord _ hm, ← W.project_diff ht hx]
  have hd := hh.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (dist0_diff hm) (hp.differentiableAt (by simp)),
    fderiv_comp _ ((W.graph_smooth (near_ball hx hne)).differentiableAt (by simp))
      differentiableAt_snd,hasFDerivAt_snd.fderiv] at hd
  exact congrArg (fun L : (ℝ × Space) →L[ℝ] ℝ => L q) hd

theorem past_speed (ht : 0 < p.1) (hx : ‖p.2‖ < S.span)
    (he : p.1 = ‖W.project p‖) (q : ℝ × Space) (htq : q.1 < 0)
    (hf : O.F p.1 p.2 (q.1⁻¹ • q.2) ≤ 1) :
    0 < -q.1 + ∑ i, W.project p i / ‖W.project p‖ * W.diff p q i := by
  rw [W.side_deriv ht hx he]
  obtain ⟨hne,hh,_⟩ := W.at_side ht hx he
  rw [hh] at hf
  have hd := W.outflow (near_ball hx hne) hf
  rw [map_smul,smul_eq_mul,← div_eq_inv_mul,div_lt_iff_of_neg htq] at hd
  linarith

end Margin

end Travel

end TruthMines.Results.VacuumPastContinuation
