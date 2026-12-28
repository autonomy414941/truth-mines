module

public import TruthMines.Results.VacuumCurvatureContinuation.Evolution
public import TruthMines.Results.VacuumCurvatureContinuation.IntegratingFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing an integrable multiple of the energy -/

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

variable {R r : ℝ} {W Y f g : ℝ → ℝ}

theorem Evolution.absorb (h : Evolution R W Y) (hr : r ≤ R)
    (hw : 0 ≤ W (-r)) (hf : Time.Budget r f) (hg : ContinuousOn g (Time.span r))
    (hn : ∀ t ∈ Time.span r, 0 ≤ g t)
    (he : ∀ t ∈ Time.span r, Y t ≤ f t * W t + g t) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Time.span r, W t ≤ B * (1 + Time.total r g t) := by
  obtain ⟨a,c,K,ha,hc,hk,hq⟩ := h
  have hp := hf.positive
  have hd := ((ha.cut hp hr).add (hf.mul hc.le)).mul hk.le
  obtain ⟨D,hD,hI⟩ := Time.gronwall hd
  let L := c*(1+W (-r)) + K
  have hl : 0 < L := by unfold L; positivity
  refine ⟨c*D*L,by positivity,?_⟩
  intro t ht
  obtain ⟨q,hq'⟩ := hq t (Time.restrict hr ht)
  have hh (u : ℝ) (hu : u ∈ Icc (-r) t) := hq' u ((Icc_subset_Icc_left (neg_le_neg hr)) hu)
  have h0 := hh _ (left_mem_Icc.mpr ht.1)
  have h1 := hh _ (right_mem_Icc.mpr ht.1)
  have hcont : ContinuousOn q (Icc (-r) t) := by
    intro u hu
    obtain ⟨_,hu',_⟩ := (hh u hu).2.2.2
    exact hu'.continuousAt.continuousWithinAt
  have hbound : q t ≤ D * (q (-r) + Time.total r (fun u => K * g u) t) := by
    apply hI _ (hg.const_mul _) (fun u hu => mul_nonneg hk.le (hn u hu)) t ht q h0.1 hcont
    intro u hu
    have hv := Ioo_subset_Icc_self hu
    have hv' := Time.earlier ht hv
    obtain ⟨d,hqD,he'⟩ := (hh u hv).2.2.2
    have hu' := (he u hv').trans (add_le_add
      (mul_le_mul_of_nonneg_left (hh u hv).2.1 (hf.sign u hv')) le_rfl)
    refine ⟨d,hqD,he'.trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_left hu' hk.le]
  have hv : Time.total r (fun u => K * g u) t = K * Time.total r g t :=
    intervalIntegral.integral_const_mul K g
  rw [hv] at hbound
  have ht' := Time.total_nn hn ht
  have hb : q (-r) + K * Time.total r g t ≤ L * (1 + Time.total r g t) := by
    unfold L
    linarith only [h0.2.2.1,hk,show 0 ≤ c * (1+W (-r)) * Time.total r g t by positivity]
  exact h1.2.1.trans ((mul_le_mul_of_nonneg_left (hbound.trans
    (mul_le_mul_of_nonneg_left hb hD.le)) hc.le).trans_eq (by ring))

end Energy

end TruthMines.Results.VacuumCurvatureContinuation
