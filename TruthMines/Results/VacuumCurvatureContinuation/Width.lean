module

public import TruthMines.Results.VacuumCurvatureContinuation.ColumnsRate
public import TruthMines.Results.VacuumCurvatureContinuation.PatchSize
public import TruthMines.Results.VacuumCurvatureContinuation.Auxiliary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A common width for both choices of spatial orientation -/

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
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

namespace Setup

variable {g : Tensor} {E : Tetrad} {R Λ M r d T : ℝ} {q : V} (c : Setup g E R Λ M r)

variable {A : ℝ}

structure Width (_c : Setup g E R Λ M r) (A T : ℝ) : Prop where
  old : 0 < A
  cut : A ≤ R
  error : 12*M^2*A*(3*M) ≤ 1/16
  pos : 0 < T
  domain : T ≤ extent g E r
  image : positionCost Λ M*T < A
  slope : slopeCost Λ M*T ≤ 1/16

theorem width {ε : ℝ} (he : 0 < ε) : ∃ A T, c.Width A T ∧ slopeCost Λ M*T ≤ ε := by
  have ha : ∀ᶠ A in 𝓝[>] (0:ℝ), 0 < A ∧ A ≤ R ∧ 12*M^2*A*(3*M) ≤ 1/16 := by
    filter_upwards [self_mem_nhdsWithin,tiny (f := id) continuous_id c.ctrl.data.pos,
      tiny (f := fun A => 12*M^2*A*(3*M)) (a := 1/16) (by fun_prop) (by norm_num)]
      with A h₀ h₁ h₂
    exact ⟨h₀,h₁.le,h₂.le⟩
  obtain ⟨A,h₀,h₁,h₂⟩ := ha.exists
  have hp : 0 < extent g E r := neg_pos.mpr c.depth
  have ht : ∀ᶠ T in 𝓝[>] (0:ℝ), c.Width A T ∧ slopeCost Λ M*T ≤ ε := by
    filter_upwards [self_mem_nhdsWithin,tiny (f := id) continuous_id hp,
      tiny (f := fun T => positionCost Λ M*T) (a := A) (by fun_prop) (by simpa using h₀),
      tiny (f := fun T => slopeCost Λ M*T) (a := 1/16) (by fun_prop) (by norm_num),
      tiny (f := fun T => slopeCost Λ M*T) (a := ε) (by fun_prop) (by simpa using he)]
      with T ht hd hi hs he'
    exact ⟨⟨h₀,h₁,h₂,ht,hd.le,hi,hs.le⟩,he'.le⟩
  exact ⟨A,ht.exists⟩

variable {c}

theorem Width.inner (w : c.Width A T) (hd : dilation r d) (hq : q ∈ wedge T r) :
    c.patch d q ∈ deeper A 0 := c.patch_deep hd w.domain w.image hq

theorem Width.full (w : c.Width A T) : wedge T r ⊆ wedge (extent g E r) r :=
  wedge_mono w.domain r

theorem Width.close (w : c.Width A T) (hd : dilation r d) (hq : q ∈ wedge T r) :
    ‖jac g E (c.patch d) q - diag d‖ ≤ slopeCost Λ M*T :=
  (c.deviation hd (w.full hq)).trans <|
    mul_le_mul_of_nonneg_left (by linarith [hq.1]) c.slope_positive.le

theorem Width.limit (w : c.Width A T) (hd : dilation r d) (hq : q ∈ wedge T r) (v : V) :
    ‖jac g E (c.patch d) q v - diag d v‖ ≤ 1/16*‖v‖ :=
  op_le ((w.close hd hq).trans w.slope) le_rfl

theorem Width.jac_le (w : c.Width A T) (hd : dilation r d) (hq : q ∈ wedge T r) (v : V) :
    ‖jac g E (c.patch d) q v‖ ≤ 3*‖v‖ := by
  linarith [norm_sub_norm_le (jac g E (c.patch d) q v) (diag d v),
    w.limit hd hq v,(diag_norm c.size.pos c.size.one hd v).2,norm_nonneg v]

theorem Width.rate (w : c.Width A T) (hd : dilation r d) (hq : q ∈ wedge T r) :
    ‖fderiv ℝ (c.patch d) q‖ ≤ 3*M := by
  have hm := c.ctrl.positive
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have hp := interior_subset (c.patch_at hd (w.full hq))
  rw [← realize_local c.ctrl.data hp (fderiv ℝ (c.patch d) q v)]
  have he := w.jac_le hd hq v
  rw [hv,mul_one] at he
  exact (op_le (c.ctrl.lift _ hp) ((flat_le _).trans he)).trans_eq (mul_comm _ _)

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
