module
public import TruthMines.Results.JointParityBarrier.Statement
public import TruthMines.Results.JointParityBarrier.EnsembleProof
public import TruthMines.Results.JointParityBarrier.Encoding
public import TruthMines.Results.JointParityBarrier.ResourceProof
public import TruthMines.Results.JointParityBarrier.SourceProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A unit physical witness violating the requested soundness on at least one odd input. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E
attribute [local instance] InnerProductSpace.complexToReal


omit [CompleteSpace E] in
private theorem unit_lower {A : EndE} {b : ℝ} (ha : ∀ v, ‖v‖ = 1 → b ≤ ray A v) (x : E) :
    b * ‖x‖^2 ≤ ray A x := by
  by_cases hx : x = 0
  · simp [hx, ray]
  have hn := norm_pos_iff.mpr hx
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have h := ha _ hu
  rw [ray_real, ContinuousLinearMap.map_smul_of_tower, real_inner_smul_left, real_inner_smul_right, ← ray_real,
    ← mul_assoc, ← sq, inv_pow, ← div_eq_inv_mul] at h
  exact (le_div_iff₀ (by positivity : 0 < ‖x‖^2)).mp h

public theorem localization_verified : Claim.localization := by
  intro n k w j E _ _ _ H X c a b hc hw ha hab hb hN h hx he hg hn
  by_contra! hbad
  have hs : sound H b := by
    intro s t
    exact ⟨(hN s t).1, (hN s t).2, fun ho => unit_lower (hbad s t · ho)⟩
  have hr := ensemble_verified n k E (Wire n) (Label n) H X (encoded X) c a b hc ha hab hb h hs
    (encoded_dominated X) hx.1 he j
  have hd : 0 < (Fintype.card (Wire n) : ℝ) * ((2:ℝ)^n)^2 := by
    rw [wire_card]
    positivity
  exact (not_lt.mpr hn) (force_linear hc hw hd hr hx.mass hg)

end
end TruthMines.Results.JointParityBarrier
