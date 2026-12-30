module
public import TruthMines.Results.DistributedReadoutBarrier.CornerRotate
public import TruthMines.Results.DistributedReadoutBarrier.PhaseTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Elementary form identities and cancellation of the spectral center. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Corner

variable {α : Type} [Fintype α] [DecidableEq α] {S : ℕ → ColSpace α}
  {d i j : ℕ} {A B x θ φ ψ : ℝ} {C D X : Op α}

omit [DecidableEq α] in
public theorem plus (C D : Op α) (v : α → ℂ) :
    energy (C+D) v = energy C v + energy D v := by
  simp only [energy,overlap,Matrix.add_mulVec,dotProduct_add,Complex.add_re]

omit [DecidableEq α] in
public theorem minus (C D : Op α) (v : α → ℂ) :
    energy (C-D) v = energy C v - energy D v := by
  simp only [energy,overlap,Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re]

omit [DecidableEq α] in
public theorem times (k : ℝ) (C : Op α) (v : α → ℂ) :
    energy ((k:ℂ) • C) v = k * energy C v := by
  simp [energy,overlap,Matrix.smul_mulVec,dotProduct_smul]

omit [DecidableEq α] in
public theorem twice (C : Op α) (v : α → ℂ) :
    energy ((2:ℂ) • C) v = 2 * energy C v := by
  simpa using times 2 C v

omit [DecidableEq α] in
public theorem moved (L U : Op α) (v : α → ℂ) :
    energy (Uᴴ * L * U) v = energy L (U *ᵥ v) := by
  unfold energy overlap
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

omit [DecidableEq α] in
public theorem both_energy (L U : Op α) (v : α → ℂ) :
    energy (both U L) v = energy L (U *ᵥ v) + energy L (Uᴴ *ᵥ v) := by
  rw [both, plus,moved,← moved L Uᴴ,Matrix.conjTranspose_conjTranspose]

omit [DecidableEq α] in
public theorem square_energy {L : Op α} (hl : Lᴴ = L) (v : α → ℂ) :
    energy (L * L) v = vectorNormSq (L *ᵥ v) := by
  rw [← norm_self]
  unfold energy overlap
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,hl,Matrix.mulVec_mulVec]

public theorem identity (v : α → ℂ) : energy (1 : Op α) v = vectorNormSq v := by
  rw [energy, Matrix.one_mulVec,norm_self]

public theorem odd_bound (hs : Monotone S) (hw : width C A) (d : ℕ) (v : α → ℂ) :
    |energy (C-Z S d*C*Z S d) v| ≤ 2*A*vectorNormSq v := by
  obtain ⟨c,hc⟩ := hw.2
  have h := hc (Z S d *ᵥ v)
  have hu : vectorNormSq (Z S d *ᵥ v) = vectorNormSq v := by
    rw [← square_energy (z_adj S d)]
    have he := z_unitary hs d
    rw [z_adj] at he
    rw [he,identity]
  rw [← moved C, z_adj, hu] at h
  rw [minus,abs_le]
  constructor <;> linarith only [abs_le.mp h,abs_le.mp (hc v)]

end Corner

end
end TruthMines.Results.DistributedReadoutBarrier
