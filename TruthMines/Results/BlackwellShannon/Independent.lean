module

public import TruthMines.Results.BlackwellCorner.Achieve

/-!
# An explicit independent-input point

Let the left terminal be active with probability 31/32 and the
right one with probability 1/2, independently. The AND reveals
the opposite input exactly when the local input is one. Hence
the two one-use conditional mutual informations are H(1/32)/2
and (31/32) log 2 in nats. We also prove operational achievability
with vanishing error using the existing coding theorem.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Asymmetric

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open scoped Classical

open TruthMines.BMC.Corner TruthMines.BMC.Corner.Pairs

def forward : ℝ := binEntropy (1/32) / 2

def reverseRate : ℝ := 31/32 * log 2

theorem independent :
    forward = (1/2) * binEntropy (31/32) ∧ reverseRate = (31/32) * binEntropy (1/2) := by
  rw [show (31/32 : ℝ) = 1 - 1/32 by norm_num,binEntropy_one_sub,one_div (2 : ℝ),
    binEntropy_two_inv]
  unfold forward reverseRate
  constructor <;> ring

private theorem entropy_lower : 0.2006 * log 2 < binEntropy (1/32) := by
  have he : (31 : ℕ)^19375 < 2^95988 := by decide +kernel
  have hr : (31 : ℝ)^19375 < 2^95988 := by exact_mod_cast he
  have hh := Real.log_lt_log (by positivity) hr
  rw [Real.log_pow,Real.log_pow] at hh
  have h := scale_entropy (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 31 by norm_num)
  norm_num [ent] at h
  have h₃₂ : log 32 = 5 * log 2 := by
    convert Real.log_pow (2 : ℝ) 5 using 1
    norm_num
  norm_num only [Nat.cast_ofNat] at hh
  linarith

theorem value : 7.082 * log 2 < 3 * forward + 7 * reverseRate := by
  unfold forward reverseRate
  linarith [entropy_lower,ln2_pos]

/-- Joint error tends to zero with independent uniform messages. -/
theorem achievable : Rates forward reverseRate 1 := by
  have hf : 0 < forward := half_pos (binEntropy_pos (by norm_num) (by norm_num))
  have hr : 0 < reverseRate := mul_pos (by norm_num) ln2_pos
  apply realize (X := Fin 1 ⊕ Fin 31) (Y := Bool) zero_lt_one hf hr
  intro P
  have h := ask P (show Joint (Prod.fst : Root (Fin 1) (Fin 31) → _) Prod.snd
    from fun _ _ he ↦ he) opening Sum.isRight id (fun _ ↦ rfl)
  apply h.mono le_rfl
  · have hh := opening_forward (A := Fin 1) (U := Fin 31)
    rw [scale_entropy (mass_pos _) (mass_pos _)] at hh
    norm_num [mass] at hh
    exact hh
  · have hh := opening_reverse (A := Fin 1) (U := Fin 31)
    norm_num [mass] at hh
    unfold reverseRate
    linarith only [hh]


end TruthMines.BMC.Asymmetric
