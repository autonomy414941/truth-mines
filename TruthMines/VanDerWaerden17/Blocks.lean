module

public import TruthMines.VanDerWaerden17.Characters
public import TruthMines.VanDerWaerden17.Words
public import TruthMines.VanDerWaerden17.Palette

/-!
# The cyclic blocks and the binary interval

Length-17 character blocks (`quartic_block`, `quintic_block`, `cubic_block`) and the length
`16 * 2899861 + 1` binary base interval (`binary_interval`), instantiated from the general plain,
additive-twist, and one-endpoint binary block theorems in
`TruthMines.Core.Combinatorics.VanDerWaerden.Palette`.
-/

@[expose] public section

namespace TruthMines.VanDerWaerden17

open TruthMines.Core.Combinatorics.VanDerWaerden

export TruthMines.Core.Combinatorics.VanDerWaerden
  (label label_of_bit label_zero plain twistLabel twistLabel_hits twist_block binary_base)

theorem quartic_block : Polychromatic 1301 4 :=
  plain quartic_windows quartic_generator (by decide)

theorem quintic_block : Polychromatic 61 5 :=
  plain quintic_windows quintic_generator (by decide)

/-- The cubic character index shifted by minus the argument modulo three. -/
noncomputable def cubicLabel (a : ℕ) : Fin 3 :=
  ⟨((label 3 (by decide) cubic (a % 5557)).val + 2 * (a % 3)) % 3, Nat.mod_lt _ (by decide)⟩

private theorem cubicLabel_eq_twistLabel (a : ℕ) :
    cubicLabel a = twistLabel 5557 3 (by decide) cubic a := by
  have hmod : ∀ m r : Fin 3,
      (m.val + 2 * r.val) % 3 = ((m.val : ZMod 3) - (r.val : ZMod 3)).val := by decide
  apply Fin.ext
  dsimp [cubicLabel, twistLabel]
  let m : Fin 3 := label 3 (by decide) cubic (a % 5557)
  let r : Fin 3 := ⟨a % 3, Nat.mod_lt _ (by decide)⟩
  have hr : ((r.val : ℕ) : ZMod 3) = (a : ZMod 3) := ZMod.natCast_mod a 3
  simpa [m, r, hr] using hmod m r

theorem cubicLabel_of_zero (a : ℕ) (ha : a % 5557 = 0) :
    (cubicLabel a).val = (2 * a) % 3 := by
  simp only [cubicLabel, ha, label_zero cubic_windows, Nat.zero_add]
  omega

/-- Identify the exact character used in the block, independently of the row generator. -/
theorem cubicLabel_of_pow (a j : ℕ) (ha : a % 5557 = 2 ^ j % 5557) :
    (cubicLabel a).val = (j + 2 * a) % 3 := by
  have bit (n : ℕ) : (cubic (n % 3)).testBit (2 ^ n % 5557) := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      have hit := cubic_windows.dilate (n % 3) (Nat.mod_lt _ (by decide)) _
        (Nat.mod_lt _ (by decide)) ih
      rw [Nat.mod_add_mod, Nat.mul_mod_mod, ← pow_succ'] at hit
      exact hit
  simp only [cubicLabel, ha, label_of_bit cubic_windows.unique (by decide)
    (Nat.mod_lt _ (by decide : 0 < 3)) (bit j)]
  omega

/-- All 17-term progressions of nonzero step modulo 16671 see all three labels. -/
theorem cubicLabel_hits (a d : ℕ) (hd : d % 16671 ≠ 0) (c : Fin 3) :
    ∃ i < 17, cubicLabel (a + i * d) = c := by
  obtain ⟨i, hi, hit⟩ :=
    twistLabel_hits cubic_windows cubic_generator (by decide) (by decide) (by decide) a d hd c
  exact ⟨i, hi, (cubicLabel_eq_twistLabel (a + i * d)).trans hit⟩

theorem cubic_block : Polychromatic 16671 3 :=
  twist_block cubic_windows cubic_generator (by decide) (by decide) (by decide)

/-- The length `16 * 2899861 + 1` binary base, including the endpoint. -/
theorem binary_interval : Avoids 2 46397777 :=
  binary_base binary_windows binary_generator (by decide)

end TruthMines.VanDerWaerden17
