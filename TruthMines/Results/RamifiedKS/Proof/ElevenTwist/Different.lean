module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Discriminants
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Distinct

/-!
# The actual six-dimensional forms have distinct rational discriminants
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

variable {r : ℕ}

private theorem distinguish (hp : 0 < r) (hr : (r : ZMod 7) = 1) {i j : ℕ} (h : i < j) :
    ¬ IsSquare (((Q r (parameter r i ^ 2 * r)).det : ℚ) *
      ((Q r (parameter r j ^ 2 * r)).det : ℚ)) := by
  rintro ⟨x,hx⟩
  apply nonsquare_prod hr h
  rw [← Rat.isSquare_natCast_iff, Nat.cast_mul]
  rw [source_det,source_det] at hx
  push_cast at hx
  refine ⟨x/((11*48*3344*44*(r : ℚ))^2*95),?_⟩
  unfold value
  have e : (r : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  linarith only [hx]

theorem different (hp : 0 < r) (hr : (r : ZMod 7) = 1) {i j : ℕ} (h : i ≠ j) :
    ¬ IsSquare (((Q r (parameter r i ^ 2 * r)).det : ℚ) *
      ((Q r (parameter r j ^ 2 * r)).det : ℚ)) := by
  rcases lt_or_gt_of_ne h with e | e
  · exact distinguish hp hr e
  · rw [mul_comm]
    exact distinguish hp hr e

end Pencil

end Bend

end

end TruthMines.ElevenTwist
