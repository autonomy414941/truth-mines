module

public import TruthMines.Core.Geometry.UnitCircleDistance.Basic

set_option autoImplicit false

/-! # Distance to the integer lattice

The common distance used in finite integer-frequency problems is the
norm on Mathlib's genuine unit additive circle. In particular its
nearest-integer and fractional-part normal forms agree exactly. This
module centralizes the integer-shift and half-period identities used
by several of the existing lonely-runner proofs.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.UnitCircleDistance

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := norm_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := by
  rw [distInt_eq_round]
  exact abs_sub_round x

lemma distInt_le_abs_sub_int (x : ℝ) (z : ℤ) : distInt x ≤ |x - (z : ℝ)| := by
  rw [distInt_eq_round]
  exact round_le x z

lemma exists_abs_sub_int_eq_distInt (x : ℝ) : ∃ z : ℤ, |x - (z : ℝ)| = distInt x :=
  ⟨round x,(distInt_eq_round x).symm⟩

lemma le_distInt_iff_forall_int {δ x : ℝ} :
    δ ≤ distInt x ↔ ∀ z : ℤ, δ ≤ |x - (z : ℝ)| := by
  constructor
  · intro h z
    exact le_trans h (distInt_le_abs_sub_int x z)
  · intro h
    rcases exists_abs_sub_int_eq_distInt x with ⟨z, hz⟩
    rw [← hz]
    exact h z

lemma abs_distInt_sub_distInt_le (x y : ℝ) : |distInt x - distInt y| ≤ |x - y| := by
  calc
    _ ≤ ‖(x : UnitAddCircle) - (y : UnitAddCircle)‖ := abs_norm_sub_norm_le _ _
    _ = distInt (x - y) := rfl
    _ ≤ _ := by simpa using distInt_le_abs_sub_int (x - y) 0

lemma continuous_distInt : Continuous distInt :=
  continuous_norm.comp (AddCircle.continuous_mk' (1 : ℝ))

lemma distInt_add_int (x : ℝ) (z : ℤ) : distInt (x + (z : ℝ)) = distInt x := by
  rw [distInt_eq_round,distInt_eq_round,round_add_intCast]
  push_cast
  congr 1
  ring

lemma distInt_sub_int (x : ℝ) (z : ℤ) : distInt (x - (z : ℝ)) = distInt x := by
  rw [distInt_eq_round,distInt_eq_round,round_sub_intCast]
  push_cast
  congr 1
  ring

lemma distInt_int_cast (z : ℤ) : distInt (z : ℝ) = 0 := by
  simp [distInt_eq_round]

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  simp [distInt]

lemma distInt_sub_half (x : ℝ) : distInt (x - 1 / 2) = 1 / 2 - distInt x := by
  have hper : distInt (x - 1 / 2) = distInt (Int.fract x - 1 / 2) := by
    have heq : x - 1 / 2 = (Int.fract x - 1 / 2) + (⌊x⌋ : ℝ) := by
      linarith [Int.floor_add_fract x]
    rw [heq, distInt_add_int]
  rw [hper]
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  by_cases hlt : Int.fract x < 1 / 2
  · have hdx : distInt x = Int.fract x := by
      rw [distInt_eq_fract, min_eq_left (by linarith)]
    have hsh : distInt (Int.fract x - 1 / 2) = distInt (Int.fract x + 1 / 2) := by
      have heq : Int.fract x - 1 / 2 = (Int.fract x + 1 / 2) - ((1 : ℤ) : ℝ) := by
        push_cast; ring
      rw [heq, distInt_sub_int]
    rw [hsh, hdx]
    simp only [distInt_eq_fract]
    have hfr : Int.fract (Int.fract x + 1 / 2) = Int.fract x + 1 / 2 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
    rw [hfr, min_eq_right (by linarith)]
    ring
  · have hge : 1 / 2 ≤ Int.fract x := not_lt.mp hlt
    have hdx : distInt x = 1 - Int.fract x := by
      rw [distInt_eq_fract, min_eq_right (by linarith)]
    rw [hdx]
    simp only [distInt_eq_fract]
    have hfr : Int.fract (Int.fract x - 1 / 2) = Int.fract x - 1 / 2 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
    rw [hfr, min_eq_left (by linarith)]
    ring

lemma distInt_add_half (x : ℝ) : distInt (x + 1 / 2) = 1 / 2 - distInt x := by
  have heq : x + 1 / 2 = (x - 1 / 2) + ((1 : ℤ) : ℝ) := by push_cast; ring
  rw [heq, distInt_add_int, distInt_sub_half]

lemma distInt_pos_iff_not_int (x : ℝ) : 0 < distInt x ↔ ¬ ∃ z : ℤ, x = (z : ℝ) := by
  change 0 < ‖(x : UnitAddCircle)‖ ↔ _
  rw [norm_pos_iff]
  apply not_congr
  rw [AddCircle.coe_eq_zero_iff (p := (1 : ℝ))]
  simp only [zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,hz.symm⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,hz.symm⟩

lemma distInt_ge_iff (x r : ℝ) :
    r ≤ distInt x ↔ r ≤ Int.fract x ∧ Int.fract x ≤ 1 - r := by
  simp only [distInt_eq_fract]
  constructor
  · intro h
    exact ⟨le_trans h (min_le_left _ _), by linarith [le_trans h (min_le_right _ _)]⟩
  · intro ⟨h1, h2⟩
    exact le_min h1 (by linarith)

lemma distInt_gt_iff (x r : ℝ) :
    r < distInt x ↔ r < Int.fract x ∧ Int.fract x < 1 - r := by
  simp only [distInt_eq_fract]
  constructor
  · intro h
    exact ⟨lt_of_lt_of_le h (min_le_left _ _), by linarith [lt_of_lt_of_le h (min_le_right _ _)]⟩
  · intro ⟨h1, h2⟩
    exact lt_min h1 (by linarith)

lemma distInt_lt_iff (x r : ℝ) :
    distInt x < r ↔ Int.fract x < r ∨ 1 - r < Int.fract x := by
  simp only [distInt_eq_fract]
  rw [min_lt_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)

lemma distInt_of_mem_Ico_zero_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    distInt x = min x (1 - x) := by
  rw [distInt_eq_fract,
    Int.fract_eq_iff.mpr ⟨h0,h1,⟨0,by push_cast; ring⟩⟩]

/-- The exact integer interval in which the circle norm is at least a given distance. -/
lemma distInt_ge_of_Icc {u δ : ℝ} (m : ℤ)
    (h1 : (m : ℝ) + δ ≤ u) (h2 : u ≤ (m : ℝ) + 1 - δ) :
    δ ≤ distInt u := by
  rw [le_distInt_iff_forall_int]
  intro z
  by_cases hzm : z ≤ m
  · have hzr : (z : ℝ) ≤ (m : ℝ) := by exact_mod_cast hzm
    exact le_trans (by linarith) (le_abs_self (u - (z : ℝ)))
  · have hmz : m + 1 ≤ z := by omega
    have hzr : (m : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hmz
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self ((z : ℝ) - u))

lemma le_distInt_iff_floor_Icc {δ u : ℝ} :
    δ ≤ distInt u ↔ (⌊u⌋ : ℝ) + δ ≤ u ∧ u ≤ (⌊u⌋ : ℝ) + 1 - δ := by
  rw [distInt_ge_iff]
  have hf := Int.floor_add_fract u
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

end TruthMines.Core.Geometry.UnitCircleDistance
