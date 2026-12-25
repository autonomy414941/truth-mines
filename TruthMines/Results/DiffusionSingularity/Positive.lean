module

public import TruthMines.Results.DiffusionSingularity.Realization
public import TruthMines.Results.DiffusionSingularity.Curve

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Site MainSlot

def trajectory (n : ℕ) (i : Species) := lifted (profile i) n

variable (n : ℕ) {t : ℝ} (x : ℝ)

/-- Only the auxiliary profiles need direct checking. Their inequalities
give the same box used in the polynomial construction. -/
theorem aux_pos (ht : t < finish) (ht' : 0 ≤ t) (i : Aux) :
    0 < i.prof.val (point n t x) := by
  apply mul_pos tiny_pos
  have hz := z_pos n x ht
  have hz' := z_le n x ht
  have hv : 0 < v (point n t x) := radius_pos x ht
  have hv' : v (point n t x) ≤ 33/16 := radius_le x ht'
  have hw : 0 < w (point n t x) := power_pos n x ht
  have hw' : w (point n t x) < 2 := power_lt n x ht ht'
  have hwv : v (point n t x) ≤ 4*w (point n t x) := power_lower n x ht ht'
  have hu : 1/64 ≤ 65/64 - z (point n t x) := by linarith
  have hl := mul_self_le_mul_self (show (0:ℝ) ≤ 1/64 by norm_num) hu
  cases i <;> simp only [Aux.raw,Form.val_add,Form.val_sub,Form.val_mul,Form.val_K,Form.val_Z,
    Form.val_V,Form.val_W,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,c_apply] <;> linarith

def atPoint (p : Coord) : Cone Coord where
  mem f := 0 ≤ f p
  const h := h
  add := add_nonneg
  mul := mul_nonneg

lemma from_point {p : Coord} {f : R} {l r : ℝ} (hf : (atPoint p).Bound f l r) (hl : 0 < l) :
    0 < f p := hl.trans_le (sub_nonneg.mp (show 0 ≤ f p - l from hf.lo))

lemma point_box (ht : t < finish) (ht' : 0 ≤ t) : Box (atPoint (point n t x)) := by
  apply Aux.generate
  · exact ⟨sub_nonneg.mpr (exponent_pos n).le,sub_nonneg.mpr (exponent_le n),by norm_num⟩
  · exact fun i => (aux_pos n x ht ht' i).le

theorem trajectory_pos (ht : t < finish) (ht' : 0 ≤ t) (i : Species) :
    0 < trajectory n i t x := by
  apply mul_pos (amplitude_pos n x ht)
  have B := point_box n x ht ht'
  match i with
  | low | high => exact zero_lt_one
  | slot (.inl drive) => exact from_point B.up_bound zero_lt_one
  | slot (.inl brake) => exact from_point B.down_bound (by norm_num)
  | slot (.inl slowFill) => exact from_point B.slow_bound zero_lt_one
  | slot (.inl fastFill) => exact from_point B.fast_bound zero_lt_one
  | slot (.inr j) => exact aux_pos n x ht ht' j

end TruthMines.Results.DiffusionSingularity
