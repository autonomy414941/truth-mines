module

public import TruthMines.Results.WilsonWeakCoupling.Slice
public import TruthMines.Results.WilsonWeakCoupling.Criterion

/-!
# Temporal gauge and natural boxes of link fields
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel
open WilsonTransfer WilsonThermal

variable {L : ℕ} [NeZero L]

abbrev law (L : ℕ) [NeZero L] : Measure (Slice L) :=
  sunProductHaar 2 (SliceLink (cube L))

def moving (U V : Slice L) : ℝ :=
  ∑ e, (1 - halfTrace (V e * (U e)⁻¹))

theorem moving_sq (U V : Slice L) : 2 * moving U V = ∑ e, chord (V e) (U e)^2 := by
  simp only [moving, Finset.mul_sum, chord_sq]

theorem moving_pos (U V : Slice L) : 0 ≤ moving U V :=
  Finset.sum_nonneg fun _ _ => defect_nonneg _

theorem moving_comm (U V : Slice L) : moving U V = moving V U := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [moving_sq, moving_sq]
  exact Finset.sum_congr rfl fun x _ => by rw [chord_comm]

theorem slab (s : ℝ) (U V : Slice L) :
    slabWilsonWeight (s^2) U V 1 = Real.exp (-(s^2 * moving U V +
      spatialActionOnSlice (s^2) (sliceLift U)/2 + spatialActionOnSlice (s^2) (sliceLift V)/2)) := by
  simp only [slabWilsonWeight, temporalEnergyWithLinks, moving, halfTrace,
    Pi.one_apply, inv_one, one_mul, mul_one, Nat.cast_ofNat]

/-- The temporal-gauge kernel, before projecting onto gauge invariants.
Keeping this kernel avoids paying a second small-ball factor at each time. -/
def bare (L : ℕ) [NeZero L] (s : ℝ) : Weight (Slice L) where
  K U V := slabWilsonWeight (s^2) U V 1
  cont := by
    have hm : Continuous (fun p : Slice L × Slice L => moving p.1 p.2) := by
      unfold moving
      refine continuous_finsetSum _ fun e _ =>
        continuous_const.sub (continuous_halfTrace.comp ?_)
      exact ((continuous_apply e).comp continuous_snd).mul
        ((continuous_apply e).comp continuous_fst).inv
    have he := (continuous_spatialActionOnSlice (S := cube L) (N := 2) (s^2)).comp
      continuous_sliceLift
    simp only [slab]
    exact Real.continuous_exp.comp
      (((continuous_const.mul hm).add ((he.comp continuous_fst).div_const _)).add
        ((he.comp continuous_snd).div_const _)).neg
  sym U V := by rw [slab, slab, moving_comm, add_right_comm]
  pos _ _ := slabWilsonWeight_pos _ _ _ _
  bound U V := by
    rw [slab, Real.exp_le_one_iff, neg_nonpos]
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (moving_pos _ _))
      (div_nonneg (space_nonneg U (sq_nonneg s)) (by norm_num)))
      (div_nonneg (space_nonneg V (sq_nonneg s)) (by norm_num))

theorem bare_eq (s : ℝ) (U V : Slice L) :
    (bare L s).K U V = Real.exp (-(s^2 * moving U V +
      spatialActionOnSlice (s^2) (sliceLift U)/2 + spatialActionOnSlice (s^2) (sliceLift V)/2)) :=
  slab s U V

/-- Every link is in one translated cap of the natural radius. -/
def box (s : ℝ) (U : Slice L) : Set (Slice L) :=
  Set.univ.pi fun e => (fun g => g * (U e)⁻¹) ⁻¹' cap s

omit [NeZero L] in
theorem box_compact (s : ℝ) (U : Slice L) : IsCompact (box s U) :=
  isCompact_univ_pi fun _ =>
    ((cap_closed s).preimage (continuous_id.mul continuous_const)).isCompact

omit [NeZero L] in
theorem box_self (s : ℝ) (U : Slice L) : U ∈ box s U := by
  intro e _
  change s^2 * (1 - halfTrace (U e * (U e)⁻¹)) ≤ 8
  norm_num [halfTrace_eq]

theorem box_volume (s : ℝ) (U : Slice L) :
    (law L).real (box s U) = volume s ^ (3 * L^3) := by
  unfold Measure.real law sunProductHaar box
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  simp only [measure_preimage_mul_right, Finset.prod_const, Finset.card_univ, link_count, volume,
    Measure.real]

omit [NeZero L] in
theorem box_near {s : ℝ} (hs : 1 ≤ s) {U V : Slice L} (h : V ∈ box s U) (e : SliceLink (cube L)) :
    chord (U e) (V e) ≤ 4 / s := by
  have hc : s^2 * (1 - halfTrace (V e * (U e)⁻¹)) ≤ 8 := h e (Set.mem_univ e)
  have hs' : 0 < s := by linarith
  rw [le_div_iff₀ hs', chord_comm]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, chord_sq]
  linarith only [hc]

end TruthMines.WilsonWeakCoupling
