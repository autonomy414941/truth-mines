module

public import TruthMines.Results.WilsonWeakCoupling.Route

/-!
# Average over origins to synchronize three parallel transports
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel

variable {L : ℕ} [NeZero L]

def frameAt (U : Field L) (y : Site L) : Frame L :=
  fun x => route U (y-x) 1 x

def twist (U : Field L) (i j : Fin 3) (y : Site L) : ℝ :=
  chord (loop U i y * loop U j y) (loop U j y * loop U i y)

def shiftError (U : Field L) (i : Fin 3) (y : Site L) : ℝ :=
  ∑ x, chord (frameAt U y x * loop U i x) (loop U i y * frameAt U y x)^2

private theorem shift_sum {U : Field L} {R : ℝ} (h : Control U 1 R) (i : Fin 3) :
    ∑ y, shiftError U i y ≤ (L:ℝ)^3 * (3*L*(L*R))^2 := by
  let f (z x : Site L) :=
    chord ((move U 1 i)^[L] (route U z 1) x) (route U z ((move U 1 i)^[L] 1) x)^2
  have he (y x : Site L) : chord (frameAt U y x * loop U i x)
      (loop U i y * frameAt U y x)^2 = f (y-x) x := by
    unfold f
    rw [coordinate_loop, route_apply U (y-x) ((move U 1 i)^[L] 1), add_sub_cancel]
    rfl
  calc
    _ = ∑ x : Site L, ∑ y : Site L, f (y-x) x := by
      unfold shiftError
      rw [Finset.sum_comm]
      simp only [he]
    _ = ∑ z : Site L, ∑ x : Site L, f z x := by
      rw [Finset.sum_comm (f := f)]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact Equiv.sum_comp (Equiv.subRight x) (fun z => f z x)
    _ ≤ ∑ _ : Site L, (3*L*(L*R))^2 := by
      refine Finset.sum_le_sum fun z _ => ?_
      have hb := pow_le_pow_left₀ (delta_nonneg _ _) (route_swap h i z 1) 2
      rw [delta_sq] at hb
      exact hb
    _ = _ := by simp

private theorem all_three {f : Fin 3 → ℝ} {b : ℝ} (h : ∀ i, f i ≤ b) :
    ∑ i, f i ≤ 3*b := by
  have ha := Finset.sum_le_card_nsmul Finset.univ f b (fun i _ => h i)
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using ha

private theorem each_three {f : Fin 3 → ℝ} (h : ∀ i, 0 ≤ f i) (i : Fin 3) :
    f i ≤ ∑ j, f j := Finset.single_le_sum (f := f) (fun j _ => h j) (Finset.mem_univ i)

/-- One basepoint works for all directions and all commutators;
no conversion from a sum to a pointwise curvature bound is needed. -/
theorem choose_site {U : Field L} {R : ℝ} (h : Control U 1 R) :
    ∃ y : Site L, (∀ i j, (L:ℝ)^3 * twist U i j y ^ 2 ≤ 36 * (L*(L*R))^2) ∧
      ∀ i, shiftError U i y ≤ 36 * (L*(L*R))^2 := by
  let c (y : Site L) := ∑ i, ∑ j, twist U i j y ^ 2
  let b (y : Site L) := ∑ i, shiftError U i y
  have hc : ∑ y, c y ≤ 3 * (3 * (L*(L*R))^2) := by
    unfold c
    rw [Finset.sum_comm]
    apply all_three
    intro i
    rw [Finset.sum_comm]
    exact all_three (fun j => loop_commutator h i j)
  have hb : ∑ y, b y ≤ 3 * ((L:ℝ)^3 * (3*L*(L*R))^2) := by
    unfold b
    rw [Finset.sum_comm]
    exact all_three (shift_sum h)
  have ht : ∑ y : Site L, ((L:ℝ)^3 * c y + b y) ≤ ∑ _ : Site L, 36 * (L*(L*R))^2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, sites,
      nsmul_eq_mul, Nat.cast_pow]
    linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (L:ℝ)^3), hb]
  obtain ⟨y, _, hy⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty ht
  have hcn : 0 ≤ c y :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsn (i) : 0 ≤ shiftError U i y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbn : 0 ≤ b y := Finset.sum_nonneg fun i _ => hsn i
  refine ⟨y,fun i j => ?_,fun i => ?_⟩
  · have hc' : twist U i j y^2 ≤ c y :=
      (each_three (f := fun j => twist U i j y^2) (fun _ => sq_nonneg _) j).trans
        (each_three (f := fun i => ∑ j, twist U i j y^2) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) i)
    exact ((mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ (L:ℝ)^3)).trans
      (le_add_of_nonneg_right hbn)).trans hy
  · exact ((each_three hsn i).trans (le_add_of_nonneg_left
      (mul_nonneg (by positivity : 0 ≤ (L:ℝ)^3) hcn))).trans hy

theorem cycle_from_site (U : Field L) (Q : Directions) (y : Site L) (i : Fin 3) :
    delta (frameAt U y) ((move U Q i)^[L] (frameAt U y))^2 ≤
      2 * ((L:ℝ)^3 * chord (Q i ^ L * loop U i y) 1 ^ 2) + 2 * shiftError U i y := by
  rw [delta_sq]
  have he : (L:ℝ)^3 * chord (Q i ^ L * loop U i y) 1 ^ 2 =
      ∑ _ : Site L, chord (Q i ^ L * loop U i y) 1 ^ 2 := by simp
  rw [he, shiftError, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  let F := frameAt U y
  have h₁ : chord (F x) (Q i ^ L * (loop U i y * F x)) = chord (Q i ^ L * loop U i y) 1 := by
    rw [← mul_assoc, chord_comm, ← chord_right (F x) (Q i ^ L * loop U i y) 1, one_mul]
  have h₂ := chord_tri (F x) (Q i ^ L * (loop U i y * F x)) ((move U Q i)^[L] F x)
  rw [h₁, move_loop, mul_assoc (Q i^L) (F x), chord_left, chord_comm (loop U i y * F x)] at h₂
  rw [move_loop, mul_assoc (Q i^L) (frameAt U y x)]
  refine (pow_le_pow_left₀ (chord_nonneg _ _) h₂ 2).trans ?_
  change _ ≤ 2 * _ + 2 * chord (F x * loop U i x) (loop U i y * F x)^2
  linarith only [sq_nonneg (chord (Q i^L * loop U i y) 1 -
    chord (F x * loop U i x) (loop U i y * F x))]

end TruthMines.WilsonWeakCoupling
