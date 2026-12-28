module

public import TruthMines.Results.QuinticDelPezzoOneThreeManin.Statement

/-!
# Auxiliary Lemmas for the `(1, 3)` Quintic Del Pezzo Model

Internal lemmas extracted from `Model.lean`.
-/

open Finset
open scoped Classical

@[expose] public section

namespace QuinticDelPezzoOneThreeManin

/-- Every binary cubic form over `ℤ` with `NoRatRoot c` is separable (`discCubic c ≠ 0`), so `S_c`
is smooth over `ℚ` (Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.2). -/
theorem discCubic_ne_zero {c : CubicCoeffs} (hc : NoRatRoot c) : discCubic c ≠ 0 := by
  intro hdisc
  set A : ℤ := 6 * c.a2 - 2 * c.a1 ^ 2
  set B : ℤ := 9 * c.a3 - c.a1 * c.a2
  by_cases hA : A ≠ 0
  · apply hc (-B) A (Or.inr hA)
    have hid : evalCubic c (-B) A =
        (2 * c.a1 ^ 3 - 9 * c.a1 * c.a2 + 27 * c.a3) * discCubic c := by
      unfold evalCubic discCubic A B
      ring
    rw [hid, hdisc, mul_zero]
  · have hA0 : A = 0 := not_ne_iff.mp hA
    have ha2 : 3 * c.a2 = c.a1 ^ 2 := by unfold A at hA0; omega
    have hdisc27 : 27 * discCubic c = -(27 * c.a3 - c.a1 ^ 3) ^ 2 := by
      calc 27 * discCubic c
          = 3 * c.a1 ^ 2 * (3 * c.a2) ^ 2 - 4 * (3 * c.a2) ^ 3 - 108 * c.a1 ^ 3 * c.a3 -
              729 * c.a3 ^ 2 + 162 * c.a1 * (3 * c.a2) * c.a3 := by
            unfold discCubic; ring
        _ = 3 * c.a1 ^ 2 * (c.a1 ^ 2) ^ 2 - 4 * (c.a1 ^ 2) ^ 3 - 108 * c.a1 ^ 3 * c.a3 -
              729 * c.a3 ^ 2 + 162 * c.a1 * (c.a1 ^ 2) * c.a3 := by rw [ha2]
        _ = -(27 * c.a3 - c.a1 ^ 3) ^ 2 := by ring
    rw [hdisc, mul_zero] at hdisc27
    have ha3 : 27 * c.a3 = c.a1 ^ 3 := by
      have hsq0 : (27 * c.a3 - c.a1 ^ 3) ^ 2 = 0 := by linarith
      have hsub0 : 27 * c.a3 - c.a1 ^ 3 = 0 := sq_eq_zero_iff.mp hsq0
      linarith
    apply hc (-c.a1) 3 (Or.inr (by norm_num))
    calc evalCubic c (-c.a1) 3
        = 2 * c.a1 ^ 3 - 3 * (3 * c.a2) * c.a1 + 27 * c.a3 := by unfold evalCubic; ring
      _ = 2 * c.a1 ^ 3 - 3 * c.a1 ^ 2 * c.a1 + c.a1 ^ 3 := by rw [ha2, ha3]
      _ = 0 := by ring
lemma height3_pos_of_isCanon3 {x : ℤ × ℤ × ℤ} (hx : IsCanon3 x) : 0 < height3 x := by
  unfold height3
  rcases hx.2 with h3 | ⟨_, h2 | ⟨_, h1⟩⟩
  · have : 0 < x.2.2.natAbs := Int.natAbs_pos.mpr (by omega)
    omega
  · have : 0 < x.2.1.natAbs := Int.natAbs_pos.mpr (by omega)
    omega
  · have : 0 < x.1.natAbs := Int.natAbs_pos.mpr (by omega)
    omega

lemma height2_pos_of_isCanon2 {y : ℤ × ℤ} (hy : IsCanon2 y) : 0 < height2 y := by
  unfold height2
  rcases hy.2 with h1 | ⟨_, h2⟩
  · have : 0 < y.1.natAbs := Int.natAbs_pos.mpr (by omega)
    omega
  · have : 0 < y.2.natAbs := Int.natAbs_pos.mpr (by omega)
    omega

private lemma mem_searchBox_of_height_le {p : (ℤ × ℤ × ℤ) × (ℤ × ℤ)} {B : ℝ}
    (hx : IsCanon3 p.1) (hy : IsCanon2 p.2) (hB : (biprojHeight p : ℝ) ≤ B) :
    p ∈ searchBox B := by
  have hx_pos : 1 ≤ height3 p.1 := height3_pos_of_isCanon3 hx
  have hy_pos : 1 ≤ height2 p.2 := height2_pos_of_isCanon2 hy
  have hB_nonneg : 0 ≤ B := le_trans (Nat.cast_nonneg _) hB
  have hN_B : max 0 B = B := max_eq_right hB_nonneg
  have hprod_le : biprojHeight p ≤ Nat.floor (max 0 B) := by
    rw [hN_B]; exact Nat.le_floor hB
  have hx_le : height3 p.1 ≤ Nat.floor (max 0 B) := by
    calc height3 p.1 ≤ height3 p.1 * height2 p.2 := Nat.le_mul_of_pos_right _ hy_pos
      _ ≤ Nat.floor (max 0 B) := hprod_le
  have hy_le : height2 p.2 ≤ Nat.floor (max 0 B) := by
    calc height2 p.2 ≤ height3 p.1 * height2 p.2 := Nat.le_mul_of_pos_left _ hx_pos
      _ ≤ Nat.floor (max 0 B) := hprod_le
  unfold searchBox height3 height2 at *
  simp only [mem_product, mem_Icc]
  have h1 : p.1.1.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_left _ _) hx_le
  have h23 : max p.1.2.1.natAbs p.1.2.2.natAbs ≤ Nat.floor (max 0 B) :=
    le_trans (le_max_right _ _) hx_le
  have h2 : p.1.2.1.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_left _ _) h23
  have h3 : p.1.2.2.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_right _ _) h23
  have h4 : p.2.1.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_left _ _) hy_le
  have h5 : p.2.2.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_right _ _) hy_le
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- Exact membership characterization of `openPoints c B`, independent of `searchBox`. -/
theorem mem_openPoints {c : CubicCoeffs} {B : ℝ} {p : (ℤ × ℤ × ℤ) × (ℤ × ℤ)} :
    p ∈ openPoints c B ↔
      IsCanon3 p.1 ∧ IsCanon2 p.2 ∧ OnSurface c p.1 p.2 ∧
        OffExceptional c p.1 p.2 ∧ (biprojHeight p : ℝ) ≤ B := by
  unfold openPoints
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_searchBox_of_height_le h.1 h.2.1 h.2.2.2.2, h⟩⟩

/-- Under `NoRatRoot c`, the base locus `Q₀(x) = Q₁(c; x) = 0` in `ℤ³ \ {0}` consists exclusively
of multiples of `(0, 0, 1)` (the single `ℚ`-rational blown-up point `P₀ = [0 : 0 : 1]`). -/
lemma baseLocus_iff_x0_x1_zero {c : CubicCoeffs} (hc : NoRatRoot c) (x : ℤ × ℤ × ℤ) :
    (Q0 x = 0 ∧ Q1 c x = 0) ↔ (x.1 = 0 ∧ x.2.1 = 0) := by
  unfold Q0 Q1
  constructor
  · rintro ⟨hq0, hq1⟩
    by_cases hx1 : x.2.1 = 0
    · have hx0sq : x.1 ^ 2 = 0 := by rw [hx1, zero_mul] at hq0; linarith
      exact ⟨sq_eq_zero_iff.mp hx0sq, hx1⟩
    · exfalso
      apply hc x.1 x.2.1 (Or.inr hx1)
      have hsub : x.2.1 * x.2.2 = x.1 ^ 2 := by linarith
      calc evalCubic c x.1 x.2.1
          = x.1 * (x.2.1 * x.2.2) + c.a1 * x.1 ^ 2 * x.2.1 +
              c.a2 * x.1 * x.2.1 ^ 2 + c.a3 * x.2.1 ^ 3 := by
            rw [hsub]; unfold evalCubic; ring
        _ = x.2.1 * (x.1 * x.2.2 + c.a1 * x.1 ^ 2 + c.a2 * x.1 * x.2.1 + c.a3 * x.2.1 ^ 2) := by
            ring
        _ = 0 := by rw [hq1, mul_zero]
  · rintro ⟨hx0, hx1⟩
    simp [hx0, hx1]

/-- Under `NoRatRoot c`, a canonical rational point `(x, y)` on `S_c(ℚ)` lies off all ten
geometric `(-1)`-curves if and only if `(x₀, x₁) ≠ (0, 0)` (off `E₀ = π₂⁻¹([0 : 0 : 1])`). -/
theorem offLines_iff_ne_zero {c : CubicCoeffs} (hc : NoRatRoot c)
    {x : ℤ × ℤ × ℤ} {y : ℤ × ℤ} (hy : IsCanon2 y) :
    OffExceptional c x y ↔ (x.1 ≠ 0 ∨ x.2.1 ≠ 0) := by
  unfold OffExceptional detCubic
  rw [baseLocus_iff_x0_x1_zero hc]
  have hy_nz : y.1 ≠ 0 ∨ -y.2 ≠ 0 := by
    rcases hy.2 with h1 | ⟨_, h2⟩
    · exact Or.inl h1.ne'
    · exact Or.inr (by omega)
  have hdet_nz : 2 * evalCubic c y.1 (-y.2) ≠ 0 :=
    mul_ne_zero two_ne_zero (hc y.1 (-y.2) hy_nz)
  tauto

/-! ### Peyre's Tamagawa Constant for Non-Split `(1, 3)` Quintic Del Pezzo Surfaces -/

end QuinticDelPezzoOneThreeManin
