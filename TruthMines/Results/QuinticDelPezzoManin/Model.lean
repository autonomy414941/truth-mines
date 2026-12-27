module

public import TruthMines.Results.QuinticDelPezzoManin.Statement

public import TruthMines.Results.QuinticDelPezzoManin.Statement

open Finset
open scoped Classical

@[expose] public section

namespace QuinticDelPezzoManin

private lemma height3_pos_of_isCanon3 {x : ℤ × ℤ × ℤ} (hx : IsCanon3 x) : 0 < height3 x := by
  unfold height3
  rcases hx.2 with h3 | ⟨_, h2 | ⟨_, h1⟩⟩
  · have : 0 < x.2.2.natAbs := Int.natAbs_pos.mpr (by omega)
    omega
  · have : 0 < x.2.1.natAbs := Int.natAbs_pos.mpr (by omega)
    omega
  · have : 0 < x.1.natAbs := Int.natAbs_pos.mpr (by omega)
    omega

private lemma height2_pos_of_isCanon2 {y : ℤ × ℤ} (hy : IsCanon2 y) : 0 < height2 y := by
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
    rw [hN_B]
    exact Nat.le_floor hB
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

/-- Exact membership characterization of `openPoints d B`, independent of `searchBox`. -/
theorem mem_openPoints {d : ℤ} {B : ℝ} {p : (ℤ × ℤ × ℤ) × (ℤ × ℤ)} :
    p ∈ openPoints d B ↔
      IsCanon3 p.1 ∧ IsCanon2 p.2 ∧ OnSurface d p.1 p.2 ∧
        OffExceptional d p.1 p.2 ∧ (biprojHeight p : ℝ) ≤ B := by
  unfold openPoints
  rw [mem_filter]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨mem_searchBox_of_height_le h.1 h.2.1 h.2.2.2.2, h⟩

/-- If `a² = d * b²` in `ℤ` with `b ≠ 0`, then `IsSquare d`. -/
lemma isSquare_of_mul_sq_eq_sq {d a b : ℤ} (hb : b ≠ 0) (heq : a ^ 2 = d * b ^ 2) :
    IsSquare d := by
  let g : ℕ := Nat.gcd a.natAbs b.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hb)
  have hga : (g : ℤ) ∣ a := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _) |>.trans
    (Int.natAbs_dvd_self)
  have hgb : (g : ℤ) ∣ b := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _) |>.trans
    (Int.natAbs_dvd_self)
  obtain ⟨a', ha'⟩ := hga
  obtain ⟨b', hb'⟩ := hgb
  have hg_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hcop_nat : Nat.Coprime a'.natAbs b'.natAbs := by
    have ha_abs : a.natAbs = g * a'.natAbs := by
      rw [ha', Int.natAbs_mul, Int.natAbs_natCast]
    have hb_abs : b.natAbs = g * b'.natAbs := by
      rw [hb', Int.natAbs_mul, Int.natAbs_natCast]
    have h1 : Nat.gcd (g * a'.natAbs) (g * b'.natAbs) = g := by
      change Nat.gcd (g * a'.natAbs) (g * b'.natAbs) = Nat.gcd a.natAbs b.natAbs
      rw [ha_abs, hb_abs]
    rw [Nat.gcd_mul_left] at h1
    have hmul1 : g * (Nat.gcd a'.natAbs b'.natAbs) = g * 1 := by simpa using h1
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul1
  have heq' : a' ^ 2 = d * b' ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg_ne)
    calc (g : ℤ) ^ 2 * a' ^ 2 = ((g : ℤ) * a') ^ 2 := by ring
      _ = d * ((g : ℤ) * b') ^ 2 := by rw [← ha', ← hb']; exact heq
      _ = (g : ℤ) ^ 2 * (d * b' ^ 2) := by ring
  have hdvd_nat : b'.natAbs ^ 2 ∣ a'.natAbs ^ 2 := by
    have hdvd_int : b' ^ 2 ∣ a' ^ 2 := ⟨d, by linarith⟩
    have := Int.natAbs_dvd_natAbs.mpr hdvd_int
    simpa [Int.natAbs_pow] using this
  have hb'_one : b'.natAbs = 1 := by
    have hcop_sq : Nat.Coprime (b'.natAbs ^ 2) (a'.natAbs ^ 2) := hcop_nat.symm.pow 2 2
    have hsq_dvd_one : b'.natAbs ^ 2 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl (b'.natAbs ^ 2)) hdvd_nat
      simpa [hcop_sq.gcd_eq_one] using this
    have hsq_one : b'.natAbs ^ 2 = 1 := Nat.eq_one_of_dvd_one hsq_dvd_one
    have hmul_one : b'.natAbs * b'.natAbs = 1 := by simpa [sq] using hsq_one
    exact Nat.eq_one_of_mul_eq_one_left hmul_one
  have hb'_sq : b' ^ 2 = 1 := by
    have : (b'.natAbs : ℤ) ^ 2 = 1 := by rw [hb'_one]; norm_num
    simpa [Int.natAbs_sq] using this
  rw [hb'_sq, mul_one] at heq'
  exact ⟨a', by linarith⟩

/-- When `¬ IsSquare d`, a canonical point `(x, y)` on `S_d(ℚ)` lies off all ten geometric
`(-1)`-curves if and only if `0 < x₂ ∧ 0 < y₀ ∧ x₀ ≠ x₁`. -/
theorem offLines_iff_pos_coords {d : ℤ} (hd : ¬ IsSquare d)
    {x : ℤ × ℤ × ℤ} {y : ℤ × ℤ}
    (hx : IsCanon3 x) (hy : IsCanon2 y) (hsurf : OnSurface d x y) :
    OffExceptional d x y ↔ 0 < x.2.2 ∧ 0 < y.1 ∧ x.1 ≠ x.2.1 := by
  unfold OffExceptional OnSurface detCubic Q0 Q1 at *
  constructor
  · rintro ⟨hQ, hC⟩
    have hy1_ne : y.1 ≠ 0 := by
      intro hy0
      apply hC
      simp [hy0]
    have hy1_pos : 0 < y.1 := by
      rcases hy.2 with hpos | ⟨hy0, _⟩
      · exact hpos
      · exact (hy1_ne hy0).elim
    have hx2_ne : x.2.2 ≠ 0 := by
      intro hx20
      have hQ10 : x.2.2 * (x.1 - x.2.1) = 0 := by simp [hx20]
      have hQ00 : x.1 * x.2.1 - d * x.2.2 ^ 2 = 0 := by
        have : y.1 * (x.1 * x.2.1 - d * x.2.2 ^ 2) = 0 := by
          rw [hQ10, mul_zero, add_zero] at hsurf
          exact hsurf
        exact (mul_eq_zero.mp this).resolve_left hy1_ne
      exact hQ ⟨hQ00, hQ10⟩
    have hx2_pos : 0 < x.2.2 := by
      rcases hx.2 with hpos | ⟨hx20, _⟩
      · exact hpos
      · exact (hx2_ne hx20).elim
    have hneq : x.1 ≠ x.2.1 := by
      intro heq
      have hQ00 : x.1 * x.2.1 - d * x.2.2 ^ 2 = 0 := by
        have : y.1 * (x.1 * x.2.1 - d * x.2.2 ^ 2) = 0 := by
          have hsub : x.1 - x.2.1 = 0 := sub_eq_zero.mpr heq
          rw [hsub, mul_zero, mul_zero, add_zero] at hsurf
          exact hsurf
        exact (mul_eq_zero.mp this).resolve_left hy1_ne
      rw [heq] at hQ00
      exact hd (@isSquare_of_mul_sq_eq_sq d x.2.1 x.2.2 hx2_ne (by linarith))
    exact ⟨hx2_pos, hy1_pos, hneq⟩
  · rintro ⟨hx2_pos, hy1_pos, hneq⟩
    refine ⟨?_, ?_⟩
    · intro hboth
      have : x.2.2 * (x.1 - x.2.1) = 0 := hboth.2
      rcases mul_eq_zero.mp this with hx20 | hsub0
      · omega
      · exact hneq (sub_eq_zero.mp hsub0)
    · intro hC0
      have hdy : d * y.1 ^ 2 - y.2 ^ 2 = 0 := by
        have h2y : 2 * y.1 ≠ 0 := by omega
        have : (2 * y.1) * (d * y.1 ^ 2 - y.2 ^ 2) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left h2y
      exact hd (isSquare_of_mul_sq_eq_sq (by omega : y.1 ≠ 0) (by linarith))

/-! ### Peyre's Tamagawa Constant for Non-Split `(1, 1, 2)` Quintic Del Pezzo Surfaces -/


end QuinticDelPezzoManin
