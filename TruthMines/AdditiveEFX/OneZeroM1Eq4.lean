/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.OneZeroGeneral
public import TruthMines.AdditiveEFX.OneZeroM1Eq4PartA
public import TruthMines.AdditiveEFX.OneZeroM1Eq4PartB
public import TruthMines.AdditiveEFX.OneZeroM1Eq4PartC1
public import TruthMines.AdditiveEFX.OneZeroM1Eq4PartC2
public import TruthMines.AdditiveEFX.OneZeroM1Eq4Aux

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

/-!
# Complete `M₁ = 4, ∀ M₂ ≥ 4` Existence Theorem (`m 0 = 1`, `|A| = 2`)

Combines the balanced-pair `A`-dominance certificate (`b2_pair_efx0_or_alpha_A_gt`),
the two `A`-only Walrasian spillover allocations at `d = 0` and `d = 1`
(`twoCoal_A_walrasian_spillover`), the `(2, 2, 0)` two-slot dichotomy
(`b2_two_slot_sharp_dichotomy`), and the `(2, 1, 1)` balanced-3-slot dichotomy
(`b2_bal3_sharp_dichotomy`) with the reflective `Int` Farkas obstruction modules to prove
complete `IsTypeCountEFX0` existence for `M₁ = 4` and all `M₂ ≥ 4`.
-/

private lemma int_gap {D : ℤ} (hD : 0 < D) (x y : ℕ) :
    IntGap D ((x : ℤ) * D) ((y : ℤ) * D) := by
  rcases lt_trichotomy x y with h | rfl | h
  · right; left
    have h1 : ((x : ℤ) + 1) * D ≤ (y : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD)
    linarith
  · left; rfl
  · right; right
    have h1 : ((y : ℤ) + 1) * D ≤ (x : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD)
    linarith

private lemma wfz_of_water_prio
    {w : Fin 4 → Fin 3 → ℤ}
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    {D : ℤ} (hD : 0 < D) {P : Fin 4 → ℤ} {c : Fin 4 → ℕ} {M₂ : ℕ}
    (hc_sum : c 0 + c 1 + c 2 + c 3 = M₂)
    (hc_water : ∀ i j : Fin 4, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D)
    (hc_prio : ∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) :
    WFZ D (P 0) (P 1) (P 2) (P 3)
      ((c 0 : ℤ) * D) ((c 1 : ℤ) * D) ((c 2 : ℤ) * D) ((c 3 : ℤ) * D) ((M₂ : ℤ) * D) := by
  have hnn : ∀ i : Fin 4, 0 ≤ (c i : ℤ) * D := fun i =>
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD)
  have hsumD : (c 0 : ℤ) * D + (c 1 : ℤ) * D + (c 2 : ℤ) * D + (c 3 : ℤ) * D = (M₂ : ℤ) * D := by
    have : (c 0 : ℤ) + (c 1 : ℤ) + (c 2 : ℤ) + (c 3 : ℤ) = (M₂ : ℤ) := by exact_mod_cast hc_sum
    calc (c 0 : ℤ) * D + (c 1 : ℤ) * D + (c 2 : ℤ) * D + (c 3 : ℤ) * D
        = ((c 0 : ℤ) + (c 1 : ℤ) + (c 2 : ℤ) + (c 3 : ℤ)) * D := by ring
      _ = (M₂ : ℤ) * D := by rw [this]
  have h0_or_D : ∀ i : Fin 4, (c i : ℤ) * D = 0 ∨ D ≤ (c i : ℤ) * D := by
    intro i
    rcases Nat.eq_zero_or_pos (c i) with h0 | hpos
    · left; simp [h0]
    · right
      have h1 : (1 : ℤ) * D ≤ (c i : ℤ) * D :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD)
      linarith
  have hpos_of_D : ∀ j : Fin 4, D ≤ (c j : ℤ) * D → 1 ≤ c j := by
    intro j hDj
    by_contra hlt
    have hz : c j = 0 := by omega
    simp [hz] at hDj; omega
  have hsubD : ∀ j : Fin 4, 1 ≤ c j → ((c j - 1 : ℕ) : ℤ) * D = (c j : ℤ) * D - D := by
    intro j hcj
    have : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
    rw [this]; ring
  have hwt : ∀ i j : Fin 4, 1 ≤ c j → P j + (c j : ℤ) * D - D ≤ P i + (c i : ℤ) * D := by
    intro i j hcj
    have hw := hc_water i j hcj
    rw [hsubD j hcj] at hw; linarith
  have hpr : ∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
      P j + (c j : ℤ) * D - D < P i + (c i : ℤ) * D := by
    intro i j hi hj hcj
    have hp := hc_prio i j hi hj hcj
    rw [hsubD j hcj] at hp; linarith
  refine ⟨hnn 0, hnn 1, hnn 2, hnn 3, hsumD,
    h0_or_D 0, h0_or_D 1, h0_or_D 2, h0_or_D 3, ?_, ?_, ?_, ?_⟩
  · intro hD0
    have hc0 := hpos_of_D 0 hD0
    exact ⟨hwt 1 0 hc0, hpr 2 0 h2B (le_of_lt h0A) hc0, hpr 3 0 h3B (le_of_lt h0A) hc0⟩
  · intro hD1
    have hc1 := hpos_of_D 1 hD1
    exact ⟨hwt 0 1 hc1, hpr 2 1 h2B (le_of_lt h1A) hc1, hpr 3 1 h3B (le_of_lt h1A) hc1⟩
  · intro hD2
    have hc2 := hpos_of_D 2 hD2
    exact ⟨hwt 0 2 hc2, hwt 1 2 hc2, hwt 3 2 hc2⟩
  · intro hD3
    have hc3 := hpos_of_D 3 hD3
    exact ⟨hwt 0 3 hc3, hwt 1 3 hc3, hwt 2 3 hc3⟩

private lemma wfz_swap01 {D p0 p1 p2 p3 c0 c1 c2 c3 M2D : ℤ}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) :
    WFZ D p1 p0 p2 p3 c1 c0 c2 c3 M2D := by
  rcases hw with ⟨n0, n1, n2, n3, hs, o0, o1, o2, o3, w0, w1, w2, w3⟩
  refine ⟨n1, n0, n2, n3, by omega, o1, o0, o2, o3, w1, w0, ?_, ?_⟩
  · intro h; rcases w2 h with ⟨a, b, c⟩; exact ⟨b, a, c⟩
  · intro h; rcases w3 h with ⟨a, b, c⟩; exact ⟨b, a, c⟩

private lemma wfz_swap23 {D p0 p1 p2 p3 c0 c1 c2 c3 M2D : ℤ}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) :
    WFZ D p0 p1 p3 p2 c0 c1 c3 c2 M2D := by
  rcases hw with ⟨n0, n1, n2, n3, hs, o0, o1, o2, o3, w0, w1, w2, w3⟩
  refine ⟨n0, n1, n3, n2, by omega, o0, o1, o3, o2, ?_, ?_, w3, w2⟩
  · intro h; rcases w0 h with ⟨a, b, c⟩; exact ⟨a, c, b⟩
  · intro h; rcases w1 h with ⟨a, b, c⟩; exact ⟨a, c, b⟩

private lemma m4_wA0_swap23
    {D a0 a1 a2 a3 b0 b1 b2 b3 p0_0 p0_1 p0_2 p0_3 c0_0 c0_1 c0_2 c0_3 : ℤ}
    (h : M4WA0PrunedZ D a0 a1 a2 a3 b0 b1 b2 b3 p0_0 p0_1 p0_2 p0_3 c0_0 c0_1 c0_2 c0_3) :
    M4WA0PrunedZ D a0 a1 a3 a2 b0 b1 b3 b2 p0_0 p0_1 p0_3 p0_2 c0_0 c0_1 c0_3 c0_2 := by
  rcases h with ⟨z1, z2, z3, z4, z5, z6, z7, o1 | o2 | o3 | o4 | o5 | o6⟩ |
                ⟨z1, z2, z3, z4, z5, z6, z7, o1 | o2 | o3 | o4 | o5 | o6⟩
  · exact Or.inl ⟨z1, z2, z3, z5, z4, z6, z7, Or.inl o1⟩
  · exact Or.inl ⟨z1, z2, z3, z5, z4, z6, z7, Or.inr (Or.inl o2)⟩
  · exact Or.inl ⟨z1, z2, z3, z5, z4, z6, z7, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl o3))))⟩
  · exact Or.inl ⟨z1, z2, z3, z5, z4, z6, z7, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr o4))))⟩
  · exact Or.inl ⟨z1, z2, z3, z5, z4, z6, z7, Or.inr (Or.inr (Or.inl o5))⟩
  · exact Or.inl ⟨z1, z2, z3, z5, z4, z6, z7, Or.inr (Or.inr (Or.inr (Or.inl o6)))⟩
  · exact Or.inr ⟨z1, z2, z3, z5, z4, z6, z7, Or.inl o1⟩
  · exact Or.inr ⟨z1, z2, z3, z5, z4, z6, z7, Or.inr (Or.inl o2)⟩
  · exact Or.inr ⟨z1, z2, z3, z5, z4, z6, z7, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl o3))))⟩
  · exact Or.inr ⟨z1, z2, z3, z5, z4, z6, z7, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr o4))))⟩
  · exact Or.inr ⟨z1, z2, z3, z5, z4, z6, z7, Or.inr (Or.inr (Or.inl o5))⟩
  · exact Or.inr ⟨z1, z2, z3, z5, z4, z6, z7, Or.inr (Or.inr (Or.inr (Or.inl o6)))⟩

private lemma m4_wA1_swap23
    {D a0 a1 a2 a3 b0 b1 p1_0 p1_1 p1_2 p1_3 c1_0 c1_1 c1_2 c1_3 : ℤ}
    (h : M4WA1PrunedZ D a0 a1 a2 a3 b0 b1 p1_0 p1_1 p1_2 p1_3 c1_0 c1_1 c1_2 c1_3) :
    M4WA1PrunedZ D a0 a1 a3 a2 b0 b1 p1_0 p1_1 p1_3 p1_2 c1_0 c1_1 c1_3 c1_2 := by
  rcases h with ⟨w1, w2, w3, w4, w5, w6, w7, o1 | o2 | o3 | o4⟩ |
                ⟨w1, w2, w3, w4, w5, w6, w7, o1 | o2 | o3 | o4⟩
  · exact Or.inl ⟨w1, w2, w3, w5, w4, w6, w7, Or.inl o1⟩
  · exact Or.inl ⟨w1, w2, w3, w5, w4, w6, w7, Or.inr (Or.inl o2)⟩
  · exact Or.inl ⟨w1, w2, w3, w5, w4, w6, w7, Or.inr (Or.inr (Or.inr o3))⟩
  · exact Or.inl ⟨w1, w2, w3, w5, w4, w6, w7, Or.inr (Or.inr (Or.inl o4))⟩
  · exact Or.inr ⟨w1, w2, w3, w5, w4, w6, w7, Or.inl o1⟩
  · exact Or.inr ⟨w1, w2, w3, w5, w4, w6, w7, Or.inr (Or.inl o2)⟩
  · exact Or.inr ⟨w1, w2, w3, w5, w4, w6, w7, Or.inr (Or.inr (Or.inr o3))⟩
  · exact Or.inr ⟨w1, w2, w3, w5, w4, w6, w7, Or.inr (Or.inr (Or.inl o4))⟩

set_option maxHeartbeats 1600000 in
private lemma m4_extract_wA0
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    {M₂ : ℕ}
    (hno : ¬ ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then 4 else M₂) x ∧
      IsTypeCountEFX0 w x) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    ∃ (P : Fin 4 → ℤ) (c : Fin 4 → ℕ),
      WFZ D (P 0) (P 1) (P 2) (P 3)
        ((c 0 : ℤ) * D) ((c 1 : ℤ) * D) ((c 2 : ℤ) * D) ((c 3 : ℤ) * D) ((M₂ : ℤ) * D) ∧
      M4WA0PrunedZ D
        (w 0 0 * σ 0) (w 1 0 * σ 1) (w 2 0 * σ 2) (w 3 0 * σ 3)
        (w 0 1 * σ 0) (w 1 1 * σ 1) (w 2 1 * σ 2) (w 3 1 * σ 3)
        (P 0) (P 1) (P 2) (P 3)
        ((c 0 : ℤ) * D) ((c 1 : ℤ) * D) ((c 2 : ℤ) * D) ((c 3 : ℤ) * D) := by
  intro σ D
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  rcases twoCoal_A_walrasian_spillover hpos h0A h1A h2B h3B (M₁ := 4) (d := 0) (by omega) M₂ with
    hx | ⟨u_hi, u_lo, P, c, hu_pair, hΔ, hPhi, hPlo, hP2, hP3, hPhi_pos, hPlo_ge,
      hc_sum, hc_water, hc_prio, _, hobs⟩
  · exact False.elim (hno hx)
  have hc_sum01 : c 0 + c 1 + c 2 + c 3 = M₂ := by
    rcases hu_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hwf := wfz_of_water_prio h0A h1A h2B h3B hD_pos hc_sum01 hc_water hc_prio
  have hu_hi_21 : w u_hi 2 ≤ w u_hi 1 := by
    rcases hu_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact le_of_lt h0A; exact le_of_lt h1A]
  have hobs_clean :
      ((c u_lo : ℤ) * D = 0 ∧ w u_hi 0 * σ u_hi + (c u_hi : ℤ) * D < 3 * (w u_hi 1 * σ u_hi)) ∨
      (D ≤ (c u_hi : ℤ) * D ∧ w u_lo 0 * σ u_lo < D ∧
        4 * (w u_lo 1 * σ u_lo) + (c u_lo : ℤ) * D < (c u_hi : ℤ) * D) ∨
      ((c u_lo : ℤ) * D = 0 ∧ (c 2 : ℤ) * D < 3 * (w 2 1 * σ 2)) ∨
      (D ≤ (c u_hi : ℤ) * D ∧ (c 2 : ℤ) * D < w 2 0 * σ 2 + (c u_hi : ℤ) * D - D) ∨
      ((c u_lo : ℤ) * D = 0 ∧ (c 3 : ℤ) * D < 3 * (w 3 1 * σ 3)) ∨
      (D ≤ (c u_hi : ℤ) * D ∧ (c 3 : ℤ) * D < w 3 0 * σ 3 + (c u_hi : ℤ) * D - D) := by
    rcases hobs with ⟨hclo0, _, h1⟩ | ⟨_, h2⟩ | ⟨_, h10, _⟩ | ⟨hchi1, hlo02, h4⟩ |
        ⟨b, hb23, ⟨hclo0, _, h5a⟩ | h5b | ⟨h10, _⟩ | ⟨hchi1, h5d⟩⟩
    · left
      refine ⟨by simp [hclo0], ?_⟩
      have hm := mul_lt_mul_of_pos_right h1 (hσ_pos u_hi)
      have hlhs : (w u_hi 0 + (0 : ℤ) * w u_hi 1 + (c u_hi : ℤ) * w u_hi 2) * σ u_hi =
          w u_hi 0 * σ u_hi + (c u_hi : ℤ) * D := by
        calc (w u_hi 0 + (0 : ℤ) * w u_hi 1 + (c u_hi : ℤ) * w u_hi 2) * σ u_hi
            = w u_hi 0 * σ u_hi + (c u_hi : ℤ) * (w u_hi 2 * σ u_hi) := by ring
          _ = w u_hi 0 * σ u_hi + (c u_hi : ℤ) * D := by rw [hσD u_hi]
      change (w u_hi 0 + (0 : ℤ) * w u_hi 1 + (c u_hi : ℤ) * w u_hi 2) * σ u_hi <
        ((3 : ℕ) : ℤ) * w u_hi 1 * σ u_hi at hm
      rw [hlhs] at hm; norm_num at hm; linarith
    · exfalso
      have hw1 := hpos u_lo 1; have hw2 := hpos u_lo 2
      have hnn : (0 : ℤ) ≤ (c u_lo : ℤ) := Nat.cast_nonneg _
      change ((4 : ℕ) : ℤ) * w u_lo 1 + (c u_lo : ℤ) * w u_lo 2 < (0 : ℤ) * w u_lo 1 at h2
      nlinarith
    · omega
    · right; left
      have hD_chi : D ≤ (c u_hi : ℤ) * D := by
        have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c u_hi : ℤ)) (le_of_lt hD_pos)
        linarith
      have ha_lt : w u_lo 0 * σ u_lo < D := by
        rw [← hσD u_lo]; exact mul_lt_mul_of_pos_right hlo02 (hσ_pos u_lo)
      have hm := mul_lt_mul_of_pos_right h4 (hσ_pos u_lo)
      change (((4 : ℕ) : ℤ) * w u_lo 1 + (c u_lo : ℤ) * w u_lo 2) * σ u_lo <
        ((0 : ℤ) * w u_lo 1 + (c u_hi : ℤ) * w u_lo 2) * σ u_lo at hm
      have hl : (((4 : ℕ) : ℤ) * w u_lo 1 + (c u_lo : ℤ) * w u_lo 2) * σ u_lo =
          4 * (w u_lo 1 * σ u_lo) + (c u_lo : ℤ) * D := by
        calc (((4 : ℕ) : ℤ) * w u_lo 1 + (c u_lo : ℤ) * w u_lo 2) * σ u_lo
            = 4 * (w u_lo 1 * σ u_lo) + (c u_lo : ℤ) * (w u_lo 2 * σ u_lo) := by norm_num; ring
          _ = 4 * (w u_lo 1 * σ u_lo) + (c u_lo : ℤ) * D := by rw [hσD u_lo]
      have hr : ((0 : ℤ) * w u_lo 1 + (c u_hi : ℤ) * w u_lo 2) * σ u_lo = (c u_hi : ℤ) * D := by
        calc ((0 : ℤ) * w u_lo 1 + (c u_hi : ℤ) * w u_lo 2) * σ u_lo
            = (c u_hi : ℤ) * (w u_lo 2 * σ u_lo) := by ring
          _ = (c u_hi : ℤ) * D := by rw [hσD u_lo]
      rw [hl, hr] at hm
      exact ⟨hD_chi, ha_lt, hm⟩
    · have hm := mul_lt_mul_of_pos_right h5a (hσ_pos b)
      change (c b : ℤ) * w b 2 * σ b < ((3 : ℕ) : ℤ) * w b 1 * σ b at hm
      rw [mul_assoc, hσD b] at hm; norm_num at hm
      rcases hb23 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨by simp [hclo0], by linarith⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hclo0], by linarith⟩))))
    · exfalso
      change (c b : ℤ) * w b 2 < (0 : ℤ) * w b 1 + (c u_hi : ℤ) * w b 2 at h5b
      rw [zero_mul, zero_add] at h5b
      have hlt_c : (c b : ℤ) < (c u_hi : ℤ) :=
        lt_of_mul_lt_mul_right h5b (le_of_lt (hpos b 2))
      have hchi1 : 1 ≤ c u_hi := by omega
      have hb_12 : w b 1 < w b 2 := by rcases hb23 with rfl | rfl <;> assumption
      have hPb0 : P b = 0 := by rcases hb23 with rfl | rfl <;> assumption
      have hpr := hc_prio b u_hi hb_12 hu_hi_21 hchi1
      change P u_hi + ((c u_hi - 1 : ℕ) : ℤ) * D + 1 ≤ P b + (c b : ℤ) * D at hpr
      rw [hPb0, zero_add] at hpr
      have hle_D : (c b : ℤ) * D ≤ ((c u_hi - 1 : ℕ) : ℤ) * D :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
      linarith
    · omega
    · have hD_chi : D ≤ (c u_hi : ℤ) * D := by
        have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c u_hi : ℤ)) (le_of_lt hD_pos)
        linarith
      have hm := mul_lt_mul_of_pos_right h5d (hσ_pos b)
      change (c b : ℤ) * w b 2 * σ b <
        (w b 0 + (0 : ℤ) * w b 1 + ((c u_hi - 1 : ℕ) : ℤ) * w b 2) * σ b at hm
      have hc_sub : ((c u_hi - 1 : ℕ) : ℤ) = (c u_hi : ℤ) - 1 := by omega
      rw [mul_assoc, hσD b, hc_sub] at hm
      have hr : (w b 0 + (0 : ℤ) * w b 1 + ((c u_hi : ℤ) - 1) * w b 2) * σ b =
          w b 0 * σ b + (c u_hi : ℤ) * D - D := by
        calc (w b 0 + (0 : ℤ) * w b 1 + ((c u_hi : ℤ) - 1) * w b 2) * σ b
            = w b 0 * σ b + ((c u_hi : ℤ) - 1) * (w b 2 * σ b) := by ring
          _ = w b 0 * σ b + (c u_hi : ℤ) * D - D := by rw [hσD b]; ring
      rw [hr] at hm
      rcases hb23 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hD_chi, hm⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hD_chi, hm⟩))))
  refine ⟨P, c, hwf, ?_⟩
  change w u_lo 0 * σ u_lo - ((4 : ℤ) - 2 * (0 : ℤ)) * (w u_lo 1 * σ u_lo) ≤
    w u_hi 0 * σ u_hi - ((4 : ℤ) - 2 * (0 : ℤ)) * (w u_hi 1 * σ u_hi) at hΔ
  change P u_hi = min (w u_hi 0 * σ u_hi + (0 : ℤ) * (w u_hi 1 * σ u_hi))
    (((4 : ℕ) : ℤ) * (w u_lo 1 * σ u_lo) + w u_hi 0 * σ u_hi -
      ((4 : ℤ) - 2 * (0 : ℤ)) * (w u_hi 1 * σ u_hi)) at hPhi
  change P u_lo = min (((4 : ℕ) : ℤ) * (w u_lo 1 * σ u_lo))
    (w u_hi 0 * σ u_hi + (0 : ℤ) * (w u_hi 1 * σ u_hi) +
      ((4 : ℕ) : ℤ) * (w u_lo 1 * σ u_lo) -
      (w u_lo 0 * σ u_lo + (0 : ℤ) * (w u_lo 1 * σ u_lo))) at hPlo
  change ((4 : ℕ) : ℤ) * D ≤ P u_lo at hPlo_ge
  norm_num at hΔ hPhi hPlo hPlo_ge
  rcases hu_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨by linarith, hPhi, hPlo, hP2, hP3, hPhi_pos, hPlo_ge, hobs_clean⟩
  · exact Or.inr ⟨by linarith, hPhi, hPlo, hP2, hP3, hPhi_pos, hPlo_ge, hobs_clean⟩

set_option maxHeartbeats 1600000 in
private lemma m4_extract_wA1
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2))
    (hpair :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      let D : ℤ := ∏ l : Fin 4, w l 2
      (w 0 1 * σ 0 < w 0 0 * σ 0 ∧ D < w 0 0 * σ 0 ∧
        2 * (w 0 1 * σ 0 - D) + w 2 0 * σ 2 < w 0 0 * σ 0 ∧
        2 * (w 0 1 * σ 0 - D) + w 3 0 * σ 3 < w 0 0 * σ 0) ∨
      (w 1 1 * σ 1 < w 1 0 * σ 1 ∧ D < w 1 0 * σ 1 ∧
        2 * (w 1 1 * σ 1 - D) + w 2 0 * σ 2 < w 1 0 * σ 1 ∧
        2 * (w 1 1 * σ 1 - D) + w 3 0 * σ 3 < w 1 0 * σ 1))
    (hn0 :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      let D : ℤ := ∏ l : Fin 4, w l 2
      (w 0 1 * σ 0 < w 0 0 * σ 0 ∧ D < w 0 0 * σ 0 ∧ w 1 1 * σ 1 < w 1 0 * σ 1 ∧ D < w 1 0 * σ 1) ∨
      (w 0 1 * σ 0 < w 0 0 * σ 0 ∧ D < w 0 0 * σ 0 ∧ w 2 1 * σ 2 < w 2 0 * σ 2 ∧ D < w 2 0 * σ 2) ∨
      (w 0 1 * σ 0 < w 0 0 * σ 0 ∧ D < w 0 0 * σ 0 ∧ w 3 1 * σ 3 < w 3 0 * σ 3 ∧ D < w 3 0 * σ 3) ∨
      (w 1 1 * σ 1 < w 1 0 * σ 1 ∧ D < w 1 0 * σ 1 ∧ w 2 1 * σ 2 < w 2 0 * σ 2 ∧ D < w 2 0 * σ 2) ∨
      (w 1 1 * σ 1 < w 1 0 * σ 1 ∧ D < w 1 0 * σ 1 ∧ w 3 1 * σ 3 < w 3 0 * σ 3 ∧ D < w 3 0 * σ 3) ∨
      (w 2 1 * σ 2 < w 2 0 * σ 2 ∧ D < w 2 0 * σ 2 ∧ w 3 1 * σ 3 < w 3 0 * σ 3 ∧ D < w 3 0 * σ 3))
    {M₂ : ℕ} (hM₂ : 4 ≤ M₂)
    (hno : ¬ ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then 4 else M₂) x ∧
      IsTypeCountEFX0 w x) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    ∃ (P : Fin 4 → ℤ) (c : Fin 4 → ℕ),
      WFZ D (P 0) (P 1) (P 2) (P 3)
        ((c 0 : ℤ) * D) ((c 1 : ℤ) * D) ((c 2 : ℤ) * D) ((c 3 : ℤ) * D) ((M₂ : ℤ) * D) ∧
      M4WA1PrunedZ D
        (w 0 0 * σ 0) (w 1 0 * σ 1) (w 2 0 * σ 2) (w 3 0 * σ 3)
        (w 0 1 * σ 0) (w 1 1 * σ 1)
        (P 0) (P 1) (P 2) (P 3)
        ((c 0 : ℤ) * D) ((c 1 : ℤ) * D) ((c 2 : ℤ) * D) ((c 3 : ℤ) * D) := by
  intro σ D
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  have hα_pos : ∀ i : Fin 4, 0 < w i 0 * σ i := fun i => mul_pos (hpos i 0) (hσ_pos i)
  have hβ0 : D < w 0 1 * σ 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h0A (hσ_pos 0)
  have hβ1 : D < w 1 1 * σ 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1A (hσ_pos 1)
  rcases twoCoal_A_walrasian_spillover hpos h0A h1A h2B h3B (M₁ := 4) (d := 1) (by omega) M₂ with
    hx | ⟨u_hi, u_lo, P, c, hu_pair, hΔ, hPhi, hPlo, hP2, hP3, hPhi_pos, hPlo_ge,
      hc_sum, hc_water, hc_prio, _, hobs⟩
  · exact False.elim (hno hx)
  have hc_sum01 : c 0 + c 1 + c 2 + c 3 = M₂ := by
    rcases hu_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hwf := wfz_of_water_prio h0A h1A h2B h3B hD_pos hc_sum01 hc_water hc_prio
  change w u_lo 0 * σ u_lo - ((4 : ℤ) - 2 * (1 : ℤ)) * (w u_lo 1 * σ u_lo) ≤
    w u_hi 0 * σ u_hi - ((4 : ℤ) - 2 * (1 : ℤ)) * (w u_hi 1 * σ u_hi) at hΔ
  change P u_hi = min (w u_hi 0 * σ u_hi + (1 : ℤ) * (w u_hi 1 * σ u_hi))
    (((3 : ℕ) : ℤ) * (w u_lo 1 * σ u_lo) + w u_hi 0 * σ u_hi -
      ((4 : ℤ) - 2 * (1 : ℤ)) * (w u_hi 1 * σ u_hi)) at hPhi
  change P u_lo = min (((3 : ℕ) : ℤ) * (w u_lo 1 * σ u_lo))
    (w u_hi 0 * σ u_hi + (1 : ℤ) * (w u_hi 1 * σ u_hi) +
      ((3 : ℕ) : ℤ) * (w u_lo 1 * σ u_lo) -
      (w u_lo 0 * σ u_lo + (1 : ℤ) * (w u_lo 1 * σ u_lo))) at hPlo
  change ((3 : ℕ) : ℤ) * D ≤ P u_lo at hPlo_ge
  simp only [one_mul] at hPhi hPlo
  norm_num at hΔ hPhi hPlo hPlo_ge
  have hβ_hi : D < w u_hi 1 * σ u_hi := by rcases hu_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hβ_lo : D < w u_lo 1 * σ u_lo := by rcases hu_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hu_hi_21 : w u_hi 2 ≤ w u_hi 1 := by
    rcases hu_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact le_of_lt h0A; exact le_of_lt h1A]
  have hu_lo_21 : w u_lo 2 ≤ w u_lo 1 := by
    rcases hu_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact le_of_lt h1A; exact le_of_lt h0A]
  have hPhi_gt_D : D < P u_hi := by
    rw [hPhi]
    rcases min_choice (w u_hi 0 * σ u_hi + w u_hi 1 * σ u_hi)
      (3 * (w u_lo 1 * σ u_lo) + w u_hi 0 * σ u_hi - 2 * (w u_hi 1 * σ u_hi)) with hm | hm
    · rw [hm]; linarith [hα_pos u_hi, hβ_hi]
    · rw [hm]; linarith [hα_pos u_lo, hβ_lo, hΔ]
  have hchi_lt_cb : ∀ b : Fin 4, (b = 2 ∨ b = 3) → 1 ≤ c u_hi → c u_hi + 1 ≤ c b := by
    intro b hb23 hchi1
    have hb_12 : w b 1 < w b 2 := by rcases hb23 with rfl | rfl <;> assumption
    have hPb0 : P b = 0 := by rcases hb23 with rfl | rfl <;> assumption
    have hpr := hc_prio b u_hi hb_12 hu_hi_21 hchi1
    change P u_hi + ((c u_hi - 1 : ℕ) : ℤ) * D + 1 ≤ P b + (c b : ℤ) * D at hpr
    rw [hPb0, zero_add] at hpr
    have hsub : ((c u_hi - 1 : ℕ) : ℤ) * D = (c u_hi : ℤ) * D - D := by
      have : ((c u_hi - 1 : ℕ) : ℤ) = (c u_hi : ℤ) - 1 := by omega
      rw [this]; ring
    rw [hsub] at hpr
    have hltD : (c u_hi : ℤ) * D < (c b : ℤ) * D := by linarith
    have hlt : (c u_hi : ℤ) < (c b : ℤ) := lt_of_mul_lt_mul_right hltD (le_of_lt hD_pos)
    omega
  have hobs_clean :
      ((c u_hi : ℤ) * D = 0 ∧ 3 * (w u_lo 1 * σ u_lo) + (c u_lo : ℤ) * D < w u_lo 0 * σ u_lo) ∨
      (D ≤ (c u_hi : ℤ) * D ∧ w u_lo 0 * σ u_lo < D ∧
        3 * (w u_lo 1 * σ u_lo) + (c u_lo : ℤ) * D < w u_lo 1 * σ u_lo + (c u_hi : ℤ) * D) ∨
      (c 2 : ℤ) * D < w 2 0 * σ 2 + (c u_hi : ℤ) * D ∨
      (c 3 : ℤ) * D < w 3 0 * σ 3 + (c u_hi : ℤ) * D := by
    rcases hobs with ⟨_, _, h1⟩ | ⟨_, h2⟩ | ⟨hchi0, _, h3⟩ | ⟨hchi1, hlo02, h4⟩ |
        ⟨b, hb23, ⟨hclo0, _, h5a⟩ | h5b | ⟨_, h5c⟩ | ⟨hchi1, h5d⟩⟩
    · exfalso
      change w u_hi 0 + (1 : ℤ) * w u_hi 1 + (c u_hi : ℤ) * w u_hi 2 <
        ((2 : ℕ) : ℤ) * w u_hi 1 at h1
      have hα_lt_β : w u_hi 0 * σ u_hi < w u_hi 1 * σ u_hi := by
        have hm := mul_lt_mul_of_pos_right h1 (hσ_pos u_hi)
        have hnn : 0 ≤ (c u_hi : ℤ) * w u_hi 2 * σ u_hi :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos u_hi 2))) (le_of_lt (hσ_pos u_hi))
        norm_num at hm; nlinarith
      dsimp only at hpair hn0
      rcases hu_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hpair with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> linarith
      · rcases hpair with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
        · rcases hn0 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ |
                          ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> linarith
        · linarith
    · exfalso
      change ((3 : ℕ) : ℤ) * w u_lo 1 + (c u_lo : ℤ) * w u_lo 2 < (1 : ℤ) * w u_lo 1 at h2
      have hw1 := hpos u_lo 1; have hw2 := hpos u_lo 2
      have hnn : (0 : ℤ) ≤ (c u_lo : ℤ) := Nat.cast_nonneg _
      norm_num at h2; nlinarith
    · left
      refine ⟨by simp [hchi0], ?_⟩
      change ((3 : ℕ) : ℤ) * w u_lo 1 + (c u_lo : ℤ) * w u_lo 2 <
        w u_lo 0 + ((0 : ℕ) : ℤ) * w u_lo 1 at h3
      have hm := mul_lt_mul_of_pos_right h3 (hσ_pos u_lo)
      have hl : (((3 : ℕ) : ℤ) * w u_lo 1 + (c u_lo : ℤ) * w u_lo 2) * σ u_lo =
          3 * (w u_lo 1 * σ u_lo) + (c u_lo : ℤ) * D := by
        calc (((3 : ℕ) : ℤ) * w u_lo 1 + (c u_lo : ℤ) * w u_lo 2) * σ u_lo
            = 3 * (w u_lo 1 * σ u_lo) + (c u_lo : ℤ) * (w u_lo 2 * σ u_lo) := by norm_num; ring
          _ = 3 * (w u_lo 1 * σ u_lo) + (c u_lo : ℤ) * D := by rw [hσD u_lo]
      rw [hl] at hm; norm_num at hm; linarith
    · right; left
      have hD_chi : D ≤ (c u_hi : ℤ) * D := by
        have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c u_hi : ℤ)) (le_of_lt hD_pos)
        linarith
      have ha_lt : w u_lo 0 * σ u_lo < D := by
        rw [← hσD u_lo]; exact mul_lt_mul_of_pos_right hlo02 (hσ_pos u_lo)
      change ((3 : ℕ) : ℤ) * w u_lo 1 + (c u_lo : ℤ) * w u_lo 2 <
        (1 : ℤ) * w u_lo 1 + (c u_hi : ℤ) * w u_lo 2 at h4
      have hm := mul_lt_mul_of_pos_right h4 (hσ_pos u_lo)
      have hl : (((3 : ℕ) : ℤ) * w u_lo 1 + (c u_lo : ℤ) * w u_lo 2) * σ u_lo =
          3 * (w u_lo 1 * σ u_lo) + (c u_lo : ℤ) * D := by
        calc (((3 : ℕ) : ℤ) * w u_lo 1 + (c u_lo : ℤ) * w u_lo 2) * σ u_lo
            = 3 * (w u_lo 1 * σ u_lo) + (c u_lo : ℤ) * (w u_lo 2 * σ u_lo) := by norm_num; ring
          _ = 3 * (w u_lo 1 * σ u_lo) + (c u_lo : ℤ) * D := by rw [hσD u_lo]
      have hr : ((1 : ℤ) * w u_lo 1 + (c u_hi : ℤ) * w u_lo 2) * σ u_lo =
          w u_lo 1 * σ u_lo + (c u_hi : ℤ) * D := by
        calc ((1 : ℤ) * w u_lo 1 + (c u_hi : ℤ) * w u_lo 2) * σ u_lo
            = w u_lo 1 * σ u_lo + (c u_hi : ℤ) * (w u_lo 2 * σ u_lo) := by ring
          _ = w u_lo 1 * σ u_lo + (c u_hi : ℤ) * D := by rw [hσD u_lo]
      rw [hl, hr] at hm
      exact ⟨hD_chi, ha_lt, hm⟩
    · exfalso
      change (c b : ℤ) * w b 2 < ((2 : ℕ) : ℤ) * w b 1 at h5a
      have hb_12 : w b 1 < w b 2 := by rcases hb23 with rfl | rfl <;> assumption
      have hcb_lt2 : (c b : ℤ) < 2 :=
        lt_of_mul_lt_mul_right (by norm_num at h5a; nlinarith) (le_of_lt (hpos b 2))
      have hcb_le1 : c b ≤ 1 := by omega
      by_cases hchi1 : 1 ≤ c u_hi
      · have := hchi_lt_cb b hb23 hchi1; omega
      · have hchi0 : c u_hi = 0 := by omega
        let b' : Fin 4 := if b = 2 then 3 else 2
        have hcb_sum : c b + c b' = c 2 + c 3 := by
          rcases hb23 with rfl | rfl <;> [rfl; (dsimp [b']; omega)]
        have hcb'_ge3 : 3 ≤ c b' := by omega
        have hPb0 : P b = 0 := by rcases hb23 with rfl | rfl <;> assumption
        have hPb'0 : P b' = 0 := by rcases hb23 with rfl | rfl <;> (dsimp [b']; assumption)
        have hwt := hc_water b b' (by omega)
        change P b' + ((c b' - 1 : ℕ) : ℤ) * D ≤ P b + (c b : ℤ) * D at hwt
        rw [hPb0, hPb'0, zero_add, zero_add] at hwt
        have h2D : 2 * D ≤ ((c b' - 1 : ℕ) : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        have h1D : (c b : ℤ) * D ≤ 1 * D :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        linarith
    · exfalso
      change (c b : ℤ) * w b 2 < (1 : ℤ) * w b 1 + (c u_hi : ℤ) * w b 2 at h5b
      have hb_12 : w b 1 < w b 2 := by rcases hb23 with rfl | rfl <;> assumption
      have hcb_lt : (c b : ℤ) < (c u_hi : ℤ) + 1 :=
        lt_of_mul_lt_mul_right (by nlinarith) (le_of_lt (hpos b 2))
      have hcb_le : c b ≤ c u_hi := by omega
      by_cases hchi1 : 1 ≤ c u_hi
      · have := hchi_lt_cb b hb23 hchi1; omega
      · have hchi0 : c u_hi = 0 := by omega
        have hcb0 : c b = 0 := by omega
        have hPb0 : P b = 0 := by rcases hb23 with rfl | rfl <;> assumption
        have hclo0 : c u_lo = 0 := by
          by_contra hclo_nz
          have hpr := hc_prio b u_lo hb_12 hu_lo_21 (by omega)
          change P u_lo + ((c u_lo - 1 : ℕ) : ℤ) * D + 1 ≤ P b + (c b : ℤ) * D at hpr
          rw [hPb0, hcb0] at hpr; simp only [Nat.cast_zero, zero_mul, add_zero] at hpr
          have hnn : 0 ≤ ((c u_lo - 1 : ℕ) : ℤ) * D :=
            mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
          linarith
        let b' : Fin 4 := if b = 2 then 3 else 2
        have hcb_sum : c b + c b' = c 2 + c 3 := by
          rcases hb23 with rfl | rfl <;> [rfl; (dsimp [b']; omega)]
        have hcb'_ge4 : 4 ≤ c b' := by omega
        have hPb'0 : P b' = 0 := by rcases hb23 with rfl | rfl <;> (dsimp [b']; assumption)
        have hwt := hc_water b b' (by omega)
        change P b' + ((c b' - 1 : ℕ) : ℤ) * D ≤ P b + (c b : ℤ) * D at hwt
        rw [hPb0, hPb'0, hcb0] at hwt; simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hwt
        have h3D : 3 * D ≤ ((c b' - 1 : ℕ) : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        linarith
    · change (c b : ℤ) * w b 2 < w b 0 + ((0 : ℕ) : ℤ) * w b 1 + (c u_hi : ℤ) * w b 2 at h5c
      have hm := mul_lt_mul_of_pos_right h5c (hσ_pos b)
      have hl : (c b : ℤ) * w b 2 * σ b = (c b : ℤ) * D := by rw [mul_assoc, hσD b]
      have hr : (w b 0 + ((0 : ℕ) : ℤ) * w b 1 + (c u_hi : ℤ) * w b 2) * σ b =
          w b 0 * σ b + (c u_hi : ℤ) * D := by
        calc (w b 0 + ((0 : ℕ) : ℤ) * w b 1 + (c u_hi : ℤ) * w b 2) * σ b
            = w b 0 * σ b + (c u_hi : ℤ) * (w b 2 * σ b) := by norm_num; ring
          _ = w b 0 * σ b + (c u_hi : ℤ) * D := by rw [hσD b]
      rw [hl, hr] at hm
      rcases hb23 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl hm))
      · exact Or.inr (Or.inr (Or.inr hm))
    · change (c b : ℤ) * w b 2 <
        w b 0 + (1 : ℤ) * w b 1 + ((c u_hi - 1 : ℕ) : ℤ) * w b 2 at h5d
      have hb_12 : w b 1 < w b 2 := by rcases hb23 with rfl | rfl <;> assumption
      have hc_sub : ((c u_hi - 1 : ℕ) : ℤ) = (c u_hi : ℤ) - 1 := by omega
      rw [hc_sub] at h5d
      have h5c' : (c b : ℤ) * w b 2 < w b 0 + (c u_hi : ℤ) * w b 2 := by linarith
      have hm := mul_lt_mul_of_pos_right h5c' (hσ_pos b)
      rw [mul_assoc, add_mul, mul_assoc, hσD b] at hm
      rcases hb23 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl hm))
      · exact Or.inr (Or.inr (Or.inr hm))
  refine ⟨P, c, hwf, ?_⟩
  rcases hu_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨by linarith, hPhi, hPlo, hP2, hP3, hPhi_pos, hPlo_ge, hobs_clean⟩
  · exact Or.inr ⟨by linarith, hPhi, hPlo, hP2, hP3, hPhi_pos, hPlo_ge, hobs_clean⟩

private lemma hpair_swap01 {D a0 a1 a2 a3 b0 b1 : ℤ}
    (h : (b0 < a0 ∧ D < a0 ∧ 2 * (b0 - D) + a2 < a0 ∧ 2 * (b0 - D) + a3 < a0) ∨
         (b1 < a1 ∧ D < a1 ∧ 2 * (b1 - D) + a2 < a1 ∧ 2 * (b1 - D) + a3 < a1)) :
    (b1 < a1 ∧ D < a1 ∧ 2 * (b1 - D) + a2 < a1 ∧ 2 * (b1 - D) + a3 < a1) ∨
    (b0 < a0 ∧ D < a0 ∧ 2 * (b0 - D) + a2 < a0 ∧ 2 * (b0 - D) + a3 < a0) := h.symm

private lemma hpair_swap23 {D a0 a1 a2 a3 b0 b1 : ℤ}
    (h : (b0 < a0 ∧ D < a0 ∧ 2 * (b0 - D) + a2 < a0 ∧ 2 * (b0 - D) + a3 < a0) ∨
         (b1 < a1 ∧ D < a1 ∧ 2 * (b1 - D) + a2 < a1 ∧ 2 * (b1 - D) + a3 < a1)) :
    (b0 < a0 ∧ D < a0 ∧ 2 * (b0 - D) + a3 < a0 ∧ 2 * (b0 - D) + a2 < a0) ∨
    (b1 < a1 ∧ D < a1 ∧ 2 * (b1 - D) + a3 < a1 ∧ 2 * (b1 - D) + a2 < a1) := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, h2, h4, h3⟩
  · exact Or.inr ⟨h1, h2, h4, h3⟩

private lemma hn0_swap01 {D a0 a1 a2 a3 b0 b1 b2 b3 : ℤ}
    (h : (b0 < a0 ∧ D < a0 ∧ b1 < a1 ∧ D < a1) ∨
         (b0 < a0 ∧ D < a0 ∧ b2 < a2 ∧ D < a2) ∨
         (b0 < a0 ∧ D < a0 ∧ b3 < a3 ∧ D < a3) ∨
         (b1 < a1 ∧ D < a1 ∧ b2 < a2 ∧ D < a2) ∨
         (b1 < a1 ∧ D < a1 ∧ b3 < a3 ∧ D < a3) ∨
         (b2 < a2 ∧ D < a2 ∧ b3 < a3 ∧ D < a3)) :
    (b1 < a1 ∧ D < a1 ∧ b0 < a0 ∧ D < a0) ∨
    (b1 < a1 ∧ D < a1 ∧ b2 < a2 ∧ D < a2) ∨
    (b1 < a1 ∧ D < a1 ∧ b3 < a3 ∧ D < a3) ∨
    (b0 < a0 ∧ D < a0 ∧ b2 < a2 ∧ D < a2) ∨
    (b0 < a0 ∧ D < a0 ∧ b3 < a3 ∧ D < a3) ∨
    (b2 < a2 ∧ D < a2 ∧ b3 < a3 ∧ D < a3) := by
  rcases h with ⟨p, q, r, t⟩ | h2 | h3 | h4 | h5 | h6
  · exact Or.inl ⟨r, t, p, q⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  · exact Or.inr (Or.inl h4)
  · exact Or.inr (Or.inr (Or.inl h5))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))

private lemma hn0_swap23 {D a0 a1 a2 a3 b0 b1 b2 b3 : ℤ}
    (h : (b0 < a0 ∧ D < a0 ∧ b1 < a1 ∧ D < a1) ∨
         (b0 < a0 ∧ D < a0 ∧ b2 < a2 ∧ D < a2) ∨
         (b0 < a0 ∧ D < a0 ∧ b3 < a3 ∧ D < a3) ∨
         (b1 < a1 ∧ D < a1 ∧ b2 < a2 ∧ D < a2) ∨
         (b1 < a1 ∧ D < a1 ∧ b3 < a3 ∧ D < a3) ∨
         (b2 < a2 ∧ D < a2 ∧ b3 < a3 ∧ D < a3)) :
    (b0 < a0 ∧ D < a0 ∧ b1 < a1 ∧ D < a1) ∨
    (b0 < a0 ∧ D < a0 ∧ b3 < a3 ∧ D < a3) ∨
    (b0 < a0 ∧ D < a0 ∧ b2 < a2 ∧ D < a2) ∨
    (b1 < a1 ∧ D < a1 ∧ b3 < a3 ∧ D < a3) ∨
    (b1 < a1 ∧ D < a1 ∧ b2 < a2 ∧ D < a2) ∨
    (b3 < a3 ∧ D < a3 ∧ b2 < a2 ∧ D < a2) := by
  rcases h with h1 | h2 | h3 | h4 | h5 | ⟨p, q, r, t⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, t, p, q⟩))))

set_option maxHeartbeats 6400000 in
/-- **Complete `M₁ = 4, ∀ M₂ ≥ 4` Existence Theorem (`m 0 = 1`, `|A| = 2`, `β`-sorted)**:
Every positive `β`-sorted `|A| = 2` four-agent three-type instance with `1 < |N₀|`, `M₁ = 4`,
and `4 ≤ M₂` admits a complete `IsTypeCountEFX0` allocation. -/
theorem exists_one_zero_cardA2_of_M1_eq_four
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2))
    (hβ32 : w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) ≤
      w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2))
    (hN₀ : 1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    {M₂ : ℕ} (hM₂ : 4 ≤ M₂) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then 4 else M₂) x ∧
      IsTypeCountEFX0 w x := by
  by_contra hno
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  let D : ℤ := ∏ l : Fin 4, w l 2
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let β : Fin 4 → ℤ := fun i => w i 1 * σ i
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  have hα_pos : ∀ i : Fin 4, 0 < α i := fun i => mul_pos (hpos i 0) (hσ_pos i)
  have hβ_pos : ∀ i : Fin 4, 0 < β i := fun i => mul_pos (hpos i 1) (hσ_pos i)
  have hβ0_gt : D < β 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h0A (hσ_pos 0)
  have hβ1_gt : D < β 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1A (hσ_pos 1)
  have hβ2_lt : β 2 < D := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2B (hσ_pos 2)
  have hβ3_lt : β 3 < D := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3B (hσ_pos 3)
  have hM2D : 4 * D ≤ (M₂ : ℤ) * D :=
    mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
  have hb_ord : β 1 ≤ β 0 ∧ D < β 1 ∧ β 2 < D ∧ β 3 ≤ β 2 ∧ 0 < β 3 :=
    ⟨hβ10, hβ1_gt, hβ2_lt, hβ32, hβ_pos 3⟩
  have ha_pos4 : 0 < α 0 ∧ 0 < α 1 ∧ 0 < α 2 ∧ 0 < α 3 :=
    ⟨hα_pos 0, hα_pos 1, hα_pos 2, hα_pos 3⟩

  -- Extract `hn0` (`|N₀| ≥ 2`) in `ℤ`
  have hinN0 : ∀ i : Fin 4,
      i ∈ Finset.univ.filter (fun l : Fin 4 => w l 1 < w l 0 ∧ w l 2 < w l 0) →
      β i < α i ∧ D < α i := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨h10, h20⟩
    refine ⟨mul_lt_mul_of_pos_right h10 (hσ_pos i), ?_⟩
    rw [← hσD i]; exact mul_lt_mul_of_pos_right h20 (hσ_pos i)
  have hn0 :
      (β 0 < α 0 ∧ D < α 0 ∧ β 1 < α 1 ∧ D < α 1) ∨
      (β 0 < α 0 ∧ D < α 0 ∧ β 2 < α 2 ∧ D < α 2) ∨
      (β 0 < α 0 ∧ D < α 0 ∧ β 3 < α 3 ∧ D < α 3) ∨
      (β 1 < α 1 ∧ D < α 1 ∧ β 2 < α 2 ∧ D < α 2) ∨
      (β 1 < α 1 ∧ D < α 1 ∧ β 3 < α 3 ∧ D < α 3) ∨
      (β 2 < α 2 ∧ D < α 2 ∧ β 3 < α 3 ∧ D < α 3) := by
    rcases Finset.one_lt_card_iff.mp hN₀ with ⟨i, j, hi, hj, hij⟩
    have hi' := hinN0 i hi; have hj' := hinN0 j hj
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · exact Or.inl ⟨hi'.1, hi'.2, hj'.1, hj'.2⟩
    · exact Or.inr (Or.inl ⟨hi'.1, hi'.2, hj'.1, hj'.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hi'.1, hi'.2, hj'.1, hj'.2⟩))
    · exact Or.inl ⟨hj'.1, hj'.2, hi'.1, hi'.2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi'.1, hi'.2, hj'.1, hj'.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi'.1, hi'.2, hj'.1, hj'.2⟩))))
    · exact Or.inr (Or.inl ⟨hj'.1, hj'.2, hi'.1, hi'.2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hj'.1, hj'.2, hi'.1, hi'.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hi'.1, hi'.2, hj'.1, hj'.2⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨hj'.1, hj'.2, hi'.1, hi'.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hj'.1, hj'.2, hi'.1, hi'.2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hj'.1, hj'.2, hi'.1, hi'.2⟩))))

  -- Extract `hpair` from `b2_pair_efx0_or_alpha_A_gt` at `M₁ = 4`
  have hpair :
      (β 0 < α 0 ∧ D < α 0 ∧ 2 * (β 0 - D) + α 2 < α 0 ∧ 2 * (β 0 - D) + α 3 < α 0) ∨
      (β 1 < α 1 ∧ D < α 1 ∧ 2 * (β 1 - D) + α 2 < α 1 ∧ 2 * (β 1 - D) + α 3 < α 1) := by
    rcases b2_pair_efx0_or_alpha_A_gt hpos h0A h1A h2B h3B hβ10 hN₀ (M₁ := 4) (M₂ := M₂)
        (by omega) hM₂ with hx | ⟨aStar, haStar, hw10, hw20, hdom⟩
    · exact False.elim (hno hx)
    · have h10' : β aStar < α aStar := mul_lt_mul_of_pos_right hw10 (hσ_pos aStar)
      have h20' : D < α aStar := by
        rw [← hσD aStar]; exact mul_lt_mul_of_pos_right hw20 (hσ_pos aStar)
      have hd2 := hdom 2 (Or.inl rfl)
      have hd3 := hdom 3 (Or.inr rfl)
      change ((2 : ℕ) : ℤ) * (β aStar - D) + α 2 < α aStar at hd2
      change ((2 : ℕ) : ℤ) * (β aStar - D) + α 3 < α aStar at hd3
      norm_num at hd2 hd3
      rcases haStar with rfl | rfl
      · exact Or.inl ⟨h10', h20', hd2, hd3⟩
      · exact Or.inr ⟨h10', h20', hd2, hd3⟩

  -- Extract `wA0` (`d = 0`) and `wA1` (`d = 1`)
  obtain ⟨P₀, c₀, hwf0, hwA0⟩ := m4_extract_wA0 hpos h0A h1A h2B h3B hno
  obtain ⟨P₁, c₁, hwf1, hwA1⟩ := m4_extract_wA1 hpos h0A h1A h2B h3B hβ10 hpair hn0 hM₂ hno

  -- Extract `(2, 1, 1)` balanced-3-slot dichotomy (`bt0`) AND `(2, 2, 0)` two-slot dichotomy (`ts`)
  rcases b2_two_slot_sharp_dichotomy (M₁ := 4) (d₁ := 2) (d₂ := 2)
      hpos h0A h1A h2B h3B hβ10 hβ32 hN₀ (by omega) (by omega) (by omega) M₂ with
    hx |
    ⟨st, u1t, u2t, u3t, Pt, ct, hst_B, hu3t_eq, hu12t, hwelf_tsB, hct_sum, hw_u3t, _,
      hPt_st, hPt_u3, hPt_lb1, hPt_lb2, hPt_min, hPt_u2_ub1, hPt_u2_ub2, hPt_u21_le,
      hPt_u1_ub1, hPt_u1_ub2, hPt_u12_le, hct_water, hct_prio,
      hct_le_st, hct_le_u1, hct_le_u2, hobs_tsB⟩ |
    ⟨st, apt, b1t, b2t, Pt, ct, hst_A, hapt_eq, hb_pair_t, hβ_b21t, hct_sum,
      hPt_b2, hPt_b1, hPt_ap_lb, hPt_st_min, hPt_st_ub1, hPt_st_ge, hPt_st_ub2,
      hPt_ap_ub1, hPt_ap_ub2, hw_st_apt, hwelf_tsA, hct_water, hct_prio, hobs_tsA⟩
  · exact hno hx

  · -- =========================================================================
    -- CASE 1: `ts` has `st ∈ B = {2, 3}` (`tsB`)
    -- =========================================================================
    have hct_sum01 : ct 0 + ct 1 + ct 2 + ct 3 = M₂ := by
      rcases hst_B with rfl | rfl <;> rcases hu12t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (dsimp at hu3t_eq; subst hu3t_eq; omega)
    have hwft := wfz_of_water_prio h0A h1A h2B h3B hD_pos hct_sum01 hct_water hct_prio
    have hPt_u12_eq : Pt u1t = Pt u2t := by
      change Pt u2t + (((2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) * β u2t ≤ Pt u1t at hPt_u21_le
      change Pt u1t ≤ Pt u2t + (((2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) * β u1t at hPt_u12_le
      norm_num at hPt_u21_le hPt_u12_le; omega
    have hPt_10 : Pt 1 = Pt 0 := by
      rcases hu12t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hwelf_ts0 : α 0 + 2 * β 1 + 2 * β 2 ≤ α st + 2 * β 0 + 2 * β 1 := by
      have h := hwelf_tsB 0 (Or.inl rfl)
      change α 0 + ((2 : ℕ) : ℤ) * β 1 + ((2 : ℕ) : ℤ) * β 2 ≤
        α st + ((2 : ℕ) : ℤ) * β 0 + ((2 : ℕ) : ℤ) * β 1 at h
      norm_num at h; exact h
    have hwelf_ts1 : α 1 + 2 * β 0 + 2 * β 2 ≤ α st + 2 * β 0 + 2 * β 1 := by
      have h := hwelf_tsB 1 (Or.inr rfl)
      change α 1 + ((2 : ℕ) : ℤ) * β 0 + ((2 : ℕ) : ℤ) * β 2 ≤
        α st + ((2 : ℕ) : ℤ) * β 0 + ((2 : ℕ) : ℤ) * β 1 at h
      norm_num at h; exact h
    have hPt1_bounds :
        2 * β st ≤ Pt 1 ∧ 2 * β u3t ≤ Pt 1 ∧
        imin (imin (2 * β 1) (2 * β 0)) (imin (Pt st + 2 * β 1 - α 1) (Pt st + 2 * β 0 - α 0)) ≤ Pt 1 ∧
        Pt 1 ≤ 2 * β 1 ∧ Pt 1 ≤ Pt st + 2 * β 1 - α 1 ∧
        Pt 0 ≤ 2 * β 0 ∧ Pt 0 ≤ Pt st + 2 * β 0 - α 0 ∧
        (ct 0 : ℤ) * D ≤ (ct u3t : ℤ) * D ∧ (ct 1 : ℤ) * D ≤ (ct u3t : ℤ) * D := by
      change ((2 : ℕ) : ℤ) * β st ≤ Pt u2t at hPt_lb1
      change ((2 : ℕ) : ℤ) * β u3t ≤ Pt u2t at hPt_lb2
      change min (min (((2 : ℕ) : ℤ) * β u2t) (((2 : ℕ) : ℤ) * β u1t))
        (min (Pt st + ((2 : ℕ) : ℤ) * β u2t - α u2t)
          (Pt st + ((2 : ℕ) : ℤ) * β u1t - α u1t -
            (((2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) * β u2t)) ≤ Pt u2t at hPt_min
      change Pt u2t ≤ ((2 : ℕ) : ℤ) * β u2t at hPt_u2_ub1
      change Pt u2t ≤ Pt st + ((2 : ℕ) : ℤ) * β u2t - α u2t at hPt_u2_ub2
      change Pt u1t ≤ ((2 : ℕ) : ℤ) * β u1t at hPt_u1_ub1
      change Pt u1t ≤ Pt st + ((2 : ℕ) : ℤ) * β u1t - α u1t at hPt_u1_ub2
      norm_num at hPt_lb1 hPt_lb2 hPt_u2_ub1 hPt_u2_ub2 hPt_u1_ub1 hPt_u1_ub2
      have hPt_min' :
          imin (imin (2 * β u2t) (2 * β u1t))
            (imin (Pt st + 2 * β u2t - α u2t) (Pt st + 2 * β u1t - α u1t)) ≤ Pt u2t := by
        have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
        rw [h2, sub_self, zero_mul, sub_zero] at hPt_min
        exact hPt_min
      have hc_u1D : (ct u1t : ℤ) * D ≤ (ct u3t : ℤ) * D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hct_le_u1) (le_of_lt hD_pos)
      have hc_u2D : (ct u2t : ℤ) * D ≤ (ct u3t : ℤ) * D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hct_le_u2) (le_of_lt hD_pos)
      rcases hu12t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hPt_lb1, hPt_lb2, hPt_min', hPt_u2_ub1, hPt_u2_ub2,
          hPt_u1_ub1, hPt_u1_ub2, hc_u1D, hc_u2D⟩
      · have hmin_sw :
            imin (imin (2 * β 1) (2 * β 0))
              (imin (Pt st + 2 * β 1 - α 1) (Pt st + 2 * β 0 - α 0)) ≤ Pt 1 := by
          rw [hPt_10]
          rcases min4_le_or_z hPt_min' with h | h | h | h
          · exact le_trans (imin_le_iff.mpr (Or.inl (imin_le_iff.mpr (Or.inr h)))) le_rfl
          · exact le_trans (imin_le_iff.mpr (Or.inl (imin_le_iff.mpr (Or.inl h)))) le_rfl
          · exact le_trans (imin_le_iff.mpr (Or.inr (imin_le_iff.mpr (Or.inr h)))) le_rfl
          · exact le_trans (imin_le_iff.mpr (Or.inr (imin_le_iff.mpr (Or.inl h)))) le_rfl
        exact ⟨by linarith, by linarith, hmin_sw, hPt_u1_ub1, hPt_u1_ub2,
          hPt_u2_ub1, hPt_u2_ub2, hc_u2D, hc_u1D⟩
    have hu3t_12 : w u3t 1 < w u3t 2 := by
      rcases hst_B with rfl | rfl <;> (dsimp at hu3t_eq; rwa [hu3t_eq])
    have hobs_tsB_clean :
        α st + (ct st : ℤ) * D < β st + (ct 0 : ℤ) * D ∨
        α st + (ct st : ℤ) * D < β st + (ct 1 : ℤ) * D ∨
        (ct u3t : ℤ) * D = (ct 0 : ℤ) * D ∨
        (ct u3t : ℤ) * D = (ct 1 : ℤ) * D := by
      rcases hobs_tsB with h1 | h2 | h3 | h4 | ⟨_, h5⟩
      · have hm := mul_lt_mul_of_pos_right h1 (hσ_pos st)
        change (w st 0 + (ct st : ℤ) * w st 2) * σ st <
          (((1 : ℕ) : ℤ) * w st 1 + (ct u1t : ℤ) * w st 2) * σ st at hm
        rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, hσD st] at hm; norm_num at hm
        rcases hu12t with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl hm
        · exact Or.inr (Or.inl hm)
      · have hm := mul_lt_mul_of_pos_right h2 (hσ_pos st)
        change (w st 0 + (ct st : ℤ) * w st 2) * σ st <
          (((1 : ℕ) : ℤ) * w st 1 + (ct u2t : ℤ) * w st 2) * σ st at hm
        rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, hσD st] at hm; norm_num at hm
        rcases hu12t with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr (Or.inl hm)
        · exact Or.inl hm
      · change (ct u3t : ℤ) * w u3t 2 < ((1 : ℕ) : ℤ) * w u3t 1 + (ct u1t : ℤ) * w u3t 2 at h3
        have hlt : (ct u3t : ℤ) < (ct u1t : ℤ) + 1 :=
          lt_of_mul_lt_mul_right (by norm_num at h3; nlinarith) (le_of_lt (hpos u3t 2))
        have heq : ct u3t = ct u1t := by omega
        rcases hu12t with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inr (Or.inr (Or.inl (by simp [heq])))
        · exact Or.inr (Or.inr (Or.inr (by simp [heq])))
      · change (ct u3t : ℤ) * w u3t 2 < ((1 : ℕ) : ℤ) * w u3t 1 + (ct u2t : ℤ) * w u3t 2 at h4
        have hlt : (ct u3t : ℤ) < (ct u2t : ℤ) + 1 :=
          lt_of_mul_lt_mul_right (by norm_num at h4; nlinarith) (le_of_lt (hpos u3t 2))
        have heq : ct u3t = ct u2t := by omega
        rcases hu12t with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (by simp [heq])))
        · exact Or.inr (Or.inr (Or.inl (by simp [heq])))
      · exfalso
        change ((2 : ℕ) : ℤ) * w u2t 1 + (ct u2t : ℤ) * w u2t 2 < ((1 : ℕ) : ℤ) * w u2t 1 at h5
        have hw1 := hpos u2t 1; have hw2 := hpos u2t 2
        have hnn : (0 : ℤ) ≤ (ct u2t : ℤ) := Nat.cast_nonneg _
        norm_num at h5; nlinarith

    have hct_st_u3D : (ct st : ℤ) * D ≤ (ct u3t : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hct_le_st) (le_of_lt hD_pos)

    -- Now unpack `(2, 1, 1)` balanced-3-slot dichotomy (`bt0`)
    rcases b2_bal3_sharp_dichotomy (M₁ := 4) (d₁ := 2) (d₂ := 1) (d₃ := 1)
        hpos h0A h1A h2B h3B hβ10 hβ32 hN₀ (by omega) rfl (by omega) (by omega) (by omega)
        (M₂ := M₂) (by omega) with
      hx |
      ⟨sb, u1b, u2b, u3b, Pb, cb, hsb_B, hu3b_eq, hu12b, hwelf_btB, hw_u3b, hβu21b_raw,
        hcb_sum, hPb_u23, hPb_u3_lb, hPb_u3_ub, hPb_sb_ub1, hPb_sb_ub2, hPb_u3_ub2,
        hPb_u1_lb, hPb_u1_ub3, hPb_u1_ub1, hPb_u1_ub2, hPb_u2_ub2, hPb_u2_lb, hPb_u1_lb2,
        hcb_water, hcb_prio, hcb_alpha, hcb_u1_le, hcb_u2_le, hcb_u3_le, hobs_btB⟩ |
      ⟨sb, apb, b1b, b2b, Pb, cb, hsb_A, hapb_eq, hb_pair_b, _, hcb_sum,
        hPb_b2, hPb_b1, hPb_ap_lb, hPb_sb_min, hPb_sb_ub1, hPb_sb_ge, hPb_sb_ub2, _,
        hPb_ap_ub1, hPb_ap_ub2, hw_sb_apb, hwelf_btA, hcb_water, hcb_prio, hobs_btA⟩
    · exact hno hx
    · -- Subcase 1a: `tsB + bt0B`
      have hcb_sum01 : cb 0 + cb 1 + cb 2 + cb 3 = M₂ := by
        rcases hsb_B with rfl | rfl <;> rcases hu12b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (dsimp at hu3b_eq; subst hu3b_eq; omega)
      have hwfb := wfz_of_water_prio h0A h1A h2B h3B hD_pos hcb_sum01 hcb_water hcb_prio
      have halpha_B :
          (α u3b ≤ α sb ∨ (cb sb : ℤ) * D = 0 ∨
            Pb sb + (cb sb : ℤ) * D - D < Pb u3b + (cb u3b : ℤ) * D) ∧
          (α sb ≤ α u3b ∨ (cb u3b : ℤ) * D = 0 ∨
            Pb u3b + (cb u3b : ℤ) * D - D < Pb sb + (cb sb : ℤ) * D) := by
        have hsb_12 : w sb 1 < w sb 2 := by rcases hsb_B with rfl | rfl <;> assumption
        have hu3b_12 : w u3b 1 < w u3b 2 := by
          rcases hsb_B with rfl | rfl <;> (dsimp at hu3b_eq; rwa [hu3b_eq])
        constructor
        · by_cases hle : α u3b ≤ α sb
          · exact Or.inl hle
          · rcases Nat.eq_zero_or_pos (cb sb) with hz | hpos_c
            · exact Or.inr (Or.inl (by simp [hz]))
            · right; right
              have hal := hcb_alpha u3b sb (Or.inl ⟨hu3b_12, hsb_12⟩) (lt_of_not_ge hle) hpos_c
              have hsub : ((cb sb - 1 : ℕ) : ℤ) * D = (cb sb : ℤ) * D - D := by
                have : ((cb sb - 1 : ℕ) : ℤ) = (cb sb : ℤ) - 1 := by omega
                rw [this]; ring
              change Pb sb + ((cb sb - 1 : ℕ) : ℤ) * D + 1 ≤ Pb u3b + (cb u3b : ℤ) * D at hal
              rw [hsub] at hal; linarith
        · by_cases hle : α sb ≤ α u3b
          · exact Or.inl hle
          · rcases Nat.eq_zero_or_pos (cb u3b) with hz | hpos_c
            · exact Or.inr (Or.inl (by simp [hz]))
            · right; right
              have hal := hcb_alpha sb u3b (Or.inl ⟨hsb_12, hu3b_12⟩) (lt_of_not_ge hle) hpos_c
              have hsub : ((cb u3b - 1 : ℕ) : ℤ) * D = (cb u3b : ℤ) * D - D := by
                have : ((cb u3b - 1 : ℕ) : ℤ) = (cb u3b : ℤ) - 1 := by omega
                rw [this]; ring
              change Pb u3b + ((cb u3b - 1 : ℕ) : ℤ) * D + 1 ≤ Pb sb + (cb sb : ℤ) * D at hal
              rw [hsub] at hal; linarith
      have hwelf_bt0 : α 0 + 2 * β 1 + β 2 + β 3 ≤ α sb + 2 * β 0 + β 1 + β u3b := by
        have h := hwelf_btB 0 (Or.inl rfl)
        change α 0 + ((2 : ℕ) : ℤ) * β 1 + ((1 : ℕ) : ℤ) * β 2 + ((1 : ℕ) : ℤ) * β 3 ≤
          α sb + ((2 : ℕ) : ℤ) * β 0 + ((1 : ℕ) : ℤ) * β 1 + ((1 : ℕ) : ℤ) * β u3b at h
        norm_num at h; exact h
      have hwelf_bt1 : α 1 + 2 * β 0 + β 2 + β 3 ≤ α sb + 2 * β 0 + β 1 + β u3b := by
        have h := hwelf_btB 1 (Or.inr rfl)
        change α 1 + ((2 : ℕ) : ℤ) * β 0 + ((1 : ℕ) : ℤ) * β 2 + ((1 : ℕ) : ℤ) * β 3 ≤
          α sb + ((2 : ℕ) : ℤ) * β 0 + ((1 : ℕ) : ℤ) * β 1 + ((1 : ℕ) : ℤ) * β u3b at h
        norm_num at h; exact h
      change α u3b + ((1 : ℕ) : ℤ) * β sb ≤ α sb + ((1 : ℕ) : ℤ) * β u3b at hw_u3b
      change (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * β u2b ≤
        (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * β u1b at hβu21b_raw
      change ((1 : ℕ) : ℤ) * β 3 ≤ Pb u3b at hPb_u3_lb
      change Pb u3b ≤ ((1 : ℕ) : ℤ) * β u3b at hPb_u3_ub
      change Pb sb ≤ Pb u3b + α sb - ((1 : ℕ) : ℤ) * β sb at hPb_sb_ub2
      change Pb u3b ≤ Pb sb + ((1 : ℕ) : ℤ) * β u3b - α u3b at hPb_u3_ub2
      change Pb u2b + (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * β u2b ≤ Pb u1b at hPb_u1_lb
      change Pb u1b ≤ Pb u2b + (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * β u1b at hPb_u1_ub3
      change Pb u1b ≤ ((2 : ℕ) : ℤ) * β u1b at hPb_u1_ub1
      change Pb u1b ≤ Pb sb + ((2 : ℕ) : ℤ) * β u1b - α u1b at hPb_u1_ub2
      change Pb u2b ≤ Pb sb + ((1 : ℕ) : ℤ) * β u2b - α u2b at hPb_u2_ub2
      change Pb sb + ((1 : ℕ) : ℤ) * β sb - α sb ≤ Pb u2b at hPb_u2_lb
      change Pb sb + ((2 : ℕ) : ℤ) * β sb - α sb ≤ Pb u1b at hPb_u1_lb2
      norm_num at hw_u3b hβu21b_raw hPb_u3_lb hPb_u3_ub hPb_sb_ub2 hPb_u3_ub2 hPb_u1_lb
      norm_num at hPb_u1_ub3 hPb_u1_ub1 hPb_u1_ub2 hPb_u2_ub2 hPb_u2_lb hPb_u1_lb2
      have hcb_u1D : (cb u1b : ℤ) * D ≤ (cb u3b : ℤ) * D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcb_u1_le) (le_of_lt hD_pos)
      have hcb_u2D : (cb u2b : ℤ) * D ≤ (cb u3b : ℤ) * D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcb_u2_le) (le_of_lt hD_pos)
      have hcb_u3D : (cb u3b : ℤ) * D ≤ (cb u2b : ℤ) * D + D := by
        have := mul_le_mul_of_nonneg_right (by omega : (cb u3b : ℤ) ≤ (cb u2b : ℤ) + 1) (le_of_lt hD_pos)
        linarith
      have hobs_btB_clean :
          α sb + (cb sb : ℤ) * D < β sb + (cb u1b : ℤ) * D ∨
          α sb + (cb sb : ℤ) * D < (cb u2b : ℤ) * D ∨
          α sb + (cb sb : ℤ) * D < (cb u3b : ℤ) * D ∨
          (D ≤ (cb sb : ℤ) * D ∧ α u1b < D ∧ 2 * β u1b + (cb u1b : ℤ) * D < (cb sb : ℤ) * D) ∨
          (D ≤ (cb sb : ℤ) * D ∧ α u2b < D ∧ β u2b + (cb u2b : ℤ) * D < (cb sb : ℤ) * D) ∨
          (D ≤ (cb sb : ℤ) * D ∧ α u3b < D ∧ (cb u3b : ℤ) * D + D ≤ (cb sb : ℤ) * D) := by
        rcases hobs_btB with h1 | h2 | h3 | ⟨hcsb1, ⟨halt, h4⟩ | ⟨halt, h5⟩ | ⟨halt, h6⟩⟩
        · left
          have hm := mul_lt_mul_of_pos_right h1 (hσ_pos sb)
          change (w sb 0 + (cb sb : ℤ) * w sb 2) * σ sb <
            (((1 : ℕ) : ℤ) * w sb 1 + (cb u1b : ℤ) * w sb 2) * σ sb at hm
          rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, hσD sb] at hm; norm_num at hm; exact hm
        · right; left
          have hm := mul_lt_mul_of_pos_right h2 (hσ_pos sb)
          change (w sb 0 + (cb sb : ℤ) * w sb 2) * σ sb <
            (((0 : ℕ) : ℤ) * w sb 1 + (cb u2b : ℤ) * w sb 2) * σ sb at hm
          rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, hσD sb] at hm; norm_num at hm; linarith
        · right; right; left
          have hm := mul_lt_mul_of_pos_right h3 (hσ_pos sb)
          change (w sb 0 + (cb sb : ℤ) * w sb 2) * σ sb <
            (((0 : ℕ) : ℤ) * w sb 1 + (cb u3b : ℤ) * w sb 2) * σ sb at hm
          rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, hσD sb] at hm; norm_num at hm; linarith
        · right; right; right; left
          have hDsb : D ≤ (cb sb : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (cb sb : ℤ)) (le_of_lt hD_pos)
            linarith
          have haD : α u1b < D := by rw [← hσD u1b]; exact mul_lt_mul_of_pos_right halt (hσ_pos u1b)
          have hm := mul_lt_mul_of_pos_right h4 (hσ_pos u1b)
          change (((2 : ℕ) : ℤ) * w u1b 1 + (cb u1b : ℤ) * w u1b 2) * σ u1b <
            (cb sb : ℤ) * w u1b 2 * σ u1b at hm
          rw [add_mul, mul_assoc, mul_assoc, mul_assoc, hσD u1b] at hm; norm_num at hm
          exact ⟨hDsb, haD, hm⟩
        · right; right; right; right; left
          have hDsb : D ≤ (cb sb : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (cb sb : ℤ)) (le_of_lt hD_pos)
            linarith
          have haD : α u2b < D := by rw [← hσD u2b]; exact mul_lt_mul_of_pos_right halt (hσ_pos u2b)
          have hm := mul_lt_mul_of_pos_right h5 (hσ_pos u2b)
          change (((1 : ℕ) : ℤ) * w u2b 1 + (cb u2b : ℤ) * w u2b 2) * σ u2b <
            (cb sb : ℤ) * w u2b 2 * σ u2b at hm
          rw [add_mul, mul_assoc, mul_assoc, mul_assoc, hσD u2b] at hm; norm_num at hm
          exact ⟨hDsb, haD, hm⟩
        · right; right; right; right; right
          have hDsb : D ≤ (cb sb : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (cb sb : ℤ)) (le_of_lt hD_pos)
            linarith
          have haD : α u3b < D := by rw [← hσD u3b]; exact mul_lt_mul_of_pos_right halt (hσ_pos u3b)
          change ((1 : ℕ) : ℤ) * w u3b 1 + (cb u3b : ℤ) * w u3b 2 < (cb sb : ℤ) * w u3b 2 at h6
          have hw1_pos := hpos u3b 1
          have hlt : (cb u3b : ℤ) < (cb sb : ℤ) :=
            lt_of_mul_lt_mul_right (by norm_num at h6; linarith) (le_of_lt (hpos u3b 2))
          have hgap : (cb u3b : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (cb u3b : ℤ) + 1 ≤ (cb sb : ℤ)) (le_of_lt hD_pos)
            linarith
          exact ⟨hDsb, haD, hgap⟩

      rcases hPt1_bounds with ⟨hPt1_s, hPt1_u3, hPt1_min, hPt1_ub1, hPt1_ub2, hPt0_ub1, hPt0_ub2, hct0_le, hct1_le⟩
      -- Unify `(u1b, u2b) = (0, 1)` vs `(1, 0)` (the latter implies `β 0 = β 1`)
      have htsB_bt0B_unified :
          ∀ {a0 a1 b0 b1 p0_0 p0_1 c0_0 c0_1 p1_0 p1_1 c1_0 c1_1
             pt_0 pt_1 ct_0 ct_1 pb_0 pb_1 cb_0 cb_1 : ℤ},
          b1 ≤ b0 ∧ D < b1 →
          0 < a0 ∧ 0 < a1 →
          ((b0 < a0 ∧ D < a0 ∧ 2 * (b0 - D) + α 2 < a0 ∧ 2 * (b0 - D) + α 3 < a0) ∨
           (b1 < a1 ∧ D < a1 ∧ 2 * (b1 - D) + α 2 < a1 ∧ 2 * (b1 - D) + α 3 < a1)) →
          ((b0 < a0 ∧ D < a0 ∧ b1 < a1 ∧ D < a1) ∨
           (b0 < a0 ∧ D < a0 ∧ β 2 < α 2 ∧ D < α 2) ∨
           (b0 < a0 ∧ D < a0 ∧ β 3 < α 3 ∧ D < α 3) ∨
           (b1 < a1 ∧ D < a1 ∧ β 2 < α 2 ∧ D < α 2) ∨
           (b1 < a1 ∧ D < a1 ∧ β 3 < α 3 ∧ D < α 3) ∨
           (β 2 < α 2 ∧ D < α 2 ∧ β 3 < α 3 ∧ D < α 3)) →
          WFZ D p0_0 p0_1 (P₀ 2) (P₀ 3) c0_0 c0_1 ((c₀ 2 : ℤ) * D) ((c₀ 3 : ℤ) * D) ((M₂ : ℤ) * D) →
          M4WA0PrunedZ D a0 a1 (α 2) (α 3) b0 b1 (β 2) (β 3)
            p0_0 p0_1 (P₀ 2) (P₀ 3) c0_0 c0_1 ((c₀ 2 : ℤ) * D) ((c₀ 3 : ℤ) * D) →
          WFZ D p1_0 p1_1 (P₁ 2) (P₁ 3) c1_0 c1_1 ((c₁ 2 : ℤ) * D) ((c₁ 3 : ℤ) * D) ((M₂ : ℤ) * D) →
          M4WA1PrunedZ D a0 a1 (α 2) (α 3) b0 b1
            p1_0 p1_1 (P₁ 2) (P₁ 3) c1_0 c1_1 ((c₁ 2 : ℤ) * D) ((c₁ 3 : ℤ) * D) →
          WFZ D pt_0 pt_1 (Pt 2) (Pt 3) ct_0 ct_1 ((ct 2 : ℤ) * D) ((ct 3 : ℤ) * D) ((M₂ : ℤ) * D) →
          (a0 + 2 * b1 + 2 * β 2 ≤ α st + 2 * b0 + 2 * b1 ∧
           a1 + 2 * b0 + 2 * β 2 ≤ α st + 2 * b0 + 2 * b1 ∧
           2 * β st ≤ pt_1 ∧ 2 * β u3t ≤ pt_1 ∧
           imin (imin (2 * b1) (2 * b0)) (imin (Pt st + 2 * b1 - a1) (Pt st + 2 * b0 - a0)) ≤ pt_1 ∧
           pt_1 ≤ 2 * b1 ∧ pt_1 ≤ Pt st + 2 * b1 - a1 ∧ pt_1 = pt_0 ∧
           pt_0 ≤ 2 * b0 ∧ pt_0 ≤ Pt st + 2 * b0 - a0 ∧
           ct_0 ≤ (ct u3t : ℤ) * D ∧ ct_1 ≤ (ct u3t : ℤ) * D ∧
           (α st + (ct st : ℤ) * D < β st + ct_0 ∨ α st + (ct st : ℤ) * D < β st + ct_1 ∨
            (ct u3t : ℤ) * D = ct_0 ∨ (ct u3t : ℤ) * D = ct_1)) →
          WFZ D pb_0 pb_1 (Pb 2) (Pb 3) cb_0 cb_1 ((cb 2 : ℤ) * D) ((cb 3 : ℤ) * D) ((M₂ : ℤ) * D) →
          (a0 + 2 * b1 + β 2 + β 3 ≤ α sb + 2 * b0 + b1 + β u3b ∧
           a1 + 2 * b0 + β 2 + β 3 ≤ α sb + 2 * b0 + b1 + β u3b ∧
           pb_1 = Pb u3b ∧ pb_1 + b1 ≤ pb_0 ∧ pb_0 ≤ pb_1 + b0 ∧ pb_0 ≤ 2 * b0 ∧
           pb_0 ≤ Pb sb + 2 * b0 - a0 ∧ pb_1 ≤ Pb sb + b1 - a1 ∧
           Pb sb + β sb - α sb ≤ pb_1 ∧ Pb sb + 2 * β sb - α sb ≤ pb_0 ∧
           cb_0 ≤ (cb u3b : ℤ) * D ∧ cb_1 ≤ (cb u3b : ℤ) * D ∧ (cb u3b : ℤ) * D ≤ cb_1 + D ∧
           (α sb + (cb sb : ℤ) * D < β sb + cb_0 ∨ α sb + (cb sb : ℤ) * D < cb_1 ∨
            α sb + (cb sb : ℤ) * D < (cb u3b : ℤ) * D ∨
            (D ≤ (cb sb : ℤ) * D ∧ a0 < D ∧ 2 * b0 + cb_0 < (cb sb : ℤ) * D) ∨
            (D ≤ (cb sb : ℤ) * D ∧ a1 < D ∧ b1 + cb_1 < (cb sb : ℤ) * D) ∨
            (D ≤ (cb sb : ℤ) * D ∧ α u3b < D ∧ (cb u3b : ℤ) * D + D ≤ (cb sb : ℤ) * D))) →
          (∀ y : ℕ, IntGap D ct_0 ((y : ℤ) * D) ∧ IntGap D ct_1 ((y : ℤ) * D) ∧
                    IntGap D cb_0 ((y : ℤ) * D) ∧ IntGap D cb_1 ((y : ℤ) * D) ∧
                    IntGap D ((y : ℤ) * D) cb_0 ∧ IntGap D ((y : ℤ) * D) cb_1) →
          IntGap D ct_0 ct_1 → IntGap D cb_0 cb_1 →
          IntGap D ct_0 cb_0 → IntGap D ct_0 cb_1 → IntGap D ct_1 cb_0 → IntGap D ct_1 cb_1 →
          False := by
        intro a0 a1 b0 b1 p0_0 p0_1 c0_0 c0_1 p1_0 p1_1 c1_0 c1_1
          pt_0 pt_1 ct_0 ct_1 pb_0 pb_1 cb_0 cb_1
          hb01 ha01 hp' hn0' hwf0' hwA0' hwf1' hwA1' hwft' hts' hwfb' hbt'
          hgy hgt01 hgb01 hgtb00 hgtb01 hgtb10 hgtb11
        have hb' : b1 ≤ b0 ∧ D < b1 ∧ β 2 < D ∧ β 3 ≤ β 2 ∧ 0 < β 3 :=
          ⟨hb01.1, hb01.2, hβ2_lt, hβ32, hβ_pos 3⟩
        have ha' : 0 < a0 ∧ 0 < a1 ∧ 0 < α 2 ∧ 0 < α 3 :=
          ⟨ha01.1, ha01.2, hα_pos 2, hα_pos 3⟩
        rcases hts' with ⟨wt0, wt1, pt1_s, pt1_u3, pt1_m, pt1_u1, pt1_u2, pt10,
          pt0_u1, pt0_u2, ct0_u, ct1_u, hobs_t'⟩
        rcases hbt' with ⟨wb0, wb1, pb1_u, pb0_lb, pb0_ub1, pb0_ub2, pb0_ub3, pb1_ub,
          pb1_lb, pb0_lb2, cb0_u, cb1_u, cbu_1, hobs_b'⟩
        rcases hst_B with rfl | rfl <;> rcases hsb_B with rfl | rfl <;>
          (dsimp at hu3t_eq hu3b_eq; subst hu3t_eq; subst hu3b_eq)
        · exact m4_contra_tsB2_btB2 hD_pos hM2D hb' ha' hp' hn0' hwft'
            ⟨wt0, wt1, hw_u3t, hPt_st, hPt_u3, pt1_s, pt1_u3, pt1_m, pt1_u1, pt1_u2, pt10,
             pt0_u1, pt0_u2, hct_st_u3D, ct0_u, ct1_u, hobs_t'⟩
            hwfb'
            ⟨wb0, wb1, hw_u3b, pb1_u, hPb_u3_lb, hPb_u3_ub, hPb_sb_ub1, hPb_sb_ub2, hPb_u3_ub2,
             pb0_lb, pb0_ub1, pb0_ub2, pb0_ub3, pb1_ub, pb1_lb, pb0_lb2, cb0_u, cb1_u, cbu_1⟩
            halpha_B hobs_b'
            hgt01 (hgy _).1 (hgy _).1 (hgy _).2.1 (hgy _).2.1 (int_gap hD_pos _ _)
            hgb01 (hgy _).2.2.1 (hgy _).2.2.1 (hgy _).2.2.2.1 (hgy _).2.2.2.1 (int_gap hD_pos _ _)
        · -- `(st, sb) = (2, 3)`: prune to core via `m4_tsB2_btB3_dead`, then apply `m4_pair_tsB2_btB3`!
          have hts2 :
              a0 + 2 * b1 + 2 * β 2 ≤ α 2 + 2 * b0 + 2 * b1 ∧
              a1 + 2 * b0 + 2 * β 2 ≤ α 2 + 2 * b0 + 2 * b1 ∧
              α 3 ≤ α 2 ∧ Pt 2 = α 2 ∧ Pt 3 = 0 ∧
              2 * β 2 ≤ pt_1 ∧ 2 * β 3 ≤ pt_1 ∧
              imin (imin (2 * b1) (2 * b0)) (imin (Pt 2 + 2 * b1 - a1) (Pt 2 + 2 * b0 - a0)) ≤ pt_1 ∧
              pt_1 ≤ 2 * b1 ∧ pt_1 ≤ Pt 2 + 2 * b1 - a1 ∧ pt_1 = pt_0 ∧
              pt_0 ≤ 2 * b0 ∧ pt_0 ≤ Pt 2 + 2 * b0 - a0 ∧
              (ct 2 : ℤ) * D ≤ (ct 3 : ℤ) * D ∧ ct_0 ≤ (ct 3 : ℤ) * D ∧ ct_1 ≤ (ct 3 : ℤ) * D ∧
              (α 2 + (ct 2 : ℤ) * D < β 2 + ct_0 ∨ α 2 + (ct 2 : ℤ) * D < β 2 + ct_1 ∨
               (ct 3 : ℤ) * D = ct_0 ∨ (ct 3 : ℤ) * D = ct_1) :=
            ⟨wt0, wt1, hw_u3t, hPt_st, hPt_u3, pt1_s, pt1_u3, pt1_m, pt1_u1, pt1_u2, pt10,
             pt0_u1, pt0_u2, hct_st_u3D, ct0_u, ct1_u, hobs_t'⟩
          have hbt3_base :
              a0 + 2 * b1 + β 2 + β 3 ≤ α 3 + 2 * b0 + b1 + β 2 ∧
              a1 + 2 * b0 + β 2 + β 3 ≤ α 3 + 2 * b0 + b1 + β 2 ∧
              α 2 + β 3 ≤ α 3 + β 2 ∧ pb_1 = Pb 2 ∧ β 3 ≤ Pb 2 ∧ Pb 2 ≤ β 2 ∧
              Pb 3 ≤ α 3 ∧ Pb 3 ≤ Pb 2 + α 3 - β 3 ∧ Pb 2 ≤ Pb 3 + β 2 - α 2 ∧
              pb_1 + b1 ≤ pb_0 ∧ pb_0 ≤ pb_1 + b0 ∧ pb_0 ≤ 2 * b0 ∧
              pb_0 ≤ Pb 3 + 2 * b0 - a0 ∧ pb_1 ≤ Pb 3 + b1 - a1 ∧
              Pb 3 + β 3 - α 3 ≤ pb_1 ∧ Pb 3 + 2 * β 3 - α 3 ≤ pb_0 ∧
              cb_0 ≤ (cb 2 : ℤ) * D ∧ cb_1 ≤ (cb 2 : ℤ) * D ∧ (cb 2 : ℤ) * D ≤ cb_1 + D :=
            ⟨wb0, wb1, hw_u3b, pb1_u, hPb_u3_lb, hPb_u3_ub, hPb_sb_ub1, hPb_sb_ub2, hPb_u3_ub2,
             pb0_lb, pb0_ub1, pb0_ub2, pb0_ub3, pb1_ub, pb1_lb, pb0_lb2, cb0_u, cb1_u, cbu_1⟩
          have hbt_core : α 3 + (cb 3 : ℤ) * D < cb_1 ∨ α 3 + (cb 3 : ℤ) * D < (cb 2 : ℤ) * D := by
            rcases hobs_b' with o1 | o2 | o3 | o4 | o5 | o6
            · exact False.elim (m4_tsB2_btB3_dead hD_pos hM2D hb' ha' hp' hn0' hwft' hts2
                hwfb' hbt3_base halpha_B (Or.inl (Or.inl o1))
                hgt01 (hgy _).1 (hgy _).1 (hgy _).2.1 (hgy _).2.1 (int_gap hD_pos _ _)
                hgb01 (hgy _).2.2.1 (hgy _).2.2.1 (hgy _).2.2.2.1 (hgy _).2.2.2.1 (int_gap hD_pos _ _))
            · exact Or.inl o2
            · exact Or.inr o3
            · exact False.elim (m4_tsB2_btB3_dead hD_pos hM2D hb' ha' hp' hn0' hwft' hts2
                hwfb' hbt3_base halpha_B (Or.inl (Or.inr (Or.inl o4)))
                hgt01 (hgy _).1 (hgy _).1 (hgy _).2.1 (hgy _).2.1 (int_gap hD_pos _ _)
                hgb01 (hgy _).2.2.1 (hgy _).2.2.1 (hgy _).2.2.2.1 (hgy _).2.2.2.1 (int_gap hD_pos _ _))
            · exact False.elim (m4_tsB2_btB3_dead hD_pos hM2D hb' ha' hp' hn0' hwft' hts2
                hwfb' hbt3_base halpha_B (Or.inl (Or.inr (Or.inr (Or.inl o5))))
                hgt01 (hgy _).1 (hgy _).1 (hgy _).2.1 (hgy _).2.1 (int_gap hD_pos _ _)
                hgb01 (hgy _).2.2.1 (hgy _).2.2.1 (hgy _).2.2.2.1 (hgy _).2.2.2.1 (int_gap hD_pos _ _))
            · exact False.elim (m4_tsB2_btB3_dead hD_pos hM2D hb' ha' hp' hn0' hwft' hts2
                hwfb' hbt3_base halpha_B (Or.inl (Or.inr (Or.inr (Or.inr o6))))
                hgt01 (hgy _).1 (hgy _).1 (hgy _).2.1 (hgy _).2.1 (int_gap hD_pos _ _)
                hgb01 (hgy _).2.2.1 (hgy _).2.2.1 (hgy _).2.2.2.1 (hgy _).2.2.2.1 (int_gap hD_pos _ _))
          have hts_core : α 2 + (ct 2 : ℤ) * D < β 2 + ct_0 ∨ α 2 + (ct 2 : ℤ) * D < β 2 + ct_1 := by
            rcases hobs_t' with t1 | t2 | t3 | t4
            · exact Or.inl t1
            · exact Or.inr t2
            · exact False.elim (m4_tsB2_btB3_dead hD_pos hM2D hb' ha' hp' hn0' hwft' hts2
                hwfb' hbt3_base halpha_B (Or.inr ⟨Or.inl t3, hbt_core⟩)
                hgt01 (hgy _).1 (hgy _).1 (hgy _).2.1 (hgy _).2.1 (int_gap hD_pos _ _)
                hgb01 (hgy _).2.2.1 (hgy _).2.2.1 (hgy _).2.2.2.1 (hgy _).2.2.2.1 (int_gap hD_pos _ _))
            · exact False.elim (m4_tsB2_btB3_dead hD_pos hM2D hb' ha' hp' hn0' hwft' hts2
                hwfb' hbt3_base halpha_B (Or.inr ⟨Or.inr t4, hbt_core⟩)
                hgt01 (hgy _).1 (hgy _).1 (hgy _).2.1 (hgy _).2.1 (int_gap hD_pos _ _)
                hgb01 (hgy _).2.2.1 (hgy _).2.2.1 (hgy _).2.2.2.1 (hgy _).2.2.2.1 (int_gap hD_pos _ _))
          rcases hbt3_base with ⟨b0', b1', b2', b3', b4', b5', b6', b7', b8', b9', b10', b11',
            b12', b13', b14', b15', b16', b17', b18'⟩
          exact m4_pair_tsB2_btB3 hD_pos hM2D hb' ha' hp' hwf0' hwA0' hwf1' hwA1'
            hwft' ⟨wt0, wt1, hw_u3t, hPt_st, hPt_u3, pt1_s, pt1_u3, pt1_m, pt1_u1, pt1_u2, pt10,
                   pt0_u1, pt0_u2, hct_st_u3D, ct0_u, ct1_u, hts_core⟩
            hwfb' ⟨b0', b1', b2', b3', b4', b5', b6', b7', b8', b9', b10', b11',
                   b12', b13', b14', b15', b16', b17', b18', hbt_core⟩
            (int_gap hD_pos _ _) (int_gap hD_pos _ _) (hgy _).2.2.2.2.2 (int_gap hD_pos _ _)
            (int_gap hD_pos _ _) (int_gap hD_pos _ _) (hgy _).2.2.1 (hgy _).2.2.2.1
            (int_gap hD_pos _ _) hgtb00 hgtb01 hgtb10 hgtb11 (hgy _).2.1
            (hgy _).2.1 (int_gap hD_pos _ _) (int_gap hD_pos _ _)
        · exact m4_contra_tsB3_btB2 hD_pos hM2D hb' ha' hp' hn0' hwft'
            ⟨wt0, wt1, hw_u3t, hPt_st, hPt_u3, pt1_s, pt1_u3, pt1_m, pt1_u1, pt1_u2, pt10,
             pt0_u1, pt0_u2, hct_st_u3D, ct0_u, ct1_u, hobs_t'⟩
            hwfb'
            ⟨wb0, wb1, hw_u3b, pb1_u, hPb_u3_lb, hPb_u3_ub, hPb_sb_ub1, hPb_sb_ub2, hPb_u3_ub2,
             pb0_lb, pb0_ub1, pb0_ub2, pb0_ub3, pb1_ub, pb1_lb, pb0_lb2, cb0_u, cb1_u, cbu_1⟩
            halpha_B hobs_b'
            hgt01 (hgy _).1 (hgy _).1 (hgy _).2.1 (hgy _).2.1 (int_gap hD_pos _ _)
            hgb01 (hgy _).2.2.1 (hgy _).2.2.1 (hgy _).2.2.2.1 (hgy _).2.2.2.1 (int_gap hD_pos _ _)
        · exact m4_contra_tsB3_btB3 hD_pos hM2D hb' ha' hp' hn0' hwft'
            ⟨wt0, wt1, hw_u3t, hPt_st, hPt_u3, pt1_s, pt1_u3, pt1_m, pt1_u1, pt1_u2, pt10,
             pt0_u1, pt0_u2, hct_st_u3D, ct0_u, ct1_u, hobs_t'⟩
            hwfb'
            ⟨wb0, wb1, hw_u3b, pb1_u, hPb_u3_lb, hPb_u3_ub, hPb_sb_ub1, hPb_sb_ub2, hPb_u3_ub2,
             pb0_lb, pb0_ub1, pb0_ub2, pb0_ub3, pb1_ub, pb1_lb, pb0_lb2, cb0_u, cb1_u, cbu_1⟩
            halpha_B hobs_b'
            hgt01 (hgy _).1 (hgy _).1 (hgy _).2.1 (hgy _).2.1 (int_gap hD_pos _ _)
            hgb01 (hgy _).2.2.1 (hgy _).2.2.1 (hgy _).2.2.2.1 (hgy _).2.2.2.1 (int_gap hD_pos _ _)

      rcases hu12b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact htsB_bt0B_unified ⟨hβ10, hβ1_gt⟩ ⟨hα_pos 0, hα_pos 1⟩ hpair hn0
          hwf0 hwA0 hwf1 hwA1 hwft
          ⟨hwelf_ts0, hwelf_ts1, hPt1_s, hPt1_u3, hPt1_min, hPt1_ub1, hPt1_ub2, hPt_10,
           hPt0_ub1, hPt0_ub2, hct0_le, hct1_le, hobs_tsB_clean⟩
          hwfb
          ⟨hwelf_bt0, hwelf_bt1, hPb_u23, hPb_u1_lb, hPb_u1_ub3, hPb_u1_ub1, hPb_u1_ub2,
           hPb_u2_ub2, by linarith, by linarith, hcb_u1D, hcb_u2D, hcb_u3D, hobs_btB_clean⟩
          (fun _ => ⟨int_gap hD_pos _ _, int_gap hD_pos _ _, int_gap hD_pos _ _,
                     int_gap hD_pos _ _, int_gap hD_pos _ _, int_gap hD_pos _ _⟩)
          (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
          (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
      · have hβ01_eq : β 0 = β 1 := le_antisymm hβu21b_raw hβ10
        have hmin_sw01 :
            imin (imin (2 * β 0) (2 * β 1))
              (imin (Pt st + 2 * β 0 - α 0) (Pt st + 2 * β 1 - α 1)) ≤ Pt 0 := by
          rw [← hPt_10]
          rcases min4_le_or_z hPt1_min with h | h | h | h
          · exact le_trans (imin_le_iff.mpr (Or.inl (imin_le_iff.mpr (Or.inr h)))) le_rfl
          · exact le_trans (imin_le_iff.mpr (Or.inl (imin_le_iff.mpr (Or.inl h)))) le_rfl
          · exact le_trans (imin_le_iff.mpr (Or.inr (imin_le_iff.mpr (Or.inr h)))) le_rfl
          · exact le_trans (imin_le_iff.mpr (Or.inr (imin_le_iff.mpr (Or.inl h)))) le_rfl
        have hobs_tsB_sw :
            α st + (ct st : ℤ) * D < β st + (ct 1 : ℤ) * D ∨
            α st + (ct st : ℤ) * D < β st + (ct 0 : ℤ) * D ∨
            (ct u3t : ℤ) * D = (ct 1 : ℤ) * D ∨
            (ct u3t : ℤ) * D = (ct 0 : ℤ) * D := by
          rcases hobs_tsB_clean with h | h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))
        exact htsB_bt0B_unified ⟨by linarith, hβ0_gt⟩ ⟨hα_pos 1, hα_pos 0⟩
          (hpair_swap01 hpair) (hn0_swap01 hn0)
          (wfz_swap01 hwf0) hwA0.symm (wfz_swap01 hwf1) hwA1.symm (wfz_swap01 hwft)
          ⟨by linarith, by linarith, by linarith, by linarith, hmin_sw01,
           hPt0_ub1, hPt0_ub2, hPt_10.symm, hPt1_ub1, hPt1_ub2, hct1_le, hct0_le, hobs_tsB_sw⟩
          (wfz_swap01 hwfb)
          ⟨by linarith, by linarith, hPb_u23, hPb_u1_lb, hPb_u1_ub3, hPb_u1_ub1, hPb_u1_ub2,
           hPb_u2_ub2, by linarith, by linarith, hcb_u1D, hcb_u2D, hcb_u3D, hobs_btB_clean⟩
          (fun _ => ⟨int_gap hD_pos _ _, int_gap hD_pos _ _, int_gap hD_pos _ _,
                     int_gap hD_pos _ _, int_gap hD_pos _ _, int_gap hD_pos _ _⟩)
          (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
          (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)

    · -- Subcase 1b: `tsB + bt0A`
      have hcb_sum01 : cb 0 + cb 1 + cb 2 + cb 3 = M₂ := by
        rcases hsb_A with rfl | rfl <;> rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (dsimp at hapb_eq; subst hapb_eq; omega)
      have hwfb := wfz_of_water_prio h0A h1A h2B h3B hD_pos hcb_sum01 hcb_water hcb_prio
      change Pb b2b = ((1 : ℕ) : ℤ) * β b2b at hPb_b2
      change Pb b1b = Pb b2b + (((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * β b1b at hPb_b1
      change (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * D ≤ Pb apb - Pb b1b at hPb_ap_lb
      change min (Pb b1b + α sb - ((1 : ℕ) : ℤ) * β sb)
        (Pb b1b + (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * β apb +
          α sb - ((2 : ℕ) : ℤ) * β sb) ≤ Pb sb at hPb_sb_min
      change Pb sb ≤ Pb b1b + α sb - ((1 : ℕ) : ℤ) * β sb at hPb_sb_ub2
      change Pb apb ≤ Pb b1b + (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * β apb at hPb_ap_ub1
      change Pb apb ≤ Pb sb + ((2 : ℕ) : ℤ) * β apb - α apb at hPb_ap_ub2
      change α apb + ((2 : ℕ) : ℤ) * β sb ≤ α sb + ((2 : ℕ) : ℤ) * β apb at hw_sb_apb
      norm_num at hPb_b2 hPb_b1 hPb_ap_lb hPb_sb_ub2 hPb_ap_ub1 hPb_ap_ub2 hw_sb_apb
      have hPb23_eq : Pb 2 = Pb 3 ∧ (Pb 3 = β 3 ∨ Pb 3 = β 2) ∧ Pb b1b = Pb 2 := by
        rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hPb_b1, Or.inl hPb_b2, rfl⟩
        · exact ⟨hPb_b1.symm, Or.inr (hPb_b1.trans hPb_b2), hPb_b1⟩
      rw [hPb23_eq.2.2] at hPb_ap_lb hPb_sb_ub2 hPb_ap_ub1
      have hPb_sb_min' :
          imin (Pb 2 + α sb - β sb) (Pb 2 + β apb + α sb - 2 * β sb) ≤ Pb sb := by
        have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
        have h1 : ((1 : ℕ) : ℤ) = 1 := rfl
        have h21 : (2 : ℤ) - 1 = 1 := rfl
        rw [hPb23_eq.2.2, h2, h1, h21] at hPb_sb_min
        simp only [one_mul] at hPb_sb_min
        exact hPb_sb_min
      have hPb_sb_pos : 0 < Pb sb := lt_of_lt_of_le (hα_pos b2b) hPb_sb_ge
      have hwelf_btA2 : α 2 + 2 * β 0 + β 1 + β 3 ≤ α sb + 2 * β apb + β 2 + β 3 := by
        have h := hwelf_btA 2 (Or.inl rfl)
        change α 2 + ((2 : ℕ) : ℤ) * β 0 + ((1 : ℕ) : ℤ) * β 1 + ((1 : ℕ) : ℤ) * β 3 ≤
          α sb + ((2 : ℕ) : ℤ) * β apb + ((1 : ℕ) : ℤ) * β b1b + ((1 : ℕ) : ℤ) * β b2b at h
        norm_num at h
        rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      have hwelf_btA3 : α 3 + 2 * β 0 + β 1 + β 2 ≤ α sb + 2 * β apb + β 2 + β 3 := by
        have h := hwelf_btA 3 (Or.inr rfl)
        change α 3 + ((2 : ℕ) : ℤ) * β 0 + ((1 : ℕ) : ℤ) * β 1 + ((1 : ℕ) : ℤ) * β 2 ≤
          α sb + ((2 : ℕ) : ℤ) * β apb + ((1 : ℕ) : ℤ) * β b1b + ((1 : ℕ) : ℤ) * β b2b at h
        norm_num at h
        rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      have hbt_base_sb :
          Pb 2 = Pb 3 ∧ (Pb 3 = β 3 ∨ Pb 3 = β 2) ∧ D ≤ Pb apb - Pb 2 ∧
          imin (Pb 2 + α sb - β sb) (Pb 2 + β apb + α sb - 2 * β sb) ≤ Pb sb ∧
          Pb sb ≤ α sb ∧ 0 < Pb sb ∧ Pb sb ≤ Pb 2 + α sb - β sb ∧
          Pb apb ≤ Pb 2 + β apb ∧ Pb apb ≤ Pb sb + 2 * β apb - α apb ∧
          α apb + 2 * β sb ≤ α sb + 2 * β apb ∧
          α 2 + 2 * β 0 + β 1 + β 3 ≤ α sb + 2 * β apb + β 2 + β 3 ∧
          α 3 + 2 * β 0 + β 1 + β 2 ≤ α sb + 2 * β apb + β 2 + β 3 :=
        ⟨hPb23_eq.1, hPb23_eq.2.1, hPb_ap_lb, hPb_sb_min', hPb_sb_ub1, hPb_sb_pos,
         hPb_sb_ub2, hPb_ap_ub1, hPb_ap_ub2, hw_sb_apb, hwelf_btA2, hwelf_btA3⟩
      have hbt_core_sb :
          ((cb 2 : ℤ) * D = (cb 3 : ℤ) * D + D ∨ (cb 3 : ℤ) * D = (cb 2 : ℤ) * D + D) ∧
          α sb + (cb sb : ℤ) * D < 2 * β sb + (cb apb : ℤ) * D := by
        have hno_dead : ¬ ((D ≤ (cb sb : ℤ) * D ∧ α 2 < D ∧ (cb 2 : ℤ) * D + D ≤ (cb sb : ℤ) * D) ∨
            (D ≤ (cb sb : ℤ) * D ∧ α 3 < D ∧ (cb 3 : ℤ) * D + D ≤ (cb sb : ℤ) * D) ∨
            (((cb 2 : ℤ) * D = (cb 3 : ℤ) * D + D ∨ (cb 3 : ℤ) * D = (cb 2 : ℤ) * D + D) ∧
             (((cb 2 : ℤ) * D ≤ (cb apb : ℤ) * D ∨ (cb 3 : ℤ) * D ≤ (cb apb : ℤ) * D) ∨
              (D ≤ (cb sb : ℤ) * D ∧ (α 2 < D ∨ α 3 < D) ∧
               ((cb 2 : ℤ) * D + D ≤ (cb sb : ℤ) * D ∨ (cb 3 : ℤ) * D + D ≤ (cb sb : ℤ) * D))))) := by
          intro hd
          rcases hsb_A with rfl | rfl <;> (dsimp at hapb_eq; subst hapb_eq)
          · exact m4_bt0A0_dead hD_pos hM2D hb_ord ha_pos4 hpair hn0 hwfb hbt_base_sb hd
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
          · exact m4_bt0A1_dead hD_pos hM2D hb_ord ha_pos4 hpair hn0 hwfb hbt_base_sb hd
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
        rcases hobs_btA with ⟨hcsb1, ⟨ha_lt, he1⟩ | ⟨ha_lt, he2⟩⟩ |
            ⟨hcpar, hm_le | hmain | ⟨hcsb1, ⟨ha_lt, hpe1⟩ | ⟨ha_lt, hpe2⟩⟩⟩
        · exfalso; apply hno_dead
          have hDsb : D ≤ (cb sb : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
          have haD : α b1b < D := by rw [← hσD b1b]; exact mul_lt_mul_of_pos_right ha_lt (hσ_pos b1b)
          change ((1 : ℕ) : ℤ) * w b1b 1 + (cb b1b : ℤ) * w b1b 2 < (cb sb : ℤ) * w b1b 2 at he1
          have hpos1 := hpos b1b 1
          have hlt : (cb b1b : ℤ) < (cb sb : ℤ) :=
            lt_of_mul_lt_mul_right (by norm_num at he1; linarith) (le_of_lt (hpos b1b 2))
          have hgap : (cb b1b : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (cb b1b : ℤ) + 1 ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
          rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hDsb, haD, hgap⟩
          · exact Or.inr (Or.inl ⟨hDsb, haD, hgap⟩)
        · exfalso; apply hno_dead
          have hDsb : D ≤ (cb sb : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
          have haD : α b2b < D := by rw [← hσD b2b]; exact mul_lt_mul_of_pos_right ha_lt (hσ_pos b2b)
          change ((1 : ℕ) : ℤ) * w b2b 1 + (cb b2b : ℤ) * w b2b 2 < (cb sb : ℤ) * w b2b 2 at he2
          have hpos1 := hpos b2b 1
          have hlt : (cb b2b : ℤ) < (cb sb : ℤ) :=
            lt_of_mul_lt_mul_right (by norm_num at he2; linarith) (le_of_lt (hpos b2b 2))
          have hgap : (cb b2b : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (cb b2b : ℤ) + 1 ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
          rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨hDsb, haD, hgap⟩)
          · exact Or.inl ⟨hDsb, haD, hgap⟩
        · exfalso; apply hno_dead
          have hparD : (cb 2 : ℤ) * D = (cb 3 : ℤ) * D + D ∨ (cb 3 : ℤ) * D = (cb 2 : ℤ) * D + D := by
            rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcpar with h | h
            · left; have : (cb 2 : ℤ) = (cb 3 : ℤ) + 1 := by omega
              rw [this]; ring
            · right; have : (cb 3 : ℤ) = (cb 2 : ℤ) + 1 := by omega
              rw [this]; ring
            · right; have : (cb 3 : ℤ) = (cb 2 : ℤ) + 1 := by omega
              rw [this]; ring
            · left; have : (cb 2 : ℤ) = (cb 3 : ℤ) + 1 := by omega
              rw [this]; ring
          have hmD : (cb 2 : ℤ) * D ≤ (cb apb : ℤ) * D ∨ (cb 3 : ℤ) * D ≤ (cb apb : ℤ) * D := by
            have h23 : cb 2 ≤ cb apb ∨ cb 3 ≤ cb apb := by
              rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact min_le_iff.mp hm_le
              · exact (min_le_iff.mp hm_le).symm
            rcases h23 with h | h
            · exact Or.inl (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (le_of_lt hD_pos))
            · exact Or.inr (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (le_of_lt hD_pos))
          exact Or.inr (Or.inr ⟨hparD, Or.inl hmD⟩)
        · have hparD : (cb 2 : ℤ) * D = (cb 3 : ℤ) * D + D ∨ (cb 3 : ℤ) * D = (cb 2 : ℤ) * D + D := by
            rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcpar with h | h
            · left; have : (cb 2 : ℤ) = (cb 3 : ℤ) + 1 := by omega
              rw [this]; ring
            · right; have : (cb 3 : ℤ) = (cb 2 : ℤ) + 1 := by omega
              rw [this]; ring
            · right; have : (cb 3 : ℤ) = (cb 2 : ℤ) + 1 := by omega
              rw [this]; ring
            · left; have : (cb 2 : ℤ) = (cb 3 : ℤ) + 1 := by omega
              rw [this]; ring
          have hm := mul_lt_mul_of_pos_right hmain (hσ_pos sb)
          change (w sb 0 + (cb sb : ℤ) * w sb 2) * σ sb <
            (((2 : ℕ) : ℤ) * w sb 1 + (cb apb : ℤ) * w sb 2) * σ sb at hm
          rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, hσD sb] at hm; norm_num at hm
          exact ⟨hparD, hm⟩
        · exfalso; apply hno_dead
          have hparD : (cb 2 : ℤ) * D = (cb 3 : ℤ) * D + D ∨ (cb 3 : ℤ) * D = (cb 2 : ℤ) * D + D := by
            rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcpar with h | h
            · left; have : (cb 2 : ℤ) = (cb 3 : ℤ) + 1 := by omega
              rw [this]; ring
            · right; have : (cb 3 : ℤ) = (cb 2 : ℤ) + 1 := by omega
              rw [this]; ring
            · right; have : (cb 3 : ℤ) = (cb 2 : ℤ) + 1 := by omega
              rw [this]; ring
            · left; have : (cb 2 : ℤ) = (cb 3 : ℤ) + 1 := by omega
              rw [this]; ring
          have hDsb : D ≤ (cb sb : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
          have haD : α 2 < D ∨ α 3 < D := by
            have h := mul_lt_mul_of_pos_right ha_lt (hσ_pos b1b)
            rw [hσD b1b] at h
            rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl h; exact Or.inr h]
          change ((1 : ℕ) : ℤ) * w b1b 1 + ((min (cb b1b) (cb b2b) : ℕ) : ℤ) * w b1b 2 <
            (cb sb : ℤ) * w b1b 2 at hpe1
          have hpos1 := hpos b1b 1
          have hlt : ((min (cb b1b) (cb b2b) : ℕ) : ℤ) < (cb sb : ℤ) :=
            lt_of_mul_lt_mul_right (by have h1 : ((1 : ℕ) : ℤ) = 1 := rfl; rw [h1, one_mul] at hpe1; linarith) (le_of_lt (hpos b1b 2))
          have hgap : (cb 2 : ℤ) * D + D ≤ (cb sb : ℤ) * D ∨ (cb 3 : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
            rcases min_choice (cb b1b) (cb b2b) with hm | hm <;> rw [hm] at hlt
            · have hd : (cb b1b : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
                have := mul_le_mul_of_nonneg_right (by omega : (cb b1b : ℤ) + 1 ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
              rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl hd; exact Or.inr hd]
            · have hd : (cb b2b : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
                have := mul_le_mul_of_nonneg_right (by omega : (cb b2b : ℤ) + 1 ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
              rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr hd; exact Or.inl hd]
          exact Or.inr (Or.inr ⟨hparD, Or.inr ⟨hDsb, haD, hgap⟩⟩)
        · exfalso; apply hno_dead
          have hparD : (cb 2 : ℤ) * D = (cb 3 : ℤ) * D + D ∨ (cb 3 : ℤ) * D = (cb 2 : ℤ) * D + D := by
            rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcpar with h | h
            · left; have : (cb 2 : ℤ) = (cb 3 : ℤ) + 1 := by omega
              rw [this]; ring
            · right; have : (cb 3 : ℤ) = (cb 2 : ℤ) + 1 := by omega
              rw [this]; ring
            · right; have : (cb 3 : ℤ) = (cb 2 : ℤ) + 1 := by omega
              rw [this]; ring
            · left; have : (cb 2 : ℤ) = (cb 3 : ℤ) + 1 := by omega
              rw [this]; ring
          have hDsb : D ≤ (cb sb : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
          have haD : α 2 < D ∨ α 3 < D := by
            have h := mul_lt_mul_of_pos_right ha_lt (hσ_pos b2b)
            rw [hσD b2b] at h
            rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr h; exact Or.inl h]
          change ((1 : ℕ) : ℤ) * w b2b 1 + ((min (cb b1b) (cb b2b) : ℕ) : ℤ) * w b2b 2 <
            (cb sb : ℤ) * w b2b 2 at hpe2
          have hpos1 := hpos b2b 1
          have hlt : ((min (cb b1b) (cb b2b) : ℕ) : ℤ) < (cb sb : ℤ) :=
            lt_of_mul_lt_mul_right (by have h1 : ((1 : ℕ) : ℤ) = 1 := rfl; rw [h1, one_mul] at hpe2; linarith) (le_of_lt (hpos b2b 2))
          have hgap : (cb 2 : ℤ) * D + D ≤ (cb sb : ℤ) * D ∨ (cb 3 : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
            rcases min_choice (cb b1b) (cb b2b) with hm | hm <;> rw [hm] at hlt
            · have hd : (cb b1b : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
                have := mul_le_mul_of_nonneg_right (by omega : (cb b1b : ℤ) + 1 ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
              rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl hd; exact Or.inr hd]
            · have hd : (cb b2b : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
                have := mul_le_mul_of_nonneg_right (by omega : (cb b2b : ℤ) + 1 ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
              rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr hd; exact Or.inl hd]
          exact Or.inr (Or.inr ⟨hparD, Or.inr ⟨hDsb, haD, hgap⟩⟩)

      rcases hPt1_bounds with ⟨hPt1_s, hPt1_u3, hPt1_min, hPt1_ub1, hPt1_ub2, hPt0_ub1, hPt0_ub2, hct0_le, hct1_le⟩
      rcases hbt_base_sb with ⟨b0', b1', b2', b3', b4', b5', b6', b7', b8', b9', b10', b11'⟩
      rcases hst_B with rfl | rfl <;> rcases hsb_A with rfl | rfl <;>
        (dsimp at hu3t_eq hapb_eq; subst hu3t_eq; subst hapb_eq)
      · exact m4_pair_tsB2_btA0 hD_pos hM2D hb_ord ha_pos4 hpair hwf0 hwA0 hwf1 hwA1
          hwft ⟨hwelf_ts0, hwelf_ts1, hw_u3t, hPt_st, hPt_u3, hPt1_s, hPt1_u3, hPt1_min,
                hPt1_ub1, hPt1_ub2, hPt_10, hPt0_ub1, hPt0_ub2, hct_st_u3D, hct0_le, hct1_le, hobs_tsB_clean⟩
          hwfb ⟨b0', b1', b2', b3', b4', b5', b6', b7', b8', b9', b10', b11', hbt_core_sb.1, hbt_core_sb.2⟩
          (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
          (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
          (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
      · exact m4_pair_tsB2_btA1 hD_pos hM2D hb_ord ha_pos4 hpair hwf0 hwA0 hwf1 hwA1
          hwft ⟨hwelf_ts0, hwelf_ts1, hw_u3t, hPt_st, hPt_u3, hPt1_s, hPt1_u3, hPt1_min,
                hPt1_ub1, hPt1_ub2, hPt_10, hPt0_ub1, hPt0_ub2, hct_st_u3D, hct0_le, hct1_le, hobs_tsB_clean⟩
          hwfb ⟨b0', b1', b2', b3', b4', b5', b6', b7', b8', b9', b10', b11', hbt_core_sb.1, hbt_core_sb.2⟩
          (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
          (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
          (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
          (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
      · exact m4_pair_tsB3_btA0 hD_pos hM2D hb_ord ha_pos4 hpair hwf0 hwA0 hwf1 hwA1
          hwft ⟨hwelf_ts0, hwelf_ts1, hw_u3t, hPt_st, hPt_u3, hPt1_s, hPt1_u3, hPt1_min,
                hPt1_ub1, hPt1_ub2, hPt_10, hPt0_ub1, hPt0_ub2, hct_st_u3D, hct0_le, hct1_le, hobs_tsB_clean⟩
          hwfb ⟨b0', b1', b2', b3', b4', b5', b6', b7', b8', b9', b10', b11', hbt_core_sb.1, hbt_core_sb.2⟩
          (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
          (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
      · exact m4_pair_tsB3_btA1 hD_pos hM2D hb_ord ha_pos4 hpair hwf0 hwA0 hwf1 hwA1
          hwft ⟨hwelf_ts0, hwelf_ts1, hw_u3t, hPt_st, hPt_u3, hPt1_s, hPt1_u3, hPt1_min,
                hPt1_ub1, hPt1_ub2, hPt_10, hPt0_ub1, hPt0_ub2, hct_st_u3D, hct0_le, hct1_le, hobs_tsB_clean⟩
          hwfb ⟨b0', b1', b2', b3', b4', b5', b6', b7', b8', b9', b10', b11', hbt_core_sb.1, hbt_core_sb.2⟩
          (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
          (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
          (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
          (int_gap hD_pos _ _) (int_gap hD_pos _ _)

  · -- =========================================================================
    -- CASE 2: `ts` has `st ∈ A = {0, 1}` (`tsA`)
    -- =========================================================================
    have hct_sum01 : ct 0 + ct 1 + ct 2 + ct 3 = M₂ := by
      rcases hst_A with rfl | rfl <;> rcases hb_pair_t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (dsimp at hapt_eq; subst hapt_eq; omega)
    have hwft := wfz_of_water_prio h0A h1A h2B h3B hD_pos hct_sum01 hct_water hct_prio
    change Pt b1t = ((2 : ℕ) : ℤ) * β b1t at hPt_b1
    change (((2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) * D ≤ Pt apt - Pt b1t at hPt_ap_lb
    change min (Pt b1t + α st - ((2 : ℕ) : ℤ) * β st)
      (Pt b1t + (((2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) * β apt +
        α st - ((2 : ℕ) : ℤ) * β st) ≤ Pt st at hPt_st_min
    change Pt st ≤ Pt b1t + α st - ((2 : ℕ) : ℤ) * β st at hPt_st_ub2
    change Pt apt ≤ Pt b1t + (((2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) * β apt at hPt_ap_ub1
    change Pt apt ≤ Pt st + ((2 : ℕ) : ℤ) * β apt - α apt at hPt_ap_ub2
    change α apt + ((2 : ℕ) : ℤ) * β st ≤ α st + ((2 : ℕ) : ℤ) * β apt at hw_st_apt
    norm_num at hPt_b1 hPt_ap_lb hPt_st_ub2 hPt_ap_ub1 hPt_ap_ub2 hw_st_apt
    have hPt_st_eq : Pt b1t + α st - 2 * β st = Pt st := by
      have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
      rw [h2, sub_self, zero_mul, add_zero, min_self] at hPt_st_min
      omega
    have hPt_ap_lb' : Pt b1t ≤ Pt apt := by omega
    have hwelf_tsA2 : α 2 + 2 * β 0 + 2 * β 1 ≤ α st + 2 * β apt + 2 * β b1t := by
      have h := hwelf_tsA 2 (Or.inl rfl)
      change α 2 + ((2 : ℕ) : ℤ) * β 0 + ((2 : ℕ) : ℤ) * β 1 ≤
        α st + ((2 : ℕ) : ℤ) * β apt + ((2 : ℕ) : ℤ) * β b1t at h
      norm_num at h; exact h
    have hwelf_tsA3 : α 3 + 2 * β 0 + 2 * β 1 ≤ α st + 2 * β apt + 2 * β b1t := by
      have h := hwelf_tsA 3 (Or.inr rfl)
      change α 3 + ((2 : ℕ) : ℤ) * β 0 + ((2 : ℕ) : ℤ) * β 1 ≤
        α st + ((2 : ℕ) : ℤ) * β apt + ((2 : ℕ) : ℤ) * β b1t at h
      norm_num at h; exact h
    have hst_21 : w st 2 ≤ w st 1 := by
      rcases hst_A with rfl | rfl <;> [exact le_of_lt h0A; exact le_of_lt h1A]
    have hapt_21 : w apt 2 ≤ w apt 1 := by
      rcases hst_A with rfl | rfl <;> (dsimp at hapt_eq; rw [hapt_eq]) <;>
        [exact le_of_lt h1A; exact le_of_lt h0A]
    have hb1t_12 : w b1t 1 < w b1t 2 := by rcases hb_pair_t with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hb2t_12 : w b2t 1 < w b2t 2 := by rcases hb_pair_t with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hβ_b1t_lt : β b1t < D := by rcases hb_pair_t with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hβ_st_gt : D < β st := by rcases hst_A with rfl | rfl <;> assumption
    have hPt_st_pos : 0 < Pt st := lt_of_lt_of_le (hα_pos b2t) hPt_st_ge
    have hPt_ap_pos : 0 < Pt apt := by linarith [hβ_pos b1t]

    -- Prune dead `tsA` obstructions (`env` and `cap = 0`), leaving `(ct b2t : ℤ) * D < β b2t + (ct b1t : ℤ) * D`
    have hobs_tsA_core : (ct b2t : ℤ) * D < β b2t + (ct b1t : ℤ) * D := by
      rcases hobs_tsA with ⟨hcst1, ⟨ha_b1, he1⟩ | ⟨_, he2⟩⟩ |
          ⟨hcap0, h0a | h0b | h0c⟩ | ⟨_, hmain⟩
      · exfalso
        have hDst : D ≤ (ct st : ℤ) * D := by
          have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (ct st : ℤ)) (le_of_lt hD_pos); linarith
        have ha_b1D : α b1t < D := by
          rw [← hσD b1t]; exact mul_lt_mul_of_pos_right ha_b1 (hσ_pos b1t)
        have hm := mul_lt_mul_of_pos_right he1 (hσ_pos b1t)
        change (((2 : ℕ) : ℤ) * w b1t 1 + (ct b1t : ℤ) * w b1t 2) * σ b1t <
          (ct st : ℤ) * w b1t 2 * σ b1t at hm
        rw [add_mul, mul_assoc, mul_assoc, mul_assoc, hσD b1t] at hm; norm_num at hm
        have hpr := hct_prio b1t st hb1t_12 hst_21 hcst1
        change Pt st + ((ct st - 1 : ℕ) : ℤ) * D + 1 ≤ Pt b1t + (ct b1t : ℤ) * D at hpr
        have hsub : ((ct st - 1 : ℕ) : ℤ) * D = (ct st : ℤ) * D - D := by
          have : ((ct st - 1 : ℕ) : ℤ) = (ct st : ℤ) - 1 := by omega
          rw [this]; ring
        rw [hsub] at hpr
        have hPt_lt : Pt st < Pt b1t := by
          by_cases hc2 : ct b1t + 2 ≤ ct st
          · have h2D : (ct b1t : ℤ) * D + 2 * D ≤ (ct st : ℤ) * D := by
              have := mul_le_mul_of_nonneg_right (by omega : (ct b1t : ℤ) + 2 ≤ (ct st : ℤ)) (le_of_lt hD_pos); linarith
            linarith
          · have hlt_c : (ct b1t : ℤ) * D < (ct st : ℤ) * D := by linarith [hβ_pos b1t]
            have hlt_n : (ct b1t : ℤ) < (ct st : ℤ) := lt_of_mul_lt_mul_right hlt_c (le_of_lt hD_pos)
            have heq_c : (ct st : ℤ) = (ct b1t : ℤ) + 1 := by omega
            have heq_D : (ct st : ℤ) * D = (ct b1t : ℤ) * D + D := by rw [heq_c]; ring
            linarith
        rcases hb_pair_t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hst_A with rfl | rfl <;> (dsimp at hapt_eq; subst hapt_eq)
          · exact m4_contra_tsA0_env2 hD_pos hM2D hb_ord ha_pos4 hpair hn0 hwf1 hwA1 hwft
              ⟨hPt_b2, hPt_b1, hPt_ap_lb', hPt_st_eq, hPt_st_ub1, hPt_st_ge, hPt_ap_ub1,
               hPt_ap_ub2, hw_st_apt, hwelf_tsA2, hwelf_tsA3, hDst, ha_b1D, hm, hPt_lt⟩
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
          · exact m4_contra_tsA1_env2 hD_pos hM2D hb_ord ha_pos4 hpair hn0 hwf1 hwA1 hwft
              ⟨hPt_b2, hPt_b1, hPt_ap_lb', hPt_st_eq, hPt_st_ub1, hPt_st_ge, hPt_ap_ub1,
               hPt_ap_ub2, hw_st_apt, hwelf_tsA2, hwelf_tsA3, hDst, ha_b1D, hm, hPt_lt⟩
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
        · have hβ23_eq : β 2 = β 3 := le_antisymm hβ_b21t hβ32
          have hb_sw : β 1 ≤ β 0 ∧ D < β 1 ∧ β 3 < D ∧ β 2 ≤ β 3 ∧ 0 < β 2 :=
            ⟨hβ10, hβ1_gt, hβ3_lt, by linarith, hβ_pos 2⟩
          have ha_sw : 0 < α 0 ∧ 0 < α 1 ∧ 0 < α 3 ∧ 0 < α 2 :=
            ⟨hα_pos 0, hα_pos 1, hα_pos 3, hα_pos 2⟩
          rcases hst_A with rfl | rfl <;> (dsimp at hapt_eq; subst hapt_eq)
          · exact m4_contra_tsA0_env2 hD_pos hM2D hb_sw ha_sw
              (hpair_swap23 hpair) (hn0_swap23 hn0)
              (wfz_swap23 hwf1) (m4_wA1_swap23 hwA1) (wfz_swap23 hwft)
              ⟨hPt_b2, hPt_b1, hPt_ap_lb', hPt_st_eq, hPt_st_ub1, hPt_st_ge, hPt_ap_ub1,
               hPt_ap_ub2, hw_st_apt, hwelf_tsA3, hwelf_tsA2, hDst, ha_b1D, hm, hPt_lt⟩
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
          · exact m4_contra_tsA1_env2 hD_pos hM2D hb_sw ha_sw
              (hpair_swap23 hpair) (hn0_swap23 hn0)
              (wfz_swap23 hwf1) (m4_wA1_swap23 hwA1) (wfz_swap23 hwft)
              ⟨hPt_b2, hPt_b1, hPt_ap_lb', hPt_st_eq, hPt_st_ub1, hPt_st_ge, hPt_ap_ub1,
               hPt_ap_ub2, hw_st_apt, hwelf_tsA3, hwelf_tsA2, hDst, ha_b1D, hm, hPt_lt⟩
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
      · exfalso
        have hlt_c : (ct b2t : ℤ) < (ct st : ℤ) :=
          lt_of_mul_lt_mul_right he2 (le_of_lt (hpos b2t 2))
        have hpr := hct_prio b2t st hb2t_12 hst_21 hcst1
        change Pt st + ((ct st - 1 : ℕ) : ℤ) * D + 1 ≤ Pt b2t + (ct b2t : ℤ) * D at hpr
        rw [hPt_b2, zero_add] at hpr
        have hle_D : (ct b2t : ℤ) * D ≤ ((ct st - 1 : ℕ) : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        linarith
      · exfalso
        have hcb1_le1 : ct b1t ≤ 1 := by
          by_cases h1 : 1 ≤ ct b1t
          · have hwt := hct_water apt b1t h1
            change Pt b1t + ((ct b1t - 1 : ℕ) : ℤ) * D ≤ Pt apt + (ct apt : ℤ) * D at hwt
            rw [hcap0] at hwt; simp only [Nat.cast_zero, zero_mul, add_zero] at hwt
            have : ((ct b1t - 1 : ℕ) : ℤ) * D ≤ 0 * D := by linarith
            have := (mul_le_mul_iff_left₀ hD_pos).mp this; omega
          · omega
        by_cases hcst1 : 1 ≤ ct st
        · change w st 0 + (ct st : ℤ) * w st 2 < ((1 : ℕ) : ℤ) * w st 1 at h0a
          have hm := mul_lt_mul_of_pos_right h0a (hσ_pos st)
          rw [add_mul, mul_assoc, mul_assoc, hσD st] at hm; norm_num at hm
          have hDst : D ≤ (ct st : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (ct st : ℤ)) (le_of_lt hD_pos); linarith
          linarith
        · have hcst0 : ct st = 0 := by omega
          have hcb2_ge3 : 3 ≤ ct b2t := by omega
          have hwt := hct_water apt b2t (by omega)
          change Pt b2t + ((ct b2t - 1 : ℕ) : ℤ) * D ≤ Pt apt + (ct apt : ℤ) * D at hwt
          rw [hPt_b2, hcap0] at hwt; simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hwt
          have h2D : 2 * D ≤ ((ct b2t - 1 : ℕ) : ℤ) * D :=
            mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
          linarith
      · exfalso
        change ((2 : ℕ) : ℤ) * w b1t 1 + (ct b1t : ℤ) * w b1t 2 < ((1 : ℕ) : ℤ) * w b1t 1 at h0b
        have hw1 := hpos b1t 1; have hw2 := hpos b1t 2
        have hnn : (0 : ℤ) ≤ (ct b1t : ℤ) := Nat.cast_nonneg _
        norm_num at h0b; nlinarith
      · exfalso
        change (ct b2t : ℤ) * w b2t 2 < ((1 : ℕ) : ℤ) * w b2t 1 at h0c
        have hlt1 : (ct b2t : ℤ) < 1 :=
          lt_of_mul_lt_mul_right (by norm_num at h0c; nlinarith) (le_of_lt (hpos b2t 2))
        have hcb2_0 : ct b2t = 0 := by omega
        have hcb1_le1 : ct b1t ≤ 1 := by
          by_cases h1 : 1 ≤ ct b1t
          · have hwt := hct_water apt b1t h1
            change Pt b1t + ((ct b1t - 1 : ℕ) : ℤ) * D ≤ Pt apt + (ct apt : ℤ) * D at hwt
            rw [hcap0] at hwt; simp only [Nat.cast_zero, zero_mul, add_zero] at hwt
            have : ((ct b1t - 1 : ℕ) : ℤ) * D ≤ 0 * D := by linarith
            have := (mul_le_mul_iff_left₀ hD_pos).mp this; omega
          · omega
        have hcst_ge3 : 3 ≤ ct st := by omega
        have hpr := hct_prio b2t st hb2t_12 hst_21 (by omega)
        change Pt st + ((ct st - 1 : ℕ) : ℤ) * D + 1 ≤ Pt b2t + (ct b2t : ℤ) * D at hpr
        rw [hPt_b2, hcb2_0] at hpr; simp only [Nat.cast_zero, zero_mul, add_zero] at hpr
        have hnn : 0 ≤ ((ct st - 1 : ℕ) : ℤ) * D :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
        linarith
      · have hm := mul_lt_mul_of_pos_right hmain (hσ_pos b2t)
        change (ct b2t : ℤ) * w b2t 2 * σ b2t <
          (((1 : ℕ) : ℤ) * w b2t 1 + (ct b1t : ℤ) * w b2t 2) * σ b2t at hm
        rw [mul_assoc, add_mul, mul_assoc, mul_assoc, hσD b2t] at hm; norm_num at hm; exact hm

    -- Unpack `(2, 1, 1)` balanced-3-slot dichotomy (`bt0`) against `tsA`
    rcases b2_bal3_sharp_dichotomy (M₁ := 4) (d₁ := 2) (d₂ := 1) (d₃ := 1)
        hpos h0A h1A h2B h3B hβ10 hβ32 hN₀ (by omega) rfl (by omega) (by omega) (by omega)
        (M₂ := M₂) (by omega) with
      hx |
      ⟨sb, _, _, u3b, _, _, hsb_B, hu3b_eq, _, hwelf_btB, _⟩ |
      ⟨sb, apb, b1b, b2b, Pb, cb, hsb_A, hapb_eq, hb_pair_b, _, hcb_sum,
        hPb_b2, hPb_b1, hPb_ap_lb, hPb_sb_min, hPb_sb_ub1, hPb_sb_ge, hPb_sb_ub2, _,
        hPb_ap_ub1, hPb_ap_ub2, hw_sb_apb, hwelf_btA, hcb_water, hcb_prio, hobs_btA⟩
    · exact hno hx
    · -- Subcase 2a: `tsA + bt0B` — immediate 15-line welfare + waterfill contradiction!
      have hβ_b1t_eq : β b1t = β 2 := by
        rcases hb_pair_t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact le_antisymm hβ32 hβ_b21t
      have hw_ts_sb : α sb + 2 * β 0 + 2 * β 1 ≤ α st + 2 * β apt + 2 * β 2 := by
        rw [← hβ_b1t_eq]
        rcases hsb_B with rfl | rfl <;> [exact hwelf_tsA2; exact hwelf_tsA3]
      have hw_bt_st : α st + 2 * β apt + β 2 + β 3 ≤ α sb + 2 * β 0 + β 1 + β u3b := by
        have h := hwelf_btB st hst_A
        change α st + ((2 : ℕ) : ℤ) * (w (if st = 0 then 1 else 0) 1 * σ (if st = 0 then 1 else 0)) +
          ((1 : ℕ) : ℤ) * β 2 + ((1 : ℕ) : ℤ) * β 3 ≤
          α sb + ((2 : ℕ) : ℤ) * β 0 + ((1 : ℕ) : ℤ) * β 1 + ((1 : ℕ) : ℤ) * β u3b at h
        rw [← hapt_eq] at h; norm_num at h; exact h
      have hb1_b3_le : β 1 + β 3 ≤ β 2 + β u3b := by linarith
      rcases hsb_B with rfl | rfl <;> (dsimp at hu3b_eq; subst hu3b_eq)
      · linarith
      · have hD_lt_2b2 : D < 2 * β b1t := by rw [hβ_b1t_eq]; linarith
        have hβ_b2t_lt : β b2t < D := by rcases hb_pair_t with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
        have hct_b2_le : ct b2t ≤ ct b1t := by
          have hltD : (ct b2t : ℤ) * D < ((ct b1t : ℤ) + 1) * D := by linarith
          have hlt : (ct b2t : ℤ) < (ct b1t : ℤ) + 1 := lt_of_mul_lt_mul_right hltD (le_of_lt hD_pos)
          omega
        by_cases hcb1_1 : 1 ≤ ct b1t
        · have hwt := hct_water b2t b1t hcb1_1
          change Pt b1t + ((ct b1t - 1 : ℕ) : ℤ) * D ≤ Pt b2t + (ct b2t : ℤ) * D at hwt
          rw [hPt_b2, hPt_b1, zero_add] at hwt
          have hsub : ((ct b1t - 1 : ℕ) : ℤ) * D = (ct b1t : ℤ) * D - D := by
            have : ((ct b1t - 1 : ℕ) : ℤ) = (ct b1t : ℤ) - 1 := by omega
            rw [this]; ring
          rw [hsub] at hwt
          have hleD : (ct b2t : ℤ) * D ≤ (ct b1t : ℤ) * D :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hct_b2_le) (le_of_lt hD_pos)
          linarith
        · have hcb1_0 : ct b1t = 0 := by omega
          have hcb2_0 : ct b2t = 0 := by omega
          have hsum_A : ct st + ct apt = M₂ := by
            have : ct st + ct apt + ct b1t + ct b2t = M₂ := hct_sum
            omega
          by_cases hcst1 : 1 ≤ ct st
          · have hpr := hct_prio b2t st hb2t_12 hst_21 hcst1
            change Pt st + ((ct st - 1 : ℕ) : ℤ) * D + 1 ≤ Pt b2t + (ct b2t : ℤ) * D at hpr
            rw [hPt_b2, hcb2_0] at hpr; simp only [Nat.cast_zero, zero_mul, add_zero] at hpr
            have hnn : 0 ≤ ((ct st - 1 : ℕ) : ℤ) * D :=
              mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
            linarith
          · have hcapt1 : 1 ≤ ct apt := by omega
            have hpr := hct_prio b2t apt hb2t_12 hapt_21 hcapt1
            change Pt apt + ((ct apt - 1 : ℕ) : ℤ) * D + 1 ≤ Pt b2t + (ct b2t : ℤ) * D at hpr
            rw [hPt_b2, hcb2_0] at hpr; simp only [Nat.cast_zero, zero_mul, add_zero] at hpr
            have hnn : 0 ≤ ((ct apt - 1 : ℕ) : ℤ) * D :=
              mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
            linarith

    · -- Subcase 2b: `tsA + bt0A`
      have hcb_sum01 : cb 0 + cb 1 + cb 2 + cb 3 = M₂ := by
        rcases hsb_A with rfl | rfl <;> rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (dsimp at hapb_eq; subst hapb_eq; omega)
      have hwfb := wfz_of_water_prio h0A h1A h2B h3B hD_pos hcb_sum01 hcb_water hcb_prio
      change Pb b2b = ((1 : ℕ) : ℤ) * β b2b at hPb_b2
      change Pb b1b = Pb b2b + (((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * β b1b at hPb_b1
      change (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * D ≤ Pb apb - Pb b1b at hPb_ap_lb
      change min (Pb b1b + α sb - ((1 : ℕ) : ℤ) * β sb)
        (Pb b1b + (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * β apb +
          α sb - ((2 : ℕ) : ℤ) * β sb) ≤ Pb sb at hPb_sb_min
      change Pb sb ≤ Pb b1b + α sb - ((1 : ℕ) : ℤ) * β sb at hPb_sb_ub2
      change Pb apb ≤ Pb b1b + (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * β apb at hPb_ap_ub1
      change Pb apb ≤ Pb sb + ((2 : ℕ) : ℤ) * β apb - α apb at hPb_ap_ub2
      change α apb + ((2 : ℕ) : ℤ) * β sb ≤ α sb + ((2 : ℕ) : ℤ) * β apb at hw_sb_apb
      norm_num at hPb_b2 hPb_b1 hPb_ap_lb hPb_sb_ub2 hPb_ap_ub1 hPb_ap_ub2 hw_sb_apb
      have hPb23_eq : Pb 2 = Pb 3 ∧ (Pb 3 = β 3 ∨ Pb 3 = β 2) ∧ Pb b1b = Pb 2 := by
        rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hPb_b1, Or.inl hPb_b2, rfl⟩
        · exact ⟨hPb_b1.symm, Or.inr (hPb_b1.trans hPb_b2), hPb_b1⟩
      rw [hPb23_eq.2.2] at hPb_ap_lb hPb_sb_ub2 hPb_ap_ub1
      have hPb_sb_min' :
          imin (Pb 2 + α sb - β sb) (Pb 2 + β apb + α sb - 2 * β sb) ≤ Pb sb := by
        have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
        have h1 : ((1 : ℕ) : ℤ) = 1 := rfl
        have h21 : (2 : ℤ) - 1 = 1 := rfl
        rw [hPb23_eq.2.2, h2, h1, h21] at hPb_sb_min
        simp only [one_mul] at hPb_sb_min
        exact hPb_sb_min
      have hPb_sb_pos : 0 < Pb sb := lt_of_lt_of_le (hα_pos b2b) hPb_sb_ge
      have hwelf_btA2 : α 2 + 2 * β 0 + β 1 + β 3 ≤ α sb + 2 * β apb + β 2 + β 3 := by
        have h := hwelf_btA 2 (Or.inl rfl)
        change α 2 + ((2 : ℕ) : ℤ) * β 0 + ((1 : ℕ) : ℤ) * β 1 + ((1 : ℕ) : ℤ) * β 3 ≤
          α sb + ((2 : ℕ) : ℤ) * β apb + ((1 : ℕ) : ℤ) * β b1b + ((1 : ℕ) : ℤ) * β b2b at h
        norm_num at h
        rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      have hwelf_btA3 : α 3 + 2 * β 0 + β 1 + β 2 ≤ α sb + 2 * β apb + β 2 + β 3 := by
        have h := hwelf_btA 3 (Or.inr rfl)
        change α 3 + ((2 : ℕ) : ℤ) * β 0 + ((1 : ℕ) : ℤ) * β 1 + ((1 : ℕ) : ℤ) * β 2 ≤
          α sb + ((2 : ℕ) : ℤ) * β apb + ((1 : ℕ) : ℤ) * β b1b + ((1 : ℕ) : ℤ) * β b2b at h
        norm_num at h
        rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      have hbt_base_sb :
          Pb 2 = Pb 3 ∧ (Pb 3 = β 3 ∨ Pb 3 = β 2) ∧ D ≤ Pb apb - Pb 2 ∧
          imin (Pb 2 + α sb - β sb) (Pb 2 + β apb + α sb - 2 * β sb) ≤ Pb sb ∧
          Pb sb ≤ α sb ∧ 0 < Pb sb ∧ Pb sb ≤ Pb 2 + α sb - β sb ∧
          Pb apb ≤ Pb 2 + β apb ∧ Pb apb ≤ Pb sb + 2 * β apb - α apb ∧
          α apb + 2 * β sb ≤ α sb + 2 * β apb ∧
          α 2 + 2 * β 0 + β 1 + β 3 ≤ α sb + 2 * β apb + β 2 + β 3 ∧
          α 3 + 2 * β 0 + β 1 + β 2 ≤ α sb + 2 * β apb + β 2 + β 3 :=
        ⟨hPb23_eq.1, hPb23_eq.2.1, hPb_ap_lb, hPb_sb_min', hPb_sb_ub1, hPb_sb_pos,
         hPb_sb_ub2, hPb_ap_ub1, hPb_ap_ub2, hw_sb_apb, hwelf_btA2, hwelf_btA3⟩
      have hbt_core_sb :
          ((cb 2 : ℤ) * D = (cb 3 : ℤ) * D + D ∨ (cb 3 : ℤ) * D = (cb 2 : ℤ) * D + D) ∧
          α sb + (cb sb : ℤ) * D < 2 * β sb + (cb apb : ℤ) * D := by
        have hno_dead : ¬ ((D ≤ (cb sb : ℤ) * D ∧ α 2 < D ∧ (cb 2 : ℤ) * D + D ≤ (cb sb : ℤ) * D) ∨
            (D ≤ (cb sb : ℤ) * D ∧ α 3 < D ∧ (cb 3 : ℤ) * D + D ≤ (cb sb : ℤ) * D) ∨
            (((cb 2 : ℤ) * D = (cb 3 : ℤ) * D + D ∨ (cb 3 : ℤ) * D = (cb 2 : ℤ) * D + D) ∧
             (((cb 2 : ℤ) * D ≤ (cb apb : ℤ) * D ∨ (cb 3 : ℤ) * D ≤ (cb apb : ℤ) * D) ∨
              (D ≤ (cb sb : ℤ) * D ∧ (α 2 < D ∨ α 3 < D) ∧
               ((cb 2 : ℤ) * D + D ≤ (cb sb : ℤ) * D ∨ (cb 3 : ℤ) * D + D ≤ (cb sb : ℤ) * D))))) := by
          intro hd
          rcases hsb_A with rfl | rfl <;> (dsimp at hapb_eq; subst hapb_eq)
          · exact m4_bt0A0_dead hD_pos hM2D hb_ord ha_pos4 hpair hn0 hwfb hbt_base_sb hd
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
          · exact m4_bt0A1_dead hD_pos hM2D hb_ord ha_pos4 hpair hn0 hwfb hbt_base_sb hd
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
              (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
        rcases hobs_btA with ⟨hcsb1, ⟨ha_lt, he1⟩ | ⟨ha_lt, he2⟩⟩ |
            ⟨hcpar, hm_le | hmain | ⟨hcsb1, ⟨ha_lt, hpe1⟩ | ⟨ha_lt, hpe2⟩⟩⟩
        · exfalso; apply hno_dead
          have hDsb : D ≤ (cb sb : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
          have haD : α b1b < D := by rw [← hσD b1b]; exact mul_lt_mul_of_pos_right ha_lt (hσ_pos b1b)
          change ((1 : ℕ) : ℤ) * w b1b 1 + (cb b1b : ℤ) * w b1b 2 < (cb sb : ℤ) * w b1b 2 at he1
          have hpos1 := hpos b1b 1
          have hlt : (cb b1b : ℤ) < (cb sb : ℤ) :=
            lt_of_mul_lt_mul_right (by norm_num at he1; linarith) (le_of_lt (hpos b1b 2))
          have hgap : (cb b1b : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (cb b1b : ℤ) + 1 ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
          rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hDsb, haD, hgap⟩
          · exact Or.inr (Or.inl ⟨hDsb, haD, hgap⟩)
        · exfalso; apply hno_dead
          have hDsb : D ≤ (cb sb : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
          have haD : α b2b < D := by rw [← hσD b2b]; exact mul_lt_mul_of_pos_right ha_lt (hσ_pos b2b)
          change ((1 : ℕ) : ℤ) * w b2b 1 + (cb b2b : ℤ) * w b2b 2 < (cb sb : ℤ) * w b2b 2 at he2
          have hpos1 := hpos b2b 1
          have hlt : (cb b2b : ℤ) < (cb sb : ℤ) :=
            lt_of_mul_lt_mul_right (by norm_num at he2; linarith) (le_of_lt (hpos b2b 2))
          have hgap : (cb b2b : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (cb b2b : ℤ) + 1 ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
          rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨hDsb, haD, hgap⟩)
          · exact Or.inl ⟨hDsb, haD, hgap⟩
        · exfalso; apply hno_dead
          have hparD : (cb 2 : ℤ) * D = (cb 3 : ℤ) * D + D ∨ (cb 3 : ℤ) * D = (cb 2 : ℤ) * D + D := by
            rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcpar with h | h
            · left; have : (cb 2 : ℤ) = (cb 3 : ℤ) + 1 := by omega
              rw [this]; ring
            · right; have : (cb 3 : ℤ) = (cb 2 : ℤ) + 1 := by omega
              rw [this]; ring
            · right; have : (cb 3 : ℤ) = (cb 2 : ℤ) + 1 := by omega
              rw [this]; ring
            · left; have : (cb 2 : ℤ) = (cb 3 : ℤ) + 1 := by omega
              rw [this]; ring
          have hmD : (cb 2 : ℤ) * D ≤ (cb apb : ℤ) * D ∨ (cb 3 : ℤ) * D ≤ (cb apb : ℤ) * D := by
            have h23 : cb 2 ≤ cb apb ∨ cb 3 ≤ cb apb := by
              rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact min_le_iff.mp hm_le
              · exact (min_le_iff.mp hm_le).symm
            rcases h23 with h | h
            · exact Or.inl (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (le_of_lt hD_pos))
            · exact Or.inr (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (le_of_lt hD_pos))
          exact Or.inr (Or.inr ⟨hparD, Or.inl hmD⟩)
        · have hparD : (cb 2 : ℤ) * D = (cb 3 : ℤ) * D + D ∨ (cb 3 : ℤ) * D = (cb 2 : ℤ) * D + D := by
            rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcpar with h | h
            · left; have : (cb 2 : ℤ) = (cb 3 : ℤ) + 1 := by omega
              rw [this]; ring
            · right; have : (cb 3 : ℤ) = (cb 2 : ℤ) + 1 := by omega
              rw [this]; ring
            · right; have : (cb 3 : ℤ) = (cb 2 : ℤ) + 1 := by omega
              rw [this]; ring
            · left; have : (cb 2 : ℤ) = (cb 3 : ℤ) + 1 := by omega
              rw [this]; ring
          have hm := mul_lt_mul_of_pos_right hmain (hσ_pos sb)
          change (w sb 0 + (cb sb : ℤ) * w sb 2) * σ sb <
            (((2 : ℕ) : ℤ) * w sb 1 + (cb apb : ℤ) * w sb 2) * σ sb at hm
          rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, hσD sb] at hm; norm_num at hm
          exact ⟨hparD, hm⟩
        · exfalso; apply hno_dead
          have hparD : (cb 2 : ℤ) * D = (cb 3 : ℤ) * D + D ∨ (cb 3 : ℤ) * D = (cb 2 : ℤ) * D + D := by
            rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcpar with h | h
            · left; have : (cb 2 : ℤ) = (cb 3 : ℤ) + 1 := by omega
              rw [this]; ring
            · right; have : (cb 3 : ℤ) = (cb 2 : ℤ) + 1 := by omega
              rw [this]; ring
            · right; have : (cb 3 : ℤ) = (cb 2 : ℤ) + 1 := by omega
              rw [this]; ring
            · left; have : (cb 2 : ℤ) = (cb 3 : ℤ) + 1 := by omega
              rw [this]; ring
          have hDsb : D ≤ (cb sb : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
          have haD : α 2 < D ∨ α 3 < D := by
            have h := mul_lt_mul_of_pos_right ha_lt (hσ_pos b1b)
            rw [hσD b1b] at h
            rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl h; exact Or.inr h]
          change ((1 : ℕ) : ℤ) * w b1b 1 + ((min (cb b1b) (cb b2b) : ℕ) : ℤ) * w b1b 2 <
            (cb sb : ℤ) * w b1b 2 at hpe1
          have hpos1 := hpos b1b 1
          have hlt : ((min (cb b1b) (cb b2b) : ℕ) : ℤ) < (cb sb : ℤ) :=
            lt_of_mul_lt_mul_right (by have h1 : ((1 : ℕ) : ℤ) = 1 := rfl; rw [h1, one_mul] at hpe1; linarith) (le_of_lt (hpos b1b 2))
          have hgap : (cb 2 : ℤ) * D + D ≤ (cb sb : ℤ) * D ∨ (cb 3 : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
            rcases min_choice (cb b1b) (cb b2b) with hm | hm <;> rw [hm] at hlt
            · have hd : (cb b1b : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
                have := mul_le_mul_of_nonneg_right (by omega : (cb b1b : ℤ) + 1 ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
              rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl hd; exact Or.inr hd]
            · have hd : (cb b2b : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
                have := mul_le_mul_of_nonneg_right (by omega : (cb b2b : ℤ) + 1 ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
              rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr hd; exact Or.inl hd]
          exact Or.inr (Or.inr ⟨hparD, Or.inr ⟨hDsb, haD, hgap⟩⟩)
        · exfalso; apply hno_dead
          have hparD : (cb 2 : ℤ) * D = (cb 3 : ℤ) * D + D ∨ (cb 3 : ℤ) * D = (cb 2 : ℤ) * D + D := by
            rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcpar with h | h
            · left; have : (cb 2 : ℤ) = (cb 3 : ℤ) + 1 := by omega
              rw [this]; ring
            · right; have : (cb 3 : ℤ) = (cb 2 : ℤ) + 1 := by omega
              rw [this]; ring
            · right; have : (cb 3 : ℤ) = (cb 2 : ℤ) + 1 := by omega
              rw [this]; ring
            · left; have : (cb 2 : ℤ) = (cb 3 : ℤ) + 1 := by omega
              rw [this]; ring
          have hDsb : D ≤ (cb sb : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
          have haD : α 2 < D ∨ α 3 < D := by
            have h := mul_lt_mul_of_pos_right ha_lt (hσ_pos b2b)
            rw [hσD b2b] at h
            rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr h; exact Or.inl h]
          change ((1 : ℕ) : ℤ) * w b2b 1 + ((min (cb b1b) (cb b2b) : ℕ) : ℤ) * w b2b 2 <
            (cb sb : ℤ) * w b2b 2 at hpe2
          have hpos1 := hpos b2b 1
          have hlt : ((min (cb b1b) (cb b2b) : ℕ) : ℤ) < (cb sb : ℤ) :=
            lt_of_mul_lt_mul_right (by have h1 : ((1 : ℕ) : ℤ) = 1 := rfl; rw [h1, one_mul] at hpe2; linarith) (le_of_lt (hpos b2b 2))
          have hgap : (cb 2 : ℤ) * D + D ≤ (cb sb : ℤ) * D ∨ (cb 3 : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
            rcases min_choice (cb b1b) (cb b2b) with hm | hm <;> rw [hm] at hlt
            · have hd : (cb b1b : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
                have := mul_le_mul_of_nonneg_right (by omega : (cb b1b : ℤ) + 1 ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
              rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl hd; exact Or.inr hd]
            · have hd : (cb b2b : ℤ) * D + D ≤ (cb sb : ℤ) * D := by
                have := mul_le_mul_of_nonneg_right (by omega : (cb b2b : ℤ) + 1 ≤ (cb sb : ℤ)) (le_of_lt hD_pos); linarith
              rcases hb_pair_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr hd; exact Or.inl hd]
          exact Or.inr (Or.inr ⟨hparD, Or.inr ⟨hDsb, haD, hgap⟩⟩)

      rcases hbt_base_sb with ⟨b0', b1', b2', b3', b4', b5', b6', b7', b8', b9', b10', b11'⟩
      rcases hb_pair_t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hst_A with rfl | rfl <;> rcases hsb_A with rfl | rfl <;>
          (dsimp at hapt_eq hapb_eq; subst hapt_eq; subst hapb_eq)
        · exact m4_pair_tsA0_btA0 hD_pos hM2D hb_ord ha_pos4 hpair hwf0 hwA0 hwf1 hwA1
            hwft ⟨hPt_b2, hPt_b1, hPt_ap_lb', hPt_st_eq, hPt_st_ub1, hPt_st_ge, hPt_ap_ub1,
                  hPt_ap_ub2, hw_st_apt, hwelf_tsA2, hwelf_tsA3, hobs_tsA_core⟩
            hwfb ⟨b0', b1', b2', b3', b4', b5', b6', b7', b8', b9', b10', b11', hbt_core_sb.1, hbt_core_sb.2⟩
            (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
        · exact m4_pair_tsA0_btA1 hD_pos hM2D hb_ord ha_pos4 hpair hwf0 hwA0 hwf1 hwA1
            hwft ⟨hPt_b2, hPt_b1, hPt_ap_lb', hPt_st_eq, hPt_st_ub1, hPt_st_ge, hPt_ap_ub1,
                  hPt_ap_ub2, hw_st_apt, hwelf_tsA2, hwelf_tsA3, hobs_tsA_core⟩
            hwfb ⟨b0', b1', b2', b3', b4', b5', b6', b7', b8', b9', b10', b11', hbt_core_sb.1, hbt_core_sb.2⟩
            (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
            (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
        · exact m4_pair_tsA1_btA0 hD_pos hM2D hb_ord ha_pos4 hpair hwf0 hwA0 hwf1 hwA1
            hwft ⟨hPt_b2, hPt_b1, hPt_ap_lb', hPt_st_eq, hPt_st_ub1, hPt_st_ge, hPt_ap_ub1,
                  hPt_ap_ub2, hw_st_apt, hwelf_tsA2, hwelf_tsA3, hobs_tsA_core⟩
            hwfb ⟨b0', b1', b2', b3', b4', b5', b6', b7', b8', b9', b10', b11', hbt_core_sb.1, hbt_core_sb.2⟩
            (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
        · exact m4_pair_tsA1_btA1 hD_pos hM2D hb_ord ha_pos4 hpair hwf0 hwA0 hwf1 hwA1
            hwft ⟨hPt_b2, hPt_b1, hPt_ap_lb', hPt_st_eq, hPt_st_ub1, hPt_st_ge, hPt_ap_ub1,
                  hPt_ap_ub2, hw_st_apt, hwelf_tsA2, hwelf_tsA3, hobs_tsA_core⟩
            hwfb ⟨b0', b1', b2', b3', b4', b5', b6', b7', b8', b9', b10', b11', hbt_core_sb.1, hbt_core_sb.2⟩
            (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
            (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
      · -- `(b1t, b2t) = (3, 2)` forces `β 2 = β 3`: swap `2 ↔ 3` across `(a, b, p0, c0, p1, c1, pt, ct, pb, cb)`!
        have hβ23_eq : β 2 = β 3 := le_antisymm hβ_b21t hβ32
        have hb_sw : β 1 ≤ β 0 ∧ D < β 1 ∧ β 3 < D ∧ β 2 ≤ β 3 ∧ 0 < β 2 :=
          ⟨hβ10, hβ1_gt, hβ3_lt, by linarith, hβ_pos 2⟩
        have ha_sw : 0 < α 0 ∧ 0 < α 1 ∧ 0 < α 3 ∧ 0 < α 2 :=
          ⟨hα_pos 0, hα_pos 1, hα_pos 3, hα_pos 2⟩
        have hb0_sw : Pb 3 = Pb 2 := b0'.symm
        have hb1_sw : Pb 2 = β 2 ∨ Pb 2 = β 3 := by
          rw [b0']; exact b1'.symm
        have hb2_sw : D ≤ Pb apb - Pb 3 := by rw [← b0']; exact b2'
        have hb3_sw : imin (Pb 3 + α sb - β sb) (Pb 3 + β apb + α sb - 2 * β sb) ≤ Pb sb := by
          rw [← b0']; exact b3'
        have hb6_sw : Pb sb ≤ Pb 3 + α sb - β sb := by rw [← b0']; exact b6'
        have hb7_sw : Pb apb ≤ Pb 3 + β apb := by rw [← b0']; exact b7'
        have hb10_sw : α 3 + 2 * β 0 + β 1 + β 2 ≤ α sb + 2 * β apb + β 3 + β 2 := by linarith
        have hb11_sw : α 2 + 2 * β 0 + β 1 + β 3 ≤ α sb + 2 * β apb + β 3 + β 2 := by linarith
        have hpar_sw : (cb 3 : ℤ) * D = (cb 2 : ℤ) * D + D ∨ (cb 2 : ℤ) * D = (cb 3 : ℤ) * D + D :=
          hbt_core_sb.1.symm
        rcases hst_A with rfl | rfl <;> rcases hsb_A with rfl | rfl <;>
          (dsimp at hapt_eq hapb_eq; subst hapt_eq; subst hapb_eq)
        · exact m4_pair_tsA0_btA0 hD_pos hM2D hb_sw ha_sw (hpair_swap23 hpair)
            (wfz_swap23 hwf0) (m4_wA0_swap23 hwA0) (wfz_swap23 hwf1) (m4_wA1_swap23 hwA1)
            (wfz_swap23 hwft)
            ⟨hPt_b2, hPt_b1, hPt_ap_lb', hPt_st_eq, hPt_st_ub1, hPt_st_ge, hPt_ap_ub1,
             hPt_ap_ub2, hw_st_apt, hwelf_tsA3, hwelf_tsA2, hobs_tsA_core⟩
            (wfz_swap23 hwfb)
            ⟨hb0_sw, hb1_sw, hb2_sw, hb3_sw, b4', b5', hb6_sw, hb7_sw, b8', b9', hb10_sw, hb11_sw,
             hpar_sw, hbt_core_sb.2⟩
            (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
        · exact m4_pair_tsA0_btA1 hD_pos hM2D hb_sw ha_sw (hpair_swap23 hpair)
            (wfz_swap23 hwf0) (m4_wA0_swap23 hwA0) (wfz_swap23 hwf1) (m4_wA1_swap23 hwA1)
            (wfz_swap23 hwft)
            ⟨hPt_b2, hPt_b1, hPt_ap_lb', hPt_st_eq, hPt_st_ub1, hPt_st_ge, hPt_ap_ub1,
             hPt_ap_ub2, hw_st_apt, hwelf_tsA3, hwelf_tsA2, hobs_tsA_core⟩
            (wfz_swap23 hwfb)
            ⟨hb0_sw, hb1_sw, hb2_sw, hb3_sw, b4', b5', hb6_sw, hb7_sw, b8', b9', hb10_sw, hb11_sw,
             hpar_sw, hbt_core_sb.2⟩
            (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
            (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
        · exact m4_pair_tsA1_btA0 hD_pos hM2D hb_sw ha_sw (hpair_swap23 hpair)
            (wfz_swap23 hwf0) (m4_wA0_swap23 hwA0) (wfz_swap23 hwf1) (m4_wA1_swap23 hwA1)
            (wfz_swap23 hwft)
            ⟨hPt_b2, hPt_b1, hPt_ap_lb', hPt_st_eq, hPt_st_ub1, hPt_st_ge, hPt_ap_ub1,
             hPt_ap_ub2, hw_st_apt, hwelf_tsA3, hwelf_tsA2, hobs_tsA_core⟩
            (wfz_swap23 hwfb)
            ⟨hb0_sw, hb1_sw, hb2_sw, hb3_sw, b4', b5', hb6_sw, hb7_sw, b8', b9', hb10_sw, hb11_sw,
             hpar_sw, hbt_core_sb.2⟩
            (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
        · exact m4_pair_tsA1_btA1 hD_pos hM2D hb_sw ha_sw (hpair_swap23 hpair)
            (wfz_swap23 hwf0) (m4_wA0_swap23 hwA0) (wfz_swap23 hwf1) (m4_wA1_swap23 hwA1)
            (wfz_swap23 hwft)
            ⟨hPt_b2, hPt_b1, hPt_ap_lb', hPt_st_eq, hPt_st_ub1, hPt_st_ge, hPt_ap_ub1,
             hPt_ap_ub2, hw_st_apt, hwelf_tsA3, hwelf_tsA2, hobs_tsA_core⟩
            (wfz_swap23 hwfb)
            ⟨hb0_sw, hb1_sw, hb2_sw, hb3_sw, b4', b5', hb6_sw, hb7_sw, b8', b9', hb10_sw, hb11_sw,
             hpar_sw, hbt_core_sb.2⟩
            (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)
            (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _) (int_gap hD_pos _ _)

end TruthMines.AdditiveEFX
