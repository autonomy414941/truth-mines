import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TruthMines.RadoBoundedness.Defs
import TruthMines.RadoBoundedness.PadicColoring
import TruthMines.RadoBoundedness.ArchimedeanColoring

/-!
# Main Bound: Every Non-Rado Three-Variable Linear Equation Is 12-Colourable

This module combines the 3-fold circular `p`-adic colouring lemmas (`PadicColoring`) with the
two-base product and single-base logarithmic 12-colouring lemmas (`ArchimedeanColoring`) to prove:

```
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 12.
```

This halves the 2006 bound `minColours a ≤ 24` of Fox and Kleitman (*On Rado's boundedness
conjecture*, J. Combin. Theory Ser. A 113 (2006), 84–100, Theorem 2) and improves the earlier
16-colour bound (`minColours_le_sixteen`, now deduced as a one-line corollary), narrowing the
homogeneous 3-variable threshold of Ben Green's Open Problem 21
(`Green21.green_21.variants.fox_kleitman_sharp`) to `[4, 12]`.
-/

set_option autoImplicit false

namespace TruthMines.RadoBoundedness

/-! ## Normalization helpers: coprimality and gcd permutations -/

/-- Dividing three coefficients by their common gcd yields a primitive representative. -/
lemma natAbs_ediv_gcd_coprime {a₁ a₂ a₃ : ℤ} (h₁ : a₁ ≠ 0) :
    let g := Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) a₃.natAbs
    0 < g ∧
    a₁ = (g : ℤ) * (a₁ / (g : ℤ)) ∧
    a₂ = (g : ℤ) * (a₂ / (g : ℤ)) ∧
    a₃ = (g : ℤ) * (a₃ / (g : ℤ)) ∧
    Nat.gcd (Nat.gcd (a₁ / (g : ℤ)).natAbs (a₂ / (g : ℤ)).natAbs) (a₃ / (g : ℤ)).natAbs = 1 := by
  intro g
  have h1_pos : 0 < a₁.natAbs := Int.natAbs_pos.mpr h₁
  have hg1 : g ∣ a₁.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hg2 : g ∣ a₂.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hg3 : g ∣ a₃.natAbs := Nat.gcd_dvd_right _ _
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg1 h1_pos
  have hd1 : (g : ℤ) ∣ a₁ := Int.natCast_dvd.mpr hg1
  have hd2 : (g : ℤ) ∣ a₂ := Int.natCast_dvd.mpr hg2
  have hd3 : (g : ℤ) ∣ a₃ := Int.natCast_dvd.mpr hg3
  have he1 : a₁ = (g : ℤ) * (a₁ / (g : ℤ)) := (Int.mul_ediv_cancel' hd1).symm
  have he2 : a₂ = (g : ℤ) * (a₂ / (g : ℤ)) := (Int.mul_ediv_cancel' hd2).symm
  have he3 : a₃ = (g : ℤ) * (a₃ / (g : ℤ)) := (Int.mul_ediv_cancel' hd3).symm
  refine ⟨hg_pos, he1, he2, he3, ?_⟩
  set d := Nat.gcd (Nat.gcd (a₁ / (g : ℤ)).natAbs (a₂ / (g : ℤ)).natAbs) (a₃ / (g : ℤ)).natAbs
  have hna1 : a₁.natAbs = g * (a₁ / (g : ℤ)).natAbs := by
    conv_lhs => rw [he1]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hna2 : a₂.natAbs = g * (a₂ / (g : ℤ)).natAbs := by
    conv_lhs => rw [he2]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hna3 : a₃.natAbs = g * (a₃ / (g : ℤ)).natAbs := by
    conv_lhs => rw [he3]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hgd1 : g * d ∣ a₁.natAbs := by
    rw [hna1]; exact mul_dvd_mul_left g (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have hgd2 : g * d ∣ a₂.natAbs := by
    rw [hna2]; exact mul_dvd_mul_left g (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hgd3 : g * d ∣ a₃.natAbs := by
    rw [hna3]; exact mul_dvd_mul_left g (Nat.gcd_dvd_right _ _)
  have hgd_g : g * d ∣ g := Nat.dvd_gcd (Nat.dvd_gcd hgd1 hgd2) hgd3
  have hd_one : d ∣ 1 := by
    rcases hgd_g with ⟨k, hk⟩
    have : d * k = 1 := by
      have : g * (d * k) = g * 1 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hg_pos this
    exact ⟨k, this.symm⟩
  exact Nat.eq_one_of_dvd_one hd_one

private lemma gcd_swap₁₂ (x y z : ℕ) : Nat.gcd (Nat.gcd y x) z = Nat.gcd (Nat.gcd x y) z := by
  rw [Nat.gcd_comm y x]

private lemma gcd_swap₂₃ (x y z : ℕ) : Nat.gcd (Nat.gcd x z) y = Nat.gcd (Nat.gcd x y) z := by
  rw [Nat.gcd_assoc, Nat.gcd_comm z y, ← Nat.gcd_assoc]

/-! ## Two positive, subadditive negative (`u₁ ≤ u₂ < u₃ < u₁ + u₂`) -/

private lemma contra_two_pos_subadditive_neg_twelve {u₁ u₂ u₃ S₁₂ S₁₃ S₂₃ S₁₂₃ : ℕ}
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂₃ : u₂ < u₃) (hsub : u₃ < u₁ + u₂)
    (hS₁₂ : S₁₂ = u₁ + u₂) (hS₁₃ : S₁₃ = u₃ - u₁)
    (hS₂₃ : S₂₃ = u₃ - u₂) (hS₁₂₃ : S₁₂₃ = u₁ + u₂ - u₃)
    (hprod : u₁ ^ 6 * u₂ ^ 6 * u₃ ^ 6 ≤ S₁₂ ^ 4 * S₁₃ ^ 4 * S₂₃ ^ 4 * S₁₂₃ ^ 5) :
    False := by
  have hu₂ : 0 < u₂ := by omega
  have hu₃ : 0 < u₃ := by omega
  have hS₁₂_le : S₁₂ ≤ 2 * u₂ := by omega
  have hS₁₃_le : S₁₃ ≤ u₂ := by omega
  have hS₂₃_le : S₂₃ ≤ u₁ := by omega
  have hamgm1 : 4 * S₂₃ * S₁₂₃ ≤ u₁ ^ 2 := by
    have hsum : S₂₃ + S₁₂₃ = u₁ := by omega
    zify at hsum ⊢; nlinarith [sq_nonneg ((S₂₃ : ℤ) - (S₁₂₃ : ℤ))]
  have hamgm2 : 4 * S₁₃ * S₁₂₃ ≤ u₂ ^ 2 := by
    have hsum : S₁₃ + S₁₂₃ = u₂ := by omega
    zify at hsum ⊢; nlinarith [sq_nonneg ((S₁₃ : ℤ) - (S₁₂₃ : ℤ))]
  have hsq : u₁ ^ 12 * u₂ ^ 12 * u₃ ^ 12 ≤ S₁₂ ^ 8 * S₁₃ ^ 8 * S₂₃ ^ 8 * S₁₂₃ ^ 10 := by
    have h2 := Nat.mul_le_mul hprod hprod
    calc u₁ ^ 12 * u₂ ^ 12 * u₃ ^ 12
        = (u₁ ^ 6 * u₂ ^ 6 * u₃ ^ 6) * (u₁ ^ 6 * u₂ ^ 6 * u₃ ^ 6) := by ring
      _ ≤ (S₁₂ ^ 4 * S₁₃ ^ 4 * S₂₃ ^ 4 * S₁₂₃ ^ 5) *
          (S₁₂ ^ 4 * S₁₃ ^ 4 * S₂₃ ^ 4 * S₁₂₃ ^ 5) := h2
      _ = S₁₂ ^ 8 * S₁₃ ^ 8 * S₂₃ ^ 8 * S₁₂₃ ^ 10 := by ring
  have h1 : u₁ * u₂ ^ 9 ≤ u₃ ^ 12 := by
    have hu13 : u₁ ≤ u₃ := by omega
    have hu23 : u₂ ≤ u₃ := by omega
    have hu3_ge1 : 1 ≤ u₃ := by omega
    calc u₁ * u₂ ^ 9 ≤ u₃ * u₃ ^ 9 := by gcongr
      _ = u₃ ^ 10 * 1 ^ 2 := by ring
      _ ≤ u₃ ^ 10 * u₃ ^ 2 := by gcongr
      _ = u₃ ^ 12 := by ring
  have hpos : 0 < u₁ ^ 12 * u₂ ^ 12 * u₃ ^ 12 := by positivity
  have hbound : 2 ^ 20 * (u₁ ^ 12 * u₂ ^ 12 * u₃ ^ 12) ≤
      2 ^ 8 * (u₁ ^ 12 * u₂ ^ 12 * u₃ ^ 12) := by
    calc 2 ^ 20 * (u₁ ^ 12 * u₂ ^ 12 * u₃ ^ 12)
        ≤ 2 ^ 20 * (S₁₂ ^ 8 * S₁₃ ^ 8 * S₂₃ ^ 8 * S₁₂₃ ^ 10) := Nat.mul_le_mul_left _ hsq
      _ = S₁₂ ^ 8 * S₁₃ ^ 3 * S₂₃ ^ 3 * (4 * S₂₃ * S₁₂₃) ^ 5 * (4 * S₁₃ * S₁₂₃) ^ 5 := by ring
      _ ≤ (2 * u₂) ^ 8 * u₂ ^ 3 * u₁ ^ 3 * (u₁ ^ 2) ^ 5 * (u₂ ^ 2) ^ 5 := by gcongr
      _ = 2 ^ 8 * (u₁ ^ 12 * u₂ ^ 12) * (u₁ * u₂ ^ 9) := by ring
      _ ≤ 2 ^ 8 * (u₁ ^ 12 * u₂ ^ 12) * u₃ ^ 12 := by gcongr
      _ = 2 ^ 8 * (u₁ ^ 12 * u₂ ^ 12 * u₃ ^ 12) := by ring
  have hlt : 2 ^ 8 * (u₁ ^ 12 * u₂ ^ 12 * u₃ ^ 12) <
      2 ^ 20 * (u₁ ^ 12 * u₂ ^ 12 * u₃ ^ 12) :=
    Nat.mul_lt_mul_of_pos_right (by norm_num) hpos
  omega

/-! ## One positive, two negative (`u₁ x₁ = u₂ x₂ + u₃ x₃`, `0 < u₁ < u₂ ≤ u₃`) -/

private lemma contra_one_pos_two_neg_twelve {u₁ u₂ u₃ S₁₂ S₁₃ S₂₃ S₁₂₃ : ℕ}
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ < u₂) (hu₂₃ : u₂ ≤ u₃)
    (hS₁₂ : S₁₂ = u₂ - u₁) (hS₁₃ : S₁₃ = u₃ - u₁)
    (hS₂₃ : S₂₃ = u₂ + u₃) (hS₁₂₃ : S₁₂₃ = u₃ + u₂ - u₁)
    (hnot34 : u₂ ^ 2 * u₃ < u₁ ^ 2 * u₃ + u₁ * u₂ ^ 2)
    (hnot43 : u₂ * u₃ ^ 2 < u₁ * u₃ ^ 2 + u₁ ^ 2 * u₂)
    (hprod : u₁ ^ 14 * u₂ ^ 14 * u₃ ^ 16 ≤ S₁₂ ^ 13 * S₁₃ ^ 10 * S₂₃ ^ 10 * S₁₂₃ ^ 11) :
    False := by
  have hu₂ : 0 < u₂ := by omega
  have hu₃ : 0 < u₃ := by omega
  -- From ¬prod34 and u₂ ≤ u₃: 8 u₂ < 13 u₁
  have h8u₂ : 8 * u₂ < 13 * u₁ := by
    have h1 : u₂ ^ 2 * u₃ < (u₁ ^ 2 + u₁ * u₂) * u₃ := by
      have : u₁ * u₂ ^ 2 ≤ u₁ * u₂ * u₃ := by
        calc u₁ * u₂ ^ 2 = (u₁ * u₂) * u₂ := by ring
          _ ≤ (u₁ * u₂) * u₃ := Nat.mul_le_mul_left _ hu₂₃
          _ = u₁ * u₂ * u₃ := by ring
      nlinarith
    have h2 : u₂ ^ 2 < u₁ ^ 2 + u₁ * u₂ := Nat.lt_of_mul_lt_mul_right h1
    by_contra hge
    nlinarith
  -- From ¬prod43: S₁₂ * u₃ ^ 2 < u₁ ^ 2 * u₂
  have hS12_u3 : S₁₂ * u₃ ^ 2 ≤ u₁ ^ 2 * u₂ := by
    zify [hS₁₂, show u₁ ≤ u₂ by omega] at hnot43 ⊢
    nlinarith
  -- Derived consequence of Q_S12 + hS12_u3: u₂ * u₃ ^ 42 ≤ u₁ ^ 12 * S₁₃ ^ 10 * S₂₃ ^ 10 * S₁₂₃ ^ 11
  have hred : u₂ * u₃ ^ 42 ≤ u₁ ^ 12 * S₁₃ ^ 10 * S₂₃ ^ 10 * S₁₂₃ ^ 11 := by
    have h1 : u₁ ^ 14 * u₂ ^ 13 * (u₂ * u₃ ^ 42) ≤
        u₁ ^ 14 * u₂ ^ 13 * (u₁ ^ 12 * S₁₃ ^ 10 * S₂₃ ^ 10 * S₁₂₃ ^ 11) := by
      calc u₁ ^ 14 * u₂ ^ 13 * (u₂ * u₃ ^ 42)
          = u₃ ^ 26 * (u₁ ^ 14 * u₂ ^ 14 * u₃ ^ 16) := by ring
        _ ≤ u₃ ^ 26 * (S₁₂ ^ 13 * S₁₃ ^ 10 * S₂₃ ^ 10 * S₁₂₃ ^ 11) := Nat.mul_le_mul_left _ hprod
        _ = (S₁₂ * u₃ ^ 2) ^ 13 * S₁₃ ^ 10 * S₂₃ ^ 10 * S₁₂₃ ^ 11 := by ring
        _ ≤ (u₁ ^ 2 * u₂) ^ 13 * S₁₃ ^ 10 * S₂₃ ^ 10 * S₁₂₃ ^ 11 := by gcongr
        _ = u₁ ^ 14 * u₂ ^ 13 * (u₁ ^ 12 * S₁₃ ^ 10 * S₂₃ ^ 10 * S₁₂₃ ^ 11) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  by_cases hlow : 4 * u₃ ≤ 7 * u₁
  · -- Small upper ratio: u₃ ≤ 7/4 * u₁
    have h13S₁₂ : 13 * S₁₂ ≤ 5 * u₂ := by omega
    have h7S₁₃ : 7 * S₁₃ ≤ 3 * u₃ := by omega
    have hS₂₃_le : S₂₃ ≤ 2 * u₃ := by omega
    have h8S₁₂₃ : 8 * S₁₂₃ ≤ 13 * u₃ := by omega
    have hpos : 0 < u₁ ^ 14 * u₂ ^ 14 * u₃ ^ 16 := by positivity
    have hbound : 13 ^ 13 * 7 ^ 10 * 8 ^ 11 * 4 ^ 15 * (u₁ ^ 14 * u₂ ^ 14 * u₃ ^ 16) ≤
        5 ^ 13 * 3 ^ 10 * 2 ^ 10 * 13 ^ 11 * 7 ^ 15 * (u₁ ^ 14 * u₂ ^ 14 * u₃ ^ 16) := by
      calc 13 ^ 13 * 7 ^ 10 * 8 ^ 11 * 4 ^ 15 * (u₁ ^ 14 * u₂ ^ 14 * u₃ ^ 16)
          ≤ 13 ^ 13 * 7 ^ 10 * 8 ^ 11 * 4 ^ 15 * (S₁₂ ^ 13 * S₁₃ ^ 10 * S₂₃ ^ 10 * S₁₂₃ ^ 11) :=
            Nat.mul_le_mul_left _ hprod
        _ = 4 ^ 15 * (13 * S₁₂) ^ 13 * (7 * S₁₃) ^ 10 * S₂₃ ^ 10 * (8 * S₁₂₃) ^ 11 := by ring
        _ ≤ 4 ^ 15 * (5 * u₂) ^ 13 * (3 * u₃) ^ 10 * (2 * u₃) ^ 10 * (13 * u₃) ^ 11 := by gcongr
        _ = 5 ^ 13 * 3 ^ 10 * 2 ^ 10 * 13 ^ 11 * u₂ ^ 13 * (4 * u₃) ^ 15 * u₃ ^ 16 := by ring
        _ ≤ 5 ^ 13 * 3 ^ 10 * 2 ^ 10 * 13 ^ 11 * u₂ ^ 13 * (7 * u₁) ^ 15 * u₃ ^ 16 := by gcongr
        _ = 5 ^ 13 * 3 ^ 10 * 2 ^ 10 * 13 ^ 11 * 7 ^ 15 * (u₁ ^ 14 * u₂ ^ 13 * u₁ * u₃ ^ 16) := by ring
        _ ≤ 5 ^ 13 * 3 ^ 10 * 2 ^ 10 * 13 ^ 11 * 7 ^ 15 * (u₁ ^ 14 * u₂ ^ 13 * u₂ * u₃ ^ 16) := by
            gcongr
        _ = 5 ^ 13 * 3 ^ 10 * 2 ^ 10 * 13 ^ 11 * 7 ^ 15 * (u₁ ^ 14 * u₂ ^ 14 * u₃ ^ 16) := by ring
    have hcoeff : 5 ^ 13 * 3 ^ 10 * 2 ^ 10 * 13 ^ 11 * 7 ^ 15 <
        13 ^ 13 * 7 ^ 10 * 8 ^ 11 * 4 ^ 15 := by norm_num
    have hlt := Nat.mul_lt_mul_of_pos_right hcoeff hpos
    omega
  · push Not at hlow
    by_cases hmid : 2 * u₃ ≤ 5 * u₁
    · -- Intermediate upper ratio: 7/4 * u₁ < u₃ ≤ 5/2 * u₁
      have h5S₁₃ : 5 * S₁₃ ≤ 3 * u₃ := by omega
      have h14S₂₃ : 14 * S₂₃ ≤ 27 * u₃ := by omega
      have h14S₁₂₃ : 14 * S₁₂₃ ≤ 19 * u₃ := by omega
      have hpos : 0 < u₁ ^ 12 * u₃ ^ 31 := by positivity
      have hbound : 5 ^ 10 * 14 ^ 21 * 7 ^ 11 * (u₁ ^ 12 * u₃ ^ 31) ≤
          3 ^ 10 * 27 ^ 10 * 19 ^ 11 * 4 ^ 11 * (u₁ ^ 12 * u₃ ^ 31) := by
        calc 5 ^ 10 * 14 ^ 21 * 7 ^ 11 * (u₁ ^ 12 * u₃ ^ 31)
            = 5 ^ 10 * 14 ^ 21 * (7 * u₁) ^ 11 * u₁ * u₃ ^ 31 := by ring
          _ ≤ 5 ^ 10 * 14 ^ 21 * (4 * u₃) ^ 11 * u₂ * u₃ ^ 31 := by gcongr
          _ = 5 ^ 10 * 14 ^ 21 * 4 ^ 11 * (u₂ * u₃ ^ 42) := by ring
          _ ≤ 5 ^ 10 * 14 ^ 21 * 4 ^ 11 * (u₁ ^ 12 * S₁₃ ^ 10 * S₂₃ ^ 10 * S₁₂₃ ^ 11) :=
              Nat.mul_le_mul_left _ hred
          _ = 4 ^ 11 * u₁ ^ 12 * (5 * S₁₃) ^ 10 * (14 * S₂₃) ^ 10 * (14 * S₁₂₃) ^ 11 := by ring
          _ ≤ 4 ^ 11 * u₁ ^ 12 * (3 * u₃) ^ 10 * (27 * u₃) ^ 10 * (19 * u₃) ^ 11 := by gcongr
          _ = 3 ^ 10 * 27 ^ 10 * 19 ^ 11 * 4 ^ 11 * (u₁ ^ 12 * u₃ ^ 31) := by ring
      have hcoeff : 3 ^ 10 * 27 ^ 10 * 19 ^ 11 * 4 ^ 11 <
          5 ^ 10 * 14 ^ 21 * 7 ^ 11 := by norm_num
      have hlt := Nat.mul_lt_mul_of_pos_right hcoeff hpos
      omega
    · -- Large upper ratio: 5/2 * u₁ < u₃
      push Not at hmid
      have hS₁₃_le : S₁₃ ≤ u₃ := by omega
      have h20S₂₃ : 20 * S₂₃ ≤ 33 * u₃ := by omega
      have h4S₁₂₃ : 4 * S₁₂₃ ≤ 5 * u₃ := by omega
      have hpos : 0 < u₁ ^ 12 * u₃ ^ 31 := by positivity
      have hbound : 20 ^ 10 * 4 ^ 11 * 5 ^ 11 * (u₁ ^ 12 * u₃ ^ 31) ≤
          33 ^ 10 * 5 ^ 11 * 2 ^ 11 * (u₁ ^ 12 * u₃ ^ 31) := by
        calc 20 ^ 10 * 4 ^ 11 * 5 ^ 11 * (u₁ ^ 12 * u₃ ^ 31)
            = 20 ^ 10 * 4 ^ 11 * (5 * u₁) ^ 11 * u₁ * u₃ ^ 31 := by ring
          _ ≤ 20 ^ 10 * 4 ^ 11 * (2 * u₃) ^ 11 * u₂ * u₃ ^ 31 := by gcongr
          _ = 20 ^ 10 * 4 ^ 11 * 2 ^ 11 * (u₂ * u₃ ^ 42) := by ring
          _ ≤ 20 ^ 10 * 4 ^ 11 * 2 ^ 11 * (u₁ ^ 12 * S₁₃ ^ 10 * S₂₃ ^ 10 * S₁₂₃ ^ 11) :=
              Nat.mul_le_mul_left _ hred
          _ = 2 ^ 11 * u₁ ^ 12 * S₁₃ ^ 10 * (20 * S₂₃) ^ 10 * (4 * S₁₂₃) ^ 11 := by ring
          _ ≤ 2 ^ 11 * u₁ ^ 12 * u₃ ^ 10 * (33 * u₃) ^ 10 * (5 * u₃) ^ 11 := by gcongr
          _ = 33 ^ 10 * 5 ^ 11 * 2 ^ 11 * (u₁ ^ 12 * u₃ ^ 31) := by ring
      have hcoeff : 33 ^ 10 * 5 ^ 11 * 2 ^ 11 < 20 ^ 10 * 4 ^ 11 * 5 ^ 11 := by norm_num
      have hlt := Nat.mul_lt_mul_of_pos_right hcoeff hpos
      omega

/-! ## Two positive, superadditive negative with `4 u₃ < 5 (u₁ + u₂)` -/

/-- Elementary degree-2 inequality: if `4 * x ≤ S`, then
`5^18 * S^7 * x^11 ≤ 4^7 * (S + x)^18`.
Follows directly from `25 * x * S ≤ 4 * (S + x)^2` (since `4(S+x)^2 - 25 x S = (S - 4x)(4S - x) ≥ 0`)
and `5 * x ≤ S + x`. -/
private lemma pow18_weighted_bound {S x : ℕ} (h4 : 4 * x ≤ S) :
    5 ^ 18 * S ^ 7 * x ^ 11 ≤ 4 ^ 7 * (S + x) ^ 18 := by
  have hquad : 25 * x * S ≤ 4 * (S + x) ^ 2 := by
    zify at h4 ⊢
    have hfac : 4 * ((S : ℤ) + (x : ℤ)) ^ 2 - 25 * (x : ℤ) * (S : ℤ) =
        ((S : ℤ) - 4 * (x : ℤ)) * (4 * (S : ℤ) - (x : ℤ)) := by ring
    have hnn : (0 : ℤ) ≤ ((S : ℤ) - 4 * (x : ℤ)) * (4 * (S : ℤ) - (x : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    linarith
  have hlin : 5 * x ≤ S + x := by omega
  calc 5 ^ 18 * S ^ 7 * x ^ 11
      = (25 * x * S) ^ 7 * (5 * x) ^ 4 := by ring
    _ ≤ (4 * (S + x) ^ 2) ^ 7 * (S + x) ^ 4 := by gcongr
    _ = 4 ^ 7 * (S + x) ^ 18 := by ring

/-- Exact weighted AM–GM identity `8^8 * a^7 * b ≤ 7^7 * (a + b)^8` for `a, b : ℕ`. -/
private lemma amgm_seven_one (a b : ℕ) :
    8 ^ 8 * a ^ 7 * b ≤ 7 ^ 7 * (a + b) ^ 8 := by
  zify
  have ha : (0 : ℤ) ≤ a := by positivity
  have hb : (0 : ℤ) ≤ b := by positivity
  have hdiff :
      7 ^ 7 * ((a : ℤ) + b) ^ 8 - 8 ^ 8 * (a : ℤ) ^ 7 * b =
      ((a : ℤ) - 7 * b) ^ 2 *
        (823543 * (a : ℤ) ^ 6 + 1340730 * (a : ℤ) ^ 5 * b + 1475817 * (a : ℤ) ^ 4 * b ^ 2 +
         1084076 * (a : ℤ) ^ 3 * b ^ 3 + 510041 * (a : ℤ) ^ 2 * b ^ 4 +
         139258 * (a : ℤ) * b ^ 5 + 16807 * (b : ℤ) ^ 6) := by ring
  have hnn : (0 : ℤ) ≤ 7 ^ 7 * ((a : ℤ) + b) ^ 8 - 8 ^ 8 * (a : ℤ) ^ 7 * b := by
    rw [hdiff]; positivity
  linarith

/-- Monotonicity of `t ↦ (t + c)^2 / t` when `c^2 ≤ a * b`. -/
private lemma quad_over_self_mono {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : c ^ 2 ≤ a * b) :
    (a + c) ^ 2 / a ≤ (b + c) ^ 2 / b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hdiff : (b + c) ^ 2 / b - (a + c) ^ 2 / a = (b - a) * (a * b - c ^ 2) / (a * b) := by
    field_simp [ha.ne', hb.ne']; ring
  have hnn : 0 ≤ (b - a) * (a * b - c ^ 2) / (a * b) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hc)) (mul_pos ha hb).le
  linarith

/-- Two-positive superadditive small-ratio range `u₁ ≤ u₂ ≤ (31/2) u₁` closed by 3 elementary monotone intervals
`[1, 5]`, `[5, 10]`, `[10, 31/2]`. -/
private lemma contra_two_pos_superadditive_small_ratio {u₁ u₂ u₃ S₁₂ S₁₃ S₂₃ S₁₂₃ : ℕ}
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ ≤ u₂) (hsup : u₁ + u₂ < u₃) (h4 : 4 * u₃ < 5 * (u₁ + u₂))
    (h31 : 2 * u₂ ≤ 31 * u₁)
    (hS₁₂ : S₁₂ = u₁ + u₂) (hS₁₃ : S₁₃ = u₃ - u₁)
    (hS₂₃ : S₂₃ = u₃ - u₂) (hS₁₂₃ : S₁₂₃ = u₃ - (u₁ + u₂))
    (hprod : u₁ ^ 9 * u₂ ^ 12 * u₃ ^ 12 ≤ S₁₂ ^ 7 * S₁₃ ^ 7 * S₂₃ ^ 8 * S₁₂₃ ^ 11) :
    False := by
  have hu₃ : 0 < u₃ := by omega
  have h4S : 4 * S₁₂₃ ≤ S₁₂ := by omega
  have hid := pow18_weighted_bound h4S
  rw [show S₁₂ + S₁₂₃ = u₃ by omega] at hid
  have hstep1 : 5 ^ 18 * u₁ ^ 9 * u₂ ^ 12 * u₃ ^ 12 ≤ 4 ^ 7 * u₃ ^ 18 * S₁₃ ^ 7 * S₂₃ ^ 8 := by
    calc 5 ^ 18 * u₁ ^ 9 * u₂ ^ 12 * u₃ ^ 12
        = 5 ^ 18 * (u₁ ^ 9 * u₂ ^ 12 * u₃ ^ 12) := by ring
      _ ≤ 5 ^ 18 * (S₁₂ ^ 7 * S₁₃ ^ 7 * S₂₃ ^ 8 * S₁₂₃ ^ 11) := Nat.mul_le_mul_left _ hprod
      _ = (5 ^ 18 * S₁₂ ^ 7 * S₁₂₃ ^ 11) * S₁₃ ^ 7 * S₂₃ ^ 8 := by ring
      _ ≤ (4 ^ 7 * u₃ ^ 18) * S₁₃ ^ 7 * S₂₃ ^ 8 := by gcongr
      _ = 4 ^ 7 * u₃ ^ 18 * S₁₃ ^ 7 * S₂₃ ^ 8 := by ring
  have hstep2 : 5 ^ 18 * u₁ ^ 9 * u₂ ^ 12 ≤ 4 ^ 7 * u₃ ^ 6 * S₁₃ ^ 7 * S₂₃ ^ 8 := by
    have h1 : u₃ ^ 12 * (5 ^ 18 * u₁ ^ 9 * u₂ ^ 12) ≤
        u₃ ^ 12 * (4 ^ 7 * u₃ ^ 6 * S₁₃ ^ 7 * S₂₃ ^ 8) := by linarith
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have h4u3 : 4 * u₃ ≤ 5 * (u₂ + u₁) := by omega
  have h4S13 : 4 * S₁₃ ≤ 5 * u₂ + u₁ := by omega
  have h4S23 : 4 * S₂₃ ≤ u₂ + 5 * u₁ := by omega
  have hpoly_le : 4 ^ 14 * 5 ^ 12 * u₁ ^ 9 * u₂ ^ 12 ≤
      (u₂ + u₁) ^ 6 * (5 * u₂ + u₁) ^ 7 * (u₂ + 5 * u₁) ^ 8 := by
    have hmul : 4 ^ 7 * 5 ^ 6 * (4 ^ 14 * 5 ^ 12 * u₁ ^ 9 * u₂ ^ 12) ≤
        4 ^ 7 * 5 ^ 6 * ((u₂ + u₁) ^ 6 * (5 * u₂ + u₁) ^ 7 * (u₂ + 5 * u₁) ^ 8) := by
      calc 4 ^ 7 * 5 ^ 6 * (4 ^ 14 * 5 ^ 12 * u₁ ^ 9 * u₂ ^ 12)
          = 4 ^ 21 * (5 ^ 18 * u₁ ^ 9 * u₂ ^ 12) := by ring
        _ ≤ 4 ^ 21 * (4 ^ 7 * u₃ ^ 6 * S₁₃ ^ 7 * S₂₃ ^ 8) := Nat.mul_le_mul_left _ hstep2
        _ = 4 ^ 7 * (4 * u₃) ^ 6 * (4 * S₁₃) ^ 7 * (4 * S₂₃) ^ 8 := by ring
        _ ≤ 4 ^ 7 * (5 * (u₂ + u₁)) ^ 6 * (5 * u₂ + u₁) ^ 7 * (u₂ + 5 * u₁) ^ 8 := by gcongr
        _ = 4 ^ 7 * 5 ^ 6 * ((u₂ + u₁) ^ 6 * (5 * u₂ + u₁) ^ 7 * (u₂ + 5 * u₁) ^ 8) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hu₁' : (0 : ℝ) < u₁ := Nat.cast_pos.mpr hu₁
  have hu₂' : (0 : ℝ) < u₂ := Nat.cast_pos.mpr (by omega)
  set t : ℝ := (u₂ : ℝ) / (u₁ : ℝ)
  have ht1 : 1 ≤ t := (one_le_div hu₁').mpr (by exact_mod_cast hu₁₂)
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have ht31 : t ≤ 31 / 2 := by
    rw [div_le_iff₀ hu₁']
    have : (2 : ℝ) * (u₂ : ℝ) ≤ 31 * (u₁ : ℝ) := by exact_mod_cast h31
    linarith
  have hpoly_r : (4 : ℝ) ^ 14 * 5 ^ 12 ≤
      ((t + 1) ^ 2 / t) ^ 3 * ((5 * t + 1) * (5 + 1 / t) ^ 6) * ((t + 5) ^ 8 / t ^ 3) := by
    have hp : (4 : ℝ) ^ 14 * 5 ^ 12 * (u₁ : ℝ) ^ 9 * (u₂ : ℝ) ^ 12 ≤
        ((u₂ : ℝ) + (u₁ : ℝ)) ^ 6 * (5 * (u₂ : ℝ) + (u₁ : ℝ)) ^ 7 * ((u₂ : ℝ) + 5 * (u₁ : ℝ)) ^ 8 := by
      exact_mod_cast hpoly_le
    have hrw : ((t + 1) ^ 2 / t) ^ 3 * ((5 * t + 1) * (5 + 1 / t) ^ 6) * ((t + 5) ^ 8 / t ^ 3) =
        (((u₂ : ℝ) + (u₁ : ℝ)) ^ 6 * (5 * (u₂ : ℝ) + (u₁ : ℝ)) ^ 7 * ((u₂ : ℝ) + 5 * (u₁ : ℝ)) ^ 8) /
        ((u₁ : ℝ) ^ 9 * (u₂ : ℝ) ^ 12) := by
      have h1 : (t + 1) ^ 2 / t = ((u₂ : ℝ) + (u₁ : ℝ)) ^ 2 / ((u₁ : ℝ) * (u₂ : ℝ)) := by
        dsimp only [t]; field_simp [hu₁'.ne', hu₂'.ne']
      have h2 : 5 * t + 1 = (5 * (u₂ : ℝ) + (u₁ : ℝ)) / (u₁ : ℝ) := by
        dsimp only [t]; field_simp [hu₁'.ne']
      have h3 : 5 + 1 / t = (5 * (u₂ : ℝ) + (u₁ : ℝ)) / (u₂ : ℝ) := by
        dsimp only [t]; field_simp [hu₁'.ne', hu₂'.ne']
      have h4 : (t + 5) ^ 8 / t ^ 3 = ((u₂ : ℝ) + 5 * (u₁ : ℝ)) ^ 8 / ((u₁ : ℝ) ^ 5 * (u₂ : ℝ) ^ 3) := by
        have ht5 : t + 5 = ((u₂ : ℝ) + 5 * (u₁ : ℝ)) / (u₁ : ℝ) := by
          dsimp only [t]; field_simp [hu₁'.ne']
        rw [ht5, show t = (u₂ : ℝ) / (u₁ : ℝ) by rfl, div_pow, div_pow]
        generalize ((u₂ : ℝ) + 5 * (u₁ : ℝ)) = Z
        field_simp [hu₁'.ne', hu₂'.ne']
      rw [h1, h2, h3, h4]
      generalize ((u₂ : ℝ) + (u₁ : ℝ)) = X
      generalize (5 * (u₂ : ℝ) + (u₁ : ℝ)) = Y
      generalize ((u₂ : ℝ) + 5 * (u₁ : ℝ)) = Z
      field_simp [hu₁'.ne', hu₂'.ne']
    rw [hrw, le_div_iff₀ (by positivity)]
    linarith only [hp]
  by_cases h5 : t ≤ 5
  · -- Interval [1, 5]
    have hf1 : (t + 1) ^ 2 / t ≤ (5 + 1) ^ 2 / 5 :=
      quad_over_self_mono ht0 h5 (by nlinarith only [ht1])
    have hf2a : 5 * t + 1 ≤ 26 := by linarith only [h5]
    have hf2b : 5 + 1 / t ≤ 6 := by
      have : 1 / t ≤ 1 := (div_le_one ht0).mpr ht1
      linarith only [this]
    have hf3 : (t + 5) ^ 8 / t ^ 3 ≤ 10 ^ 8 := by
      have hnum : (t + 5) ^ 8 ≤ (10 : ℝ) ^ 8 := by gcongr; linarith only [h5]
      have hden : (1 : ℝ) ≤ t ^ 3 := one_le_pow₀ ht1
      calc (t + 5) ^ 8 / t ^ 3 ≤ (10 : ℝ) ^ 8 / 1 := div_le_div₀ (by positivity) hnum zero_lt_one hden
        _ = 10 ^ 8 := by norm_num
    have hbd : ((t + 1) ^ 2 / t) ^ 3 * ((5 * t + 1) * (5 + 1 / t) ^ 6) * ((t + 5) ^ 8 / t ^ 3) ≤
        ((5 + 1 : ℝ) ^ 2 / 5) ^ 3 * (26 * 6 ^ 6) * 10 ^ 8 := by gcongr
    have hnum : ((5 + 1 : ℝ) ^ 2 / 5) ^ 3 * (26 * 6 ^ 6) * 10 ^ 8 < 4 ^ 14 * 5 ^ 12 := by norm_num
    linarith only [hpoly_r, hbd, hnum]
  · push Not at h5
    have hsplit3 : (t + 5) ^ 8 / t ^ 3 = ((t + 5) ^ 2 / t) ^ 3 * (t + 5) ^ 2 := by
      generalize (t + 5) = W
      field_simp [ht0.ne']
    rw [hsplit3] at hpoly_r
    by_cases h10 : t ≤ 10
    · -- Interval [5, 10]
      have hf1 : (t + 1) ^ 2 / t ≤ (10 + 1) ^ 2 / 10 :=
        quad_over_self_mono ht0 h10 (by nlinarith only [ht1])
      have hf2a : 5 * t + 1 ≤ 51 := by linarith only [h10]
      have hf2b : 5 + 1 / t ≤ 26 / 5 := by
        have : 1 / t ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h5.le
        linarith only [this]
      have hf3a : (t + 5) ^ 2 / t ≤ (10 + 5) ^ 2 / 10 :=
        quad_over_self_mono ht0 h10 (by nlinarith only [h5])
      have hf3b : t + 5 ≤ 15 := by linarith only [h10]
      have hbd : ((t + 1) ^ 2 / t) ^ 3 * ((5 * t + 1) * (5 + 1 / t) ^ 6) *
          (((t + 5) ^ 2 / t) ^ 3 * (t + 5) ^ 2) ≤
          ((10 + 1 : ℝ) ^ 2 / 10) ^ 3 * (51 * (26 / 5) ^ 6) *
          (((10 + 5 : ℝ) ^ 2 / 10) ^ 3 * 15 ^ 2) := by gcongr
      have hnum : ((10 + 1 : ℝ) ^ 2 / 10) ^ 3 * (51 * (26 / 5) ^ 6) *
          (((10 + 5 : ℝ) ^ 2 / 10) ^ 3 * 15 ^ 2) < 4 ^ 14 * 5 ^ 12 := by norm_num
      linarith only [hpoly_r, hbd, hnum]
    · -- Interval [10, 31/2]
      push Not at h10
      have hf1 : (t + 1) ^ 2 / t ≤ (31 / 2 + 1) ^ 2 / (31 / 2) :=
        quad_over_self_mono ht0 ht31 (by nlinarith only [ht1])
      have hf2a : 5 * t + 1 ≤ 5 * (31 / 2) + 1 := by linarith only [ht31]
      have hf2b : 5 + 1 / t ≤ 51 / 10 := by
        have : 1 / t ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) h10.le
        linarith only [this]
      have hf3a : (t + 5) ^ 2 / t ≤ (31 / 2 + 5) ^ 2 / (31 / 2) :=
        quad_over_self_mono ht0 ht31 (by nlinarith only [h10])
      have hf3b : t + 5 ≤ 31 / 2 + 5 := by linarith only [ht31]
      have hbd : ((t + 1) ^ 2 / t) ^ 3 * ((5 * t + 1) * (5 + 1 / t) ^ 6) *
          (((t + 5) ^ 2 / t) ^ 3 * (t + 5) ^ 2) ≤
          ((31 / 2 + 1 : ℝ) ^ 2 / (31 / 2)) ^ 3 * ((5 * (31 / 2) + 1) * (51 / 10) ^ 6) *
          (((31 / 2 + 5 : ℝ) ^ 2 / (31 / 2)) ^ 3 * (31 / 2 + 5) ^ 2) := by gcongr
      have hnum : ((31 / 2 + 1 : ℝ) ^ 2 / (31 / 2)) ^ 3 * ((5 * (31 / 2) + 1) * (51 / 10) ^ 6) *
          (((31 / 2 + 5 : ℝ) ^ 2 / (31 / 2)) ^ 3 * (31 / 2 + 5) ^ 2) < 4 ^ 14 * 5 ^ 12 := by norm_num
      linarith only [hpoly_r, hbd, hnum]

/-- Consequence of `¬prod34` in the two-positive superadditive case: if `u₂ / u₁ ≥ tl` and `tl² * M * (M - 1)³ ≥ 1` (`1 < M`),
then `√(u₃ / u₂) < M`, and hence `u₃ / u₂ < M²`. -/
private lemma sqrt_A_lt_of_not_prod34 {u₁ u₂ u₃ : ℕ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hu₂₃ : u₂ < u₃)
    (hnotP : ((u₃ : ℝ) / (u₁ : ℝ)) ^ 2 * (1 - (Real.sqrt ((u₃ : ℝ) / (u₂ : ℝ)))⁻¹) ^ 3 < 1)
    {tl M : ℚ} (htl0 : (0 : ℚ) < tl) (hM1 : (1 : ℚ) < M)
    (ht_ge : (tl : ℝ) ≤ (u₂ : ℝ) / (u₁ : ℝ))
    (hcond : (1 : ℚ) ≤ tl ^ 2 * M * (M - 1) ^ 3) :
    Real.sqrt ((u₃ : ℝ) / (u₂ : ℝ)) < (M : ℝ) := by
  have hu₁' : (0 : ℝ) < u₁ := Nat.cast_pos.mpr hu₁
  have hu₂' : (0 : ℝ) < u₂ := Nat.cast_pos.mpr hu₂
  have hu₃' : (0 : ℝ) < u₃ := Nat.cast_pos.mpr (by omega)
  set A : ℝ := (u₃ : ℝ) / (u₂ : ℝ)
  set t : ℝ := (u₂ : ℝ) / (u₁ : ℝ)
  have hA1 : 1 < A := (one_lt_div hu₂').mpr (by exact_mod_cast hu₂₃)
  have hA0 : 0 < A := by linarith
  have hs0 : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA0
  have hBA : (u₃ : ℝ) / (u₁ : ℝ) = A * t := by dsimp only [A, t]; field_simp [hu₁'.ne', hu₂'.ne']
  have hrew : ((u₃ : ℝ) / (u₁ : ℝ)) ^ 2 * (1 - (Real.sqrt A)⁻¹) ^ 3 =
      t ^ 2 * Real.sqrt A * (Real.sqrt A - 1) ^ 3 := by
    rw [hBA]
    have hsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0.le
    have hA_eq : A ^ 2 = Real.sqrt A ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
    have h1 : 1 - (Real.sqrt A)⁻¹ = (Real.sqrt A - 1) / Real.sqrt A := by
      field_simp [hs0.ne']
    rw [h1, mul_pow, hA_eq, div_pow]
    field_simp [hs0.ne']
  rw [hrew] at hnotP
  by_contra hge; push Not at hge
  have htl' : (0 : ℝ) < (tl : ℝ) := by exact_mod_cast htl0
  have hM1' : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hcond' : (1 : ℝ) ≤ (tl : ℝ) ^ 2 * (M : ℝ) * ((M : ℝ) - 1) ^ 3 := by exact_mod_cast hcond
  have hsub : (M : ℝ) - 1 ≤ Real.sqrt A - 1 := by linarith
  have hmul : (tl : ℝ) ^ 2 * (M : ℝ) * ((M : ℝ) - 1) ^ 3 ≤
      t ^ 2 * Real.sqrt A * (Real.sqrt A - 1) ^ 3 := by
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := by linarith
    have hMsub : (0 : ℝ) ≤ (M : ℝ) - 1 := by linarith
    gcongr
  linarith

/-- Reusable monotone box contradiction for the two-positive superadditive case on `t ∈ [tl, th]`, `u₃ / u₂ ≤ A_hi`. -/
private lemma contra_two_pos_superadditive_box {u₁ u₂ u₃ S₁₂ S₁₃ S₂₃ S₁₂₃ : ℕ}
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ ≤ u₂) (hsup : u₁ + u₂ < u₃)
    (hS₁₂ : S₁₂ = u₁ + u₂) (hS₁₃ : S₁₃ = u₃ - u₁)
    (hS₂₃ : S₂₃ = u₃ - u₂) (hS₁₂₃ : S₁₂₃ = u₃ - (u₁ + u₂))
    (hprod : u₁ ^ 9 * u₂ ^ 12 * u₃ ^ 12 ≤ S₁₂ ^ 7 * S₁₃ ^ 7 * S₂₃ ^ 8 * S₁₂₃ ^ 11)
    (tl th A_hi : ℚ)
    (htl_pos : (0 : ℚ) < tl) (hth_pos : (0 : ℚ) < th) (hA_gt1 : (1 : ℚ) < A_hi)
    (ht_lo : (tl : ℝ) ≤ (u₂ : ℝ) / (u₁ : ℝ)) (ht_hi : (u₂ : ℝ) / (u₁ : ℝ) ≤ (th : ℝ))
    (hA_le : (u₃ : ℝ) / (u₂ : ℝ) ≤ (A_hi : ℝ))
    (hnum : (1 + 1 / tl) ^ 7 * (1 - 1 / (A_hi * th)) ^ 7 * (1 - 1 / A_hi) ^ 5 *
      (A_hi - 1) ^ 3 * (A_hi - 1 - 1 / th) ^ 11 * th ^ 9 < 1) :
    False := by
  have hu₁' : (0 : ℝ) < u₁ := Nat.cast_pos.mpr hu₁
  have hu₂' : (0 : ℝ) < u₂ := Nat.cast_pos.mpr (by omega)
  have hu₃' : (0 : ℝ) < u₃ := Nat.cast_pos.mpr (by omega)
  set t : ℝ := (u₂ : ℝ) / (u₁ : ℝ)
  set A : ℝ := (u₃ : ℝ) / (u₂ : ℝ)
  have ht_pos : 0 < t := div_pos hu₂' hu₁'
  have hA_pos : 0 < A := div_pos hu₃' hu₂'
  have htl' : (0 : ℝ) < (tl : ℝ) := by exact_mod_cast htl_pos
  have hth' : (0 : ℝ) < (th : ℝ) := by exact_mod_cast hth_pos
  have hA_hi1 : (1 : ℝ) < (A_hi : ℝ) := by exact_mod_cast hA_gt1
  have hA_hi0 : (0 : ℝ) < (A_hi : ℝ) := by linarith
  have hS12_r : (S₁₂ : ℝ) = (u₁ : ℝ) + (u₂ : ℝ) := by exact_mod_cast hS₁₂
  have hS13_r : (S₁₃ : ℝ) = (u₃ : ℝ) - (u₁ : ℝ) := by
    have : S₁₃ + u₁ = u₃ := by omega
    have : (S₁₃ : ℝ) + (u₁ : ℝ) = (u₃ : ℝ) := by exact_mod_cast this
    linarith
  have hS23_r : (S₂₃ : ℝ) = (u₃ : ℝ) - (u₂ : ℝ) := by
    have : S₂₃ + u₂ = u₃ := by omega
    have : (S₂₃ : ℝ) + (u₂ : ℝ) = (u₃ : ℝ) := by exact_mod_cast this
    linarith
  have hS123_r : (S₁₂₃ : ℝ) = (u₃ : ℝ) - (u₂ : ℝ) - (u₁ : ℝ) := by
    have : S₁₂₃ + u₁ + u₂ = u₃ := by omega
    have : (S₁₂₃ : ℝ) + (u₁ : ℝ) + (u₂ : ℝ) = (u₃ : ℝ) := by exact_mod_cast this
    linarith
  have hprod_r : (1 : ℝ) ≤
      ((S₁₂ : ℝ) / (u₂ : ℝ)) ^ 7 * ((S₁₃ : ℝ) / (u₃ : ℝ)) ^ 7 *
      ((S₂₃ : ℝ) / (u₃ : ℝ)) ^ 5 * ((S₂₃ : ℝ) / (u₂ : ℝ)) ^ 3 *
      ((S₁₂₃ : ℝ) / (u₂ : ℝ)) ^ 11 * t ^ 9 := by
    have hp : (u₁ : ℝ) ^ 9 * (u₂ : ℝ) ^ 12 * (u₃ : ℝ) ^ 12 ≤
        (S₁₂ : ℝ) ^ 7 * (S₁₃ : ℝ) ^ 7 * (S₂₃ : ℝ) ^ 8 * (S₁₂₃ : ℝ) ^ 11 := by exact_mod_cast hprod
    have hden : (0 : ℝ) < (u₁ : ℝ) ^ 9 * (u₂ : ℝ) ^ 12 * (u₃ : ℝ) ^ 12 := by positivity
    have hrw : ((S₁₂ : ℝ) / (u₂ : ℝ)) ^ 7 * ((S₁₃ : ℝ) / (u₃ : ℝ)) ^ 7 *
        ((S₂₃ : ℝ) / (u₃ : ℝ)) ^ 5 * ((S₂₃ : ℝ) / (u₂ : ℝ)) ^ 3 *
        ((S₁₂₃ : ℝ) / (u₂ : ℝ)) ^ 11 * t ^ 9 =
        ((S₁₂ : ℝ) ^ 7 * (S₁₃ : ℝ) ^ 7 * (S₂₃ : ℝ) ^ 8 * (S₁₂₃ : ℝ) ^ 11) /
        ((u₁ : ℝ) ^ 9 * (u₂ : ℝ) ^ 12 * (u₃ : ℝ) ^ 12) := by
      dsimp only [t]; field_simp [hu₁'.ne', hu₂'.ne', hu₃'.ne']
    rw [hrw, one_le_div hden]; exact hp
  have hb1 : (S₁₂ : ℝ) / (u₂ : ℝ) ≤ 1 + 1 / (tl : ℝ) := by
    rw [hS12_r, add_div, div_self hu₂'.ne']
    have h1 : (u₁ : ℝ) / (u₂ : ℝ) = 1 / t := by dsimp only [t]; field_simp [hu₁'.ne', hu₂'.ne']
    rw [h1]
    have h2 : 1 / t ≤ 1 / (tl : ℝ) := one_div_le_one_div_of_le htl' ht_lo
    linarith
  have hb2 : (S₁₃ : ℝ) / (u₃ : ℝ) ≤ 1 - 1 / ((A_hi : ℝ) * (th : ℝ)) := by
    rw [hS13_r, sub_div, div_self hu₃'.ne']
    have h1 : (u₁ : ℝ) / (u₃ : ℝ) = 1 / (A * t) := by
      dsimp only [A, t]; field_simp [hu₁'.ne', hu₂'.ne', hu₃'.ne']
    rw [h1]
    have hAt : A * t ≤ (A_hi : ℝ) * (th : ℝ) := mul_le_mul hA_le ht_hi ht_pos.le hA_hi0.le
    have h2 : 1 / ((A_hi : ℝ) * (th : ℝ)) ≤ 1 / (A * t) :=
      one_div_le_one_div_of_le (mul_pos hA_pos ht_pos) hAt
    linarith
  have hb3 : (S₂₃ : ℝ) / (u₃ : ℝ) ≤ 1 - 1 / (A_hi : ℝ) := by
    rw [hS23_r, sub_div, div_self hu₃'.ne']
    have h1 : (u₂ : ℝ) / (u₃ : ℝ) = 1 / A := by dsimp only [A]; field_simp [hu₂'.ne', hu₃'.ne']
    rw [h1]
    have h2 : 1 / (A_hi : ℝ) ≤ 1 / A := one_div_le_one_div_of_le hA_pos hA_le
    linarith
  have hb4 : (S₂₃ : ℝ) / (u₂ : ℝ) ≤ (A_hi : ℝ) - 1 := by
    rw [hS23_r, sub_div, div_self hu₂'.ne']; linarith
  have hb5 : (S₁₂₃ : ℝ) / (u₂ : ℝ) ≤ (A_hi : ℝ) - 1 - 1 / (th : ℝ) := by
    rw [hS123_r, sub_div, sub_div, div_self hu₂'.ne']
    have h1 : (u₁ : ℝ) / (u₂ : ℝ) = 1 / t := by dsimp only [t]; field_simp [hu₁'.ne', hu₂'.ne']
    rw [h1]
    have h2 : 1 / (th : ℝ) ≤ 1 / t := one_div_le_one_div_of_le ht_pos ht_hi
    linarith
  have hS12_nn : 0 ≤ (S₁₂ : ℝ) / (u₂ : ℝ) := by positivity
  have hS13_nn : 0 ≤ (S₁₃ : ℝ) / (u₃ : ℝ) := by positivity
  have hS23_nn : 0 ≤ (S₂₃ : ℝ) / (u₃ : ℝ) := by positivity
  have hS23'_nn : 0 ≤ (S₂₃ : ℝ) / (u₂ : ℝ) := by positivity
  have hS123_nn : 0 ≤ (S₁₂₃ : ℝ) / (u₂ : ℝ) := by positivity
  have hr1_nn : 0 ≤ 1 + 1 / (tl : ℝ) := le_trans hS12_nn hb1
  have hr2_nn : 0 ≤ 1 - 1 / ((A_hi : ℝ) * (th : ℝ)) := le_trans hS13_nn hb2
  have hr3_nn : 0 ≤ 1 - 1 / (A_hi : ℝ) := le_trans hS23_nn hb3
  have hr4_nn : 0 ≤ (A_hi : ℝ) - 1 := le_trans hS23'_nn hb4
  have hr5_nn : 0 ≤ (A_hi : ℝ) - 1 - 1 / (th : ℝ) := le_trans hS123_nn hb5
  have hbound :
      ((S₁₂ : ℝ) / (u₂ : ℝ)) ^ 7 * ((S₁₃ : ℝ) / (u₃ : ℝ)) ^ 7 *
      ((S₂₃ : ℝ) / (u₃ : ℝ)) ^ 5 * ((S₂₃ : ℝ) / (u₂ : ℝ)) ^ 3 *
      ((S₁₂₃ : ℝ) / (u₂ : ℝ)) ^ 11 * t ^ 9 ≤
      (1 + 1 / (tl : ℝ)) ^ 7 * (1 - 1 / ((A_hi : ℝ) * (th : ℝ))) ^ 7 *
      (1 - 1 / (A_hi : ℝ)) ^ 5 * ((A_hi : ℝ) - 1) ^ 3 *
      ((A_hi : ℝ) - 1 - 1 / (th : ℝ)) ^ 11 * (th : ℝ) ^ 9 := by
    gcongr
  have hnum_r :
      (1 + 1 / (tl : ℝ)) ^ 7 * (1 - 1 / ((A_hi : ℝ) * (th : ℝ))) ^ 7 *
      (1 - 1 / (A_hi : ℝ)) ^ 5 * ((A_hi : ℝ) - 1) ^ 3 *
      ((A_hi : ℝ) - 1 - 1 / (th : ℝ)) ^ 11 * (th : ℝ) ^ 9 < 1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hnum
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one] using h
  exact lt_irrefl (1 : ℝ) (lt_of_le_of_lt (le_trans hprod_r hbound) hnum_r)

/-- Two-positive superadditive large-ratio tail `u₂ ≥ 40 u₁`: closed in one shot using `k = 6` copies of `¬prod34`
and `amgm_seven_one`. -/
private lemma contra_two_pos_superadditive_large_ratio {u₁ u₂ u₃ S₁₂ S₁₃ S₂₃ S₁₂₃ : ℕ}
    (hu₁ : 0 < u₁) (_hu₁₂ : u₁ ≤ u₂) (hsup : u₁ + u₂ < u₃)
    (h40 : 40 * u₁ ≤ u₂)
    (hS₁₂ : S₁₂ = u₁ + u₂) (hS₁₃ : S₁₃ = u₃ - u₁)
    (hS₂₃ : S₂₃ = u₃ - u₂) (hS₁₂₃ : S₁₂₃ = u₃ - (u₁ + u₂))
    (hnotP : ((u₃ : ℝ) / (u₁ : ℝ)) ^ 2 * (1 - (Real.sqrt ((u₃ : ℝ) / (u₂ : ℝ)))⁻¹) ^ 3 < 1)
    (hprod : u₁ ^ 9 * u₂ ^ 12 * u₃ ^ 12 ≤ S₁₂ ^ 7 * S₁₃ ^ 7 * S₂₃ ^ 8 * S₁₂₃ ^ 11) :
    False := by
  have hu₂ : 0 < u₂ := by omega
  have hu₃ : 0 < u₃ := by omega
  have hu₁' : (0 : ℝ) < u₁ := Nat.cast_pos.mpr hu₁
  have hu₂' : (0 : ℝ) < u₂ := Nat.cast_pos.mpr hu₂
  have hu₃' : (0 : ℝ) < u₃ := Nat.cast_pos.mpr hu₃
  have hu₂₃ : u₂ < u₃ := by omega
  set A : ℝ := (u₃ : ℝ) / (u₂ : ℝ)
  set t : ℝ := (u₂ : ℝ) / (u₁ : ℝ)
  have ht_ge : ((40 : ℚ) : ℝ) ≤ t := by
    rw [show ((40 : ℚ) : ℝ) = 40 by norm_num, le_div_iff₀ hu₁']
    have : (40 : ℝ) * (u₁ : ℝ) ≤ (u₂ : ℝ) := by exact_mod_cast h40
    linarith
  have hs_lt : Real.sqrt A < ((271 / 250 : ℚ) : ℝ) :=
    sqrt_A_lt_of_not_prod34 hu₁ (by omega) hu₂₃ hnotP (tl := 40) (M := 271 / 250)
      (by norm_num) (by norm_num) ht_ge (by norm_num)
  have hA1 : 1 < A := (one_lt_div hu₂').mpr (by exact_mod_cast hu₂₃)
  have hA0 : 0 < A := by linarith
  have hs1 : 1 < Real.sqrt A := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hA1)
  have hA_lt : A < (271 / 250 : ℝ) ^ 2 := by
    have hsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0.le
    have hs_lt' : Real.sqrt A < 271 / 250 := by simpa using hs_lt
    nlinarith
  -- From ¬prod34: S₂₃ ^ 3 < (M + 1) ^ 3 * u₁ ^ 2 * u₂
  have hS23_r : (S₂₃ : ℝ) = (u₃ : ℝ) - (u₂ : ℝ) := by
    have : S₂₃ + u₂ = u₃ := by omega
    have : (S₂₃ : ℝ) + (u₂ : ℝ) = (u₃ : ℝ) := by exact_mod_cast this
    linarith
  have hS23_cube : (S₂₃ : ℝ) ^ 3 < (521 / 250 : ℝ) ^ 3 * (u₁ : ℝ) ^ 2 * (u₂ : ℝ) := by
    have hBA : (u₃ : ℝ) / (u₁ : ℝ) = A * t := by dsimp only [A, t]; field_simp [hu₁'.ne', hu₂'.ne']
    have hrew : ((u₃ : ℝ) / (u₁ : ℝ)) ^ 2 * (1 - (Real.sqrt A)⁻¹) ^ 3 =
        t ^ 2 * Real.sqrt A * (Real.sqrt A - 1) ^ 3 := by
      rw [hBA]
      have hsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0.le
      have hA_eq : A ^ 2 = Real.sqrt A ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
      have hs0 : 0 < Real.sqrt A := by linarith
      have h1 : 1 - (Real.sqrt A)⁻¹ = (Real.sqrt A - 1) / Real.sqrt A := by field_simp [hs0.ne']
      rw [h1, mul_pow, hA_eq, div_pow]
      field_simp [hs0.ne']
    rw [hrew] at hnotP
    have hA_sub : A - 1 = (S₂₃ : ℝ) / (u₂ : ℝ) := by
      rw [hS23_r, sub_div, div_self hu₂'.ne']
    have hfac : (Real.sqrt A - 1) * (Real.sqrt A + 1) = (S₂₃ : ℝ) / (u₂ : ℝ) := by
      have hsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0.le
      linarith [show (Real.sqrt A - 1) * (Real.sqrt A + 1) = Real.sqrt A ^ 2 - 1 by ring]
    have hsum_le : Real.sqrt A + 1 < 521 / 250 := by
      have : Real.sqrt A < 271 / 250 := by simpa using hs_lt
      linarith
    have hs_sub_ge : (S₂₃ : ℝ) / ((521 / 250 : ℝ) * (u₂ : ℝ)) < Real.sqrt A - 1 := by
      have hS23_pos : (0 : ℝ) < S₂₃ := Nat.cast_pos.mpr (by omega)
      have h1 : (S₂₃ : ℝ) / (u₂ : ℝ) < (Real.sqrt A - 1) * (521 / 250 : ℝ) := by
        have hpos_sub : 0 < Real.sqrt A - 1 := by linarith
        nlinarith
      rw [div_lt_iff₀ (by positivity)]
      have h2 := mul_lt_mul_of_pos_right h1 hu₂'
      rw [div_mul_cancel₀ _ hu₂'.ne'] at h2
      linarith
    have hS23_nn : 0 ≤ (S₂₃ : ℝ) / ((521 / 250 : ℝ) * (u₂ : ℝ)) := by positivity
    have hcube : ((S₂₃ : ℝ) / ((521 / 250 : ℝ) * (u₂ : ℝ))) ^ 3 < (Real.sqrt A - 1) ^ 3 :=
      pow_lt_pow_left₀ hs_sub_ge hS23_nn (by norm_num)
    have hgt1 : t ^ 2 * ((S₂₃ : ℝ) / ((521 / 250 : ℝ) * (u₂ : ℝ))) ^ 3 < 1 := by
      have hpos_t2 : 0 < t ^ 2 := by positivity
      have h1 : t ^ 2 * ((S₂₃ : ℝ) / ((521 / 250 : ℝ) * (u₂ : ℝ))) ^ 3 <
          t ^ 2 * (Real.sqrt A - 1) ^ 3 := mul_lt_mul_of_pos_left hcube hpos_t2
      have h2 : t ^ 2 * (Real.sqrt A - 1) ^ 3 < t ^ 2 * Real.sqrt A * (Real.sqrt A - 1) ^ 3 := by
        have h3 : 0 < t ^ 2 * (Real.sqrt A - 1) ^ 3 := by
          have : 0 < Real.sqrt A - 1 := by linarith
          positivity
        nlinarith
      linarith
    have hrw2 : t ^ 2 * ((S₂₃ : ℝ) / ((521 / 250 : ℝ) * (u₂ : ℝ))) ^ 3 =
        (S₂₃ : ℝ) ^ 3 / ((521 / 250 : ℝ) ^ 3 * (u₁ : ℝ) ^ 2 * (u₂ : ℝ)) := by
      dsimp only [t]; field_simp [hu₁'.ne', hu₂'.ne']
    rw [hrw2, div_lt_one (by positivity)] at hgt1
    exact hgt1
  -- Plug 6 copies of hS23_cube and amgm_seven_one into Q_hi23
  have hamgm_r : (8 : ℝ) ^ 8 * (S₁₂ : ℝ) ^ 7 * (S₁₂₃ : ℝ) ≤ (7 : ℝ) ^ 7 * (u₃ : ℝ) ^ 8 := by
    have h := amgm_seven_one S₁₂ S₁₂₃
    rw [show S₁₂ + S₁₂₃ = u₃ by omega] at h
    exact_mod_cast h
  have hS13_le : (S₁₃ : ℝ) ≤ (u₃ : ℝ) := by exact_mod_cast (show S₁₃ ≤ u₃ by omega)
  have hS123_le : (S₁₂₃ : ℝ) ≤ (S₂₃ : ℝ) := by exact_mod_cast (show S₁₂₃ ≤ S₂₃ by omega)
  have hprod_r : (u₁ : ℝ) ^ 9 * (u₂ : ℝ) ^ 12 * (u₃ : ℝ) ^ 12 ≤
      (S₁₂ : ℝ) ^ 7 * (S₁₃ : ℝ) ^ 7 * (S₂₃ : ℝ) ^ 8 * (S₁₂₃ : ℝ) ^ 11 := by exact_mod_cast hprod
  have hchain : (8 : ℝ) ^ 8 * (u₁ : ℝ) ^ 9 * (u₂ : ℝ) ^ 12 * (u₃ : ℝ) ^ 12 <
      (7 : ℝ) ^ 7 * (521 / 250 : ℝ) ^ 18 * (u₁ : ℝ) ^ 12 * (u₂ : ℝ) ^ 6 * (u₃ : ℝ) ^ 15 := by
    have hpow6 : ((S₂₃ : ℝ) ^ 3) ^ 6 < ((521 / 250 : ℝ) ^ 3 * (u₁ : ℝ) ^ 2 * (u₂ : ℝ)) ^ 6 :=
      pow_lt_pow_left₀ hS23_cube (by positivity) (by norm_num)
    calc (8 : ℝ) ^ 8 * (u₁ : ℝ) ^ 9 * (u₂ : ℝ) ^ 12 * (u₃ : ℝ) ^ 12
        = (8 : ℝ) ^ 8 * ((u₁ : ℝ) ^ 9 * (u₂ : ℝ) ^ 12 * (u₃ : ℝ) ^ 12) := by ring
      _ ≤ (8 : ℝ) ^ 8 * ((S₁₂ : ℝ) ^ 7 * (S₁₃ : ℝ) ^ 7 * (S₂₃ : ℝ) ^ 8 * (S₁₂₃ : ℝ) ^ 11) := by
          gcongr
      _ = ((8 : ℝ) ^ 8 * (S₁₂ : ℝ) ^ 7 * (S₁₂₃ : ℝ)) * (S₁₃ : ℝ) ^ 7 *
          ((S₂₃ : ℝ) ^ 8 * (S₁₂₃ : ℝ) ^ 10) := by ring
      _ ≤ ((7 : ℝ) ^ 7 * (u₃ : ℝ) ^ 8) * (u₃ : ℝ) ^ 7 * ((S₂₃ : ℝ) ^ 8 * (S₂₃ : ℝ) ^ 10) := by
          gcongr
      _ = (7 : ℝ) ^ 7 * (u₃ : ℝ) ^ 15 * ((S₂₃ : ℝ) ^ 3) ^ 6 := by ring
      _ < (7 : ℝ) ^ 7 * (u₃ : ℝ) ^ 15 * ((521 / 250 : ℝ) ^ 3 * (u₁ : ℝ) ^ 2 * (u₂ : ℝ)) ^ 6 := by
          gcongr
      _ = (7 : ℝ) ^ 7 * (521 / 250 : ℝ) ^ 18 * (u₁ : ℝ) ^ 12 * (u₂ : ℝ) ^ 6 * (u₃ : ℝ) ^ 15 := by
          ring
  -- Cancel u₁^9 * u₂^6 * u₃^12 and plug u₃ < (271/250)^2 * u₂ and u₂ ≥ 40 u₁
  have hu3_le : (u₃ : ℝ) ≤ (271 / 250 : ℝ) ^ 2 * (u₂ : ℝ) := by
    have h1 := (div_lt_iff₀ hu₂').mp hA_lt
    linarith
  have hfinal : (8 : ℝ) ^ 8 * (40 : ℝ) ^ 3 * ((u₁ : ℝ) ^ 12 * (u₂ : ℝ) ^ 9 * (u₃ : ℝ) ^ 12) <
      (7 : ℝ) ^ 7 * (521 / 250 : ℝ) ^ 18 * (271 / 250 : ℝ) ^ 6 *
      ((u₁ : ℝ) ^ 12 * (u₂ : ℝ) ^ 9 * (u₃ : ℝ) ^ 12) := by
    have h40' : (40 : ℝ) * (u₁ : ℝ) ≤ (u₂ : ℝ) := by exact_mod_cast h40
    calc (8 : ℝ) ^ 8 * (40 : ℝ) ^ 3 * ((u₁ : ℝ) ^ 12 * (u₂ : ℝ) ^ 9 * (u₃ : ℝ) ^ 12)
        = (8 : ℝ) ^ 8 * (40 * (u₁ : ℝ)) ^ 3 * ((u₁ : ℝ) ^ 9 * (u₂ : ℝ) ^ 9 * (u₃ : ℝ) ^ 12) := by
          ring
      _ ≤ (8 : ℝ) ^ 8 * (u₂ : ℝ) ^ 3 * ((u₁ : ℝ) ^ 9 * (u₂ : ℝ) ^ 9 * (u₃ : ℝ) ^ 12) := by gcongr
      _ = (8 : ℝ) ^ 8 * (u₁ : ℝ) ^ 9 * (u₂ : ℝ) ^ 12 * (u₃ : ℝ) ^ 12 := by ring
      _ < (7 : ℝ) ^ 7 * (521 / 250 : ℝ) ^ 18 * (u₁ : ℝ) ^ 12 * (u₂ : ℝ) ^ 6 * (u₃ : ℝ) ^ 15 :=
          hchain
      _ = (7 : ℝ) ^ 7 * (521 / 250 : ℝ) ^ 18 * (u₁ : ℝ) ^ 12 * (u₂ : ℝ) ^ 6 * (u₃ : ℝ) ^ 12 *
          (u₃ : ℝ) ^ 3 := by ring
      _ ≤ (7 : ℝ) ^ 7 * (521 / 250 : ℝ) ^ 18 * (u₁ : ℝ) ^ 12 * (u₂ : ℝ) ^ 6 * (u₃ : ℝ) ^ 12 *
          ((271 / 250 : ℝ) ^ 2 * (u₂ : ℝ)) ^ 3 := by gcongr
      _ = (7 : ℝ) ^ 7 * (521 / 250 : ℝ) ^ 18 * (271 / 250 : ℝ) ^ 6 *
          ((u₁ : ℝ) ^ 12 * (u₂ : ℝ) ^ 9 * (u₃ : ℝ) ^ 12) := by ring
  have hcoeff : (7 : ℝ) ^ 7 * (521 / 250 : ℝ) ^ 18 * (271 / 250 : ℝ) ^ 6 ≤
      (8 : ℝ) ^ 8 * (40 : ℝ) ^ 3 := by norm_num
  have hpos_m : (0 : ℝ) < (u₁ : ℝ) ^ 12 * (u₂ : ℝ) ^ 9 * (u₃ : ℝ) ^ 12 := by positivity
  have hge := mul_le_mul_of_nonneg_right hcoeff hpos_m.le
  linarith

/-- Complete two-positive superadditive contradiction (`4 u₃ < 5 (u₁ + u₂)` and `¬prod34`). -/
private lemma contra_two_pos_superadditive_neg_twelve {u₁ u₂ u₃ S₁₂ S₁₃ S₂₃ S₁₂₃ : ℕ}
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ ≤ u₂) (hsup : u₁ + u₂ < u₃) (h4 : 4 * u₃ < 5 * (u₁ + u₂))
    (hS₁₂ : S₁₂ = u₁ + u₂) (hS₁₃ : S₁₃ = u₃ - u₁)
    (hS₂₃ : S₂₃ = u₃ - u₂) (hS₁₂₃ : S₁₂₃ = u₃ - (u₁ + u₂))
    (hnotP : ((u₃ : ℝ) / (u₁ : ℝ)) ^ 2 * (1 - (Real.sqrt ((u₃ : ℝ) / (u₂ : ℝ)))⁻¹) ^ 3 < 1)
    (hprod : u₁ ^ 9 * u₂ ^ 12 * u₃ ^ 12 ≤ S₁₂ ^ 7 * S₁₃ ^ 7 * S₂₃ ^ 8 * S₁₂₃ ^ 11) :
    False := by
  by_cases h31 : 2 * u₂ ≤ 31 * u₁
  · exact contra_two_pos_superadditive_small_ratio hu₁ hu₁₂ hsup h4 h31 hS₁₂ hS₁₃ hS₂₃ hS₁₂₃ hprod
  · by_cases h40 : 40 * u₁ ≤ u₂
    · exact contra_two_pos_superadditive_large_ratio hu₁ hu₁₂ hsup h40 hS₁₂ hS₁₃ hS₂₃ hS₁₂₃ hnotP hprod
    · -- Middle range t = u₂ / u₁ ∈ (31/2, 40)
      have hu₁' : (0 : ℝ) < u₁ := Nat.cast_pos.mpr hu₁
      have hu₂' : (0 : ℝ) < u₂ := Nat.cast_pos.mpr (by omega)
      have hu₂₃ : u₂ < u₃ := by omega
      set t : ℝ := (u₂ : ℝ) / (u₁ : ℝ)
      have ht_lo0 : ((31 / 2 : ℚ) : ℝ) ≤ t := by
        rw [show ((31 / 2 : ℚ) : ℝ) = 31 / 2 by norm_num, le_div_iff₀ hu₁']
        have h : (31 : ℝ) * (u₁ : ℝ) < (2 : ℝ) * (u₂ : ℝ) := by exact_mod_cast (show 31 * u₁ < 2 * u₂ by omega)
        linarith only [h]
      have ht_hi0 : t ≤ ((40 : ℚ) : ℝ) := by
        rw [show ((40 : ℚ) : ℝ) = 40 by norm_num, div_le_iff₀ hu₁']
        have h : (u₂ : ℝ) < (40 : ℝ) * (u₁ : ℝ) := by exact_mod_cast (show u₂ < 40 * u₁ by omega)
        linarith only [h]
      -- Local helpers for one prod-capped box and one D-capped box
      have stepP : ∀ (tl th M : ℚ), (0 : ℚ) < tl → (0 : ℚ) < th → (1 : ℚ) < M →
          (tl : ℝ) ≤ t → t ≤ (th : ℝ) →
          (1 : ℚ) ≤ tl ^ 2 * M * (M - 1) ^ 3 →
          (1 + 1 / tl) ^ 7 * (1 - 1 / (M ^ 2 * th)) ^ 7 * (1 - 1 / M ^ 2) ^ 5 *
            (M ^ 2 - 1) ^ 3 * (M ^ 2 - 1 - 1 / th) ^ 11 * th ^ 9 < 1 → False := by
        intro tl th M htl0 hth0 hM1 hlo hhi hcond hnum
        have hs := sqrt_A_lt_of_not_prod34 hu₁ (by omega) hu₂₃ hnotP htl0 hM1 hlo hcond
        have hA_le : (u₃ : ℝ) / (u₂ : ℝ) ≤ ((M ^ 2 : ℚ) : ℝ) := by
          have hA0 : 0 ≤ (u₃ : ℝ) / (u₂ : ℝ) := by positivity
          have hsq : Real.sqrt ((u₃ : ℝ) / (u₂ : ℝ)) ^ 2 = (u₃ : ℝ) / (u₂ : ℝ) := Real.sq_sqrt hA0
          have h1 : Real.sqrt ((u₃ : ℝ) / (u₂ : ℝ)) ^ 2 ≤ (M : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hs.le 2
          rw [hsq] at h1
          simpa only [Rat.cast_pow] using h1
        have hM2_gt1 : (1 : ℚ) < M ^ 2 := by nlinarith only [hM1]
        exact contra_two_pos_superadditive_box hu₁ hu₁₂ hsup hS₁₂ hS₁₃ hS₂₃ hS₁₂₃ hprod tl th (M ^ 2)
          htl0 hth0 hM2_gt1 hlo hhi hA_le hnum
      have stepD : ∀ (tl th : ℚ), (0 : ℚ) < tl → (0 : ℚ) < th →
          (tl : ℝ) ≤ t → t ≤ (th : ℝ) →
          (1 + 1 / tl) ^ 7 * (1 - 1 / ((5 / 4 * (1 + 1 / tl)) * th)) ^ 7 *
            (1 - 1 / (5 / 4 * (1 + 1 / tl))) ^ 5 *
            (5 / 4 * (1 + 1 / tl) - 1) ^ 3 *
            (5 / 4 * (1 + 1 / tl) - 1 - 1 / th) ^ 11 * th ^ 9 < 1 → False := by
        intro tl th htl0 hth0 hlo hhi hnum
        have hA_le : (u₃ : ℝ) / (u₂ : ℝ) ≤ (((5 / 4 : ℚ) * (1 + 1 / tl) : ℚ) : ℝ) := by
          have h4' : (4 : ℝ) * (u₃ : ℝ) < 5 * ((u₁ : ℝ) + (u₂ : ℝ)) := by exact_mod_cast h4
          have htl' : (0 : ℝ) < (tl : ℝ) := by exact_mod_cast htl0
          have hinv : (u₁ : ℝ) / (u₂ : ℝ) ≤ 1 / (tl : ℝ) := by
            have h1 : (u₁ : ℝ) / (u₂ : ℝ) = 1 / t := by dsimp only [t]; field_simp [hu₁'.ne', hu₂'.ne']
            rw [h1]; exact one_div_le_one_div_of_le htl' hlo
          have h2 : (u₃ : ℝ) / (u₂ : ℝ) < (5 / 4 : ℝ) * (1 + (u₁ : ℝ) / (u₂ : ℝ)) := by
            rw [div_lt_iff₀ hu₂']
            have heq : (5 / 4 : ℝ) * (1 + (u₁ : ℝ) / (u₂ : ℝ)) * (u₂ : ℝ) =
                (5 / 4 : ℝ) * ((u₁ : ℝ) + (u₂ : ℝ)) := by field_simp [hu₂'.ne']; ring
            linarith only [h4', heq]
          push_cast; linarith only [h2, hinv]
        have hA_gt1 : (1 : ℚ) < 5 / 4 * (1 + 1 / tl) := by
          have h : (0 : ℚ) < 1 / tl := by positivity
          linarith only [h]
        exact contra_two_pos_superadditive_box hu₁ hu₁₂ hsup hS₁₂ hS₁₃ hS₂₃ hS₁₂₃ hprod tl th (5 / 4 * (1 + 1 / tl))
          htl0 hth0 hA_gt1 hlo hhi hA_le hnum
      -- 24-box monotone chain covering [31/2, 40]
      by_cases c1 : t ≤ ((311 / 20 : ℚ) : ℝ)
      · exact stepP (31/2) (311/20) (2307/2000) (by norm_num) (by norm_num) (by norm_num) ht_lo0 c1 (by norm_num) (by norm_num)
      by_cases c2 : t ≤ ((623 / 40 : ℚ) : ℝ)
      · exact stepD (311/20) (623/40) (by norm_num) (by norm_num) (le_of_not_ge c1) c2 (by norm_num)
      by_cases c3 : t ≤ ((313 / 20 : ℚ) : ℝ)
      · exact stepP (623/40) (313/20) (1153/1000) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c2) c3 (by norm_num) (by norm_num)
      by_cases c4 : t ≤ ((63 / 4 : ℚ) : ℝ)
      · exact stepP (313/20) (63/4) (461/400) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c3) c4 (by norm_num) (by norm_num)
      by_cases c5 : t ≤ ((317 / 20 : ℚ) : ℝ)
      · exact stepP (63/4) (317/20) (144/125) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c4) c5 (by norm_num) (by norm_num)
      by_cases c6 : t ≤ ((319 / 20 : ℚ) : ℝ)
      · exact stepP (317/20) (319/20) (2303/2000) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c5) c6 (by norm_num) (by norm_num)
      by_cases c7 : t ≤ ((321 / 20 : ℚ) : ℝ)
      · exact stepP (319/20) (321/20) (1151/1000) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c6) c7 (by norm_num) (by norm_num)
      by_cases c8 : t ≤ ((323 / 20 : ℚ) : ℝ)
      · exact stepP (321/20) (323/20) (2301/2000) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c7) c8 (by norm_num) (by norm_num)
      by_cases c9 : t ≤ ((327 / 20 : ℚ) : ℝ)
      · exact stepP (323/20) (327/20) (2299/2000) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c8) c9 (by norm_num) (by norm_num)
      by_cases c10 : t ≤ ((331 / 20 : ℚ) : ℝ)
      · exact stepP (327/20) (331/20) (2297/2000) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c9) c10 (by norm_num) (by norm_num)
      by_cases c11 : t ≤ ((67 / 4 : ℚ) : ℝ)
      · exact stepP (331/20) (67/4) (459/400) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c10) c11 (by norm_num) (by norm_num)
      by_cases c12 : t ≤ ((171 / 10 : ℚ) : ℝ)
      · exact stepP (67/4) (171/10) (573/500) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c11) c12 (by norm_num) (by norm_num)
      by_cases c13 : t ≤ ((87 / 5 : ℚ) : ℝ)
      · exact stepP (171/10) (87/5) (2289/2000) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c12) c13 (by norm_num) (by norm_num)
      by_cases c14 : t ≤ ((179 / 10 : ℚ) : ℝ)
      · exact stepP (87/5) (179/10) (457/400) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c13) c14 (by norm_num) (by norm_num)
      by_cases c15 : t ≤ ((37 / 2 : ℚ) : ℝ)
      · exact stepP (179/10) (37/2) (57/50) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c14) c15 (by norm_num) (by norm_num)
      by_cases c16 : t ≤ ((193 / 10 : ℚ) : ℝ)
      · exact stepP (37/2) (193/10) (1137/1000) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c15) c16 (by norm_num) (by norm_num)
      by_cases c17 : t ≤ ((81 / 4 : ℚ) : ℝ)
      · exact stepP (193/10) (81/4) (2267/2000) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c16) c17 (by norm_num) (by norm_num)
      by_cases c18 : t ≤ ((429 / 20 : ℚ) : ℝ)
      · exact stepP (81/4) (429/20) (2259/2000) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c17) c18 (by norm_num) (by norm_num)
      by_cases c19 : t ≤ ((459 / 20 : ℚ) : ℝ)
      · exact stepP (429/20) (459/20) (9/8) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c18) c19 (by norm_num) (by norm_num)
      by_cases c20 : t ≤ ((501 / 20 : ℚ) : ℝ)
      · exact stepP (459/20) (501/20) (2239/2000) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c19) c20 (by norm_num) (by norm_num)
      by_cases c21 : t ≤ ((279 / 10 : ℚ) : ℝ)
      · exact stepP (501/20) (279/10) (1113/1000) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c20) c21 (by norm_num) (by norm_num)
      by_cases c22 : t ≤ ((637 / 20 : ℚ) : ℝ)
      · exact stepP (279/10) (637/20) (2211/2000) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c21) c22 (by norm_num) (by norm_num)
      by_cases c23 : t ≤ ((75 / 2 : ℚ) : ℝ)
      · exact stepP (637/20) (75/2) (1097/1000) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c22) c23 (by norm_num) (by norm_num)
      exact stepP (75/2) 40 (1087/1000) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c23) ht_hi0 (by norm_num) (by norm_num)

/-! ## Alternating signs (`u₁ x₁ + u₃ x₃ = u₂ x₂`, `0 < u₁ < u₂ < u₃`) -/

/-- Exact monotonicity of `(1 + 1 / (a * b)) * (1 - 1 / b)` on `1 ≤ al ≤ a`, `1 < b ≤ b_hi`. -/
private lemma pair_monotone_le {a b al b_hi : ℝ}
    (hal1 : 1 ≤ al) (ha_lo : al ≤ a) (hb1 : 1 < b) (hb_hi : b ≤ b_hi) :
    (1 + 1 / (a * b)) * (1 - 1 / b) ≤ (1 + 1 / (al * b_hi)) * (1 - 1 / b_hi) := by
  have hal0 : 0 < al := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hb_hi0 : 0 < b_hi := by linarith
  have hstep1 : (1 + 1 / (a * b)) * (1 - 1 / b) ≤ (1 + 1 / (al * b)) * (1 - 1 / b) := by
    have h1 : 1 / (a * b) ≤ 1 / (al * b) :=
      one_div_le_one_div_of_le (mul_pos hal0 hb0) (mul_le_mul_of_nonneg_right ha_lo hb0.le)
    have hnn : 0 ≤ 1 - 1 / b := by
      have : 1 / b ≤ 1 := (div_le_one hb0).mpr hb1.le
      linarith
    gcongr
  have hstep2 : (1 + 1 / (al * b)) * (1 - 1 / b) ≤ (1 + 1 / (al * b_hi)) * (1 - 1 / b_hi) := by
    have hrw1 : (1 + 1 / (al * b)) * (1 - 1 / b) = 1 - (1 - 1 / al) * (1 / b) - 1 / (al * b ^ 2) := by
      field_simp [hal0.ne', hb0.ne']; ring
    have hrw2 : (1 + 1 / (al * b_hi)) * (1 - 1 / b_hi) =
        1 - (1 - 1 / al) * (1 / b_hi) - 1 / (al * b_hi ^ 2) := by
      field_simp [hal0.ne', hb_hi0.ne']; ring
    rw [hrw1, hrw2]
    have h1al : 0 ≤ 1 - 1 / al := by
      have : 1 / al ≤ 1 := (div_le_one hal0).mpr hal1
      linarith
    have hb_inv : 1 / b_hi ≤ 1 / b := one_div_le_one_div_of_le hb0 hb_hi
    have hb2_inv : 1 / (al * b_hi ^ 2) ≤ 1 / (al * b ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hsq : b ^ 2 ≤ b_hi ^ 2 := pow_le_pow_left₀ hb0.le hb_hi 2
      exact mul_le_mul_of_nonneg_left hsq hal0.le
    have hmul : (1 - 1 / al) * (1 / b_hi) ≤ (1 - 1 / al) * (1 / b) :=
      mul_le_mul_of_nonneg_left hb_inv h1al
    linarith
  exact le_trans hstep1 hstep2

/-- Consequence of `¬prod43` in the alternating-sign case: if `a ≥ al` and `b_hi⁴ ≤ al * (b_hi² - 1)²` (`1 < b_hi`),
then `u₃ / u₂ ≤ b_hi`. -/
private lemma upper_b_of_not_prod43 {u₁ u₂ u₃ : ℕ}
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ < u₂) (hu₂₃ : u₂ < u₃)
    (hnotP2 : (u₂ : ℤ) * ((u₃ : ℤ) ^ 2 - (u₂ : ℤ) ^ 2) ^ 2 < (u₁ : ℤ) * (u₃ : ℤ) ^ 4)
    {al b_hi : ℚ} (hal0 : (0 : ℚ) < al) (hb1 : (1 : ℚ) < b_hi)
    (ha_lo : (al : ℝ) ≤ (u₂ : ℝ) / (u₁ : ℝ))
    (hcond : b_hi ^ 4 ≤ al * (b_hi ^ 2 - 1) ^ 2) :
    (u₃ : ℝ) / (u₂ : ℝ) ≤ (b_hi : ℝ) := by
  have hu₁' : (0 : ℝ) < u₁ := Nat.cast_pos.mpr hu₁
  have hu₂' : (0 : ℝ) < u₂ := Nat.cast_pos.mpr (by omega)
  have hu₃' : (0 : ℝ) < u₃ := Nat.cast_pos.mpr (by omega)
  set a : ℝ := (u₂ : ℝ) / (u₁ : ℝ)
  set b : ℝ := (u₃ : ℝ) / (u₂ : ℝ)
  have hb_gt1 : 1 < b := (one_lt_div hu₂').mpr (by exact_mod_cast hu₂₃)
  have hP2_r : a * (1 - 1 / b ^ 2) ^ 2 < 1 := by
    have h1 : (u₂ : ℝ) * ((u₃ : ℝ) ^ 2 - (u₂ : ℝ) ^ 2) ^ 2 < (u₁ : ℝ) * (u₃ : ℝ) ^ 4 := by
      exact_mod_cast hnotP2
    have hrw : a * (1 - 1 / b ^ 2) ^ 2 =
        ((u₂ : ℝ) * ((u₃ : ℝ) ^ 2 - (u₂ : ℝ) ^ 2) ^ 2) / ((u₁ : ℝ) * (u₃ : ℝ) ^ 4) := by
      dsimp only [a, b]; field_simp [hu₁'.ne', hu₂'.ne', hu₃'.ne']
    rw [hrw, div_lt_one (by positivity)]
    exact h1
  by_contra hgt; push Not at hgt
  have hb1' : (1 : ℝ) < (b_hi : ℝ) := by exact_mod_cast hb1
  have hb_hi0 : (0 : ℝ) < (b_hi : ℝ) := by linarith
  have hsq_le : (b_hi : ℝ) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hb_hi0.le hgt.le 2
  have hinv_le : 1 / b ^ 2 ≤ 1 / (b_hi : ℝ) ^ 2 := one_div_le_one_div_of_le (by positivity) hsq_le
  have hsub_le : 1 - 1 / (b_hi : ℝ) ^ 2 ≤ 1 - 1 / b ^ 2 := by linarith
  have hsub_nn : 0 ≤ 1 - 1 / (b_hi : ℝ) ^ 2 := by
    have : 1 / (b_hi : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  have hal0' : (0 : ℝ) < (al : ℝ) := by exact_mod_cast hal0
  have hprod_le : (al : ℝ) * (1 - 1 / (b_hi : ℝ) ^ 2) ^ 2 ≤ a * (1 - 1 / b ^ 2) ^ 2 := by gcongr
  have hcond_r : (1 : ℝ) ≤ (al : ℝ) * (1 - 1 / (b_hi : ℝ) ^ 2) ^ 2 := by
    have hc : ((b_hi : ℝ) ^ 4) ≤ (al : ℝ) * ((b_hi : ℝ) ^ 2 - 1) ^ 2 := by exact_mod_cast hcond
    have hrw : (al : ℝ) * (1 - 1 / (b_hi : ℝ) ^ 2) ^ 2 =
        ((al : ℝ) * ((b_hi : ℝ) ^ 2 - 1) ^ 2) / (b_hi : ℝ) ^ 4 := by
      field_simp [hb_hi0.ne']
    rw [hrw, one_le_div (by positivity)]
    exact hc
  linarith

/-- Reusable monotone box contradiction for the alternating-sign small-lower-ratio band (`Q_S12`). -/
private lemma contra_alternating_small_lower_ratio_box {u₁ u₂ u₃ S₁₂ S₁₃ S₂₃ S₁₂₃ : ℕ}
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ < u₂) (hu₂₃ : u₂ < u₃)
    (hS₁₂ : S₁₂ = u₂ - u₁) (hS₁₃ : S₁₃ = u₃ + u₁)
    (hS₂₃ : S₂₃ = u₃ - u₂) (hS₁₂₃ : S₁₂₃ = u₃ + u₁ - u₂)
    (hprod : u₁ ^ 14 * u₂ ^ 14 * u₃ ^ 16 ≤ S₁₂ ^ 13 * S₁₃ ^ 10 * S₂₃ ^ 10 * S₁₂₃ ^ 11)
    (al ah b_hi : ℚ)
    (hal1 : (1 : ℚ) ≤ al) (hah_pos : (0 : ℚ) < ah) (hb1 : (1 : ℚ) < b_hi)
    (ha_lo : (al : ℝ) ≤ (u₂ : ℝ) / (u₁ : ℝ)) (ha_hi : (u₂ : ℝ) / (u₁ : ℝ) ≤ (ah : ℝ))
    (hb_hi : (u₃ : ℝ) / (u₂ : ℝ) ≤ (b_hi : ℝ))
    (hnum : (1 - 1 / ah) ^ 13 * ah ^ 14 * ((1 + 1 / (al * b_hi)) * (1 - 1 / b_hi)) ^ 10 *
      (1 - (1 - 1 / al) / b_hi) ^ 11 * b_hi ^ 15 < 1) :
    False := by
  have hu₁' : (0 : ℝ) < u₁ := Nat.cast_pos.mpr hu₁
  have hu₂' : (0 : ℝ) < u₂ := Nat.cast_pos.mpr (by omega)
  have hu₃' : (0 : ℝ) < u₃ := Nat.cast_pos.mpr (by omega)
  set a : ℝ := (u₂ : ℝ) / (u₁ : ℝ)
  set b : ℝ := (u₃ : ℝ) / (u₂ : ℝ)
  have ha1 : 1 < a := (one_lt_div hu₁').mpr (by exact_mod_cast hu₁₂)
  have hb_gt1 : 1 < b := (one_lt_div hu₂').mpr (by exact_mod_cast hu₂₃)
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hal1' : (1 : ℝ) ≤ (al : ℝ) := by exact_mod_cast hal1
  have hal0' : (0 : ℝ) < (al : ℝ) := by linarith
  have hah0' : (0 : ℝ) < (ah : ℝ) := by exact_mod_cast hah_pos
  have hb1' : (1 : ℝ) < (b_hi : ℝ) := by exact_mod_cast hb1
  have hb_hi0' : (0 : ℝ) < (b_hi : ℝ) := by linarith
  have hS12_r : (S₁₂ : ℝ) = (u₂ : ℝ) - (u₁ : ℝ) := by
    have : S₁₂ + u₁ = u₂ := by omega
    have : (S₁₂ : ℝ) + (u₁ : ℝ) = (u₂ : ℝ) := by exact_mod_cast this
    linarith
  have hS13_r : (S₁₃ : ℝ) = (u₃ : ℝ) + (u₁ : ℝ) := by exact_mod_cast hS₁₃
  have hS23_r : (S₂₃ : ℝ) = (u₃ : ℝ) - (u₂ : ℝ) := by
    have : S₂₃ + u₂ = u₃ := by omega
    have : (S₂₃ : ℝ) + (u₂ : ℝ) = (u₃ : ℝ) := by exact_mod_cast this
    linarith
  have hS123_r : (S₁₂₃ : ℝ) = (u₃ : ℝ) - (u₂ : ℝ) + (u₁ : ℝ) := by
    have : S₁₂₃ + u₂ = u₃ + u₁ := by omega
    have : (S₁₂₃ : ℝ) + (u₂ : ℝ) = (u₃ : ℝ) + (u₁ : ℝ) := by exact_mod_cast this
    linarith
  have hprod_r : (1 : ℝ) ≤
      ((S₁₂ : ℝ) / (u₂ : ℝ)) ^ 13 * a ^ 14 *
      (((S₁₃ : ℝ) / (u₃ : ℝ)) * ((S₂₃ : ℝ) / (u₃ : ℝ))) ^ 10 *
      ((S₁₂₃ : ℝ) / (u₃ : ℝ)) ^ 11 * b ^ 15 := by
    have hp : (u₁ : ℝ) ^ 14 * (u₂ : ℝ) ^ 14 * (u₃ : ℝ) ^ 16 ≤
        (S₁₂ : ℝ) ^ 13 * (S₁₃ : ℝ) ^ 10 * (S₂₃ : ℝ) ^ 10 * (S₁₂₃ : ℝ) ^ 11 := by exact_mod_cast hprod
    have hrw : ((S₁₂ : ℝ) / (u₂ : ℝ)) ^ 13 * a ^ 14 *
        (((S₁₃ : ℝ) / (u₃ : ℝ)) * ((S₂₃ : ℝ) / (u₃ : ℝ))) ^ 10 *
        ((S₁₂₃ : ℝ) / (u₃ : ℝ)) ^ 11 * b ^ 15 =
        ((S₁₂ : ℝ) ^ 13 * (S₁₃ : ℝ) ^ 10 * (S₂₃ : ℝ) ^ 10 * (S₁₂₃ : ℝ) ^ 11) /
        ((u₁ : ℝ) ^ 14 * (u₂ : ℝ) ^ 14 * (u₃ : ℝ) ^ 16) := by
      dsimp only [a, b]; field_simp [hu₁'.ne', hu₂'.ne', hu₃'.ne']
    rw [hrw, one_le_div (by positivity)]; exact hp
  have h1 : (S₁₂ : ℝ) / (u₂ : ℝ) ≤ 1 - 1 / (ah : ℝ) := by
    rw [hS12_r, sub_div, div_self hu₂'.ne']
    have : (u₁ : ℝ) / (u₂ : ℝ) = 1 / a := by dsimp only [a]; field_simp [hu₁'.ne', hu₂'.ne']
    rw [this]; linarith [one_div_le_one_div_of_le ha0 ha_hi]
  have h2 : ((S₁₃ : ℝ) / (u₃ : ℝ)) * ((S₂₃ : ℝ) / (u₃ : ℝ)) ≤
      (1 + 1 / ((al : ℝ) * (b_hi : ℝ))) * (1 - 1 / (b_hi : ℝ)) := by
    have h13 : (S₁₃ : ℝ) / (u₃ : ℝ) = 1 + 1 / (a * b) := by
      rw [hS13_r, add_div, div_self hu₃'.ne']; dsimp only [a, b]; field_simp [hu₁'.ne', hu₂'.ne', hu₃'.ne']
    have h23 : (S₂₃ : ℝ) / (u₃ : ℝ) = 1 - 1 / b := by
      rw [hS23_r, sub_div, div_self hu₃'.ne']; dsimp only [b]; field_simp [hu₂'.ne', hu₃'.ne']
    rw [h13, h23]
    exact pair_monotone_le hal1' ha_lo hb_gt1 hb_hi
  have h3 : (S₁₂₃ : ℝ) / (u₃ : ℝ) ≤ 1 - (1 - 1 / (al : ℝ)) / (b_hi : ℝ) := by
    have hrw : (S₁₂₃ : ℝ) / (u₃ : ℝ) = 1 - (1 - 1 / a) / b := by
      rw [hS123_r]; dsimp only [a, b]; field_simp [hu₁'.ne', hu₂'.ne', hu₃'.ne']; ring
    rw [hrw]
    have h1a : 1 - 1 / (al : ℝ) ≤ 1 - 1 / a := by linarith [one_div_le_one_div_of_le hal0' ha_lo]
    have hnn : 0 ≤ 1 - 1 / (al : ℝ) := by
      have : 1 / (al : ℝ) ≤ 1 := (div_le_one hal0').mpr hal1'
      linarith
    have hdiv : (1 - 1 / (al : ℝ)) / (b_hi : ℝ) ≤ (1 - 1 / a) / b := by
      calc (1 - 1 / (al : ℝ)) / (b_hi : ℝ)
          ≤ (1 - 1 / (al : ℝ)) / b := div_le_div_of_nonneg_left hnn hb0 hb_hi
        _ ≤ (1 - 1 / a) / b := div_le_div_of_nonneg_right h1a hb0.le
    linarith
  have hnn1 : 0 ≤ (S₁₂ : ℝ) / (u₂ : ℝ) := by positivity
  have hnn2 : 0 ≤ ((S₁₃ : ℝ) / (u₃ : ℝ)) * ((S₂₃ : ℝ) / (u₃ : ℝ)) := by positivity
  have hnn3 : 0 ≤ (S₁₂₃ : ℝ) / (u₃ : ℝ) := by positivity
  have hr1_nn : 0 ≤ 1 - 1 / (ah : ℝ) := le_trans hnn1 h1
  have hr2_nn : 0 ≤ (1 + 1 / ((al : ℝ) * (b_hi : ℝ))) * (1 - 1 / (b_hi : ℝ)) := le_trans hnn2 h2
  have hr3_nn : 0 ≤ 1 - (1 - 1 / (al : ℝ)) / (b_hi : ℝ) := le_trans hnn3 h3
  have hbound :
      ((S₁₂ : ℝ) / (u₂ : ℝ)) ^ 13 * a ^ 14 *
      (((S₁₃ : ℝ) / (u₃ : ℝ)) * ((S₂₃ : ℝ) / (u₃ : ℝ))) ^ 10 *
      ((S₁₂₃ : ℝ) / (u₃ : ℝ)) ^ 11 * b ^ 15 ≤
      (1 - 1 / (ah : ℝ)) ^ 13 * (ah : ℝ) ^ 14 *
      ((1 + 1 / ((al : ℝ) * (b_hi : ℝ))) * (1 - 1 / (b_hi : ℝ))) ^ 10 *
      (1 - (1 - 1 / (al : ℝ)) / (b_hi : ℝ)) ^ 11 * (b_hi : ℝ) ^ 15 := by
    gcongr
  have hnum_r :
      (1 - 1 / (ah : ℝ)) ^ 13 * (ah : ℝ) ^ 14 *
      ((1 + 1 / ((al : ℝ) * (b_hi : ℝ))) * (1 - 1 / (b_hi : ℝ))) ^ 10 *
      (1 - (1 - 1 / (al : ℝ)) / (b_hi : ℝ)) ^ 11 * (b_hi : ℝ) ^ 15 < 1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hnum
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one] using h
  exact lt_irrefl (1 : ℝ) (lt_of_le_of_lt (le_trans hprod_r hbound) hnum_r)

/-- Complete alternating-sign small-lower-ratio contradiction (`20 u₂ < 31 u₁` and `¬prod43`). -/
private lemma contra_alternating_small_lower_ratio_twelve {u₁ u₂ u₃ S₁₂ S₁₃ S₂₃ S₁₂₃ : ℕ}
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ < u₂) (hu₂₃ : u₂ < u₃) (ha_lt : 20 * u₂ < 31 * u₁)
    (hS₁₂ : S₁₂ = u₂ - u₁) (hS₁₃ : S₁₃ = u₃ + u₁)
    (hS₂₃ : S₂₃ = u₃ - u₂) (hS₁₂₃ : S₁₂₃ = u₃ + u₁ - u₂)
    (hnotP2 : (u₂ : ℤ) * ((u₃ : ℤ) ^ 2 - (u₂ : ℤ) ^ 2) ^ 2 < (u₁ : ℤ) * (u₃ : ℤ) ^ 4)
    (hprod : u₁ ^ 14 * u₂ ^ 14 * u₃ ^ 16 ≤ S₁₂ ^ 13 * S₁₃ ^ 10 * S₂₃ ^ 10 * S₁₂₃ ^ 11) :
    False := by
  have hu₂ : 0 < u₂ := by omega
  have hu₃ : 0 < u₃ := by omega
  by_cases hb_big : 7 * u₂ ≤ 2 * u₃
  · -- Tail b ≥ 7/2: from ¬P2, S₁₂ * u₃² < 2 u₂³ => 49 S₁₂ < 8 u₂ => 41 u₂ < 49 u₁
    have hS12_u3 : S₁₂ * u₃ ^ 2 < 2 * u₂ ^ 3 := by
      zify [hS₁₂, show u₁ ≤ u₂ by omega] at hnotP2 ⊢
      have hu₂z : (0 : ℤ) < (u₂ : ℤ) := by exact_mod_cast hu₂
      have hu₃z : (0 : ℤ) < (u₃ : ℤ) := by exact_mod_cast hu₃
      have hpos_u32 : (0 : ℤ) < (u₃ : ℤ) ^ 2 := by positivity
      have h1 : ((u₂ : ℤ) - u₁) * (u₃ : ℤ) ^ 4 < 2 * (u₂ : ℤ) ^ 3 * (u₃ : ℤ) ^ 2 := by
        have hpos_u25 : (0 : ℤ) < (u₂ : ℤ) * (u₂ : ℤ) ^ 4 := by positivity
        have hexp : (u₂ : ℤ) * ((u₃ : ℤ) ^ 2 - (u₂ : ℤ) ^ 2) ^ 2 =
            (u₂ : ℤ) * (u₃ : ℤ) ^ 4 - 2 * (u₂ : ℤ) ^ 3 * (u₃ : ℤ) ^ 2 + (u₂ : ℤ) * (u₂ : ℤ) ^ 4 := by ring
        linarith only [hnotP2, hpos_u25, hexp]
      nlinarith only [h1, hpos_u32]
    have h41u2 : 41 * u₂ < 49 * u₁ := by
      have hsq : 49 * u₂ ^ 2 ≤ 4 * u₃ ^ 2 := by nlinarith only [hb_big]
      have h1 : 49 * S₁₂ * u₂ ^ 2 < 8 * u₂ ^ 3 := by nlinarith only [hS12_u3, hsq]
      have hu2_2 : 0 < u₂ ^ 2 := by positivity
      have h2 : 49 * S₁₂ < 8 * u₂ := by nlinarith only [h1, hu2_2]
      omega
    have hS13S23 : S₁₃ * S₂₃ ≤ u₃ ^ 2 := by
      zify [hS₁₃, hS₂₃, show u₂ ≤ u₃ by omega]
      have hu12z : (u₁ : ℤ) < (u₂ : ℤ) := by exact_mod_cast hu₁₂
      have hu1z : (0 : ℤ) < (u₁ : ℤ) := by exact_mod_cast hu₁
      have hu2z : (0 : ℤ) < (u₂ : ℤ) := by exact_mod_cast (show 0 < u₂ by omega)
      have hu3z : (0 : ℤ) < (u₃ : ℤ) := by exact_mod_cast (show 0 < u₃ by omega)
      nlinarith only [hu12z, hu1z, hu2z, hu3z]
    have hS123_le : S₁₂₃ ≤ u₃ := by omega
    have hpos : 0 < u₁ ^ 14 * u₂ ^ 25 * u₃ ^ 31 := by positivity
    have hbound : 7 ^ 11 * 41 ^ 14 * (u₁ ^ 14 * u₂ ^ 25 * u₃ ^ 31) ≤
        2 ^ 24 * 49 ^ 14 * (u₁ ^ 14 * u₂ ^ 25 * u₃ ^ 31) := by
      calc 7 ^ 11 * 41 ^ 14 * (u₁ ^ 14 * u₂ ^ 25 * u₃ ^ 31)
          = 41 ^ 14 * u₁ ^ 14 * u₂ ^ 14 * (7 * u₂) ^ 11 * u₃ ^ 31 := by ring
        _ ≤ 41 ^ 14 * u₁ ^ 14 * u₂ ^ 14 * (2 * u₃) ^ 11 * u₃ ^ 31 := by gcongr
        _ = 41 ^ 14 * 2 ^ 11 * u₃ ^ 26 * (u₁ ^ 14 * u₂ ^ 14 * u₃ ^ 16) := by ring
        _ ≤ 41 ^ 14 * 2 ^ 11 * u₃ ^ 26 * (S₁₂ ^ 13 * S₁₃ ^ 10 * S₂₃ ^ 10 * S₁₂₃ ^ 11) := by gcongr
        _ = 41 ^ 14 * 2 ^ 11 * (S₁₂ * u₃ ^ 2) ^ 13 * (S₁₃ * S₂₃) ^ 10 * S₁₂₃ ^ 11 := by ring
        _ ≤ 41 ^ 14 * 2 ^ 11 * (2 * u₂ ^ 3) ^ 13 * (u₃ ^ 2) ^ 10 * u₃ ^ 11 := by gcongr
        _ = 2 ^ 24 * (41 * u₂) ^ 14 * u₂ ^ 25 * u₃ ^ 31 := by ring
        _ ≤ 2 ^ 24 * (49 * u₁) ^ 14 * u₂ ^ 25 * u₃ ^ 31 := by gcongr
        _ = 2 ^ 24 * 49 ^ 14 * (u₁ ^ 14 * u₂ ^ 25 * u₃ ^ 31) := by ring
    have hcoeff : 2 ^ 24 * 49 ^ 14 < 7 ^ 11 * 41 ^ 14 := by norm_num
    have hlt := Nat.mul_lt_mul_of_pos_right hcoeff hpos
    omega
  · -- Bounded b < 7/2: 10 1D boxes on a ∈ (1, 31/20)
    push Not at hb_big
    have hu₁' : (0 : ℝ) < u₁ := Nat.cast_pos.mpr hu₁
    have hu₂' : (0 : ℝ) < u₂ := Nat.cast_pos.mpr (by omega)
    set a : ℝ := (u₂ : ℝ) / (u₁ : ℝ)
    set b : ℝ := (u₃ : ℝ) / (u₂ : ℝ)
    have ha_lo0 : ((1 : ℚ) : ℝ) ≤ a := by
      rw [show ((1 : ℚ) : ℝ) = 1 by norm_num, one_le_div hu₁']; exact_mod_cast hu₁₂.le
    have ha_hi0 : a ≤ ((31 / 20 : ℚ) : ℝ) := by
      rw [show ((31 / 20 : ℚ) : ℝ) = 31 / 20 by norm_num, div_le_iff₀ hu₁']
      have h : (20 : ℝ) * (u₂ : ℝ) < 31 * (u₁ : ℝ) := by exact_mod_cast ha_lt
      linarith only [h]
    have hb_hi0 : b ≤ ((7 / 2 : ℚ) : ℝ) := by
      rw [show ((7 / 2 : ℚ) : ℝ) = 7 / 2 by norm_num, div_le_iff₀ hu₂']
      have h : (2 : ℝ) * (u₃ : ℝ) < 7 * (u₂ : ℝ) := by exact_mod_cast hb_big
      linarith only [h]
    have stepP2 : ∀ (al ah b_hi : ℚ), (1 : ℚ) ≤ al → (0 : ℚ) < ah → (1 : ℚ) < b_hi →
        (al : ℝ) ≤ a → a ≤ (ah : ℝ) →
        b_hi ^ 4 ≤ al * (b_hi ^ 2 - 1) ^ 2 →
        (1 - 1 / ah) ^ 13 * ah ^ 14 * ((1 + 1 / (al * b_hi)) * (1 - 1 / b_hi)) ^ 10 *
          (1 - (1 - 1 / al) / b_hi) ^ 11 * b_hi ^ 15 < 1 → False := by
      intro al ah b_hi hal1 hah0 hb1 hlo hhi hcond hnum
      have hb_le := upper_b_of_not_prod43 hu₁ hu₁₂ hu₂₃ hnotP2 (lt_of_lt_of_le zero_lt_one hal1) hb1 hlo hcond
      exact contra_alternating_small_lower_ratio_box hu₁ hu₁₂ hu₂₃ hS₁₂ hS₁₃ hS₂₃ hS₁₂₃ hprod al ah b_hi
        hal1 hah0 hb1 hlo hhi hb_le hnum
    by_cases c1 : a ≤ ((249 / 200 : ℚ) : ℝ)
    · exact contra_alternating_small_lower_ratio_box hu₁ hu₁₂ hu₂₃ hS₁₂ hS₁₃ hS₂₃ hS₁₂₃ hprod
        1 (249/200) (7/2) (by norm_num) (by norm_num) (by norm_num) ha_lo0 c1 hb_hi0 (by norm_num)
    by_cases c2 : a ≤ ((131 / 100 : ℚ) : ℝ)
    · exact stepP2 (249/200) (131/100) (1553/500) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c1) c2 (by norm_num) (by norm_num)
    by_cases c3 : a ≤ ((273 / 200 : ℚ) : ℝ)
    · exact stepP2 (131/100) (273/200) (1407/500) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c2) c3 (by norm_num) (by norm_num)
    by_cases c4 : a ≤ ((141 / 100 : ℚ) : ℝ)
    · exact stepP2 (273/200) (141/100) (659/250) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c3) c4 (by norm_num) (by norm_num)
    by_cases c5 : a ≤ ((29 / 20 : ℚ) : ℝ)
    · exact stepP2 (141/100) (29/20) (1259/500) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c4) c5 (by norm_num) (by norm_num)
    by_cases c6 : a ≤ ((37 / 25 : ℚ) : ℝ)
    · exact stepP2 (29/20) (37/25) (243/100) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c5) c6 (by norm_num) (by norm_num)
    by_cases c7 : a ≤ ((301 / 200 : ℚ) : ℝ)
    · exact stepP2 (37/25) (301/200) (593/250) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c6) c7 (by norm_num) (by norm_num)
    by_cases c8 : a ≤ ((61 / 40 : ℚ) : ℝ)
    · exact stepP2 (301/200) (61/40) (1163/500) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c7) c8 (by norm_num) (by norm_num)
    by_cases c9 : a ≤ ((77 / 50 : ℚ) : ℝ)
    · exact stepP2 (61/40) (77/50) (1147/500) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c8) c9 (by norm_num) (by norm_num)
    exact stepP2 (77/50) (31/20) (227/100) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c9) ha_hi0 (by norm_num) (by norm_num)

/-- Reusable monotone box contradiction for the alternating-sign small-upper-ratio band (`Q_hi23` with 6-pair identity). -/
private lemma contra_alternating_small_upper_ratio_box {u₁ u₂ u₃ S₁₂ S₁₃ S₂₃ S₁₂₃ : ℕ}
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ < u₂) (hu₂₃ : u₂ < u₃)
    (hS₁₂ : S₁₂ = u₂ - u₁) (hS₁₃ : S₁₃ = u₃ + u₁)
    (hS₂₃ : S₂₃ = u₃ - u₂) (hS₁₂₃ : S₁₂₃ = u₃ + u₁ - u₂)
    (hprod : u₁ ^ 9 * u₂ ^ 12 * u₃ ^ 12 ≤ S₁₂ ^ 7 * S₁₃ ^ 7 * S₂₃ ^ 8 * S₁₂₃ ^ 11)
    (al ah b_hi : ℚ)
    (hal1 : (1 : ℚ) ≤ al) (_hah_pos : (0 : ℚ) < ah) (hb1 : (1 : ℚ) < b_hi)
    (ha_lo : (al : ℝ) ≤ (u₂ : ℝ) / (u₁ : ℝ)) (ha_hi : (u₂ : ℝ) / (u₁ : ℝ) ≤ (ah : ℝ))
    (hb_hi : (u₃ : ℝ) / (u₂ : ℝ) ≤ (b_hi : ℝ))
    (hnum : (1 - 1 / ah) ^ 7 * ((1 + 1 / (al * b_hi)) * (1 - 1 / b_hi)) ^ 6 *
      (b_hi + 1 / al) * (b_hi - 1) ^ 2 * (b_hi - 1 + 1 / al) ^ 11 * ah ^ 9 < 1) :
    False := by
  have hu₁' : (0 : ℝ) < u₁ := Nat.cast_pos.mpr hu₁
  have hu₂' : (0 : ℝ) < u₂ := Nat.cast_pos.mpr (by omega)
  have hu₃' : (0 : ℝ) < u₃ := Nat.cast_pos.mpr (by omega)
  set a : ℝ := (u₂ : ℝ) / (u₁ : ℝ)
  set b : ℝ := (u₃ : ℝ) / (u₂ : ℝ)
  have ha1 : 1 < a := (one_lt_div hu₁').mpr (by exact_mod_cast hu₁₂)
  have hb_gt1 : 1 < b := (one_lt_div hu₂').mpr (by exact_mod_cast hu₂₃)
  have ha0 : 0 < a := by linarith
  have hal1' : (1 : ℝ) ≤ (al : ℝ) := by exact_mod_cast hal1
  have hal0' : (0 : ℝ) < (al : ℝ) := by linarith
  have hS12_r : (S₁₂ : ℝ) = (u₂ : ℝ) - (u₁ : ℝ) := by
    have : S₁₂ + u₁ = u₂ := by omega
    have : (S₁₂ : ℝ) + (u₁ : ℝ) = (u₂ : ℝ) := by exact_mod_cast this
    linarith
  have hS13_r : (S₁₃ : ℝ) = (u₃ : ℝ) + (u₁ : ℝ) := by exact_mod_cast hS₁₃
  have hS23_r : (S₂₃ : ℝ) = (u₃ : ℝ) - (u₂ : ℝ) := by
    have : S₂₃ + u₂ = u₃ := by omega
    have : (S₂₃ : ℝ) + (u₂ : ℝ) = (u₃ : ℝ) := by exact_mod_cast this
    linarith
  have hS123_r : (S₁₂₃ : ℝ) = (u₃ : ℝ) - (u₂ : ℝ) + (u₁ : ℝ) := by
    have : S₁₂₃ + u₂ = u₃ + u₁ := by omega
    have : (S₁₂₃ : ℝ) + (u₂ : ℝ) = (u₃ : ℝ) + (u₁ : ℝ) := by exact_mod_cast this
    linarith
  have hprod_r : (1 : ℝ) ≤
      ((S₁₂ : ℝ) / (u₂ : ℝ)) ^ 7 *
      (((S₁₃ : ℝ) / (u₃ : ℝ)) * ((S₂₃ : ℝ) / (u₃ : ℝ))) ^ 6 *
      ((S₁₃ : ℝ) / (u₂ : ℝ)) * ((S₂₃ : ℝ) / (u₂ : ℝ)) ^ 2 *
      ((S₁₂₃ : ℝ) / (u₂ : ℝ)) ^ 11 * a ^ 9 := by
    have hp : (u₁ : ℝ) ^ 9 * (u₂ : ℝ) ^ 12 * (u₃ : ℝ) ^ 12 ≤
        (S₁₂ : ℝ) ^ 7 * (S₁₃ : ℝ) ^ 7 * (S₂₃ : ℝ) ^ 8 * (S₁₂₃ : ℝ) ^ 11 := by exact_mod_cast hprod
    have hrw : ((S₁₂ : ℝ) / (u₂ : ℝ)) ^ 7 *
        (((S₁₃ : ℝ) / (u₃ : ℝ)) * ((S₂₃ : ℝ) / (u₃ : ℝ))) ^ 6 *
        ((S₁₃ : ℝ) / (u₂ : ℝ)) * ((S₂₃ : ℝ) / (u₂ : ℝ)) ^ 2 *
        ((S₁₂₃ : ℝ) / (u₂ : ℝ)) ^ 11 * a ^ 9 =
        ((S₁₂ : ℝ) ^ 7 * (S₁₃ : ℝ) ^ 7 * (S₂₃ : ℝ) ^ 8 * (S₁₂₃ : ℝ) ^ 11) /
        ((u₁ : ℝ) ^ 9 * (u₂ : ℝ) ^ 12 * (u₃ : ℝ) ^ 12) := by
      dsimp only [a]; field_simp [hu₁'.ne', hu₂'.ne', hu₃'.ne']
    rw [hrw, one_le_div (by positivity)]; exact hp
  have h1 : (S₁₂ : ℝ) / (u₂ : ℝ) ≤ 1 - 1 / (ah : ℝ) := by
    rw [hS12_r, sub_div, div_self hu₂'.ne']
    have : (u₁ : ℝ) / (u₂ : ℝ) = 1 / a := by dsimp only [a]; field_simp [hu₁'.ne', hu₂'.ne']
    rw [this]; linarith [one_div_le_one_div_of_le ha0 ha_hi]
  have h2 : ((S₁₃ : ℝ) / (u₃ : ℝ)) * ((S₂₃ : ℝ) / (u₃ : ℝ)) ≤
      (1 + 1 / ((al : ℝ) * (b_hi : ℝ))) * (1 - 1 / (b_hi : ℝ)) := by
    have h13 : (S₁₃ : ℝ) / (u₃ : ℝ) = 1 + 1 / (a * b) := by
      rw [hS13_r, add_div, div_self hu₃'.ne']; dsimp only [a, b]; field_simp [hu₁'.ne', hu₂'.ne', hu₃'.ne']
    have h23 : (S₂₃ : ℝ) / (u₃ : ℝ) = 1 - 1 / b := by
      rw [hS23_r, sub_div, div_self hu₃'.ne']; dsimp only [b]; field_simp [hu₂'.ne', hu₃'.ne']
    rw [h13, h23]
    exact pair_monotone_le hal1' ha_lo hb_gt1 hb_hi
  have hinv_a : (u₁ : ℝ) / (u₂ : ℝ) ≤ 1 / (al : ℝ) := by
    have : (u₁ : ℝ) / (u₂ : ℝ) = 1 / a := by dsimp only [a]; field_simp [hu₁'.ne', hu₂'.ne']
    rw [this]; exact one_div_le_one_div_of_le hal0' ha_lo
  have h3 : (S₁₃ : ℝ) / (u₂ : ℝ) ≤ (b_hi : ℝ) + 1 / (al : ℝ) := by
    rw [hS13_r, add_div]; linarith
  have h4 : (S₂₃ : ℝ) / (u₂ : ℝ) ≤ (b_hi : ℝ) - 1 := by
    rw [hS23_r, sub_div, div_self hu₂'.ne']; linarith
  have h5 : (S₁₂₃ : ℝ) / (u₂ : ℝ) ≤ (b_hi : ℝ) - 1 + 1 / (al : ℝ) := by
    rw [hS123_r, add_div, sub_div, div_self hu₂'.ne']; linarith
  have hnn1 : 0 ≤ (S₁₂ : ℝ) / (u₂ : ℝ) := by positivity
  have hnn2 : 0 ≤ ((S₁₃ : ℝ) / (u₃ : ℝ)) * ((S₂₃ : ℝ) / (u₃ : ℝ)) := by positivity
  have hnn3 : 0 ≤ (S₁₃ : ℝ) / (u₂ : ℝ) := by positivity
  have hnn4 : 0 ≤ (S₂₃ : ℝ) / (u₂ : ℝ) := by positivity
  have hnn5 : 0 ≤ (S₁₂₃ : ℝ) / (u₂ : ℝ) := by positivity
  have hr1_nn : 0 ≤ 1 - 1 / (ah : ℝ) := le_trans hnn1 h1
  have hr2_nn : 0 ≤ (1 + 1 / ((al : ℝ) * (b_hi : ℝ))) * (1 - 1 / (b_hi : ℝ)) := le_trans hnn2 h2
  have hr3_nn : 0 ≤ (b_hi : ℝ) + 1 / (al : ℝ) := le_trans hnn3 h3
  have hr4_nn : 0 ≤ (b_hi : ℝ) - 1 := le_trans hnn4 h4
  have hr5_nn : 0 ≤ (b_hi : ℝ) - 1 + 1 / (al : ℝ) := le_trans hnn5 h5
  have hbound :
      ((S₁₂ : ℝ) / (u₂ : ℝ)) ^ 7 *
      (((S₁₃ : ℝ) / (u₃ : ℝ)) * ((S₂₃ : ℝ) / (u₃ : ℝ))) ^ 6 *
      ((S₁₃ : ℝ) / (u₂ : ℝ)) * ((S₂₃ : ℝ) / (u₂ : ℝ)) ^ 2 *
      ((S₁₂₃ : ℝ) / (u₂ : ℝ)) ^ 11 * a ^ 9 ≤
      (1 - 1 / (ah : ℝ)) ^ 7 *
      ((1 + 1 / ((al : ℝ) * (b_hi : ℝ))) * (1 - 1 / (b_hi : ℝ))) ^ 6 *
      ((b_hi : ℝ) + 1 / (al : ℝ)) * ((b_hi : ℝ) - 1) ^ 2 *
      ((b_hi : ℝ) - 1 + 1 / (al : ℝ)) ^ 11 * (ah : ℝ) ^ 9 := by
    gcongr
  have hnum_r :
      (1 - 1 / (ah : ℝ)) ^ 7 *
      ((1 + 1 / ((al : ℝ) * (b_hi : ℝ))) * (1 - 1 / (b_hi : ℝ))) ^ 6 *
      ((b_hi : ℝ) + 1 / (al : ℝ)) * ((b_hi : ℝ) - 1) ^ 2 *
      ((b_hi : ℝ) - 1 + 1 / (al : ℝ)) ^ 11 * (ah : ℝ) ^ 9 < 1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hnum
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one] using h
  exact lt_irrefl (1 : ℝ) (lt_of_le_of_lt (le_trans hprod_r hbound) hnum_r)

/-- Complete alternating-sign small-upper-ratio contradiction (`2 u₃ < 3 u₂`, `¬prod34`, and `¬prod43`). -/
private lemma contra_alternating_small_upper_ratio_twelve {u₁ u₂ u₃ S₁₂ S₁₃ S₂₃ S₁₂₃ : ℕ}
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ < u₂) (hu₂₃ : u₂ < u₃) (hb_lt : 2 * u₃ < 3 * u₂)
    (hS₁₂ : S₁₂ = u₂ - u₁) (hS₁₃ : S₁₃ = u₃ + u₁)
    (hS₂₃ : S₂₃ = u₃ - u₂) (hS₁₂₃ : S₁₂₃ = u₃ + u₁ - u₂)
    (hnotP1 : (u₂ : ℤ) ^ 2 * ((u₃ : ℤ) - (u₂ : ℤ)) ^ 3 < (u₁ : ℤ) ^ 2 * (u₃ : ℤ) ^ 3)
    (hnotP2 : (u₂ : ℤ) * ((u₃ : ℤ) ^ 2 - (u₂ : ℤ) ^ 2) ^ 2 < (u₁ : ℤ) * (u₃ : ℤ) ^ 4)
    (hprod : u₁ ^ 9 * u₂ ^ 12 * u₃ ^ 12 ≤ S₁₂ ^ 7 * S₁₃ ^ 7 * S₂₃ ^ 8 * S₁₂₃ ^ 11) :
    False := by
  have hu₂ : 0 < u₂ := by omega
  have hu₃ : 0 < u₃ := by omega
  have hu₁' : (0 : ℝ) < u₁ := Nat.cast_pos.mpr hu₁
  have hu₂' : (0 : ℝ) < u₂ := Nat.cast_pos.mpr (by omega)
  set a : ℝ := (u₂ : ℝ) / (u₁ : ℝ)
  set b : ℝ := (u₃ : ℝ) / (u₂ : ℝ)
  by_cases ha_big : 10 * u₁ ≤ u₂
  · -- Tail a ≥ 10: ¬P2 gives u₃ / u₂ ≤ 61 / 50; split S₂₃ ≤ 2 u₁ vs S₂₃ > 2 u₁
    have ha_ge10 : ((10 : ℚ) : ℝ) ≤ a := by
      rw [show ((10 : ℚ) : ℝ) = 10 by norm_num, le_div_iff₀ hu₁']
      have : (10 : ℝ) * (u₁ : ℝ) ≤ (u₂ : ℝ) := by exact_mod_cast ha_big
      linarith
    have hb_61 : b ≤ ((61 / 50 : ℚ) : ℝ) :=
      upper_b_of_not_prod43 hu₁ hu₁₂ hu₂₃ hnotP2 (al := 10) (b_hi := 61 / 50)
        (by norm_num) (by norm_num) ha_ge10 (by norm_num)
    have h50u3 : 50 * u₃ ≤ 61 * u₂ := by
      have h1 : (u₃ : ℝ) ≤ (61 / 50 : ℝ) * (u₂ : ℝ) := by
        have := (div_le_iff₀ hu₂').mp (by simpa using hb_61)
        linarith
      have h2 : (50 : ℝ) * (u₃ : ℝ) ≤ 61 * (u₂ : ℝ) := by linarith
      exact_mod_cast h2
    have hS12_le : S₁₂ ≤ u₂ := by omega
    have h10S13 : 10 * S₁₃ ≤ 11 * u₃ := by omega
    by_cases hS23_sm : S₂₃ ≤ 2 * u₁
    · have hS123_le : S₁₂₃ ≤ 3 * u₁ := by omega
      have hu2_le_u3 : u₂ ≤ u₃ := by omega
      have hpos : 0 < u₁ ^ 19 * u₂ ^ 7 * u₃ ^ 7 := by positivity
      have hbound : 10 ^ 17 * (u₁ ^ 19 * u₂ ^ 7 * u₃ ^ 7) ≤
          11 ^ 7 * 2 ^ 8 * 3 ^ 11 * (u₁ ^ 19 * u₂ ^ 7 * u₃ ^ 7) := by
        calc 10 ^ 17 * (u₁ ^ 19 * u₂ ^ 7 * u₃ ^ 7)
            = 10 ^ 7 * u₁ ^ 9 * (10 * u₁) ^ 5 * (10 * u₁) ^ 5 * u₂ ^ 7 * u₃ ^ 7 := by ring
          _ ≤ 10 ^ 7 * u₁ ^ 9 * u₂ ^ 5 * u₃ ^ 5 * u₂ ^ 7 * u₃ ^ 7 := by gcongr; omega
          _ = 10 ^ 7 * (u₁ ^ 9 * u₂ ^ 12 * u₃ ^ 12) := by ring
          _ ≤ 10 ^ 7 * (S₁₂ ^ 7 * S₁₃ ^ 7 * S₂₃ ^ 8 * S₁₂₃ ^ 11) := Nat.mul_le_mul_left _ hprod
          _ = S₁₂ ^ 7 * (10 * S₁₃) ^ 7 * S₂₃ ^ 8 * S₁₂₃ ^ 11 := by ring
          _ ≤ u₂ ^ 7 * (11 * u₃) ^ 7 * (2 * u₁) ^ 8 * (3 * u₁) ^ 11 := by gcongr
          _ = 11 ^ 7 * 2 ^ 8 * 3 ^ 11 * (u₁ ^ 19 * u₂ ^ 7 * u₃ ^ 7) := by ring
      have hcoeff : 11 ^ 7 * 2 ^ 8 * 3 ^ 11 < 10 ^ 17 := by norm_num
      have hlt := Nat.mul_lt_mul_of_pos_right hcoeff hpos
      omega
    · -- S₂₃ > 2 u₁: 2 S₁₂₃ ≤ 3 S₂₃, apply ¬P1 (u₂² S₂₃³ < u₁² u₃³) six times
      have h2S123 : 2 * S₁₂₃ ≤ 3 * S₂₃ := by omega
      have hP1_nat : u₂ ^ 2 * S₂₃ ^ 3 ≤ u₁ ^ 2 * u₃ ^ 3 := by
        zify [hS₂₃, show u₂ ≤ u₃ by omega]; linarith
      have h50S23 : 50 * S₂₃ ≤ 11 * u₂ := by omega
      have hpos : 0 < u₁ ^ 12 * u₂ ^ 21 * u₃ ^ 12 := by positivity
      have hbound : 10 ^ 10 * 2 ^ 11 * 50 ^ 14 * (u₁ ^ 12 * u₂ ^ 21 * u₃ ^ 12) ≤
          11 ^ 8 * 3 ^ 11 * 61 ^ 13 * (u₁ ^ 12 * u₂ ^ 21 * u₃ ^ 12) := by
        calc 10 ^ 10 * 2 ^ 11 * 50 ^ 14 * (u₁ ^ 12 * u₂ ^ 21 * u₃ ^ 12)
            = 10 ^ 7 * 2 ^ 11 * 50 ^ 14 * u₁ ^ 9 * (10 * u₁) ^ 3 * u₂ ^ 21 * u₃ ^ 12 := by ring
          _ ≤ 10 ^ 7 * 2 ^ 11 * 50 ^ 14 * u₁ ^ 9 * u₂ ^ 3 * u₂ ^ 21 * u₃ ^ 12 := by gcongr
          _ = 10 ^ 7 * 2 ^ 11 * 50 ^ 14 * u₂ ^ 12 * (u₁ ^ 9 * u₂ ^ 12 * u₃ ^ 12) := by ring
          _ ≤ 10 ^ 7 * 2 ^ 11 * 50 ^ 14 * u₂ ^ 12 * (S₁₂ ^ 7 * S₁₃ ^ 7 * S₂₃ ^ 8 * S₁₂₃ ^ 11) :=
              Nat.mul_le_mul_left _ hprod
          _ = 50 ^ 14 * S₁₂ ^ 7 * (10 * S₁₃) ^ 7 * (u₂ ^ 12 * S₂₃ ^ 8 * (2 * S₁₂₃) ^ 11) := by ring
          _ ≤ 50 ^ 14 * u₂ ^ 7 * (11 * u₃) ^ 7 * (u₂ ^ 12 * S₂₃ ^ 8 * (3 * S₂₃) ^ 11) := by gcongr
          _ = 11 ^ 7 * 3 ^ 11 * 50 ^ 13 * u₂ ^ 7 * u₃ ^ 7 * (u₂ ^ 2 * S₂₃ ^ 3) ^ 6 * (50 * S₂₃) := by
              ring
          _ ≤ 11 ^ 7 * 3 ^ 11 * 50 ^ 13 * u₂ ^ 7 * u₃ ^ 7 * (u₁ ^ 2 * u₃ ^ 3) ^ 6 * (11 * u₂) := by
              gcongr
          _ = 11 ^ 8 * 3 ^ 11 * u₁ ^ 12 * u₂ ^ 8 * u₃ ^ 12 * (50 * u₃) ^ 13 := by ring
          _ ≤ 11 ^ 8 * 3 ^ 11 * u₁ ^ 12 * u₂ ^ 8 * u₃ ^ 12 * (61 * u₂) ^ 13 := by gcongr
          _ = 11 ^ 8 * 3 ^ 11 * 61 ^ 13 * (u₁ ^ 12 * u₂ ^ 21 * u₃ ^ 12) := by ring
      have hcoeff : 11 ^ 8 * 3 ^ 11 * 61 ^ 13 < 10 ^ 10 * 2 ^ 11 * 50 ^ 14 := by norm_num
      have hlt := Nat.mul_lt_mul_of_pos_right hcoeff hpos
      omega
  · -- Bounded a < 10: 12 1D boxes on a ∈ (1, 10)
    push Not at ha_big
    have ha_lo0 : ((1 : ℚ) : ℝ) ≤ a := by
      rw [show ((1 : ℚ) : ℝ) = 1 by norm_num, one_le_div hu₁']; exact_mod_cast hu₁₂.le
    have ha_hi0 : a ≤ ((10 : ℚ) : ℝ) := by
      rw [show ((10 : ℚ) : ℝ) = 10 by norm_num, div_le_iff₀ hu₁']
      have h : (u₂ : ℝ) < 10 * (u₁ : ℝ) := by exact_mod_cast ha_big
      linarith only [h]
    have hb_32 : b ≤ ((3 / 2 : ℚ) : ℝ) := by
      rw [show ((3 / 2 : ℚ) : ℝ) = 3 / 2 by norm_num, div_le_iff₀ hu₂']
      have h : (2 : ℝ) * (u₃ : ℝ) < 3 * (u₂ : ℝ) := by exact_mod_cast hb_lt
      linarith only [h]
    have stepP2 : ∀ (al ah b_hi : ℚ), (1 : ℚ) ≤ al → (0 : ℚ) < ah → (1 : ℚ) < b_hi →
        (al : ℝ) ≤ a → a ≤ (ah : ℝ) →
        b_hi ^ 4 ≤ al * (b_hi ^ 2 - 1) ^ 2 →
        (1 - 1 / ah) ^ 7 * ((1 + 1 / (al * b_hi)) * (1 - 1 / b_hi)) ^ 6 *
          (b_hi + 1 / al) * (b_hi - 1) ^ 2 * (b_hi - 1 + 1 / al) ^ 11 * ah ^ 9 < 1 → False := by
      intro al ah b_hi hal1 hah0 hb1 hlo hhi hcond hnum
      have hb_le := upper_b_of_not_prod43 hu₁ hu₁₂ hu₂₃ hnotP2 (lt_of_lt_of_le zero_lt_one hal1) hb1 hlo hcond
      exact contra_alternating_small_upper_ratio_box hu₁ hu₁₂ hu₂₃ hS₁₂ hS₁₃ hS₂₃ hS₁₂₃ hprod al ah b_hi
        hal1 hah0 hb1 hlo hhi hb_le hnum
    by_cases c1 : a ≤ ((7 / 4 : ℚ) : ℝ)
    · exact contra_alternating_small_upper_ratio_box hu₁ hu₁₂ hu₂₃ hS₁₂ hS₁₃ hS₂₃ hS₁₂₃ hprod 1 (7/4) (3/2) (by norm_num) (by norm_num) (by norm_num) ha_lo0 c1 hb_32 (by norm_num)
    by_cases c2 : a ≤ ((49 / 20 : ℚ) : ℝ)
    · exact contra_alternating_small_upper_ratio_box hu₁ hu₁₂ hu₂₃ hS₁₂ hS₁₃ hS₂₃ hS₁₂₃ hprod (7/4) (49/20) (3/2) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c1) c2 hb_32 (by norm_num)
    by_cases c3 : a ≤ ((59 / 20 : ℚ) : ℝ)
    · exact contra_alternating_small_upper_ratio_box hu₁ hu₁₂ hu₂₃ hS₁₂ hS₁₃ hS₂₃ hS₁₂₃ hprod (49/20) (59/20) (3/2) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c2) c3 hb_32 (by norm_num)
    by_cases c4 : a ≤ ((16 / 5 : ℚ) : ℝ)
    · exact contra_alternating_small_upper_ratio_box hu₁ hu₁₂ hu₂₃ hS₁₂ hS₁₃ hS₂₃ hS₁₂₃ hprod (59/20) (16/5) (3/2) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c3) c4 hb_32 (by norm_num)
    by_cases c5 : a ≤ ((67 / 20 : ℚ) : ℝ)
    · exact contra_alternating_small_upper_ratio_box hu₁ hu₁₂ hu₂₃ hS₁₂ hS₁₃ hS₂₃ hS₁₂₃ hprod (16/5) (67/20) (3/2) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c4) c5 hb_32 (by norm_num)
    by_cases c6 : a ≤ ((7 / 2 : ℚ) : ℝ)
    · exact stepP2 (67/20) (7/2) (149/100) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c5) c6 (by norm_num) (by norm_num)
    by_cases c7 : a ≤ ((37 / 10 : ℚ) : ℝ)
    · exact stepP2 (7/2) (37/10) (147/100) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c6) c7 (by norm_num) (by norm_num)
    by_cases c8 : a ≤ ((4 : ℚ) : ℝ)
    · exact stepP2 (37/10) 4 (29/20) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c7) c8 (by norm_num) (by norm_num)
    by_cases c9 : a ≤ ((9 / 2 : ℚ) : ℝ)
    · exact stepP2 4 (9/2) (71/50) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c8) c9 (by norm_num) (by norm_num)
    by_cases c10 : a ≤ ((27 / 5 : ℚ) : ℝ)
    · exact stepP2 (9/2) (27/5) (69/50) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c9) c10 (by norm_num) (by norm_num)
    by_cases c11 : a ≤ ((141 / 20 : ℚ) : ℝ)
    · exact stepP2 (27/5) (141/20) (133/100) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c10) c11 (by norm_num) (by norm_num)
    exact stepP2 (141/20) 10 (127/100) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge c11) ha_hi0 (by norm_num) (by norm_num)

/-! ## Core normalized theorem (`0 < a₁`, `|a₁| ≤ |a₂| ≤ |a₃|`, coprime) -/

private lemma avoidsThree_twelve_normalized {a₁ a₂ a₃ : ℤ}
    (hNR : NonRadoThree a₁ a₂ a₃)
    (hgcd : Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) a₃.natAbs = 1)
    (ha₁_pos : 0 < a₁)
    (hle₁₂ : a₁.natAbs ≤ a₂.natAbs)
    (hle₂₃ : a₂.natAbs ≤ a₃.natAbs) :
    AvoidsThree a₁ a₂ a₃ 12 := by
  set u₁ := a₁.natAbs
  set u₂ := a₂.natAbs
  set u₃ := a₃.natAbs
  have hu₁_pos : 0 < u₁ := Int.natAbs_pos.mpr hNR.h₁
  have hu₂_pos : 0 < u₂ := Int.natAbs_pos.mpr hNR.h₂
  have hu₃_pos : 0 < u₃ := Int.natAbs_pos.mpr hNR.h₃
  have ha₁_eq : a₁ = (u₁ : ℤ) := (Int.natAbs_of_nonneg ha₁_pos.le).symm
  rcases lt_or_gt_of_ne hNR.h₂ with ha₂_neg | ha₂_pos
  · -- a₂ < 0
    have ha₂_eq : a₂ = -(u₂ : ℤ) := by
      have := Int.ofNat_natAbs_of_nonpos ha₂_neg.le; omega
    have hu₁₂_lt : u₁ < u₂ := by
      have : a₁ + a₂ ≠ 0 := hNR.h₁₂; omega
    rcases lt_or_gt_of_ne hNR.h₃ with ha₃_neg | ha₃_pos
    · -- One positive, two negative: a₁ > 0, a₂ < 0, a₃ < 0
      have ha₃_eq : a₃ = -(u₃ : ℤ) := by
        have := Int.ofNat_natAbs_of_nonpos ha₃_neg.le; omega
      by_cases h34 : u₁ ^ 2 * u₃ + u₁ * u₂ ^ 2 ≤ u₂ ^ 2 * u₃
      · rw [ha₁_eq, ha₂_eq, ha₃_eq]
        exact avoidsThree_prod34_one_pos_two_neg (Int.natCast_pos.mpr hu₁_pos)
          (Int.natCast_pos.mpr hu₂_pos) (Int.natCast_pos.mpr hu₃_pos)
          (by omega) (by omega) (by exact_mod_cast h34)
      · by_cases h43 : u₁ * u₃ ^ 2 + u₁ ^ 2 * u₂ ≤ u₂ * u₃ ^ 2
        · rw [ha₁_eq, ha₂_eq, ha₃_eq]
          exact avoidsThree_prod43_one_pos_two_neg (Int.natCast_pos.mpr hu₁_pos)
            (Int.natCast_pos.mpr hu₂_pos) (Int.natCast_pos.mpr hu₃_pos)
            (by omega) (by omega) (by exact_mod_cast h43)
        · by_contra hno
          have hprod := (three_inequalities_of_not_avoids_twelve hNR hgcd hno).2.1
          exact contra_one_pos_two_neg_twelve hu₁_pos hu₁₂_lt hle₂₃
            (by rw [show a₁ + a₂ = -((u₂ - u₁ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
            (by rw [show a₁ + a₃ = -((u₃ - u₁ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
            (by rw [show a₂ + a₃ = -((u₂ + u₃ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
            (by rw [show a₁ + a₂ + a₃ = -((u₃ + u₂ - u₁ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
            (by omega) (by omega) hprod
    · -- Alternating signs: a₁ > 0, a₂ < 0, a₃ > 0
      have ha₃_eq : a₃ = (u₃ : ℤ) := (Int.natAbs_of_nonneg ha₃_pos.le).symm
      have hu₂₃_lt : u₂ < u₃ := by
        have : a₂ + a₃ ≠ 0 := hNR.h₂₃; omega
      by_cases hP1 : (u₁ : ℤ) ^ 2 * (u₃ : ℤ) ^ 3 ≤ (u₂ : ℤ) ^ 2 * ((u₃ : ℤ) - (u₂ : ℤ)) ^ 3
      · rw [ha₁_eq, ha₂_eq, ha₃_eq]
        exact avoidsThree_prod34_alternating (Int.natCast_pos.mpr hu₁_pos)
          (Int.natCast_pos.mpr hu₂_pos) (Int.natCast_pos.mpr hu₃_pos)
          (by omega) (by omega) hP1
      · by_cases hP2 : (u₁ : ℤ) * (u₃ : ℤ) ^ 4 ≤ (u₂ : ℤ) * ((u₃ : ℤ) ^ 2 - (u₂ : ℤ) ^ 2) ^ 2
        · rw [ha₁_eq, ha₂_eq, ha₃_eq]
          exact avoidsThree_prod43_alternating (Int.natCast_pos.mpr hu₁_pos)
            (Int.natCast_pos.mpr hu₂_pos) (Int.natCast_pos.mpr hu₃_pos)
            (by omega) (by omega) hP2
        · push Not at hP1 hP2
          by_cases hA_arch : 31 * (u₁ : ℤ) ≤ 20 * (u₂ : ℤ)
          · by_cases hB_arch : 3 * (u₂ : ℤ) ≤ 2 * (u₃ : ℤ)
            · rw [ha₁_eq, ha₂_eq, ha₃_eq]
              exact avoidsThree_arch12_alternating_box (Int.natCast_pos.mpr hu₁_pos)
                (Int.natCast_pos.mpr hu₂_pos) (Int.natCast_pos.mpr hu₃_pos) hA_arch hB_arch
            · by_contra hno
              have hprod := (three_inequalities_of_not_avoids_twelve hNR hgcd hno).2.2
              exact contra_alternating_small_upper_ratio_twelve hu₁_pos hu₁₂_lt hu₂₃_lt (by omega)
                (by rw [show a₁ + a₂ = -((u₂ - u₁ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
                (by rw [show a₁ + a₃ = ((u₃ + u₁ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
                (by rw [show a₂ + a₃ = ((u₃ - u₂ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
                (by rw [show a₁ + a₂ + a₃ = ((u₃ + u₁ - u₂ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
                hP1 hP2 hprod
          · by_contra hno
            have hprod := (three_inequalities_of_not_avoids_twelve hNR hgcd hno).2.1
            exact contra_alternating_small_lower_ratio_twelve hu₁_pos hu₁₂_lt hu₂₃_lt (by omega)
              (by rw [show a₁ + a₂ = -((u₂ - u₁ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
              (by rw [show a₁ + a₃ = ((u₃ + u₁ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
              (by rw [show a₂ + a₃ = ((u₃ - u₂ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
              (by rw [show a₁ + a₂ + a₃ = ((u₃ + u₁ - u₂ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
              hP2 hprod
  · -- a₂ > 0
    have ha₂_eq : a₂ = (u₂ : ℤ) := (Int.natAbs_of_nonneg ha₂_pos.le).symm
    rcases lt_or_gt_of_ne hNR.h₃ with ha₃_neg | ha₃_pos
    · -- Two positive, one negative: a₁ > 0, a₂ > 0, a₃ < 0
      have ha₃_eq : a₃ = -(u₃ : ℤ) := by
        have := Int.ofNat_natAbs_of_nonpos ha₃_neg.le; omega
      have hu₂₃_lt : u₂ < u₃ := by
        have : a₂ + a₃ ≠ 0 := hNR.h₂₃; omega
      have hne_sum : u₃ ≠ u₁ + u₂ := by
        have : a₁ + a₂ + a₃ ≠ 0 := hNR.h₁₂₃; omega
      rcases lt_or_gt_of_ne hne_sum with hsub | hsup
      · -- Two positive, subadditive negative
        by_contra hno
        have hprod := (three_inequalities_of_not_avoids_twelve hNR hgcd hno).1
        exact contra_two_pos_subadditive_neg_twelve hu₁_pos hle₁₂ hu₂₃_lt hsub
          (by rw [show a₁ + a₂ = ((u₁ + u₂ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
          (by rw [show a₁ + a₃ = -((u₃ - u₁ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
          (by rw [show a₂ + a₃ = -((u₃ - u₂ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
          (by rw [show a₁ + a₂ + a₃ = ((u₁ + u₂ - u₃ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
          hprod
      · -- Two positive, superadditive negative
        by_cases hD_arch : 5 * ((u₁ : ℤ) + (u₂ : ℤ)) ≤ 4 * (u₃ : ℤ)
        · rw [ha₁_eq, ha₂_eq, ha₃_eq]
          exact avoidsThree_arch12_two_pos_large_neg (Int.natCast_pos.mpr hu₁_pos)
            (Int.natCast_pos.mpr hu₂_pos) (Int.natCast_pos.mpr hu₃_pos) (by omega) hD_arch
        · by_cases hP : 1 ≤ ((u₃ : ℝ) / (u₁ : ℝ)) ^ 2 *
              (1 - (Real.sqrt ((u₃ : ℝ) / (u₂ : ℝ)))⁻¹) ^ 3
          · rw [ha₁_eq, ha₂_eq, ha₃_eq]
            exact avoidsThree_prod34_two_pos_one_neg (Int.natCast_pos.mpr hu₁_pos)
              (Int.natCast_pos.mpr hu₂_pos) (Int.natCast_pos.mpr hu₃_pos)
              (by omega) (by omega) hP
          · push Not at hP
            by_contra hno
            have hprod := (three_inequalities_of_not_avoids_twelve hNR hgcd hno).2.2
            exact contra_two_pos_superadditive_neg_twelve hu₁_pos hle₁₂ hsup (by omega)
              (by rw [show a₁ + a₂ = ((u₁ + u₂ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
              (by rw [show a₁ + a₃ = -((u₃ - u₁ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
              (by rw [show a₂ + a₃ = -((u₃ - u₂ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
              (by rw [show a₁ + a₂ + a₃ = -((u₃ - (u₁ + u₂) : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
              hP hprod
    · -- All three positive
      exact avoidsThree_mono (by omega) (avoidsThree_of_pos ha₁_pos ha₂_pos ha₃_pos)

/-! ## Lifting normalization to arbitrary non-Rado `a : Fin 3 → ℤ` -/

private lemma avoidsThree_twelve_of_sorted {a₁ a₂ a₃ : ℤ}
    (hNR : NonRadoThree a₁ a₂ a₃)
    (hgcd : Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) a₃.natAbs = 1)
    (hle₁₂ : a₁.natAbs ≤ a₂.natAbs) (hle₂₃ : a₂.natAbs ≤ a₃.natAbs) :
    AvoidsThree a₁ a₂ a₃ 12 := by
  rcases lt_or_gt_of_ne hNR.h₁ with hneg | hpos
  · apply avoidsThree_neg
    exact avoidsThree_twelve_normalized (nonRadoThree_neg hNR)
      (by simpa [Int.natAbs_neg] using hgcd) (by omega)
      (by simpa [Int.natAbs_neg] using hle₁₂) (by simpa [Int.natAbs_neg] using hle₂₃)
  · exact avoidsThree_twelve_normalized hNR hgcd hpos hle₁₂ hle₂₃

private lemma avoidsThree_twelve_of_coprime {a₁ a₂ a₃ : ℤ}
    (hNR : NonRadoThree a₁ a₂ a₃)
    (hgcd : Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) a₃.natAbs = 1) :
    AvoidsThree a₁ a₂ a₃ 12 := by
  have of_max_last : ∀ {x y z : ℤ}, NonRadoThree x y z →
      Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
      x.natAbs ≤ z.natAbs → y.natAbs ≤ z.natAbs → AvoidsThree x y z 12 := by
    intro x y z hNR' hgcd' hxz hyz
    rcases le_total x.natAbs y.natAbs with hxy | hyx
    · exact avoidsThree_twelve_of_sorted hNR' hgcd' hxy hyz
    · exact avoidsThree_swap₁₂ (avoidsThree_twelve_of_sorted (nonRadoThree_swap₁₂ hNR')
        (by rw [gcd_swap₁₂]; exact hgcd') hyx hxz)
  have of_first_le_second : ∀ {x y z : ℤ}, NonRadoThree x y z →
      Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
      x.natAbs ≤ y.natAbs → AvoidsThree x y z 12 := by
    intro x y z hNR' hgcd' hxy
    rcases le_total y.natAbs z.natAbs with hyz | hzy
    · exact of_max_last hNR' hgcd' (le_trans hxy hyz) hyz
    · exact avoidsThree_swap₂₃ (of_max_last (nonRadoThree_swap₂₃ hNR')
        (by rw [gcd_swap₂₃]; exact hgcd') hxy hzy)
  rcases le_total a₁.natAbs a₂.natAbs with h12 | h21
  · exact of_first_le_second hNR hgcd h12
  · exact avoidsThree_swap₁₂ (of_first_le_second (nonRadoThree_swap₁₂ hNR)
      (by rw [gcd_swap₁₂]; exact hgcd) h21)

/-- **Main Theorem**: Every non-Rado homogeneous 3-variable linear equation
`a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` admits a 12-colouring of `ℕ` without monochromatic positive
solutions. -/
theorem avoidsColoring_twelve (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    AvoidsColoring a 12 := by
  apply avoidsColoring_of_avoidsThree
  have hNR := nonRadoThree_of_not_radoCondition ha
  obtain ⟨hg_pos, he1, he2, he3, hgcd⟩ := natAbs_ediv_gcd_coprime hNR.h₁
  set g := Nat.gcd (Nat.gcd (a 0).natAbs (a 1).natAbs) (a 2).natAbs
  have hg_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hg_pos)
  have hNR' : NonRadoThree (a 0 / (g : ℤ)) (a 1 / (g : ℤ)) (a 2 / (g : ℤ)) := by
    apply nonRadoThree_of_scale (g := (g : ℤ))
    rwa [← he1, ← he2, ← he3]
  have hcol := avoidsThree_twelve_of_coprime hNR' hgcd
  rw [he1, he2, he3]
  exact avoidsThree_scale hg_ne hcol

/-- **12-Colour Rado Boundedness Theorem**: For every `a : Fin 3 → ℤ` failing Rado's condition,
`minColours a ≤ 12` (halving the 2006 Fox–Kleitman bound of `24`). -/
theorem minColours_le_twelve (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ 12 :=
  minColours_le_of_avoids (avoidsColoring_twelve a ha)

/-- Immediate corollary settling `RadoThreeVariableBoundFifteen` (`minColours a ≤ 15`). -/
theorem minColours_le_fifteen (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ 15 :=
  le_trans (minColours_le_twelve a ha) (by omega)

/-- 16-colour witnessing corollary (preserved for compatibility). -/
theorem avoidsColoring_sixteen (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    AvoidsColoring a 16 := by
  apply avoidsColoring_of_avoidsThree
  have h12 := avoidsColoring_twelve a ha
  have h3 : AvoidsThree (a 0) (a 1) (a 2) 12 := by
    have heq : a = ![a 0, a 1, a 2] := by ext i; fin_cases i <;> rfl
    rw [heq] at h12
    exact (avoidsColoring_iff_avoidsThree (a 0) (a 1) (a 2) 12).mp h12
  exact avoidsThree_mono (by omega) h3

/-- 16-colour bound corollary (preserved for compatibility). -/
theorem minColours_le_sixteen (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ 16 :=
  le_trans (minColours_le_twelve a ha) (by omega)

/-- **Fox–Kleitman 24-Colour Bound** (matching the statement of
`Green21.green_21.variants.fox_kleitman`): immediate corollary of `minColours_le_twelve`. -/
theorem minColours_le_twentyFour (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ 24 :=
  le_trans (minColours_le_twelve a ha) (by omega)

end TruthMines.RadoBoundedness
