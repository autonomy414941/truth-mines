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
# Main Bound: Every Non-Rado Three-Variable Linear Equation Is 16-Colourable

This module combines the 3-fold circular p-adic colouring lemmas (`PadicColoring`) with the
multi-scale logarithmic colouring lemmas (`ArchimedeanColoring`) to prove:

```
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 16.
```

This sharpens the 2006 bound `minColours a ≤ 24` of Fox and Kleitman (*On Rado's boundedness
conjecture*, J. Combin. Theory Ser. A 113 (2006), 84–100) by 8 colours, improving the upper bound
for Ben Green's Open Problem 21 (`Green21.green_21.variants.fox_kleitman_sharp`) from `24` to `16`
(alongside the literature lower bound `4` from Guy's bound on `x + 2y - 5z = 0`, cited in
Fox–Kleitman 2006, p. 2, which is not formalized here).
-/

set_option autoImplicit false

namespace TruthMines.RadoBoundedness

/-! ## Normalization helpers: coprimality, sorting, and sign choice -/

private lemma natAbs_ediv_gcd_coprime {a₁ a₂ a₃ : ℤ} (h₁ : a₁ ≠ 0) :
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

/-! ## Pure `ℕ` contradictions for the five narrow-ratio regimes -/

private lemma contra_one_pos_two_neg_small_ratio {u₁ u₂ u₃ S₁₂ S₁₃ S₂₃ S₁₂₃ : ℕ}
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ < u₂) (hu₂₃ : u₂ ≤ u₃) (h10 : 10 * u₂ < 11 * u₁)
    (hS₁₂ : S₁₂ = u₂ - u₁) (hS₁₃ : S₁₃ = u₃ - u₁)
    (hS₂₃ : S₂₃ = u₂ + u₃) (hS₁₂₃ : S₁₂₃ = u₃ + u₂ - u₁)
    (hprod : u₁ ^ 10 * u₂ ^ 10 * u₃ ^ 20 ≤ S₁₂ ^ 20 * S₁₃ ^ 7 * S₂₃ ^ 7 * S₁₂₃ ^ 6) :
    False := by
  have h11S₁₂ : 11 * S₁₂ ≤ u₂ := by omega
  have hS₁₃_le : S₁₃ ≤ u₃ := by omega
  have hS₂₃_le : S₂₃ ≤ 2 * u₃ := by omega
  have h10S₁₂₃ : 10 * S₁₂₃ ≤ 11 * u₃ := by omega
  have hu₂ : 0 < u₂ := by omega
  have hu₃ : 0 < u₃ := by omega
  have hpos_prod : 0 < u₁ ^ 10 * u₂ ^ 10 * u₃ ^ 20 := by positivity
  have hbound : 11 ^ 20 * 10 ^ 16 * (u₁ ^ 10 * u₂ ^ 10 * u₃ ^ 20) ≤
      2 ^ 7 * 11 ^ 16 * (u₁ ^ 10 * u₂ ^ 10 * u₃ ^ 20) := by
    calc 11 ^ 20 * 10 ^ 16 * (u₁ ^ 10 * u₂ ^ 10 * u₃ ^ 20)
        ≤ 11 ^ 20 * 10 ^ 16 * (S₁₂ ^ 20 * S₁₃ ^ 7 * S₂₃ ^ 7 * S₁₂₃ ^ 6) :=
          Nat.mul_le_mul_left _ hprod
      _ = 10 ^ 10 * (11 * S₁₂) ^ 20 * S₁₃ ^ 7 * S₂₃ ^ 7 * (10 * S₁₂₃) ^ 6 := by ring
      _ ≤ 10 ^ 10 * u₂ ^ 20 * u₃ ^ 7 * (2 * u₃) ^ 7 * (11 * u₃) ^ 6 := by gcongr
      _ = 2 ^ 7 * 11 ^ 6 * (10 * u₂) ^ 10 * u₂ ^ 10 * u₃ ^ 20 := by ring
      _ ≤ 2 ^ 7 * 11 ^ 6 * (11 * u₁) ^ 10 * u₂ ^ 10 * u₃ ^ 20 := by gcongr
      _ = 2 ^ 7 * 11 ^ 16 * (u₁ ^ 10 * u₂ ^ 10 * u₃ ^ 20) := by ring
  have hcoeff : 2 ^ 7 * 11 ^ 16 < 11 ^ 20 * 10 ^ 16 := by norm_num
  have hlt : 2 ^ 7 * 11 ^ 16 * (u₁ ^ 10 * u₂ ^ 10 * u₃ ^ 20) <
      11 ^ 20 * 10 ^ 16 * (u₁ ^ 10 * u₂ ^ 10 * u₃ ^ 20) :=
    Nat.mul_lt_mul_of_pos_right hcoeff hpos_prod
  omega

private lemma contra_alternating_small_upper_ratio {u₁ u₂ u₃ S₁₂ S₁₃ S₂₃ S₁₂₃ : ℕ}
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ < u₂) (hu₂₃ : u₂ < u₃) (h5 : 5 * u₃ ≤ 7 * u₂)
    (hS₁₂ : S₁₂ = u₂ - u₁) (hS₁₃ : S₁₃ = u₃ + u₁)
    (hS₂₃ : S₂₃ = u₃ - u₂) (hS₁₂₃ : S₁₂₃ = u₃ + u₁ - u₂)
    (hprod : u₂ ^ 13 * u₃ ^ 13 ≤ S₁₂ ^ 3 * S₁₃ ^ 3 * S₂₃ ^ 6 * S₁₂₃ ^ 14) :
    False := by
  have hS₁₂_le : S₁₂ ≤ u₂ := by omega
  have hS₁₃_le : S₁₃ ≤ 2 * u₃ := by omega
  have h7S₂₃ : 7 * S₂₃ ≤ 2 * u₃ := by omega
  have hS₁₂₃_le : S₁₂₃ ≤ u₃ := by omega
  have hu₂ : 0 < u₂ := by omega
  have hu₃ : 0 < u₃ := by omega
  have hpos_prod : 0 < u₂ ^ 13 * u₃ ^ 13 := by positivity
  have hbound : 7 ^ 6 * 5 ^ 10 * (u₂ ^ 13 * u₃ ^ 13) ≤
      2 ^ 9 * 7 ^ 10 * (u₂ ^ 13 * u₃ ^ 13) := by
    calc 7 ^ 6 * 5 ^ 10 * (u₂ ^ 13 * u₃ ^ 13)
        ≤ 7 ^ 6 * 5 ^ 10 * (S₁₂ ^ 3 * S₁₃ ^ 3 * S₂₃ ^ 6 * S₁₂₃ ^ 14) :=
          Nat.mul_le_mul_left _ hprod
      _ = 5 ^ 10 * S₁₂ ^ 3 * S₁₃ ^ 3 * (7 * S₂₃) ^ 6 * S₁₂₃ ^ 14 := by ring
      _ ≤ 5 ^ 10 * u₂ ^ 3 * (2 * u₃) ^ 3 * (2 * u₃) ^ 6 * u₃ ^ 14 := by gcongr
      _ = 2 ^ 9 * (5 * u₃) ^ 10 * u₂ ^ 3 * u₃ ^ 13 := by ring
      _ ≤ 2 ^ 9 * (7 * u₂) ^ 10 * u₂ ^ 3 * u₃ ^ 13 := by gcongr
      _ = 2 ^ 9 * 7 ^ 10 * (u₂ ^ 13 * u₃ ^ 13) := by ring
  have hcoeff : 2 ^ 9 * 7 ^ 10 < 7 ^ 6 * 5 ^ 10 := by norm_num
  have hlt : 2 ^ 9 * 7 ^ 10 * (u₂ ^ 13 * u₃ ^ 13) <
      7 ^ 6 * 5 ^ 10 * (u₂ ^ 13 * u₃ ^ 13) :=
    Nat.mul_lt_mul_of_pos_right hcoeff hpos_prod
  omega

private lemma contra_alternating_small_lower_ratio {u₁ u₂ u₃ S₁₂ S₁₃ S₂₃ S₁₂₃ : ℕ}
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ < u₂) (hu₂₃ : u₂ < u₃) (h4 : 4 * u₂ ≤ 7 * u₁)
    (hS₁₂ : S₁₂ = u₂ - u₁) (hS₁₃ : S₁₃ = u₃ + u₁)
    (hS₂₃ : S₂₃ = u₃ - u₂) (hS₁₂₃ : S₁₂₃ = u₃ + u₁ - u₂)
    (hprod : u₁ ^ 10 * u₂ ^ 10 * u₃ ^ 20 ≤ S₁₂ ^ 20 * S₁₃ ^ 7 * S₂₃ ^ 7 * S₁₂₃ ^ 6) :
    False := by
  have h7S₁₂ : 7 * S₁₂ ≤ 3 * u₂ := by omega
  have hS₁₃S₂₃ : S₁₃ * S₂₃ ≤ u₃ ^ 2 := by
    zify [hS₁₃, hS₂₃, show u₂ ≤ u₃ by omega]
    nlinarith
  have hS₁₂₃_le : S₁₂₃ ≤ u₃ := by omega
  have hu₂ : 0 < u₂ := by omega
  have hu₃ : 0 < u₃ := by omega
  have hpos_prod : 0 < u₁ ^ 10 * u₂ ^ 10 * u₃ ^ 20 := by positivity
  have hbound : 7 ^ 20 * 4 ^ 10 * (u₁ ^ 10 * u₂ ^ 10 * u₃ ^ 20) ≤
      3 ^ 20 * 7 ^ 10 * (u₁ ^ 10 * u₂ ^ 10 * u₃ ^ 20) := by
    calc 7 ^ 20 * 4 ^ 10 * (u₁ ^ 10 * u₂ ^ 10 * u₃ ^ 20)
        ≤ 7 ^ 20 * 4 ^ 10 * (S₁₂ ^ 20 * S₁₃ ^ 7 * S₂₃ ^ 7 * S₁₂₃ ^ 6) :=
          Nat.mul_le_mul_left _ hprod
      _ = 4 ^ 10 * (7 * S₁₂) ^ 20 * (S₁₃ * S₂₃) ^ 7 * S₁₂₃ ^ 6 := by ring
      _ ≤ 4 ^ 10 * (3 * u₂) ^ 20 * (u₃ ^ 2) ^ 7 * u₃ ^ 6 := by gcongr
      _ = 3 ^ 20 * (4 * u₂) ^ 10 * u₂ ^ 10 * u₃ ^ 20 := by ring
      _ ≤ 3 ^ 20 * (7 * u₁) ^ 10 * u₂ ^ 10 * u₃ ^ 20 := by gcongr
      _ = 3 ^ 20 * 7 ^ 10 * (u₁ ^ 10 * u₂ ^ 10 * u₃ ^ 20) := by ring
  have hcoeff : 3 ^ 20 * 7 ^ 10 < 7 ^ 20 * 4 ^ 10 := by norm_num
  have hlt : 3 ^ 20 * 7 ^ 10 * (u₁ ^ 10 * u₂ ^ 10 * u₃ ^ 20) <
      7 ^ 20 * 4 ^ 10 * (u₁ ^ 10 * u₂ ^ 10 * u₃ ^ 20) :=
    Nat.mul_lt_mul_of_pos_right hcoeff hpos_prod
  omega

private lemma contra_two_pos_subadditive_neg {u₁ u₂ u₃ S₁₂ S₁₃ S₂₃ S₁₂₃ : ℕ}
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂₃ : u₂ < u₃) (hsub : u₃ < u₁ + u₂)
    (hS₁₂ : S₁₂ = u₁ + u₂) (hS₁₃ : S₁₃ = u₃ - u₁)
    (hS₂₃ : S₂₃ = u₃ - u₂) (hS₁₂₃ : S₁₂₃ = u₁ + u₂ - u₃)
    (hprod : u₁ ^ 2 * u₂ ^ 2 * u₃ ≤ S₁₂ * S₁₃ * S₂₃ * S₁₂₃ ^ 2) :
    False := by
  have hS₁₂_le : S₁₂ ≤ 2 * u₂ := by omega
  have hamgm1 : 4 * S₂₃ * S₁₂₃ ≤ u₁ ^ 2 := by
    have hsum : S₂₃ + S₁₂₃ = u₁ := by omega
    zify at hsum ⊢; nlinarith [sq_nonneg ((S₂₃ : ℤ) - (S₁₂₃ : ℤ))]
  have hamgm2 : 4 * S₁₃ * S₁₂₃ ≤ u₂ ^ 2 := by
    have hsum : S₁₃ + S₁₂₃ = u₂ := by omega
    zify at hsum ⊢; nlinarith [sq_nonneg ((S₁₃ : ℤ) - (S₁₂₃ : ℤ))]
  have hu₂ : 0 < u₂ := by omega
  have hu₃ : 0 < u₃ := by omega
  have hpos_prod : 0 < u₁ ^ 2 * u₂ ^ 2 * u₃ := by positivity
  have hbound : 16 * (u₁ ^ 2 * u₂ ^ 2 * u₃) ≤ 2 * (u₁ ^ 2 * u₂ ^ 2 * u₃) := by
    calc 16 * (u₁ ^ 2 * u₂ ^ 2 * u₃)
        ≤ 16 * (S₁₂ * S₁₃ * S₂₃ * S₁₂₃ ^ 2) := Nat.mul_le_mul_left _ hprod
      _ = S₁₂ * (4 * S₂₃ * S₁₂₃) * (4 * S₁₃ * S₁₂₃) := by ring
      _ ≤ (2 * u₂) * u₁ ^ 2 * u₂ ^ 2 := by gcongr
      _ = 2 * (u₁ ^ 2 * u₂ ^ 2 * u₂) := by ring
      _ ≤ 2 * (u₁ ^ 2 * u₂ ^ 2 * u₃) := by gcongr
  omega

private lemma contra_two_pos_superadditive_neg_small_ratio {u₁ u₂ u₃ S₁₂ S₁₃ S₂₃ S₁₂₃ : ℕ}
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ ≤ u₂) (hsup : u₁ + u₂ < u₃) (h5 : 5 * u₃ < 7 * (u₁ + u₂))
    (hS₁₂ : S₁₂ = u₁ + u₂) (hS₁₃ : S₁₃ = u₃ - u₁)
    (hS₂₃ : S₂₃ = u₃ - u₂) (hS₁₂₃ : S₁₂₃ = u₃ - (u₁ + u₂))
    (hprod : u₂ ^ 13 * u₃ ^ 13 ≤ S₁₂ ^ 3 * S₁₃ ^ 3 * S₂₃ ^ 6 * S₁₂₃ ^ 14) :
    False := by
  have h5u₃ : 5 * u₃ ≤ 14 * u₂ := by omega
  have hS₁₂_le : S₁₂ ≤ 2 * u₂ := by omega
  have hS₁₃_le : S₁₃ ≤ u₃ := by omega
  have hS₂₃_le : S₂₃ ≤ u₃ := by omega
  have h7S₁₂₃ : 7 * S₁₂₃ ≤ 2 * u₃ := by omega
  have hu₂ : 0 < u₂ := by omega
  have hu₃ : 0 < u₃ := by omega
  have hpos_prod : 0 < u₂ ^ 13 * u₃ ^ 13 := by positivity
  have hbound : 7 ^ 14 * 5 ^ 10 * (u₂ ^ 13 * u₃ ^ 13) ≤
      2 ^ 17 * 14 ^ 10 * (u₂ ^ 13 * u₃ ^ 13) := by
    calc 7 ^ 14 * 5 ^ 10 * (u₂ ^ 13 * u₃ ^ 13)
        ≤ 7 ^ 14 * 5 ^ 10 * (S₁₂ ^ 3 * S₁₃ ^ 3 * S₂₃ ^ 6 * S₁₂₃ ^ 14) :=
          Nat.mul_le_mul_left _ hprod
      _ = 5 ^ 10 * S₁₂ ^ 3 * S₁₃ ^ 3 * S₂₃ ^ 6 * (7 * S₁₂₃) ^ 14 := by ring
      _ ≤ 5 ^ 10 * (2 * u₂) ^ 3 * u₃ ^ 3 * u₃ ^ 6 * (2 * u₃) ^ 14 := by gcongr
      _ = 2 ^ 17 * (5 * u₃) ^ 10 * u₂ ^ 3 * u₃ ^ 13 := by ring
      _ ≤ 2 ^ 17 * (14 * u₂) ^ 10 * u₂ ^ 3 * u₃ ^ 13 := by gcongr
      _ = 2 ^ 17 * 14 ^ 10 * (u₂ ^ 13 * u₃ ^ 13) := by ring
  have hcoeff : 2 ^ 17 * 14 ^ 10 < 7 ^ 14 * 5 ^ 10 := by norm_num
  have hlt : 2 ^ 17 * 14 ^ 10 * (u₂ ^ 13 * u₃ ^ 13) <
      7 ^ 14 * 5 ^ 10 * (u₂ ^ 13 * u₃ ^ 13) :=
    Nat.mul_lt_mul_of_pos_right hcoeff hpos_prod
  omega

/-! ## Core normalized theorem (`0 < a₁`, `|a₁| ≤ |a₂| ≤ |a₃|`, coprime) -/

private lemma avoidsThree_sixteen_normalized {a₁ a₂ a₃ : ℤ}
    (hNR : NonRadoThree a₁ a₂ a₃)
    (hgcd : Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) a₃.natAbs = 1)
    (ha₁_pos : 0 < a₁)
    (hle₁₂ : a₁.natAbs ≤ a₂.natAbs)
    (hle₂₃ : a₂.natAbs ≤ a₃.natAbs) :
    AvoidsThree a₁ a₂ a₃ 16 := by
  set u₁ := a₁.natAbs
  set u₂ := a₂.natAbs
  set u₃ := a₃.natAbs
  have hu₁_pos : 0 < u₁ := Int.natAbs_pos.mpr hNR.h₁
  have hu₂_pos : 0 < u₂ := Int.natAbs_pos.mpr hNR.h₂
  have hu₃_pos : 0 < u₃ := Int.natAbs_pos.mpr hNR.h₃
  have ha₁_eq : a₁ = (u₁ : ℤ) := (Int.natAbs_of_nonneg ha₁_pos.le).symm
  -- Split on the signs of a₂ and a₃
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
      by_cases harch : 11 * (u₁ : ℤ) ≤ 10 * (u₂ : ℤ)
      · rw [ha₁_eq, ha₂_eq, ha₃_eq]
        exact avoidsThree_arch_one_pos_two_neg (Int.natCast_pos.mpr hu₁_pos)
          (Int.natCast_pos.mpr hu₂_pos) (Int.natCast_pos.mpr hu₃_pos) harch (by omega)
      · by_contra hno
        have hprod := (three_inequalities_of_not_avoids_sixteen hNR hgcd hno).1
        exact contra_one_pos_two_neg_small_ratio hu₁_pos hu₁₂_lt hle₂₃ (by omega)
          (by rw [show a₁ + a₂ = -((u₂ - u₁ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
          (by rw [show a₁ + a₃ = -((u₃ - u₁ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
          (by rw [show a₂ + a₃ = -((u₂ + u₃ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
          (by rw [show a₁ + a₂ + a₃ = -((u₃ + u₂ - u₁ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
          hprod
    · -- Alternating signs: a₁ > 0, a₂ < 0, a₃ > 0
      have ha₃_eq : a₃ = (u₃ : ℤ) := (Int.natAbs_of_nonneg ha₃_pos.le).symm
      have hu₂₃_lt : u₂ < u₃ := by
        have : a₂ + a₃ ≠ 0 := hNR.h₂₃; omega
      by_cases hA_arch : 7 * (u₁ : ℤ) ≤ 4 * (u₂ : ℤ)
      · by_cases hB_arch : 7 * (u₂ : ℤ) ≤ 5 * (u₃ : ℤ)
        · rw [ha₁_eq, ha₂_eq, ha₃_eq]
          exact avoidsThree_arch_alternating_signs (Int.natCast_pos.mpr hu₁_pos)
            (Int.natCast_pos.mpr hu₂_pos) (Int.natCast_pos.mpr hu₃_pos) hA_arch hB_arch
        · by_contra hno
          have hprod := (three_inequalities_of_not_avoids_sixteen hNR hgcd hno).2.2
          exact contra_alternating_small_upper_ratio hu₁_pos hu₁₂_lt hu₂₃_lt (by omega)
            (by rw [show a₁ + a₂ = -((u₂ - u₁ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
            (by rw [show a₁ + a₃ = ((u₃ + u₁ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
            (by rw [show a₂ + a₃ = ((u₃ - u₂ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
            (by rw [show a₁ + a₂ + a₃ = ((u₃ + u₁ - u₂ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
            hprod
      · by_contra hno
        have hprod := (three_inequalities_of_not_avoids_sixteen hNR hgcd hno).1
        exact contra_alternating_small_lower_ratio hu₁_pos hu₁₂_lt hu₂₃_lt (by omega)
          (by rw [show a₁ + a₂ = -((u₂ - u₁ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
          (by rw [show a₁ + a₃ = ((u₃ + u₁ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
          (by rw [show a₂ + a₃ = ((u₃ - u₂ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
          (by rw [show a₁ + a₂ + a₃ = ((u₃ + u₁ - u₂ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
          hprod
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
      · by_contra hno
        have hprod := (three_inequalities_of_not_avoids_sixteen hNR hgcd hno).2.1
        exact contra_two_pos_subadditive_neg hu₁_pos hle₁₂ hu₂₃_lt hsub
          (by rw [show a₁ + a₂ = ((u₁ + u₂ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
          (by rw [show a₁ + a₃ = -((u₃ - u₁ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
          (by rw [show a₂ + a₃ = -((u₃ - u₂ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
          (by rw [show a₁ + a₂ + a₃ = ((u₁ + u₂ - u₃ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
          hprod
      · by_cases hD_arch : 7 * ((u₁ : ℤ) + (u₂ : ℤ)) ≤ 5 * (u₃ : ℤ)
        · rw [ha₁_eq, ha₂_eq, ha₃_eq]
          exact avoidsThree_arch_two_pos_large_neg (Int.natCast_pos.mpr hu₁_pos)
            (Int.natCast_pos.mpr hu₂_pos) (Int.natCast_pos.mpr hu₃_pos) (by omega) hD_arch
        · by_contra hno
          have hprod := (three_inequalities_of_not_avoids_sixteen hNR hgcd hno).2.2
          exact contra_two_pos_superadditive_neg_small_ratio hu₁_pos hle₁₂ hsup (by omega)
            (by rw [show a₁ + a₂ = ((u₁ + u₂ : ℕ) : ℤ) by omega, Int.natAbs_natCast])
            (by rw [show a₁ + a₃ = -((u₃ - u₁ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
            (by rw [show a₂ + a₃ = -((u₃ - u₂ : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
            (by rw [show a₁ + a₂ + a₃ = -((u₃ - (u₁ + u₂) : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast])
            hprod
    · -- All three positive
      exact avoidsThree_mono (by omega) (avoidsThree_of_pos ha₁_pos ha₂_pos ha₃_pos)

/-! ## Lifting normalization to arbitrary non-Rado `a : Fin 3 → ℤ` -/

private lemma avoidsThree_sixteen_of_sorted {a₁ a₂ a₃ : ℤ}
    (hNR : NonRadoThree a₁ a₂ a₃)
    (hgcd : Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) a₃.natAbs = 1)
    (hle₁₂ : a₁.natAbs ≤ a₂.natAbs) (hle₂₃ : a₂.natAbs ≤ a₃.natAbs) :
    AvoidsThree a₁ a₂ a₃ 16 := by
  rcases lt_or_gt_of_ne hNR.h₁ with hneg | hpos
  · apply avoidsThree_neg
    exact avoidsThree_sixteen_normalized (nonRadoThree_neg hNR)
      (by simpa [Int.natAbs_neg] using hgcd) (by omega)
      (by simpa [Int.natAbs_neg] using hle₁₂) (by simpa [Int.natAbs_neg] using hle₂₃)
  · exact avoidsThree_sixteen_normalized hNR hgcd hpos hle₁₂ hle₂₃

private lemma avoidsThree_sixteen_of_coprime {a₁ a₂ a₃ : ℤ}
    (hNR : NonRadoThree a₁ a₂ a₃)
    (hgcd : Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) a₃.natAbs = 1) :
    AvoidsThree a₁ a₂ a₃ 16 := by
  -- Sorting network on (a₁.natAbs, a₂.natAbs, a₃.natAbs)
  have of_max_last : ∀ {x y z : ℤ}, NonRadoThree x y z →
      Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
      x.natAbs ≤ z.natAbs → y.natAbs ≤ z.natAbs → AvoidsThree x y z 16 := by
    intro x y z hNR' hgcd' hxz hyz
    rcases le_total x.natAbs y.natAbs with hxy | hyx
    · exact avoidsThree_sixteen_of_sorted hNR' hgcd' hxy hyz
    · exact avoidsThree_swap₁₂ (avoidsThree_sixteen_of_sorted (nonRadoThree_swap₁₂ hNR')
        (by rw [gcd_swap₁₂]; exact hgcd') hyx hxz)
  have of_first_le_second : ∀ {x y z : ℤ}, NonRadoThree x y z →
      Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
      x.natAbs ≤ y.natAbs → AvoidsThree x y z 16 := by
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
`a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` admits a 16-colouring of `ℕ` without monochromatic positive
solutions. -/
theorem avoidsColoring_sixteen (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    AvoidsColoring a 16 := by
  apply avoidsColoring_of_avoidsThree
  have hNR := nonRadoThree_of_not_radoCondition ha
  obtain ⟨hg_pos, he1, he2, he3, hgcd⟩ := natAbs_ediv_gcd_coprime hNR.h₁
  set g := Nat.gcd (Nat.gcd (a 0).natAbs (a 1).natAbs) (a 2).natAbs
  have hg_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hg_pos)
  have hNR' : NonRadoThree (a 0 / (g : ℤ)) (a 1 / (g : ℤ)) (a 2 / (g : ℤ)) := by
    apply nonRadoThree_of_scale (g := (g : ℤ))
    rwa [← he1, ← he2, ← he3]
  have hcol := avoidsThree_sixteen_of_coprime hNR' hgcd
  rw [he1, he2, he3]
  exact avoidsThree_scale hg_ne hcol

/-- **Improved Fox–Kleitman Bound**: For every `a : Fin 3 → ℤ` failing Rado's condition,
`minColours a ≤ 16` (improving the 2006 Fox–Kleitman bound of `24`). -/
theorem minColours_le_sixteen (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ 16 :=
  minColours_le_of_avoids (avoidsColoring_sixteen a ha)

/-- **Fox–Kleitman 24-Colour Bound** (matching the statement of
`Green21.green_21.variants.fox_kleitman`): immediate corollary of `minColours_le_sixteen`. -/
theorem minColours_le_twentyFour (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ 24 :=
  le_trans (minColours_le_sixteen a ha) (by omega)

end TruthMines.RadoBoundedness
