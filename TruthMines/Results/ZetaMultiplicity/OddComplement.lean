module

public import TruthMines.Results.ZetaMultiplicity.FourDivides
public import TruthMines.Results.ZetaMultiplicity.OddRegular
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The two factors of the torus extension

For q congruent to three modulo four we use the fixed field of the
dihedral group or its quadratic factor, depending on q modulo eight.
One of the factors has an order constrained modulo two by the
translation and Borel orders. This forces the multiplicity threshold
q−1 in the top field.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

private theorem residue_three {q : ℕ} (hq : q % 8 = 3) {m a b c d v : ℤ}
    (h₁ : 2*m + (↑(q-1 : ℕ) : ℤ)*b = 2*a + (↑(q-1 : ℕ) : ℤ)*c)
    (h₂ : 6*d + m = 3*c + 4*v) :
    4 ∣ 2*(c-d) - a - 3*b := by
  let k := (↑(q / 8) : ℤ)
  have he : (↑(q-1 : ℕ) : ℤ) = 8*k + 2 := by omega
  rw [he] at h₁
  have hh : 6*(2*(c-d) - a - 3*b) = 8*(c - v - 2*b + k*(c-b)) - 4*(a+b) := by
    linear_combination h₁ - 2*h₂
  have hi : 2*(3*d - c - 2*v) = -a + b + 4*k*(b-c) := by
    linarith
  omega

private theorem threshold {t : ℕ} {m a b c w : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : w ≤ c)
    (he : m = a + t*(c-b))
    (hr : 4 ∣ 2*w - a - b ∨ 4 ∣ 2*w - a - 3*b)
    (hp : 0 < 2*w-a-3*b) : 2 * (t : ℤ) ≤ m := by
  have hh : 2 ≤ c-b := by rcases hr with h|h <;> omega
  rw [he, mul_comm 2]
  exact (mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg t)).trans (le_add_of_nonneg_left ha)

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (hq : Fintype.card F % 4 = 3)

include hρ hq

theorem dihedral_orders (s : ℂ) :
    let m := multiplicity (subfield ρ ⊥) s
    let a := multiplicity (subfield ρ (U F)) s
    let b := multiplicity (subfield ρ (B F)) s
    let c := multiplicity (subfield ρ (T F)) s
    let d := multiplicity (subfield ρ (D F)) s
    let w := if Fintype.card F % 8 = 7 then d else c-d
    m = a + Nat.card (T F) * (c-b) ∧ w ≤ c ∧
      (4 ∣ 2*w-a-b ∨ 4 ∣ 2*w-a-3*b) := by
  intro m a b c d w
  have hd : d ≤ c := by
    apply quadratic_fixed ρ hρ (Subgroup.map_mono (Split.torus_le_dihedral F))
    change 2 * Nat.card (T F) = Nat.card (D F)
    rw [card_D hq, Fintype.card_units]
    have := card_T (F := F) (by omega)
    omega
  have hw : w ≤ c := by
    dsimp [w]
    split
    · exact hd
    · exact sub_le_self _ (multiplicity_nonneg _ _)
  by_cases hs : 0 < s.re ∧ s.re < 1
  · have h₁ := order_identity ρ hρ ⊥ (B F) (U F) (T F) 2 (Fintype.card Fˣ) 2
      (Fintype.card Fˣ) (borel_relation hq) s
    rw [Fintype.card_units, Nat.cast_ofNat] at h₁
    refine ⟨?_, hw, ?_⟩
    · have he : Fintype.card F - 1 = 2 * Nat.card (T F) := by
        have := card_T (F := F) (by omega)
        omega
      rw [he, Nat.cast_mul, Nat.cast_ofNat] at h₁
      simp only [m, a, b, c, multiplicity, ite_eq_left hs]
      linarith
    · by_cases hg : Fintype.card F % 8 = 7
      · left
        simpa only [w, a, b, d, multiplicity, ite_eq_left hs, ite_eq_left hg] using
          four_divides ρ hρ hg s
      · right
        obtain ⟨V, hV⟩ := dihedral_relation hq
        have h₂ := order_identity ρ hρ (D F) ⊥ (T F) V 6 1 3 4
          (fun g => by simpa only [one_mul] using hV g) s
        norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul] at h₂
        simp only [w, a, b, c, d, multiplicity, ite_eq_left hs, ite_eq_right hg]
        exact residue_three (q := Fintype.card F) (by omega) h₁ h₂
  · simp [w, m, a, b, c, d, multiplicity, hs]

theorem complement_bound (s : ℂ) :
    let a := multiplicity (subfield ρ (U F)) s
    let b := multiplicity (subfield ρ (B F)) s
    let c := multiplicity (subfield ρ (T F)) s
    let d := multiplicity (subfield ρ (D F)) s
    let w := if Fintype.card F % 8 = 7 then d else c-d
    (Nat.card (T F) : ℤ) * (2*w-a-3*b) ≤
      2 * large (Fintype.card F - 1) (multiplicity (subfield ρ ⊥)) s := by
  intro a b c d w
  have ha : 0 ≤ a := multiplicity_nonneg _ _
  have hb : 0 ≤ b := multiplicity_nonneg _ _
  obtain ⟨he, hw, hr⟩ := dihedral_orders ρ hρ hq s
  have ht := Int.natCast_nonneg (Nat.card (T F))
  have hm := multiplicity_nonneg (subfield ρ ⊥) s
  have hle : (Nat.card (T F) : ℤ) * (2*w-a-3*b) ≤ 2 * multiplicity (subfield ρ ⊥) s := by
    rw [he]
    have hl : 2*w-a-3*b ≤ 2*(c-b) := by change w ≤ c at hw; omega
    exact (mul_le_mul_of_nonneg_left hl ht).trans (by dsimp only [c, b, a] at *; linarith)
  unfold large
  split
  · exact hle
  · rw [mul_zero]
    apply mul_nonpos_of_nonneg_of_nonpos ht
    by_contra! hp
    have hh := threshold ha hb hw he hr hp
    have := card_T (F := F) (by omega)
    omega

end TruthMines.ZetaMultiplicity.Odd
