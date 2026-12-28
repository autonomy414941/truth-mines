module

public import TruthMines.Results.ZetaMultiplicity.TetrahedralGeneration
public import TruthMines.Results.ZetaMultiplicity.Primitive
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.Tactic.Linarith

/-!
# Maximal tetrahedral stabilizers

When q is prime and 13 modulo 24, and q² is −1 modulo 5, Lagrange's
theorem rules out overgroups of orders 24 and 60. The two fixed point
count and the generation argument therefore prove maximality.
-/

@[expose] public noncomputable section

open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] {H : Subgroup PSL(2,F)}

theorem card_PSL (hq : Fintype.card F % 2 = 1) :
    2 * Nat.card PSL(2,F) = Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
  have he := proj_card_double (minus_one_ne hq) ⊤ (Subgroup.mem_top _)
  rw [map_top_of_surjective (proj F) (QuotientGroup.mk'_surjective _), card_top, card_top] at he
  rw [he]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Fˣ))
  rw [card_SL_mul_card_units, card_GL_field, Fin.prod_univ_two, Nat.card_units,
    Nat.card_eq_fintype_card]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ Fintype.card F from Fintype.card_pos)
  rw [hk, show (1+k)^2 - 1 = k * (k+2) by
        rw [show (1+k)^2 = k * (k+2)+1 by ring, Nat.add_sub_cancel],
      show (1+k)^2 - (1+k) = k * (1+k) by
        rw [show (1+k)^2 = k * (1+k)+(1+k) by ring, Nat.add_sub_cancel],
      Nat.add_sub_cancel_left]
  ring

theorem overgroup_orders (h : Tetrahedral H)
    (hp : (Fintype.card F).Prime) (hq : Fintype.card F % 2 = 1)
    {L : Subgroup PSL(2,F)} (hle : H ≤ L) (hne : L ≠ ⊤) :
    Nat.card L = 12 ∨ Nat.card L = 24 ∨ Nat.card L = 60 :=
  h.orders hle hq fun _ hg hn hz => hne (h.full_of_unipotent hle hp hq hg hn hz)

private theorem residues {q : ℕ} (hq : q % 24 = 13) (h₅ : q % 5 = 2 ∨ q % 5 = 3) :
    ¬ 16 ∣ q * (q-1) * (q+1) ∧ ¬ 5 ∣ q * (q-1) * (q+1) := by
  constructor
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.mul_mod q]
    rcases (show q % 16 = 5 ∨ q % 16 = 13 by omega) with he | he
    · rw [he, show (q-1) % 16 = 4 by omega, show (q+1) % 16 = 6 by omega]
      decide
    · rw [he, show (q-1) % 16 = 12 by omega, show (q+1) % 16 = 14 by omega]
      decide
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.mul_mod q]
    rcases h₅ with he | he
    · rw [he, show (q-1) % 5 = 1 by omega, show (q+1) % 5 = 3 by omega]
      decide
    · rw [he, show (q-1) % 5 = 2 by omega, show (q+1) % 5 = 4 by omega]
      decide

theorem not_top_of_order {n : ℕ} (hc : Nat.card H = n) (hn : n ≤ 60)
    (hq : Fintype.card F % 2 = 1) (hl : 13 ≤ Fintype.card F) : H ≠ ⊤ := by
  intro he
  rw [he, card_top] at hc
  have hh := Nat.mul_le_mul (Nat.mul_le_mul hl (show 12 ≤ Fintype.card F - 1 by omega))
    (show 14 ≤ Fintype.card F + 1 by omega)
  rw [← card_PSL hq, hc] at hh
  omega

theorem not_normal_of_order {n : ℕ} (hc : Nat.card H = n) (hn : n ≤ 60) (hn' : 1 < n)
    (hq : Fintype.card F % 2 = 1) (hl : 13 ≤ Fintype.card F) : ¬ H.Normal := by
  have := ProjectiveSpecialLinearGroup.rank_two_simple (F := F)
    (by rw [Nat.card_eq_fintype_card]; omega)
  intro h
  rcases Normal.eq_bot_or_eq_top H with he | he
  · rw [he, card_bot] at hc
    omega
  · exact not_top_of_order hc hn hq hl he

theorem Tetrahedral.maximal (h : Tetrahedral H) (hp : (Fintype.card F).Prime)
    (hq : Fintype.card F % 24 = 13) (h₅ : Fintype.card F % 5 = 2 ∨ Fintype.card F % 5 = 3) :
    IsCoatom H := by
  have ho : Fintype.card F % 2 = 1 := by omega
  refine ⟨not_top_of_order h.card (by decide) ho (by omega), ?_⟩
  intro L hlt
  by_contra hn
  have hd := Nat.mul_dvd_mul_left 2 (card_subgroup_dvd_card L)
  rw [card_PSL ho] at hd
  rcases overgroup_orders h hp ho hlt.le hn with hh | hh | hh
  · exact hlt.ne (eq_of_le_of_card_ge hlt.le (by rw [hh, h.card]))
  · rw [hh] at hd
    exact (residues hq h₅).1 (dvd_trans (by decide) hd)
  · rw [hh] at hd
    exact (residues hq h₅).2 (dvd_trans (by decide) hd)

theorem Tetrahedral.primitive (h : Tetrahedral H) (hp : (Fintype.card F).Prime)
    (hq : Fintype.card F % 24 = 13) (h₅ : Fintype.card F % 5 = 2 ∨ Fintype.card F % 5 = 3)
    {M : Type} [Field M] [NumberField M] (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) :
    subfield ρ ⊤ ⋖ subfield ρ H ∧
    (letI := (IntermediateField.inclusion (base_le ρ H)).toAlgebra
     ¬ Normal (subfield ρ ⊤) (subfield ρ H)) :=
  ⟨primitive_of_maximal ρ hρ (h.maximal hp hq h₅),
    not_normal_of_action ρ hρ (not_normal_of_order h.card (by decide) (by decide)
      (by omega) (by omega))⟩

end TruthMines.ZetaMultiplicity.Odd
