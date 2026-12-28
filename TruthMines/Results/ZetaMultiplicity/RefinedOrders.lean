module

public import TruthMines.Results.ZetaMultiplicity.QuadraticOrders
public import TruthMines.Results.ZetaMultiplicity.TorusParity
public import TruthMines.Results.ZetaMultiplicity.Affine

/-!
# The exceptional quadratic factor

Let C be the subgroup of index two in the projective torus T, of
order t. After removal of t copies of the relative zeta order for
the quadratic extension between the two affine fixed fields, the
difference between the regular and translation counts is divisible
by 2t.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {M : Type} [Field M] [NumberField M]

namespace Odd

variable {F : Type} [Field F] [Fintype F] {C : Subgroup PSL(2,F)} (hc : C ≤ T F)

include hc

theorem affine_card : Nat.card (affine C) = Nat.card C * Fintype.card F := by
  rw [affine, ← Nat.card_congr (affine_pair hc).equiv, Nat.card_prod, card_translations_image]

omit hc in
theorem double_divisibility {c t m a i j x y v w : ℤ} (hc : 2*c = t)
    (hi : c*i + a = m + c*x) (hj : t*j + a = m + t*y) (hv : 2*v + j = 2*w + i) :
    2*t ∣ m - a - t*(x-y) := by
  refine ⟨v-w-(x-y), ?_⟩
  rw [← hc] at hj ⊢
  linear_combination -2 * hi + hj - 2 * c * hv

variable (h₂ : 2 * Nat.card C = Nat.card (T F))
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include h₂ hρ

theorem affine_quadratic (s : ℂ) :
    multiplicity (subfield ρ (affine (T F))) s ≤ multiplicity (subfield ρ (affine C)) s := by
  apply quadratic_fixed ρ hρ
  · exact sup_le_sup_right hc _
  · rw [affine_card hc, affine_card (le_refl _), ← mul_assoc, h₂]

theorem twice_torus (hq : Fintype.card F % 4 = 1) (s : ℂ) :
    2 * (Nat.card (T F) : ℤ) ∣ multiplicity (subfield ρ ⊥) s - multiplicity (subfield ρ (U F)) s -
      Nat.card (T F) * (multiplicity (subfield ρ (affine C)) s -
        multiplicity (subfield ρ (affine (T F))) s) := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · simp only [multiplicity, ite_eq_left hs]
    obtain ⟨V, W, h⟩ := torus_parity hq hc
    have h₁ := order_identity ρ hρ C (U F) ⊥ (affine C) (Nat.card C) 1 1 (Nat.card C)
      (fun x => by simpa only [one_mul] using affine_relation hc x) s
    have h₂' := order_identity ρ hρ (T F) (U F) ⊥ (affine (T F)) (Nat.card (T F)) 1 1
      (Nat.card (T F)) (fun x => by simpa only [one_mul] using affine_relation (le_refl (T F)) x) s
    have h₃ := order_identity ρ hρ V (T F) W C 2 1 2 1
      (fun g => by simpa only [one_mul] using h g) s
    norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul] at h₁ h₂' h₃
    exact double_divisibility (by exact_mod_cast h₂) h₁ h₂' h₃
  · simp [multiplicity, hs]

end Odd
end TruthMines.ZetaMultiplicity
