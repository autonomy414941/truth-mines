module

public import TruthMines.Results.LinearUniformity.Characters

/-! # A two-coloring with no large monochromatic punctured subspace -/

@[expose] public section

noncomputable section
open Module Finset
open scoped Classical
namespace TruthMines.Results.LinearUniformity

lemma card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube, F, ZMod.card]

lemma rank_cube (n : ℕ) : finrank F (Cube n) = n := by simp [Cube]

private lemma count_fixed {d : ℕ} (S : Finset (Cube d)) (b : Bool) :
    #{c : Cube d → Bool | ∀ x ∈ S, c x = b} ≤ 2 ^ (2 ^ d - S.card) := by
  let T := univ.filter (fun c : Cube d → Bool => ∀ x ∈ S, c x = b)
  let res : T → (↥(Sᶜ : Finset (Cube d)) → Bool) := fun c x => c.val x.val
  have hi : Function.Injective res := by
    intro c c' h
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · exact ((mem_filter.mp c.property).2 x hx).trans ((mem_filter.mp c'.property).2 x hx).symm
    · exact congrFun h ⟨x, mem_compl.mpr hx⟩
  have h := Fintype.card_le_of_injective res hi
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    card_compl, card_cube] at h
  exact h

theorem coloring (r d : ℕ) (h : r * d + 2 < 2 ^ r) :
    ∃ c : Cube d → Bool, ∀ U : Submodule F (Cube d), ∀ b : Bool,
      (∀ x ∈ U, x ≠ 0 → c x = b) → Fintype.card U ≤ 2 ^ r := by
  by_cases hrd : d < r
  · refine ⟨fun _ => false, fun U _ _ => ?_⟩
    refine (Fintype.card_le_of_injective (Subtype.val : U → Cube d) Subtype.val_injective).trans ?_
    rw [card_cube]
    exact Nat.pow_le_pow_right (by decide) hrd.le
  let J := (Cube r →ₗ[F] Cube d) × Bool
  let points (p : J) := ((univ : Finset (Cube r)).erase 0).image p.1
  let bad (p : J) := univ.filter (fun c : Cube d → Bool =>
    Function.Injective p.1 ∧ ∀ x ∈ points p, c x = p.2)
  have hc : Fintype.card J = 2 ^ (r * d + 1) := by
    unfold J
    rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := F),
      finrank_linearMap F F, rank_cube, rank_cube, Fintype.card_bool, pow_succ]
    simp [F, ZMod.card]
  have hb (p : J) : (bad p).card ≤ 2 ^ (2 ^ d - (2 ^ r - 1)) := by
    by_cases hp : Function.Injective p.1
    · have hsize : (points p).card = 2 ^ r - 1 := by
        unfold points
        rw [card_image_of_injective _ hp, card_erase_of_mem (mem_univ _),
          card_univ, card_cube]
      simpa only [bad, hp, true_and, hsize] using count_fixed (points p) p.2
    · simp [bad, hp]
  have small : (univ.biUnion bad).card < (univ : Finset (Cube d → Bool)).card := by
    refine card_biUnion_le.trans_lt ((sum_le_sum (fun p _ => hb p)).trans_lt ?_)
    rw [sum_const, smul_eq_mul, card_univ, card_univ, hc, Fintype.card_fun,
      Fintype.card_bool, card_cube, ← pow_add]
    have := Nat.pow_le_pow_right (n := 2) (by decide) (le_of_not_gt hrd)
    exact pow_lt_pow_right₀ (by decide) (by omega)
  obtain ⟨c, _, hg⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨c, fun U b hmono => ?_⟩
  by_contra! hbig
  have hr : finrank F (Cube r) ≤ finrank F U := by
    rw [rank_cube]
    rw [Module.card_eq_pow_finrank (K := F), show Fintype.card F = 2 from ZMod.card 2] at hbig
    exact le_of_not_gt fun hlt => hbig.not_ge (Nat.pow_le_pow_right (by decide) hlt.le)
  obtain ⟨L, hL⟩ := finrank_le_iff_exists_linearMap.mp hr
  let p : J := (U.subtype.comp L, b)
  have hp : Function.Injective p.1 := Subtype.val_injective.comp hL
  apply hg
  refine mem_biUnion.mpr ⟨p, mem_univ _, mem_filter.mpr ⟨mem_univ _, hp, ?_⟩⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
  exact hmono _ (L z).property (fun he => (mem_erase.mp hz).1 (hp (he.trans (map_zero p.1).symm)))

end TruthMines.Results.LinearUniformity
