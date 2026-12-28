module

public import TruthMines.Results.ZetaMultiplicity.Unipotent
public import TruthMines.Results.ZetaMultiplicity.AxisOrbit
import all TruthMines.Results.ZetaMultiplicity.SplitTorus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Overgroups of the tetrahedral stabilizer with unipotent elements -/

@[expose] public noncomputable section

open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F]

section

variable {K : Subgroup SL(2,F)}

theorem all_translations [Fintype F] (hp : (Fintype.card F).Prime)
    {b : F} (hb : b ≠ 0) (ht : upper 1 b ∈ K) : ∀ t : F, upper 1 t ∈ K := by
  let V := translations F ⊓ K
  have hd : Nat.card V ∣ Fintype.card F := by
    rw [← card_translations]
    exact card_dvd_of_le inf_le_left
  have he : V = translations F := by
    apply Subgroup.eq_of_le_of_card_ge inf_le_left
    rw [card_translations]
    rcases (Nat.dvd_prime hp).mp hd with hh | hh
    · have h : V = ⊥ := Subgroup.eq_bot_of_card_eq V hh
      have hm : upper 1 b ∈ V := ⟨⟨b, rfl⟩, ht⟩
      rw [h, mem_bot, ← upper_one] at hm
      exact False.elim (hb (upper_inj hm).2)
    · exact hh.ge
  intro t
  have hh : upper 1 t ∈ V := by rw [he]; exact ⟨t, rfl⟩
  exact hh.2

end

private theorem fixed_infinity {i : Fˣ} (hi : (i : F)^2 = -1) (h₂ : (2 : F) ≠ 0)
    (Q : SL(2,F)) :
    (Q⁻¹ * J F * Q) 1 0 ≠ 0 ∨ (Q⁻¹ * upper i 0 * Q) 1 0 ≠ 0 := by
  by_contra! h
  obtain ⟨u, hu⟩ := upper_of_zero h.1
  obtain ⟨w, hw⟩ := upper_of_zero h.2
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hu hw
  have a := congrArg (fun m : SL(2,F) => m.val 0 0) hu
  have b := congrArg (fun m : SL(2,F) => m.val 1 0) hu
  have c := congrArg (fun m : SL(2,F) => m.val 0 0) hw
  have d := congrArg (fun m : SL(2,F) => m.val 1 0) hw
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at a b c d
  simp [J, form, upper, inv_i hi] at a b c d
  have hn : Q 0 0 ≠ 0 := by
    intro hz
    have he := det_entries Q
    simp [a, hz] at he
  have h₁ : Q 1 0 ≠ 0 := by rw [a]; exact mul_ne_zero hn u.ne_zero
  have e₁ : (i : F) = w := by apply mul_right_cancel₀ hn; rw [c, mul_comm]
  have e₂ : -(i : F) = w := by apply mul_right_cancel₀ h₁; rw [neg_mul, d, mul_comm]
  apply mul_ne_zero h₂ i.ne_zero
  linear_combination e₁ - e₂

variable [Fintype F] {H L : Subgroup PSL(2,F)}

theorem Tetrahedral.full_of_unipotent (h : Tetrahedral H) (hle : H ≤ L)
    (hp : (Fintype.card F).Prime) (hq : Fintype.card F % 2 = 1)
    {g : SL(2,F)} (hg : proj F g ∈ L) (hne : proj F g ≠ 1) (hz : (direction g).det = 0) :
    L = ⊤ := by
  rw [direction_det, sub_eq_zero] at hz
  obtain ⟨g, ht, hg, hne⟩ : ∃ a : SL(2,F), a.val.trace = 2 ∧ proj F a ∈ L ∧ proj F a ≠ 1 := by
    rcases eq_or_eq_neg_of_sq_eq_sq g.val.trace 2 (by rw [← hz]; ring) with e | e
    · exact ⟨g, e, hg, hne⟩
    · exact ⟨-g, by simp [e], by rwa [proj_neg], by rwa [proj_neg]⟩
  obtain ⟨Q, b, he⟩ := conjugate_translation ht
  let f := (proj F).comp (MulAut.conj Q).toMonoidHom
  let K := L.comap f
  have hb : b ≠ 0 := by
    intro hb
    rw [hb, upper_one, mul_one, mul_inv_cancel] at he
    exact hne (by rw [← he, map_one])
  have hm : upper 1 b ∈ K := by
    change proj F (Q * upper 1 b * Q⁻¹) ∈ L
    rwa [he]
  have hv := all_translations hp hb hm
  obtain ⟨i, r, hi, _, _, rfl⟩ := h
  rw [tetra, sup_le_iff, sup_le_iff, zpowers_le, zpowers_le, zpowers_le] at hle
  have hin (x : SL(2,F)) (hx : proj F x ∈ L) : Q⁻¹ * x * Q ∈ K := by
    change proj F (Q * (Q⁻¹ * x * Q) * Q⁻¹) ∈ L
    simpa [mul_assoc] using hx
  have htop : K = ⊤ := by
    rcases fixed_infinity hi (two_ne hq) Q with e | e
    · exact generated_by_translations hv (hin _ hle.1.1) e
    · exact generated_by_translations hv (hin _ hle.1.2) e
  have hs : Function.Surjective (proj F) := QuotientGroup.mk'_surjective _
  apply Subgroup.comap_injective (show Function.Surjective f from hs.comp (MulAut.conj Q).surjective)
  rw [Subgroup.comap_top]
  exact htop

end TruthMines.ZetaMultiplicity.Odd
