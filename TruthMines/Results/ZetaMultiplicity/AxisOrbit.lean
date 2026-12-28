module

public import TruthMines.Results.ZetaMultiplicity.AxisPair
public import TruthMines.Results.ZetaMultiplicity.TetrahedralGroup
public import TruthMines.Results.ZetaMultiplicity.Exceptional
import Mathlib.Tactic.LinearCombination

/-!
# Small orbits for tetrahedral groups

No orbit of axes has size one or two. Otherwise the threefold rotations
fix it pointwise and so do the two perpendicular involutions they generate.
This forces the order of every overgroup with semisimple elements only.
-/

@[expose] public noncomputable section

open Matrix MulAction Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

private theorem fixed_of_cube {G X : Type*} [Group G] [MulAction G X] [Finite X]
    {L : Subgroup G} {v : X} (ho : Nat.card (orbit L v) < 3)
    {g : G} (hg : g ∈ L) (hp : g ^ 3 = 1) : g • v = v := by
  by_contra hn
  have he : g • g • g • v = v := by
    rw [← mul_smul, ← mul_smul, mul_assoc, ← pow_three, hp, one_smul]
  have h₁ : g • g • v ≠ v := by
    intro h
    rw [h] at he
    exact hn he
  have h₂ : g • g • v ≠ g • v := fun h => hn (MulAction.injective g h)
  let f : Fin 3 → orbit L v :=
    ![⟨v, 1, one_smul L v⟩, ⟨g • v, ⟨g, hg⟩, rfl⟩,
      ⟨g • g • v, ⟨g*g, L.mul_mem hg hg⟩, mul_smul g g v⟩]
  have hf : Function.Injective f := by
    intro i j hh
    have hc := congrArg Subtype.val hh
    fin_cases i <;> fin_cases j <;>
      simp [f, hn, Ne.symm hn, h₁, h₁.symm, h₂, h₂.symm] at hc ⊢
  exact ho.not_ge (by simpa using Nat.card_le_card_of_injective f hf)

variable {F : Type} [Field F] [Fintype F] {H L : Subgroup PSL(2,F)}

theorem Tetrahedral.orbit_bound (h : Tetrahedral H) (hle : H ≤ L)
    (h₂ : (2 : F) ≠ 0) {d : F} (hd : ¬ IsSquare d) (v : Axis d) :
    3 ≤ Nat.card (orbit L v) := by
  obtain ⟨i, r, hi, hf, _, rfl⟩ := h
  rw [tetra, sup_le_iff, sup_le_iff, zpowers_le, zpowers_le, zpowers_le] at hle
  obtain ⟨⟨hx, hy⟩, hr⟩ := hle
  by_contra! ho
  have hr' := fixed_of_cube ho hr hf.cube
  have hv (g : PSL(2,F)) (hg : g ∈ L) (hc : IsConj r (g*r)) : g • v = v := by
    have he := IsConj.pow 3 hc
    rw [hf.cube, isConj_one_right] at he
    simpa only [mul_smul, hr'] using fixed_of_cube ho (L.mul_mem hg hr) he
  have hx' := hv _ hx (hf.conj _ (by simp)).1
  have hy' := hv _ hy (hf.conj _ (by simp)).1
  change proj F (Split.upper i 0) • v = v at hy'
  rw [Axis.fixed_iff] at hx' hy'
  have ha := congrArg (fun m : Mat₂ F => m 0 1) hx'
  have hc := congrArg (fun m : Mat₂ F => m 0 1) hy'
  simp [J, form, Split.upper, Matrix.mul_apply, Fin.sum_univ_two, inv_i hi] at ha hc
  have ht := v.trace_zero
  rw [trace_fin_two] at ht
  have e₁ : v.val 0 0 = 0 := by
    apply (mul_eq_zero.mp (show 2 * v.val 0 0 = 0 by linear_combination ht - ha)).resolve_left h₂
  have e₂ : v.val 0 1 = 0 := by
    apply (mul_eq_zero.mp (show 2 * (i : F) * v.val 0 1 = 0 by linear_combination hc)).resolve_left
      (mul_ne_zero h₂ i.ne_zero)
  exact Axis.det_ne hd v (by simp [det_fin_two, e₁, e₂])

theorem Tetrahedral.orders (h : Tetrahedral H) (hle : H ≤ L)
    (hq : Fintype.card F % 2 = 1)
    (hg : ∀ g : SL(2,F), proj F g ∈ L → proj F g ≠ 1 → (direction g).det ≠ 0) :
    Nat.card L = 12 ∨ Nat.card L = 24 ∨ Nat.card L = 60 := by
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare (F := F)
    (by intro he; rw [FiniteField.even_card_of_char_two he] at hq; omega)
  refine two_fixed_orders L (Axis d) ?_ ?_ (h.orbit_bound hle (two_ne hq) hd)
  · have hh := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hle)
    rw [h.card] at hh
    omega
  · intro a ha
    obtain ⟨g, hg'⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2,F)) a.val
    change proj F g = a.val at hg'
    have hne : a.val ≠ 1 := fun he => ha (Subtype.ext he)
    change Nat.card {x : Axis d // a.val • x = x} = 2
    rw [← hg']
    exact Axis.fixed_pair (two_ne hq) hd (hg g (hg'.symm ▸ a.property) (hg' ▸ hne))

end TruthMines.ZetaMultiplicity.Odd
