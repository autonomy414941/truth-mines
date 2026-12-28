module

public import TruthMines.Results.ZetaMultiplicity.ProjectiveDihedral
public import TruthMines.Results.ZetaMultiplicity.DoubleCosets
import TruthMines.Results.ZetaMultiplicity.Fibers
import all TruthMines.Results.ZetaMultiplicity.SplitTorus

/-!
# Maximality for the dihedral fixed fields

A direct argument in dimension two. If a proper overgroup contains a
matrix g outside the normalizer, compare g diag(t,1/t) g as t varies.
Each of the four possible off-diagonal products accounts for at most
four values of t. This rules out the overgroup as soon as q−1 exceeds 16.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F]

private theorem comap_D : (D F).comap (proj F) = dihedral F := by
  rw [D, Subgroup.comap_map_eq]
  apply sup_of_le_left
  intro g hg
  rcases proj_ker.mp hg with rfl | rfl
  · exact (dihedral F).one_mem
  · exact .inl ⟨-1, upper_neg_one⟩

/-- The projective dihedral subgroup is not normal. -/
theorem not_normal (F : Type*) [Field F] : ¬ (D F).Normal := by
  intro hn
  have hh := hn.comap (proj F)
  rw [comap_D] at hh
  have he := hh.conj_mem _ J_mem (upper 1 1)
  rw [upper_inv, inv_one] at he
  let w := upper (1 : Fˣ) 1 * J F * upper 1 (-1)
  have hc : w 1 0 ≠ 0 := by
    change ((upper (1 : Fˣ) 1).val * (J F).val * (upper (1 : Fˣ) (-1)).val) 1 0 ≠ 0
    simp [J, form, upper, Matrix.mul_apply, Fin.sum_univ_two]
  have ha : w 0 0 ≠ 0 := by
    change ((upper (1 : Fˣ) 1).val * (J F).val * (upper (1 : Fˣ) (-1)).val) 0 0 ≠ 0
    simp [J, form, upper, Matrix.mul_apply, Fin.sum_univ_two]
  rcases he with (⟨a, he⟩ | ⟨a, he⟩)
  · exact hc (congrArg (fun g : SL(2,F) => g 1 0) he.symm)
  · exact ha (congrArg (fun g : SL(2,F) => g 0 0) he.symm)

private theorem off_formula (g : SL(2,F)) (t : Fˣ) :
    off (g * upper t 0 * g) = off g * (g 0 0 * t + g 1 1 * ↑t⁻¹)^2 := by
  change (g.val * (upper t 0).val * g.val) 0 1 * (g.val * (upper t 0).val * g.val) 1 0 = _
  simp [off, upper, Matrix.mul_apply, Fin.sum_univ_two]
  ring

variable [Fintype F]

private theorem small_field {H : Subgroup SL(2,F)} (hq : Fintype.card F % 4 = 3)
    (hH : dihedral F < H) (hne : H ≠ ⊤) : Fintype.card F ≤ 17 := by
  obtain ⟨g, hg, ho⟩ := IsConcreteLE.exists_of_lt hH
  obtain ⟨ha, hm⟩ := nonzero_entries hH.le hq hne hg ho
  let S : Finset F := {0, -1, off g, -1 - off g}
  have hh : S.card ≤ 4 := by
    refine (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans
      (Nat.add_le_add_right ((card_insert_le ..).trans ?_) _)) _)
    rw [card_singleton]
  have hs : Fintype.card Fˣ ≤ 4 * S.card := by
    apply four_to_one (d := g 1 1) ha hm
    intro t
    rw [← off_formula]
    exact four_values hH.le hq hne hg ho (H.mul_mem (H.mul_mem hg (diag_mem hH.le t)) hg)
  rw [card_field F]
  omega

/-- Maximality of the projective normalizer, without a subgroup classification. -/
theorem maximal (hq : Fintype.card F % 4 = 3) (hl : 17 < Fintype.card F) :
    IsCoatom (D F) := by
  have hs : Function.Surjective (proj F) := QuotientGroup.mk'_surjective _
  have hi := Subgroup.comap_injective hs
  constructor
  · intro h
    exact not_normal F (by rw [h]; infer_instance)
  intro H hh
  have he : (D F).comap (proj F) < H.comap (proj F) :=
    lt_of_le_of_ne (Subgroup.comap_mono hh.le) (fun h => hh.ne (hi h))
  rw [comap_D] at he
  apply hi
  rw [Subgroup.comap_top]
  exact by_contra (fun hn => hl.not_ge (small_field hq he hn))

end TruthMines.ZetaMultiplicity.Odd
