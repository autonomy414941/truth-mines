module

public import TruthMines.Results.ZetaMultiplicity.ProjectiveReflection
public import TruthMines.Results.ZetaMultiplicity.ProjectiveFrobenius
import Mathlib.Tactic.LinearCombination

/-!
# Orders for the two affine subgroups of PGL₂

The full group of dilations gives divisibility by q − 1. Restricting
to square dilations and using the other coset in the dihedral extension
gives a separate parity constraint on the two affine orders.
-/

@[expose] public noncomputable section

open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

namespace Odd

variable {F M : Type} [Field F] [Field M] [NumberField M]

theorem square_pair : FrobeniusPair (squareTorus F) (additive F) :=
  (affine_pair (le_refl (T F))).map (embed F) embed_injective

theorem square_comm : IsMulCommutative (squareTorus F) := by
  rw [squareTorus,← diag_range,← MonoidHom.range_comp]
  infer_instance

theorem additive_comm : IsMulCommutative (additive F) := by
  apply IsMulCommutative.of_comm
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  apply Subtype.ext
  change x * y = y * x
  obtain ⟨a,rfl⟩ := mem_additive.mp hx
  obtain ⟨b,rfl⟩ := mem_additive.mp hy
  rw [← map_mul,← map_mul,tr_mul,tr_mul,add_comm]

variable [Fintype F]

theorem finite_projective : Finite PGL(2,F) :=
  Finite.of_surjective _ ProjGenLinGroup.mk_surjective

attribute [local instance] finite_projective square_comm additive_comm

theorem card_square (hq : Fintype.card F % 2 = 1) :
    2 * Nat.card (squareTorus F) + 1 = Fintype.card F := by
  rw [squareTorus,card_map_of_injective embed_injective,card_T hq]

theorem card_square_affine :
    Nat.card (squareTorus F ⊔ additive F : Subgroup PGL(2,F)) =
    Nat.card (squareTorus F) * Fintype.card F := by
  rw [← Nat.card_congr square_pair.equiv,Nat.card_prod,card_additive]

/-- At each point, w counts the drop to the translations in units of q − 1.
Here c is the torus order, a is the translation order and b the affine order. -/
structure ProjectiveOrders (q : ℕ) (m a b c r : ℤ) : Prop where
  nonneg : 0 ≤ b
  le : b ≤ a
  reflection : 2*r - m ≤ c
  parity : 2 ∣ a-b
  loss : ∃ w : ℤ, 0 ≤ w ∧ m = a + (q-1:ℤ)*w ∧ c = b + 2*w

variable (ρ : PGL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include hρ in
theorem projective_orders (hq : Fintype.card F % 2 = 1) (s : ℂ) :
    ProjectiveOrders (Fintype.card F) (multiplicity (subfield ρ ⊥) s)
      (multiplicity (subfield ρ (additive F)) s)
      (multiplicity (subfield ρ (squareTorus F ⊔ additive F)) s)
      (multiplicity (subfield ρ (squareTorus F)) s)
      (multiplicity (subfield ρ (zpowers (weyl F))) s) := by
  let : Fintype PGL(2,F) := Fintype.ofFinite _
  obtain ⟨D,hd,he⟩ := reflection_difference ρ hρ weyl_square (squareTorus F) weyl_outside
    weyl_inverts weyl_conjugate s
  have ht : (Fintype.card F : ℤ) - 1 = 2 * Nat.card (squareTorus F) := by
    have := card_square hq
    omega
  have hpos : (0 : ℤ) < Nat.card (squareTorus F) := by exact_mod_cast Nat.card_pos
  obtain ⟨w,hw⟩ := dilate_pair.divides ρ hρ s
  rw [card_dilate,Int.natCast_sub Fintype.card_pos, Nat.cast_one,ht] at hw
  have hs := square_pair.loss ρ hρ s
  have hc := mul_left_cancel₀ hpos.ne' (hs.symm.trans (hw.trans
    (show 2 * (Nat.card (squareTorus F) : ℤ) * w = Nat.card (squareTorus F) * (2*w) by ring)))
  have hp := sub_nonneg.mpr (fixed_le_top ρ hρ (additive F) s)
  rw [hw] at hp
  have hw' : 0 ≤ w := nonneg_of_mul_nonneg_right hp (by positivity)
  have hil : 2 ∣ multiplicity (subfield ρ ⊥) s - multiplicity (subfield ρ (additive F)) s :=
    ⟨_,hw.trans (mul_assoc _ _ _)⟩
  refine ⟨multiplicity_nonneg _ _,?_,by omega,by omega,w,hw',?_,by omega⟩
  · rw [sup_comm]
    exact adjoin_le ρ hρ square_pair.normalizes s
  · rw [ht]
    omega

end Odd
end TruthMines.ZetaMultiplicity
