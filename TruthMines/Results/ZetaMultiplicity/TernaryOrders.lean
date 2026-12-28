module

public import TruthMines.Results.ZetaMultiplicity.ProjectiveOrders
public import TruthMines.Results.ZetaMultiplicity.TranslationFrame
public import TruthMines.Results.ZetaMultiplicity.Certified
import TruthMines.Results.ZetaMultiplicity.InvolutionOrders
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Orders at least q + 1 in characteristic three

When the order at the translations equals the order upstairs, the
tetrahedron forces equality at the Weyl element. Reflection then
gives equality at the torus. Thus any positive difference between
the translation and affine orders costs at least q − 1 upstairs in
addition to the translation order, which must be at least two.
-/

@[expose] public noncomputable section

open Filter Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F M : Type} [Field F] [Fintype F] [CharP F 3] [Field M] [NumberField M]
    (ρ : PGL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

attribute [local instance] finite_projective additive_comm

theorem ternary_odd : Fintype.card F % 2 = 1 := by
  obtain ⟨k,_,he⟩ := FiniteField.card F 3
  rw [he,← Nat.odd_iff]
  exact (show Odd (3 : ℕ) from ⟨1,rfl⟩).pow

include hρ in
theorem translation_weyl (s : ℂ) :
    multiplicity (subfield ρ (additive F)) s ≤
      multiplicity (subfield ρ (zpowers (weyl F))) s := by
  let : Fintype PGL(2,F) := Fintype.ofFinite _
  obtain ⟨y,h⟩ := translation_frame (F := F)
  refine le_trans ?_ (h.rotation_le ρ hρ s)
  obtain ⟨v,hv⟩ := Heilbronn.local_exists ρ hρ s
  apply hv.abelian (zpowers_le.mpr (mem_additive.mpr ⟨1,rfl⟩))
  intro x y
  rw [mul_comm' x y,div_self']
  exact one_mem _

theorem ProjectiveOrders.ternary {q : ℕ} (hq : 1 < q) {m a b c r : ℤ}
    (h : ProjectiveOrders q m a b c r) (ha : a ≤ r) (hp : b < a) :
    (q : ℤ) + 1 ≤ m := by
  obtain ⟨hb,_,hr,he,w,hw,hm,hc⟩ := h
  have hw' : 1 ≤ w := by
    by_contra! h
    have hz : w = 0 := by omega
    rw [hz,mul_zero] at hm
    omega
  have ht := le_mul_of_one_le_right (show (0:ℤ) ≤ q-1 by omega) hw'
  omega

include hρ

theorem ternary_minorant (s : ℂ) :
    multiplicity (subfield ρ (additive F)) s -
      multiplicity (subfield ρ (squareTorus F ⊔ additive F)) s ≤
        large (Fintype.card F + 1) (multiplicity M) s := by
  rw [← subfield_bot_multiplicity ρ]
  have h := projective_orders ρ hρ ternary_odd s
  have hr := translation_weyl ρ hρ s
  have hl := fixed_le_top ρ hρ (additive F) s
  have hb := h.nonneg
  have he := h.ternary Fintype.one_lt_card hr
  unfold large
  split <;> omega

theorem ternary_certificate :
    ((Fintype.card F : ℝ)-3) / (Fintype.card F * ((Fintype.card F : ℝ)-1)) ≤
      certifiedDensity M (Fintype.card F + 1) := by
  have hf := HasMass.fixedField ρ hρ
  have hh := ((hf (additive F)).sub (hf (squareTorus F ⊔ additive F))).certify M
    Nat.one_pos (n := Fintype.card F + 1) (by simpa using ternary_minorant ρ hρ)
  have ht : (Fintype.card F : ℝ) = 2 * Nat.card (squareTorus F) + 1 := by
    exact_mod_cast (card_square (F := F) ternary_odd).symm
  have hu : (0 : ℝ) < Nat.card (squareTorus F) := by exact_mod_cast Nat.card_pos
  have hd : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  rw [card_square_affine,card_additive,Nat.cast_mul,Nat.cast_one,one_mul] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [ht,add_sub_cancel_right]
  field_simp
  ring

end TruthMines.ZetaMultiplicity.Odd
