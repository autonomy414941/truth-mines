module

public import TruthMines.Results.ZetaMultiplicity.NonsplitFrame
public import TruthMines.Results.ZetaMultiplicity.Certified
import TruthMines.Results.ZetaMultiplicity.Counting
import TruthMines.Results.ZetaMultiplicity.InvolutionOrders
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# A positive proportion at order q + 1 when q is one modulo four

Let m be the order upstairs, a the order for the translations,
b the order for the square affine group, e the order for a split
involution and l the order for the projective special linear group.
The quantity b + m − 2e − 2l is at most a − b by the affine comparison,
and at most 2(m − a)/(q − 1) by the nonsplit dihedral comparison.
The parity of a − b is essential for the last unit in the threshold.
-/

@[expose] public noncomputable section

open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    (ρ : PGL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

attribute [local instance] finite_projective square_comm

private theorem combine {q : ℕ} (hq : 1 < q) {m a b c r e l n : ℤ}
    (h : ProjectiveOrders q m a b c r) (hl : 0 ≤ l)
    (he : m - a ≤ 2*(e-b)) (hn : m ≤ 2*e + n)
    (ht : ∀ w : ℤ, m = a + ((q:ℤ)-1)*w → c+n = 4*w + 2*l) :
    ((q:ℤ)+1)*(b+m-2*e-2*l) ≤ 2 * (if ((q:ℤ)+1) ≤ m then m else 0) := by
  obtain ⟨hb,ha,_,hp,w,hw,hm,hc⟩ := h
  have hh := ht w hm
  let d := b+m-2*e-2*l
  have hd : d ≤ a-b := by unfold d; omega
  have hw' : d ≤ 2*w := by unfold d; omega
  have hu := mul_le_mul_of_nonneg_left hw' (show (0:ℤ) ≤ q-1 by omega)
  split
  · change ((q:ℤ)+1)*d ≤ 2*m
    linear_combination hu + 2*hd + 2*hb - 2*hm
  · have hd' : d ≤ 0 := by
      by_contra! h
      have := le_mul_of_one_le_right (show (0:ℤ) ≤ q-1 by omega) (show 1 ≤ w by omega)
      omega
    rw [mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hd'

include hρ

theorem affine_comparison {i : Fˣ} (hi : (i : F)^2 = -1) (h₂ : (2:F) ≠ 0) (s : ℂ) :
    multiplicity (subfield ρ ⊥) s - multiplicity (subfield ρ (additive F)) s ≤
      2 * (multiplicity (subfield ρ (zpowers (spin i))) s -
        multiplicity (subfield ρ (squareTorus F ⊔ additive F)) s) := by
  have he : zpowers (spin i) ≤ squareTorus F := zpowers_le.mpr (spin_mem _)
  have hp : FrobeniusPair (zpowers (spin i)) (additive F) :=
    ⟨he.trans square_pair.normalizes,fun _ _ hc => square_pair.free (he hc)⟩
  rw [hp.loss ρ hρ, spin_card hi h₂, Nat.cast_ofNat]
  have hb := adjoin_intermediate ρ hρ square_pair.normalizes
    (J := zpowers (spin i) ⊔ additive F) le_sup_right
    (sup_le (he.trans le_sup_right) le_sup_left) s
  rw [sup_comm (additive F)] at hb
  omega

theorem square_minorant (hq : Fintype.card F % 2 = 1) {i : Fˣ}
    (hi : (i : F)^2 = -1) (s : ℂ) :
    ((Fintype.card F:ℤ)+1) * (multiplicity (subfield ρ (squareTorus F ⊔ additive F)) s +
      multiplicity M s - 2 * multiplicity (subfield ρ (zpowers (spin i))) s -
      2 * multiplicity (subfield ρ (project F).range) s) ≤
        2 * large (Fintype.card F + 1) (multiplicity M) s := by
  let : Fintype PGL(2,F) := Fintype.ofFinite _
  obtain ⟨d,hd⟩ := FiniteField.exists_nonsquare (F := F)
    (by intro h; rw [FiniteField.even_card_of_char_two h] at hq; omega)
  obtain ⟨D,_,he⟩ := reflection_difference ρ hρ (spin_square hi)
    ((normTorus d).map (project F)) (spin_outside hi (two_ne hq)) (spin_inverts hi)
    (spin_conjugate hi (two_ne hq)) s
  rw [← subfield_bot_multiplicity ρ,large,Nat.cast_add,Nat.cast_one]
  apply combine (n := multiplicity (subfield ρ ((normTorus d).map (project F))) s)
    Fintype.one_lt_card (projective_orders ρ hρ hq s) (multiplicity_nonneg _ _)
    (affine_comparison ρ hρ hi (two_ne hq) s)
  · have := multiplicity_nonneg (subfield ρ D) s
    omega
  · exact fun _ => torus_orders (ClassAverages.orders ρ hρ s) hq hd

theorem square_certificate (hq : Fintype.card F % 4 = 1) :
    1 / (Fintype.card F : ℝ) ≤ certifiedDensity M (Fintype.card F + 1) := by
  obtain ⟨u, hu⟩ := FiniteField.isSquare_neg_one_iff (F := F) |>.mpr (by omega)
  let i := Units.mk0 u (show u ≠ 0 by rintro rfl; simp at hu)
  have hi : (i : F)^2 = -1 := by rw [sq]; exact hu.symm
  have ho : Fintype.card F % 2 = 1 := by omega
  have hf := HasMass.fixedField ρ hρ
  have ha := ((((hf (squareTorus F ⊔ additive F)).add (HasMass.zeta M)).sub
    ((hf (zpowers (spin i))).mul 2)).sub ((hf (project F).range).mul 2)).mul (Fintype.card F+1)
  have hh := ha.certify M (by decide : 0 < 2) (n := Fintype.card F + 1) (by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using square_minorant ρ hρ ho hi)
  have ht : (Fintype.card F : ℝ) = 2 * Nat.card (squareTorus F) + 1 := by
    exact_mod_cast (card_square ho).symm
  have hp : (Nat.card (project F).range : ℝ) =
      (Fintype.card F : ℝ) * (Fintype.card F - (1:ℝ)) * (Fintype.card F + 1) / 2 := by
    rw [eq_div_iff (by norm_num),mul_comm]
    have := congrArg (fun x : ℕ => (x : ℝ)) (card_project ho)
    simpa [Nat.cast_sub Fintype.card_pos] using this
  have hu : (0 : ℝ) < Nat.card (squareTorus F) := by exact_mod_cast Nat.card_pos
  have hd : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  rw [card_square_affine,spin_card hi (two_ne ho),Nat.cast_mul,Nat.cast_add,Nat.cast_one,hp] at hh
  push_cast at hh
  refine le_trans (le_of_eq ?_) hh
  rw [ht,add_sub_cancel_right]
  field_simp
  ring

end TruthMines.ZetaMultiplicity.Odd
