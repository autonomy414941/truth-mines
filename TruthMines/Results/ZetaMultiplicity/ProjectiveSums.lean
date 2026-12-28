module

public import TruthMines.Results.ZetaMultiplicity.TraceAverages
public import TruthMines.Results.ZetaMultiplicity.ProjectiveOrders
public import TruthMines.Results.ZetaMultiplicity.ClassAverages
import TruthMines.Results.ZetaMultiplicity.RankTwo
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The two torus orders

If w is the drop to the translations in units of q − 1, the sum of
the two torus orders is 4w plus twice the order for the field fixed
by the projective special linear group.
-/

@[expose] public noncomputable section

open Finset Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F] [Fintype F]

theorem card_project (hq : Fintype.card F % 2 = 1) :
    2 * Nat.card (project F).range = Fintype.card F * (Fintype.card F - 1) *
      (Fintype.card F + 1) := by
  rw [← card_SL₂,project,MonoidHom.range_comp,card_map_of_injective embed_injective,
    ← Subgroup.map_top,proj_card_double (minus_one_ne hq) _ (mem_top _),Subgroup.card_top]

variable [Fintype PGL(2,F)]

theorem additive_value (v : PGL(2,F) → ℝ) (hv : ∀ ⦃x y⦄, IsConj x y → v x = v y) :
    (Fintype.card F:ℝ) * classMean v (additive F) =
      v 1 + ((Fintype.card F:ℝ)-1) * v (embed F (tr 1)) := by
  have he := sum_hom_map (project F) v (translations F)
  rw [← Equiv.sum_comp translationsEquiv,card_translations,project,← Subgroup.map_map] at he
  rw [additive,U,← he]
  change ∑ x : F, v (embed F (tr x)) = _
  have hx (x : F) : v (embed F (tr x)) =
      (if x = 0 then v 1 - v (embed F (tr 1)) else 0) + v (embed F (tr 1)) := by
    by_cases hz : x = 0
    · simp [hz,tr_zero]
    rw [ite_eq_right hz,zero_add]
    apply hv
    refine IsConj.symm ⟨toUnits (dilate F (Units.mk0 x hz)),?_⟩
    change dilate F _ * _ = _ * dilate F _
    rw [dilate_tr, mul_one]
    rfl
  rw [sum_congr rfl (fun x _ => hx x)]
  rw [sum_add_distrib,sum_ite_eq',sum_const,card_univ,nsmul_eq_mul,ite_eq_left (mem_univ _)]
  ring

variable {m : Subgroup PGL(2,F) → ℤ}

theorem torus_orders (hm : ClassAverages m) (hq : Fintype.card F % 2 = 1)
    {d : F} (hd : ¬ IsSquare d) {w : ℤ}
    (hw : m ⊥ = m (additive F) + ((Fintype.card F:ℤ)-1)*w) :
    m (squareTorus F) + m ((normTorus d).map (project F)) = 4*w + 2*m (project F).range := by
  obtain ⟨v,hv,he⟩ := hm.means
  have hh : ringChar F ≠ 2 := fun h => by rw [FiniteField.even_card_of_char_two h] at hq; omega
  have ht := torus_means v hv hh (minus_one_ne hq) hd
  have hu := additive_value v hv
  have h₁ : v 1 = (m ⊥ : ℝ) := by
    rw [← he, classMean]
    simp
    rfl
  rw [show (torus F).map (project F) = squareTorus F by rw [project,squareTorus,T,Subgroup.map_map],
    h₁,he,he,he] at ht
  rw [h₁,he] at hu
  have hq' : (1:ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hp : (0:ℝ) < Fintype.card F := zero_lt_one.trans hq'
  have hw' : (m ⊥ : ℝ) = m (additive F) + ((Fintype.card F:ℝ)-1)*w := by exact_mod_cast hw
  have hδ : (m ⊥ : ℝ) - v (embed F (tr 1)) = Fintype.card F * (w:ℝ) := by
    apply mul_left_cancel₀ (ne_of_gt (sub_pos.mpr hq'))
    linear_combination hu + (Fintype.card F:ℝ)*hw'
  apply Int.cast_injective (α := ℝ)
  push_cast
  apply mul_left_cancel₀ hp.ne'
  linear_combination ht + 4*hδ

end TruthMines.ZetaMultiplicity.Odd
