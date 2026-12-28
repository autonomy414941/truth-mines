module

public import TruthMines.Results.ZetaMultiplicity.AbelianOrders
public import TruthMines.Results.ZetaMultiplicity.FrobeniusOrders
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group

/-!
# Monotonicity and a formula for the loss to a Frobenius kernel

If a commutative subgroup normalizes a given subgroup, adjoining
it cannot increase the order in the corresponding fixed field.
-/

@[expose] public noncomputable section

open Subgroup
open scoped Classical Pointwise

namespace TruthMines.ZetaMultiplicity

variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]
    (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    {C U : Subgroup G}

omit [Finite G] in
theorem adjoin_commutes [IsMulCommutative C] (hn : C ≤ normalizer U)
    (x y : ↥(U ⊔ C : Subgroup G)) : (x.val * y.val) / (y.val * x.val) ∈ U := by
  revert x y
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  rw [← SetLike.mem_coe, coe_mul_of_right_le_normalizer_left _ _ hn] at hx hy
  obtain ⟨a,ha,c,hc,rfl⟩ := hx
  obtain ⟨b,hb,d,hd,rfl⟩ := hy
  have he : c*d = d*c :=
    congrArg Subtype.val (mul_comm' (⟨c,hc⟩ : C) ⟨d,hd⟩)
  have he' : ∀ a b c d : G, (a*c)*(b*d) = a*(c*b*c⁻¹)*(c*d) := by
    intros
    group
  change (a*c)*(b*d)/((b*d)*(a*c)) ∈ U
  rw [he', he' b, he, mul_div_mul_right_eq_div]
  exact U.div_mem (U.mul_mem ha ((mem_normalizer_iff.mp (hn hc) _).mp hb))
    (U.mul_mem hb ((mem_normalizer_iff.mp (hn hd) _).mp ha))

include hρ

theorem adjoin_intermediate [IsMulCommutative C] (hn : C ≤ normalizer U)
    {J : Subgroup G} (hl : U ≤ J) (hr : J ≤ U ⊔ C) (s : ℂ) :
    multiplicity (subfield ρ (U ⊔ C)) s ≤ multiplicity (subfield ρ J) s := by
  let : Fintype G := Fintype.ofFinite _
  obtain ⟨v,hv⟩ := Heilbronn.local_exists ρ hρ s
  apply hv.abelian hr
  exact fun x y => hl (adjoin_commutes hn x y)

theorem adjoin_le [IsMulCommutative C] (hn : C ≤ normalizer U) (s : ℂ) :
    multiplicity (subfield ρ (U ⊔ C)) s ≤ multiplicity (subfield ρ U) s :=
  adjoin_intermediate ρ hρ hn le_rfl le_sup_left s

end TruthMines.ZetaMultiplicity
