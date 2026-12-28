module

public import TruthMines.Results.ZetaMultiplicity.OrbitDensity

/-!
# Slicing a local character on a direct product

Taking a linear-character coefficient in one variable preserves integrality
and nonnegativity on every linear character of every subgroup of the
other factor. In particular this needs no hypothesis on higher-dimensional
Artin factors.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open Finset
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Heilbronn

variable {G G' H H' : Type} [Group G] [Group G'] [Group H] [Group H']
    [Fintype H] [Fintype H'] {v : G × G' → qbar} {i : H →* G} {j : H' →* G'}

theorem weight_reindex (e : H ≃ H') (w : H → qbar) (w' : H' → qbar)
    (χ : Dual H) (χ' : Dual H') (hw : ∀ x, w x = w' (e x))
    (hχ : ∀ x, χ x = χ' (e x)) : weight w χ = weight w' χ' := by
  have he : coeff w ((Units.coeHom qbar).comp χ) = coeff w' ((Units.coeHom qbar).comp χ') := by
    rw [coeff, coeff, Nat.card_congr e, ← e.sum_comp]
    exact congrArg _ (sum_congr rfl fun x _ => by simp only [MonoidHom.comp_apply,
      map_inv, hw x, hχ x])
  unfold weight
  rw [he]

def slice (v : G × G' → qbar) (i : H →* G) (χ : Dual H) (g' : G') : qbar :=
  coeff (fun h => v (i h, g')) ((Units.coeHom qbar).comp χ)

theorem slice_invariant (h : ∀ ⦃x y⦄, IsConj x y → v x = v y) (i : H →* G) (χ : Dual H)
    ⦃x y : G'⦄ (he : IsConj x y) : slice v i χ x = slice v i χ y := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp he
  unfold slice
  congr 1
  funext z
  exact h (isConj_iff.mpr ⟨(1, g), by simp⟩)

theorem coeff_slice (v : G × G' → qbar) (i : H →* G) (χ : Dual H)
    (j : H' →* G') (ψ : H' →* qbar) :
    coeff (slice v i χ ∘ j) ψ = coeff (v ∘ i.prodMap j)
      (((Units.coeHom qbar).comp χ).coprod ψ) := by
  simp only [coeff, Function.comp_apply, slice, Nat.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type, Prod.inv_mk, MonoidHom.coprod_apply,
    mul_inv_rev]
  rw [sum_comm (s := (univ : Finset H)), mul_assoc]
  simp only [mul_sum, sum_mul]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [show (i.prodMap j) (b,a) = (i b,j a) from rfl]
  ring

theorem Positive.slice (hv : Positive v) (hi : Function.Injective i) (χ : Dual H) :
    Positive (slice v i χ) := by
  intro K _ _ j hj ψ
  rw [coeff_slice]
  exact hv (i.prodMap j) (Prod.map_injective.mpr ⟨hi,hj⟩) _

theorem weight_slice (hv : Positive v) (hi : Function.Injective i)
    (χ : Dual H) (hj : Function.Injective j) (ψ : Dual H') :
    weight (slice v i χ ∘ j) ψ = weight (v ∘ i.prodMap j) (χ.coprod ψ) := by
  apply Int.cast_injective (α := qbar)
  rw [weight_cast (hv.slice hi χ) hj, coeff_slice,
    weight_cast hv (i := i.prodMap j) (Prod.map_injective.mpr ⟨hi,hj⟩)]
  rfl

theorem slice_one (hv : Positive v) (hi : Function.Injective i) (χ : Dual H) :
    slice v i χ 1 =
      (weight (((v ∘ MonoidHom.inl G G') ∘ i)) χ : qbar) := by
  have he : Function.Injective (MonoidHom.inl G G') := fun _ _ h => congrArg Prod.fst h
  exact (weight_cast (hv.comp _ he) hi χ).symm

end TruthMines.ZetaMultiplicity.Heilbronn
