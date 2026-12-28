module

public import TruthMines.Results.ZetaMultiplicity.TorusOrbits
public import TruthMines.Results.ZetaMultiplicity.BinaryPowers
import all TruthMines.Results.ZetaMultiplicity.SplitTorus
import Mathlib.FieldTheory.Finite.Basic

/-!
# Multiplicities for all field-automorphism extensions of PSL₂ in even characteristic

Let q = 2^f with f at least three. In the extension of PSL₂(q) by
the subgroup of field automorphisms of order d, a positive proportion
of the zeros has order at least d(q+1). The theorem only requires
the corresponding conjugacies of diagonal matrices.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

open Heilbronn

variable {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]
    (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    {f r d : ℕ} (hf : 3 ≤ f) (hq : Fintype.card F = 2^f) (hr : 0 < r)
    (hd : r*d = f)
    (he : ∀ a : Fˣ, IsConj (ρ (upper a 0)) (ρ (upper (a ^ (2^r)) 0)))

omit [Fintype F] [CharP F 2] in
theorem invert (a : Fˣ) :
    IsConj (ρ (upper a 0)) (ρ (upper a⁻¹ 0)) := by
  refine isConj_iff.mpr ⟨ρ (anti 1), mul_inv_eq_iff_eq_mul.mpr ?_⟩
  rw [← map_mul, ← map_mul, anti_upper, upper_anti, one_mul, mul_one]

omit [CharP F 2] in
include hf hq hr hd he in
theorem field_conj (p : Fin d × Bool) (a : Fˣ) :
    IsConj (ρ (upper a 0)) (ρ (upper (a ^ binaryPowers f r d p) 0)) := by
  have hc (i : ℕ) : IsConj (ρ (upper a 0)) (ρ (upper (a ^ 2^(r*i)) 0)) := by
    induction i with
    | zero => rw [Nat.mul_zero, pow_zero, pow_one]
    | succ i ih =>
      rw [Nat.mul_succ, pow_add, pow_mul]
      exact ih.trans (he _)
  have ht : Fintype.card Fˣ = 2^f-1 := by rw [Fintype.card_units, hq]
  unfold binaryPowers
  split
  · have hlt : 2^(r*p.1.val) ≤ 2^f-1 := by
      have hh := (binary_range hf hr hd.le (p.1,false)).2
      simpa only [binaryPowers, Bool.false_eq_true, ↓reduceIte] using hh.le
    rw [pow_sub a hlt, ← ht, pow_card_eq_one, one_mul]
    exact (hc _).trans (invert ρ _)
  · exact hc _

include hf hq hr hd he hρ

/-- The full count of characters having the largest signed orbit. -/
theorem field_orbit_certificate :
    ((Fintype.card F : ℝ)+1) * (free (Dual Fˣ) (binaryPowers f r d)).card /
      (2*((Fintype.card Fˣ : ℝ)*Fintype.card F)) ≤
      certifiedDensity M (d * (Fintype.card F+1)) := by
  have hp : 0 < d := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hd; omega)
  let : NeZero d := ⟨hp.ne'⟩
  apply power_certificate ρ hρ _ (field_conj ρ hf hq hr hd he)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact le_of_eq (by ring)

/-- A positive explicit bound for the maximum degree, uniform in d. -/
theorem field_certificate :
    ((Fintype.card F : ℝ)+1) * Nat.totient (Fintype.card Fˣ) /
      (2*((Fintype.card Fˣ : ℝ)*Fintype.card F)) ≤
      certifiedDensity M (d * (Fintype.card F+1)) := by
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Fˣ qbar).some
  let : IsCyclic (Dual Fˣ) := isCyclic_of_injective e.toMonoidHom e.injective
  apply le_trans _ (field_orbit_certificate ρ hρ hf hq hr hd he)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc : Nat.card (Dual Fˣ) = Fintype.card Fˣ := by rw [card_dual, Nat.card_eq_fintype_card]
  have hh := free_lower (X := Dual Fˣ) (binary_injective hf hr hd.le) (fun p => by
    rw [hc, Fintype.card_units, hq]; exact binary_range hf hr hd.le p)
  rw [hc] at hh
  exact_mod_cast hh

end TruthMines.ZetaMultiplicity.Split
