module

public import TruthMines.Results.ZetaMultiplicity.ReflectionCoset
public import TruthMines.Results.ZetaMultiplicity.TetrahedralGroup
import all TruthMines.Results.ZetaMultiplicity.SplitTorus
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.LinearCombination

/-!
# Comparing the torus to its subgroup of squares

For odd q congruent to one modulo four the projective torus has even
order. We compare its dihedral extension with the one formed from
its subgroup of index two. Both outside cosets consist of conjugates
of the same involution.
-/

@[expose] public noncomputable section

open Matrix Subgroup
open scoped MatrixGroups Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F]

private theorem anti_conj {i : Fˣ} (hi : (i : F)^2 = -1) (h₂ : (2 : F) ≠ 0)
    (a : Fˣ) : IsConj (upper i 0) (anti a) := by
  let d := -(2 : F) * a * i
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h₂) a.ne_zero) i.ne_zero
  let w : SL(2,F) := ⟨!![(a : F) * d⁻¹, a; (i : F) * d⁻¹, -(i : F)], by
    simp only [det_fin_two_of]
    have he := mul_inv_cancel₀ hd
    dsimp [d] at *
    linear_combination he⟩
  refine ⟨toUnits w, ?_⟩
  change w * upper i 0 = anti a * w
  apply Subtype.ext
  change w.val * (upper i 0).val = (anti a).val * w.val
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp only [w, upper, anti, Matrix.mul_apply, Fin.sum_univ_two, inv_i hi] <;> simp
  · ring
  · linear_combination d⁻¹ * hi
  · linear_combination hi

private theorem anti_eq (a : Fˣ) : diagHom F a * proj F (J F) = proj F (anti a) := by
  have he : J F = anti 1 := by apply Subtype.ext; simp [J, form, anti]
  change proj F (upper a 0) * proj F (J F) = _
  rw [← map_mul, he, upper_anti, mul_one]

variable [Fintype F]

theorem half_torus (hq : Fintype.card F % 4 = 1) :
    ∃ C : Subgroup PSL(2,F), C ≤ T F ∧ 2 * Nat.card C = Nat.card (T F) := by
  have hcy : IsCyclic (T F) := by
    rw [← diag_range]
    exact isCyclic_of_surjective (diagHom F).rangeRestrict (diagHom F).rangeRestrict_surjective
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcy
  refine ⟨zpowers (g.val^2), zpowers_le.mpr ((T F).pow_mem g.property 2), ?_⟩
  have he : orderOf g.val = Nat.card (T F) :=
    (orderOf_submonoid (H := (T F).toSubmonoid) g).trans hg
  have ht := card_T (F := F) (by omega)
  rw [Nat.card_zpowers, orderOf_pow, he, Nat.gcd_eq_right (by omega)]
  omega

theorem reflection (hq : Fintype.card F % 4 = 1) {C : Subgroup PSL(2,F)} (hc : C ≤ T F) :
    ∃ D : Subgroup PSL(2,F), ∀ x : PSL(2,F),
      2 * fixed x D = fixed x C + transporters x (proj F (J F)) := by
  obtain ⟨u, hu⟩ := FiniteField.isSquare_neg_one_iff (F := F) |>.mpr (by omega)
  let i := Units.mk0 u (show u ≠ 0 by rintro rfl; simp at hu)
  have hi : (i : F)^2 = -1 := by rw [sq]; exact hu.symm
  have hh (a : Fˣ) := (proj F).map_isConj (anti_conj hi (two_ne (by omega)) a)
  have hw : IsConj (proj F (upper i 0)) (proj F (J F)) := by
    simpa only [← anti_eq, map_one, one_mul] using hh 1
  apply reflection_coset proj_J_mul
  · intro hm
    have hg := hc hm
    rw [← diag_range] at hg
    obtain ⟨a, ha⟩ := hg
    change proj F (upper a 0) = _ at ha
    rcases proj_eq_iff.mp ha with e | e
    · exact a.ne_zero (congrArg (fun m : SL(2,F) => m 0 0) e)
    · apply a.ne_zero
      exact (show (a : F) = -(0 : F) from congrArg (fun m : SL(2,F) => m 0 0) e).trans neg_zero
  · intro g hg
    replace hg := hc hg
    rw [← diag_range] at hg
    obtain ⟨a, rfl⟩ := hg
    rw [← map_inv, anti_eq]
    change proj F (J F) * proj F (upper a 0) = _
    have he : J F = anti 1 := by apply Subtype.ext; simp [J, form, anti]
    rw [← map_mul, he, anti_upper, one_mul]
  · intro g hg
    replace hg := hc hg
    rw [← diag_range] at hg
    obtain ⟨a, rfl⟩ := hg
    rw [anti_eq]
    exact (hh a).symm.trans hw

/-- The two rotation permutation characters differ by twice an integral character. -/
theorem torus_parity (hq : Fintype.card F % 4 = 1) {C : Subgroup PSL(2,F)} (hc : C ≤ T F) :
    ∃ V W : Subgroup PSL(2,F), ∀ x : PSL(2,F),
      2 * fixed x V + fixed x (T F) = 2 * fixed x W + fixed x C := by
  obtain ⟨V, hV⟩ := reflection hq hc
  obtain ⟨W, hW⟩ := reflection hq (le_refl (T F))
  exact ⟨V, W, fun x => by rw [hV, hW]; omega⟩

end TruthMines.ZetaMultiplicity.Odd
