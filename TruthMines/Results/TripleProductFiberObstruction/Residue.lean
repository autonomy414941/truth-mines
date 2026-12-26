/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.LocalFactors
public import TruthMines.Results.SelfDualConverseSharpness.AdmissiblePairs

/-!
# The quadratic extension and the fifth-order inertia element

Construct the extension in the algebraic closure of ℚ₁₉ by adjoining a
square root of -1. The degree and the absence of fifth roots of unity
in the base both follow from the order of the Teichmüller group.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Results.SelfDualConverseSharpness
open TruthMines.Core.NumberTheory.Arith.Local
open IntermediateField Module Polynomial

private lemma abs_unram {E : Extension} (h : E ≤ unram 19) :
    E.fixingSubgroup.relIndex (TruthMines.Core.NumberTheory.Arith.Local.inertia 19) = 1 :=
  Subgroup.relIndex_eq_one.mpr (le_unram_iff.mp h)

public lemma order_prime {E : Extension} [FiniteDimensional ℚ_[19] E]
    (h : E ≤ unram 19) : ordInt E (uniformizer19 E) = 1 := by
  have e := ordInt_p_eq_relIndex_inertia E
  rw [abs_unram h, Nat.cast_one] at e
  exact e

public lemma is_tame (D : InducingData) :
    IsTamelyRamified (show ground ≤ D.E from bot_le) := by
  have h := ramIdxRel_mul_relIndex_inertia (show ground ≤ D.E from bot_le)
  rw [abs_unram (E := ground) bot_le, abs_unram D.unram, mul_one] at h
  unfold IsTamelyRamified
  rw [h]
  decide

public lemma unit_count {E : Extension} [FiniteDimensional ℚ_[19] E]
    (h : E ≤ unram 19) :
    Nat.card (res E)ˣ = 19 ^ finrank ℚ_[19] E - 1 := by
  rw [Nat.card_units]
  change TruthMines.Results.SelfDualConverseSharpness.resCard E - 1 = _
  rw [resCard_eq_p_pow, le_unram_iff_finrank_res.mp h]

private lemma teich_power {E : Extension} [FiniteDimensional ℚ_[19] E]
    (h : E ≤ unram 19) {u : Eˣ} (hu : u ∈ teichmullerSubgroup E) :
    u ^ (19 ^ finrank ℚ_[19] E - 1) = 1 := by
  rw [← unit_count h, ← Nat.card_congr (teichResEquiv E).toEquiv]
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨u,hu⟩ : teichmullerSubgroup E)))

/-- Order five in the extension maps to the trivial element in the base. -/
public lemma norm_unit (D : InducingData) :
    normUnitsHom (show ground ≤ D.E from bot_le) D.unit = 1 := by
  let u := normUnitsHom (show ground ≤ D.E from bot_le) D.unit
  have h5 : u ^ 5 = 1 := by
    dsimp only [u]
    rw [← map_pow, D.unit_fifth, map_one]
  have h18 : u ^ 18 = 1 := by
    have h := teich_power (E := ground) bot_le (u := u) ⟨5, by decide, h5⟩
    rw [show finrank ℚ_[19] ground = 1 from IntermediateField.finrank_bot] at h
    exact h
  have h20 : u ^ 20 = 1 := by rw [show 20 = 5 * 4 by decide, pow_mul, h5, one_pow]
  have h2 : u ^ 2 = 1 := by
    rw [show 20 = 18 + 2 by decide, pow_add, h18, one_mul] at h20
    exact h20
  rw [show 5 = 2 * 2 + 1 by decide, pow_succ, pow_mul, h2, one_pow, one_mul] at h5
  exact h5

private lemma fourth_root_degree {E : Extension} [FiniteDimensional ℚ_[19] E]
    (h : E ≤ unram 19) {u : E} (hu : u ^ 2 = -1) :
    2 ≤ finrank ℚ_[19] E := by
  have hn : u ≠ 0 := by intro he; rw [he] at hu; norm_num at hu
  let v := Units.mk0 u hn
  have hv : v ^ 4 = 1 := by
    apply Units.ext
    change u ^ 4 = 1
    rw [show 4 = 2 * 2 by decide, pow_mul, hu]
    norm_num
  have hpow := teich_power h (u := v) ⟨4,by decide,hv⟩
  have hp := finrank_pos (R := ℚ_[19]) (M := E)
  by_contra! he
  rw [show finrank ℚ_[19] E = 1 by omega] at hpow
  change v ^ 18 = 1 at hpow
  rw [show 18 = 4*4+2 by decide, pow_add, pow_mul, hv, one_pow, one_mul] at hpow
  have h2 : u ^ 2 = 1 := congrArg Units.val hpow
  rw [hu] at h2
  norm_num at h2

public lemma quadratic_exists :
    ∃ (E : Extension) (_ : FiniteDimensional ℚ_[19] E),
      finrank ℚ_[19] E = 2 ∧ E ≤ unram 19 := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qpbar 19) (by decide : 0 < 2)
  have h4 : u ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, hu]
    norm_num
  let E := ℚ_[19]⟮u⟯
  have h : E ≤ unram 19 := adjoin_simple_le_iff.mpr (root_mem_unram (by decide) h4)
  have hi : IsIntegral ℚ_[19] u := (Algebra.IsAlgebraic.isAlgebraic u).isIntegral
  let : FiniteDimensional ℚ_[19] E := IntermediateField.adjoin.finiteDimensional hi
  let v : E := ⟨u,mem_adjoin_simple_self ℚ_[19] u⟩
  refine ⟨E,inferInstance, le_antisymm ?_ (fourth_root_degree h (u := v) (Subtype.ext hu)), h⟩
  dsimp [E]
  rw [IntermediateField.adjoin.finrank hi]
  let P : Polynomial ℚ_[19] := X^2 + C 1
  have hd : P.natDegree = 2 := natDegree_X_pow_add_C
  have hn : P ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hd; contradiction
  have hz : aeval u P = 0 := by simp [P,hu]
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ hz) hn).trans_eq hd

end TruthMines.Results.TripleProductFiberObstruction
