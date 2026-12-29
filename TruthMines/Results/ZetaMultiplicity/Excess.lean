module

public import TruthMines.Results.ZetaMultiplicity.HeightCount
public import TruthMines.Results.ZetaMultiplicity.FixedFields
import TruthMines.Results.ZetaMultiplicity.Transport
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticContinuation
import Mathlib.Tactic.Linarith

/-! # A pointwise and a summed lower bound for large multiplicities -/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Artin NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

/-- Only zeros of multiplicity at least `n` can pay for positive excess. -/
theorem large_lower {b d m : ℤ} {n : ℕ} (hb : 0 ≤ b) (h : b + n * (d - b) ≤ m) :
    (n : ℤ) * (d - b) ≤ if (n : ℤ) ≤ m then m else 0 := by
  split
  · linarith
  next ht =>
    by_cases hd : d ≤ b
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hd)
    · have h₁ : 1 ≤ d - b := by omega
      exact (ht ((le_mul_of_one_le_right (Int.natCast_nonneg n) h₁).trans
        ((le_add_of_nonneg_left hb).trans h))).elim

variable {M B D : Type} [Field M] [Field B] [Field D]
  [NumberField M] [NumberField B] [NumberField D]

theorem sum_excess {n : ℕ}
    (h : ∀ z, (n : ℤ) * (multiplicity D z - multiplicity B z) ≤
      large n (multiplicity M) z) (x : ℝ) :
    (n : ℝ) * (heightCount (multiplicity D) x - heightCount (multiplicity B) x) ≤
      heightCount (large n (multiplicity M)) x := by
  let S := zerosUpTo D x ∪ zerosUpTo B x ∪ zerosUpTo M x
  have hd : ∀ z, |z.im| ≤ x → multiplicity D z ≠ 0 → z ∈ S := fun z hz hn =>
    Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_zerosUpTo D x z).mpr ⟨hz, hn⟩))
  have hb : ∀ z, |z.im| ≤ x → multiplicity B z ≠ 0 → z ∈ S := fun z hz hn =>
    Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_zerosUpTo B x z).mpr ⟨hz, hn⟩))
  have hm : ∀ z, |z.im| ≤ x → large n (multiplicity M) z ≠ 0 → z ∈ S := fun z hz hn =>
    Finset.mem_union_right _ ((mem_zerosUpTo M x z).mpr
      ⟨hz, by intro he; simp [large, he] at hn⟩)
  rw [height_sum _ _ hd, height_sum _ _ hb, height_sum _ _ hm,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : |z.im| ≤ x
  · simp only [ite_eq_left hz]
    exact_mod_cast h z
  · simp [hz]

namespace Split

variable {F : Type} [Field F] [CharP F 2] [Fintype F]

/-- Every faithful action gives a pair of fields with an explicit degree gap.
Each unit of excess in their zero counts forces `q + 1` units of multiplicity
in zeros of order at least `q + 1` upstairs. -/
theorem excess (ρ : SL(2, F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) :
    ∃ (B D : IntermediateField ℚ ℂ) (_ : NumberField B) (_ : NumberField D),
      (Fintype.card Fˣ * Fintype.card F) * Module.finrank ℚ B = Module.finrank ℚ M ∧
      (2 * Fintype.card Fˣ) * Module.finrank ℚ D = Module.finrank ℚ M ∧
      ∀ x : ℝ, ((Fintype.card F : ℝ) + 1) *
        (heightCount (multiplicity D) x - heightCount (multiplicity B) x) ≤
          heightCount (large (Fintype.card F + 1) (multiplicity M)) x := by
  let := classFieldTheory
  let := Thesis.assemblyStepLTheory.{0}
  let := Artin.Euler.theory
  obtain ⟨K, L, iK, iL, π, e, hπ, hk, a, _⟩ := field_quotient ρ hρ
  obtain ⟨B, D, iB, iD, hb, hd, he⟩ := comparison e π hπ hk
  have hs : Module.finrank ℚ L = Module.finrank ℚ M := a.toRatAlgEquiv.toLinearEquiv.finrank_eq
  refine ⟨B, D, iB, iD, hb.trans hs, hd.trans hs, fun x => ?_⟩
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  apply sum_excess
  intro z
  apply large_lower (multiplicity_nonneg B z)
  by_cases hz : 0 < z.re ∧ z.re < 1
  · have hn : z ≠ 1 := by rintro rfl; simp at hz
    simpa only [multiplicity, ite_eq_left hz, Nat.cast_add, Nat.cast_one, zetaOrder_congr a]
      using he z hn
  · simp [multiplicity, hz]

end Split
end TruthMines.ZetaMultiplicity
