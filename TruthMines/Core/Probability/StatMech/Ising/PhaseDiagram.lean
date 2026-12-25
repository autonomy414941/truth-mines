module

public import TruthMines.Core.Probability.StatMech.Ising.Uniqueness
public import TruthMines.Core.Probability.StatMech.Potts.PlanarCriticalPoint

/-!
# The phase diagram of the Ising model on `ℤ^d`

Consider the ferromagnetic Ising model on `ℤ^d` for `d ≥ 2`, at the inverse temperature `β ≥ 0` and
in the magnetic field `h`. There is a critical value `β_c` such that, for `β ≠ β_c`, there is more
than one Gibbs measure if and only if `h = 0` and `β > β_c`
(`integerLattice_existsUnique_isGibbsMeasure_ising_iff`). On `ℤ²`, `β_c = log (1 + √2) / 2`
(`integerLattice_two_existsUnique_isGibbsMeasure_ising_iff`).

For `h ≠ 0` this is the uniqueness in a magnetic field, by the theorem of Lee and Yang. For `h = 0`
it is the phase transition of the Potts model with two spins. The case `h = 0`, `β = β_c` is not
treated here.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory

variable {ι : Type*} [Fintype ι] [Nontrivial ι] {β : ℝ}

/-- **The phase diagram of the ferromagnetic Ising model on `ℤ^d`**, `d ≥ 2`, at every inverse
temperature `β ≠ β_c`: there is more than one Gibbs measure if and only if `h = 0` and `β > β_c`.
The critical value `2 β_c` is the one of the Potts model with two spins. -/
theorem integerLattice_existsUnique_isGibbsMeasure_ising_iff (hβ : 0 ≤ β)
    (hc : 2 * β ≠ pottsCriticalBeta ι Bool) (h : ℝ) :
    (∃! μ : Measure ((ι → ℤ) → Bool),
      IsGibbsMeasure (fun Λ η ↦ isingMeasure (integerLattice ι) Λ β h η) μ) ↔
        h ≠ 0 ∨ 2 * β < pottsCriticalBeta ι Bool := by
  by_cases hh : h = 0
  · subst hh
    simp only [isingMeasure_zero, ne_eq, not_true_eq_false, false_or]
    refine ⟨fun hu ↦ ?_, existsUnique_isGibbsMeasure_of_lt (by positivity)⟩
    by_contra hlt
    obtain ⟨μ, hinj, hμ⟩ := exists_injective_isGibbsMeasure_of_lt
      (lt_of_le_of_ne (not_lt.1 hlt) hc.symm)
    exact Bool.false_ne_true (hinj (hu.unique (hμ false).1 (hμ true).1))
  · exact iff_of_true (integerLattice_existsUnique_isGibbsMeasure_ising hβ hh) (.inl hh)

/-- **The phase diagram of the ferromagnetic Ising model on `ℤ²`**, with the critical inverse
temperature `β_c = log (1 + √2) / 2` of Kramers, Wannier and Onsager. -/
theorem integerLattice_two_existsUnique_isGibbsMeasure_ising_iff (hβ : 0 ≤ β)
    (hc : β ≠ Real.log (1 + √2) / 2) (h : ℝ) :
    (∃! μ : Measure ((Fin 2 → ℤ) → Bool),
      IsGibbsMeasure (fun Λ η ↦ isingMeasure (integerLattice (Fin 2)) Λ β h η) μ) ↔
        h ≠ 0 ∨ β < Real.log (1 + √2) / 2 := by
  have h₁ : pottsCriticalBeta (Fin 2) Bool = Real.log (1 + √2) := by
    rw [pottsCriticalBeta_two, Fintype.card_bool, Nat.cast_ofNat]
  rw [integerLattice_existsUnique_isGibbsMeasure_ising_iff hβ (by
    rw [h₁]; exact fun h₂ ↦ hc (by linarith)), h₁, lt_div_iff₀ two_pos, mul_comm β]

end TruthMines.Core.Probability.StatMech
