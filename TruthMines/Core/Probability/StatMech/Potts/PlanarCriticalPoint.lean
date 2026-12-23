module

public import TruthMines.Core.Probability.StatMech.Potts.GibbsMeasures
public import TruthMines.Core.Probability.StatMech.RandomCluster.PlanarCriticalPoint

/-!
# The critical temperature of the Potts model on `ℤ²`

The critical inverse temperature of the Potts model on `ℤ²` with `q ≥ 2` spin values is
`β_c = log (1 + √q)` (`pottsCriticalBeta_two`). So there is exactly one Gibbs measure for
`0 ≤ β < log (1 + √q)`, and there are at least `q` for `β > log (1 + √q)`
(`integerLattice_two_potts_phaseTransition`). In `pottsMeasure` a pair of neighbours with equal
spins has the energy `-1`. So the Ising model in the usual normalization, with the energy
`-σ x σ y` and `σ x = ± 1`, has the inverse temperature `β / 2`. For `q = 2` this gives the critical
value `log (1 + √2) / 2`. Kramers and Wannier found it under the assumption that there is only one
critical point, and Onsager's formula for the free energy confirmed it.

The proof uses the relation `p = 1 - exp (-β)` to the random-cluster model, whose critical
probability is `√q / (1 + √q)`.

References: V. Beffara and H. Duminil-Copin, *Probab. Theory Related Fields* 153 (2012) 511–542
([arXiv:1006.5073](https://arxiv.org/abs/1006.5073)); H. A. Kramers and G. H. Wannier, *Phys. Rev.*
60 (1941) 252–262; L. Onsager, *Phys. Rev.* 65 (1944) 117–149.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

variable {S : Type*} [Fintype S] [Nontrivial S]

/-- **The critical inverse temperature of the Potts model on `ℤ²`** with `q ≥ 2` spin values is
`log (1 + √q)`. -/
theorem pottsCriticalBeta_two : pottsCriticalBeta (Fin 2) S = Real.log (1 + √(Fintype.card S)) := by
  have hq : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have h : 0 < 1 + √(Fintype.card S : ℝ) := by positivity
  rw [pottsCriticalBeta, integerLattice_two_randomClusterCriticalProbability hq (.inr rfl),
    ← Real.log_inv]
  congr 1
  field_simp
  ring

open MeasureTheory in
/-- **The phase transition of the Potts model on `ℤ²`** with a finite set `S` of `q ≥ 2` spin values
(Beffara–Duminil-Copin, Theorem 3). For `0 ≤ β < log (1 + √q)` there is exactly one Gibbs measure.
For `β > log (1 + √q)` there is a different Gibbs measure for every spin value `i`, in which every
vertex prefers the spin `i`. -/
theorem integerLattice_two_potts_phaseTransition [MeasurableSpace S] [MeasurableSingletonClass S] :
    (∀ β, 0 ≤ β → β < Real.log (1 + √(Fintype.card S)) →
      ∃! μ : Measure ((Fin 2 → ℤ) → S),
        IsGibbsMeasure (fun Λ η ↦ pottsMeasure (integerLattice (Fin 2)) Λ β η) μ) ∧
    (∀ β, Real.log (1 + √(Fintype.card S)) < β →
      ∃ μ : S → Measure ((Fin 2 → ℤ) → S), Function.Injective μ ∧
        ∀ i, IsGibbsMeasure (fun Λ η ↦ pottsMeasure (integerLattice (Fin 2)) Λ β η) (μ i) ∧
          ∀ x, ∀ j ≠ i, (μ i).real {σ | σ x = j} < (μ i).real {σ | σ x = i}) := by
  rw [← pottsCriticalBeta_two]
  exact ⟨fun _ ↦ existsUnique_isGibbsMeasure_of_lt, fun _ ↦ exists_injective_isGibbsMeasure_of_lt⟩

end TruthMines.Core.Probability.StatMech
