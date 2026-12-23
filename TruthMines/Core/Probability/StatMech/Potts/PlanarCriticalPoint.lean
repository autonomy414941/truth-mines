module

public import TruthMines.Core.Probability.StatMech.Potts.Lattice
public import TruthMines.Core.Probability.StatMech.RandomCluster.PlanarCriticalPoint

/-!
# The critical temperature of the Potts model on `ℤ²`

The critical inverse temperature of the Potts model on `ℤ²` with `q ≥ 2` spin values is
`β_c = log (1 + √q)` (`pottsCriticalBeta_two`). In `pottsMeasure` a pair of neighbours with equal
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

end TruthMines.Core.Probability.StatMech
