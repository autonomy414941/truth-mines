module

public import TruthMines.Results.MultiplicativeComplexity.Statement
import TruthMines.Results.MultiplicativeComplexity.UpperBounds
import TruthMines.Results.MultiplicativeComplexity.LowerBounds
import TruthMines.Results.MultiplicativeComplexity.OutputProjections

/-!
# Proofs: Multiplicative Complexity Separation on Six Inputs

Self-contained Lean 4.35 `module` proofs of all three `Claim.*` propositions declared in
`Statement.lean`:
- `six_vs_seven`: `MC(Qmap) = 6` and `qMC(Qmap) = 7`,
- `separates_Qmap`: `Qmap` separates `MC` from `qMC`,
- `qmcLe_six_modulo_direction`: six quadratic AND gates compute `Qmap` modulo any nonzero output
  direction.
-/

namespace TruthMines.Results.MultiplicativeComplexity

/-- Obuchi's theorem: `MC(Qmap) = 6` and `qMC(Qmap) = 7`. -/
public theorem six_vs_seven : Claim.six_vs_seven :=
  ⟨exists_circuit_six, six_le_size_of_computes, exists_quadratic_circuit_seven,
    seven_le_size_of_isQuadratic⟩

/-- Obuchi's map on six inputs with five outputs separates `MC` from `qMC`. -/
public theorem separates_Qmap : Claim.separates_Qmap := by
  obtain ⟨hmc, -, hq, hqlow⟩ := six_vs_seven
  refine ⟨⟨7, ?_⟩, 6, ?_, ?_⟩
  · obtain ⟨C, hC, hs, hcomp⟩ := hq
    exact ⟨C, hC, hs.le, hcomp⟩
  · obtain ⟨C, hs, hcomp⟩ := hmc
    exact ⟨C, hs.le, hcomp⟩
  · rintro ⟨C, hC, hs, hcomp⟩
    have := hqlow C hC hcomp
    omega

/-- Up to a multiple of any nonzero direction `n`, six quadratic AND gates compute `Qmap`. -/
public theorem qmcLe_six_modulo_direction : Claim.qmcLe_six_modulo_direction :=
  OutputProjections.qmcLe_six_modulo_direction

end TruthMines.Results.MultiplicativeComplexity
