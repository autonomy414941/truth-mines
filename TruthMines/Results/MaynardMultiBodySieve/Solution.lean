module

public import TruthMines.Results.MaynardMultiBodySieve.Statement
import TruthMines.Results.MaynardMultiBodySieve.MultiBodyCorrelations

/-!
# Solutions for Multi-Body Rational Correlations and `M_53 > 3.9968`
-/

set_option autoImplicit false

namespace TruthMines.Results.MaynardMultiBodySieve

open TruthMines.Core.NumberTheory.Sieve

public theorem standardMaynardConstant_ge_multiBodyTrial :
    Claim.standardMaynardConstant_ge_multiBodyTrial :=
  fun hA terms hPos => standardMaynardConstant_ge_multiBodyTrial_proof hA terms hPos

public theorem standardMaynardConstant_52_gt_39968_div_10000 :
    Claim.standardMaynardConstant_52_gt_39968_div_10000 := by
  intro hCert
  have hle := standardMaynardConstant_ge_multiBodyTrial (k := 52) (A := witness53A)
    (by unfold witness53A; norm_num) witness53Terms hCert.1
  change ((((52 : ℝ) + 1) * standardMarginalEnergy (0 : Fin 53) witness53Trial) /
      standardSimplexEnergy 53 witness53Trial) ≤ standardMaynardConstant 52 at hle
  have hlt : (39968 : ℝ) / 10000 <
      (((52 : ℝ) + 1) * standardMarginalEnergy (0 : Fin 53) witness53Trial) /
        standardSimplexEnergy 53 witness53Trial := by
    rw [lt_div_iff₀ hCert.1]
    linarith [hCert.2]
  exact hlt.trans_le hle

end TruthMines.Results.MaynardMultiBodySieve
