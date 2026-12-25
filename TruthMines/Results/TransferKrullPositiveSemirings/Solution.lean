module

public import TruthMines.Results.TransferKrullPositiveSemirings.Statement
import TruthMines.Results.TransferKrullPositiveSemirings.Defs
import TruthMines.Results.TransferKrullPositiveSemirings.SplittingConstruction

/-!
# Proofs for Transfer Krull Positive Semirings
-/

set_option autoImplicit false

namespace TruthMines.Results.TransferKrullPositiveSemirings

private theorem counterexampleSemiring_add_free :
    ∃ P : Type, Nonempty (Multiplicative counterexampleSemiring ≃* Multiplicative (P →₀ ℕ)) :=
  ⟨counterexampleBasis, ⟨counterexampleAddEquiv⟩⟩

public theorem addFreeMulHalfFactorialPositiveSemiringExists :
    Claim.addFreeMulHalfFactorialPositiveSemiringExists :=
  ⟨counterexampleSemiring,
    counterexampleSemiring_isPositive,
    counterexampleSemiring_ne_nat,
    counterexampleSemiring_add_free,
    counterexampleSemiring_add_divisorTheory,
    counterexampleSemiring_mul_reduced,
    counterexampleSemiring_mul_halfFactorial⟩

public theorem exists_addKrull_mulTransferKrull_positiveSemiring_ne_nat :
    Claim.exists_addKrull_mulTransferKrull_positiveSemiring_ne_nat :=
  ⟨counterexampleSemiring,
    counterexampleSemiring_isPositive,
    counterexampleSemiring_ne_nat,
    counterexampleSemiring_add_krull,
    counterexampleSemiring_mul_transferKrull⟩

public theorem mixedAdditiveKrullMultiplicativeTransferKrull_disproved :
    Claim.mixedAdditiveKrullMultiplicativeTransferKrull_disproved := by
  intro hAll
  exact counterexampleSemiring_ne_nat
    (hAll counterexampleSemiring
      counterexampleSemiring_isPositive
      counterexampleSemiring_add_krull
      counterexampleSemiring_mul_transferKrull)

end TruthMines.Results.TransferKrullPositiveSemirings
