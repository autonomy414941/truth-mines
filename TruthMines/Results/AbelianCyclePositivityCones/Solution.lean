module

public import TruthMines.Results.AbelianCyclePositivityCones.Statement
import TruthMines.Results.AbelianCyclePositivityCones.Basic
import TruthMines.Results.AbelianCyclePositivityCones.CodimTwoThreeFactors
import TruthMines.Results.AbelianCyclePositivityCones.HigherCodimSemiNotStrong
import TruthMines.Results.AbelianCyclePositivityCones.HigherCodimStrongNotSym
import TruthMines.Results.AbelianCyclePositivityCones.Question4_7NegativeAndDichotomy

/-!
# Headline Solutions for `TruthMines.Results.AbelianCyclePositivityCones`

Connects the three formal claims in `Statement.lean` to their kernel-checked proofs:

1. `rempelSection1_higherCodimensionStrictSeparation`: strict double separation
   `Sym^k Psef¹_can(A^e) ⊂ Strong^k_can(A^e) ⊂ Semi^k_can(A^e)` for all `3 ≤ k ≤ g` and `e ≥ 2`;
2. `rempelQuestion1_5_codimTwoThreeFactorsSeparation`: strict separation
   `Sym² Psef¹_can(A^e) ⊆ Strong²_can(A^e) ⊂ Semi²_can(A^e)` for all `g ≥ 2` and `e ≥ 3`;
3. `rempelQuestion4_7_rankOneExtremalDichotomy`: universal validity of the first half of
   Rempel Question 4.7 (`1 ≤ k ≤ g`) and the exact `k ∈ {1, 2, g}` dichotomy for its second half
   in codimension `2g - k`.
-/

set_option autoImplicit false

namespace TruthMines.Results.AbelianCyclePositivityCones

/-- Strict separation `Sym^k Psef¹_can(A^e) ⊂ Strong^k_can(A^e) ⊂ Semi^k_can(A^e)` in every
higher codimension `3 ≤ k ≤ g` on `e ≥ 2` factors. -/
public theorem rempelSection1_higherCodimensionStrictSeparation :
    Claim.rempelSection1_higherCodimensionStrictSeparation := by
  intro g e k _hg he hk hkg
  refine ⟨exists_standard_ppav g, ?_⟩
  intro V _ _ _ _ _ L _ _ R hB
  exact ⟨higherCodim_symPsef1Canonical_ssubset_strongCanonical L R he hk hkg hB,
    higherCodim_strongCanonical_ssubset_semiCanonical L R he hk hkg hB⟩

/-- Strict separation `Sym² Psef¹_can(A^e) ⊆ Strong²_can(A^e) ⊂ Semi²_can(A^e)` in codimension
two on `e ≥ 3` factors for all dimensions `g ≥ 2` (including abelian surfaces `g = 2`). -/
public theorem rempelQuestion1_5_codimTwoThreeFactorsSeparation :
    Claim.rempelQuestion1_5_codimTwoThreeFactorsSeparation :=
  rempelQuestion1_5_codimTwoThreeFactorsSeparation_proof

/-- Complete solution to both halves of Rempel Question 4.7: the rank-`1` extremal-ray
characterization via `hermiteSymBlock` holds for all `1 ≤ k ≤ g`, while the dual codimension
`2g - k` characterization via `hermiteTopSymBlock` holds if and only if `k = 1 ∨ k = 2 ∨ k = g`. -/
public theorem rempelQuestion4_7_rankOneExtremalDichotomy :
    Claim.rempelQuestion4_7_rankOneExtremalDichotomy :=
  rempelQuestion4_7_rankOneExtremalDichotomy_proof

end TruthMines.Results.AbelianCyclePositivityCones
