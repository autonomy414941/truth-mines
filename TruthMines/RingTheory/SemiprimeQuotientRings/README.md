# Semiprime Quotient Rings (Goldie's Theorems)

Formalization of Goldie's classical structure theorems characterizing semiprime and prime left
Goldie rings via their classical left rings of quotients, aligned natively with Mathlib's
left-ideal (`Ideal R`) and left-Ore (`OreLocalization`) conventions.

## Overview

This concept formalizes three flagship theorems of noncommutative ring theory missing from Mathlib:

1. **Goldie's Regular Element Characterization** (`Proof/RegularElements.lean`): in a semiprime
   left Goldie ring `R`, a left ideal is essential if and only if it contains a regular element
   (`c ∈ nonZeroDivisors R`).
2. **Goldie's Theorem for Semiprime Rings** (`Proof/QuotientRing.lean`): a ring `R` is a
   semiprime left Goldie ring if and only if `nonZeroDivisors R` satisfies the left Ore condition
   (`OreLocalization.OreSet`) and the classical left quotient ring
   `OreLocalization (nonZeroDivisors R) R` is semisimple Artinian.
3. **Goldie's Theorem for Prime Rings** (`Proof/QuotientRing.lean`): a ring `R` is a prime left
   Goldie ring if and only if `nonZeroDivisors R` satisfies the left Ore condition
   (`OreLocalization.OreSet`) and the classical left quotient ring
   `OreLocalization (nonZeroDivisors R) R` is simple Artinian.

## Conventions and Edge Cases

- **Left convention**: Mathlib's `Ideal R` models left ideals (`Submodule R R`),
  `OreLocalization.OreSet` is the left Ore condition (`s' * r = r' * s`), `OreLocalization S R`
  constructs left fractions `s⁻¹ * r`, and `IsSemisimpleRing` / `IsArtinianRing` are defined on
  `R` as a left `R`-module. These left-Goldie theorems are the left-handed mirror images of the
  right-Goldie textbook statements in Goodearl & Warfield (2004) and Lam (1999), matching Mathlib
  natively without opposite-ring wrappers.
- **Zero-ring edge case**: In the trivial ring (`Subsingleton R`), `IsSemiprimeRing R` and
  `IsLeftGoldieRing R` hold vacuously, `nonZeroDivisors R` is a trivial left Ore set, and
  `OreLocalization (nonZeroDivisors R) R` is subsingleton (hence semisimple Artinian). Thus
  `Claim.goldie_regular_iff_essential_ideal` and `Claim.goldie_semiprime_quotient_ring_theorem`
  hold for all rings without a `[Nontrivial R]` assumption. In
  `Claim.goldie_prime_quotient_ring_theorem`, `IsPrimeRing R` requires `Nontrivial R`, matching
  Mathlib's `IsSimpleRing` (which requires `IsSimpleOrder (TwoSidedIdeal R)` and hence
  nontriviality).
- **Artinian conjunct**: In Mathlib, `IsSemisimpleRing Q` implies `IsArtinianRing Q`, whereas
  `IsSimpleRing Q` alone does not. Both quotient-ring claims state `IsArtinianRing` explicitly to
  match the classical statements.

## Claims (`Statement.lean` / `Theorem.lean`)

| Claim | Mathematical Content | Literature Locator |
|---|---|---|
| `Claim.goldie_regular_iff_essential_ideal` | In a semiprime left Goldie ring, a left ideal is essential iff it contains a regular element | Goldie (1960); Goodearl & Warfield (2004), Proposition 6.13; Lam (1999), Theorem 11.13 |
| `Claim.goldie_semiprime_quotient_ring_theorem` | `R` is semiprime left Goldie ↔ `R⁰` is left Ore and `R[R⁰⁻¹]` is semisimple Artinian | Goldie (1960); Goodearl & Warfield (2004), Theorem 6.15; Lam (1999), Theorem 11.13 |
| `Claim.goldie_prime_quotient_ring_theorem` | `R` is prime left Goldie ↔ `R⁰` is left Ore and `R[R⁰⁻¹]` is simple Artinian | Goldie (1958); Lesieur & Croisot (1959), Theorem 11; Goodearl & Warfield (2004), Theorem 6.18 |

## Sources

- A. W. Goldie, *The structure of prime rings under ascending chain conditions*, Proceedings of
  the London Mathematical Society (3) **8** (1958), 589–608.
  DOI: `https://doi.org/10.1112/plms/s3-8.4.589`.
- L. Lesieur and R. Croisot, *Sur les anneaux premiers noethériens à gauche*, Annales
  scientifiques de l'École Normale Supérieure (3) **76** (1959), no. 3, 161–183 (pp. 162, 179,
  Theorem 11). DOI: `https://doi.org/10.24033/asens.1081`.
- A. W. Goldie, *Semi-Prime Rings with Maximum Condition*, Proceedings of the London Mathematical
  Society (3) **10** (1960), 201–220.
  DOI: `https://doi.org/10.1112/plms/s3-10.1.201`.
- K. R. Goodearl and R. B. Warfield Jr., *An Introduction to Noncommutative Noetherian Rings*,
  2nd ed., London Mathematical Society Student Texts **61**, Cambridge University Press, 2004.
  DOI: `https://doi.org/10.1017/CBO9780511841699` (Proposition 6.13, Theorem 6.15, Theorem 6.18).
- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer,
  1999. DOI: `https://doi.org/10.1007/978-1-4612-0525-8` (Theorem 11.13).

## Mathlib Reuse

- `Mathlib.RingTheory.OreLocalization.Ring` and `Mathlib.RingTheory.OreLocalization.NonZeroDivisors`:
  reuses `OreLocalization`, `OreLocalization.OreSet`, `OreLocalization.numeratorRingHom`,
  `OreLocalization.numeratorHom_inj`, and `nonZeroDivisors`.
- `Mathlib.RingTheory.SimpleModule.Basic`, `Mathlib.RingTheory.SimpleModule.WedderburnArtin`,
  `Mathlib.RingTheory.SimpleRing.Defs`, `Mathlib.RingTheory.Artinian.Defs`, and
  `Mathlib.RingTheory.FiniteLength`: reuses `IsSemisimpleRing`, `IsSimpleRing`, `IsArtinianRing`,
  `IsNoetherianRing`, `ComplementedLattice`, and `isSimpleRing_isArtinianRing_iff`.
- `Mathlib.Order.SupIndep` and `Mathlib.Order.WellFounded`: reuses `iSupIndep` and `WellFoundedGT`.
- Only the Goldie-specific predicates (`IsSemiprimeRing`, `IsPrimeRing`, `IsEssentialLeftIdeal`,
  `IsLeftAnnihilator`, `HasACCOnLeftAnnihilators`, `HasFiniteLeftUniformDim`, and
  `IsLeftGoldieRing`), which have no Mathlib counterparts, are defined in `Statement.lean`.

## Files

- `Statement.lean`: transparent definitions of semiprime, prime, essential left ideals, left
  annihilators, ACC on left annihilators, finite left uniform dimension, left Goldie rings, and
  the three closed `Claim.*` propositions.
- `Proof/RegularElements.lean`: vanishing of the left singular ideal, regularity/essentialness of
  right non-zero-divisors, non-nilpotent element extraction, Goldie's regular element
  characterization, and construction of the left Ore set structure on `nonZeroDivisors R`.
- `Proof/QuotientRing.lean`: left Ore ideal extension/contraction correspondence, proofs of
  Goldie's semiprime and prime quotient ring theorems (using Zorn's lemma + `ComplementedLattice`
  for the forward direction, Noetherian/essential ideal lifting for the converse, and central
  idempotents for primeness).
- `Theorem.lean`: public gateway exporting the three theorems matching `Claim.*`.

## Verification

```sh
lake build TruthMines.RingTheory.SemiprimeQuotientRings.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/RingTheory/SemiprimeQuotientRings/Statement.lean \
  TruthMines/RingTheory/SemiprimeQuotientRings/Theorem.lean \
  TruthMines/RingTheory/SemiprimeQuotientRings/Proof/*.lean
python3 tools/check_concepts.py
```

## License

MIT (`SPDX-License-Identifier: MIT`).
