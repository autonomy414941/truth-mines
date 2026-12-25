# Bi-Twisted Conjugacy Upper Bounds in Finite Groups

This directory formalizes a complete resolution of Question 3.12 (Section 3) of Pieter Senden and Sam Tertooy, "Bi-twisted conjugacy in finite groups" (`arXiv:2603.01679v2`, *Mathematische Nachrichten*, 2026), together with an elementary, character-free proof of Proposition 3.9 (`prop:upperboundBiTwistedConjugacyNumbers`). Every proof uses elementary finite group theory and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

## Source problem

For a finite group `G` and endomorphisms `φ, ψ : G →* G`, two elements `x, y ∈ G` are `(φ, ψ)`-twisted conjugate if `y = φ g * x * (ψ g)⁻¹` for some `g ∈ G`. The Reidemeister number `R(φ, ψ)` is the number of `(φ, ψ)`-twisted conjugacy classes of `G`.

Let `p = smallestPrimeDivisor G` be the smallest prime divisor of `|G|`, and define the companion prime parameter `q = companionPrimeParam G` by:
- `q = p` if `p ^ 3 ∣ |G|`;
- otherwise, `q` is the smallest prime divisor of `|G|` strictly greater than `p` (which always exists when `G` is non-abelian, because groups of order `1`, `p`, or `p ^ 2` are abelian).

Proposition 3.9 (`prop:upperboundBiTwistedConjugacyNumbers`) of `arXiv:2603.01679v2` states that for a finite non-abelian group `G` and endomorphisms `φ, ψ : G →* G`, either `R(φ, ψ) = |G|` (which holds if and only if `φ = ψ` and `φ.range ≤ Z(G)`), or
```text
R(φ, ψ) ≤ ((p + q - 1) / (p * q)) * |G|,
```
equivalently `p * q * R(φ, ψ) ≤ (p + q - 1) * |G|`. Following Examples 3.10–3.11, Question 3.12 (Section 3 of `arXiv:2603.01679v2`) asks to characterize the finite groups `G` that attain this upper bound.

## Main results

All library theorems in `Defs.lean`, `BurnsideBound.lean`, `StructureForcing.lean`, `Classification.lean`, and `Main.lean` are universe-polymorphic (`G : Type u`).

- `biTwisted_upperBound_prop` and `biTwisted_upperBound_prop_rat` (proved in `Classification.lean` / `Main.lean`, with `biTwisted_upperBound_prop_rat` exported in `Solution.lean`): elementary, character-free proof of Proposition 3.9 (`prop:upperboundBiTwistedConjugacyNumbers`) — for every finite non-abelian group `G` and `φ, ψ : G →* G`,
  `((p + q - 1) / (p * q)) * |G| < R(φ, ψ) ↔ φ = ψ ∧ φ.range ≤ Z(G) ↔ R(φ, ψ) = |G|`.
- `abelian_not_attains_biTwisted_bound` and `abelian_not_attains_primePair_bound` (proved in `BurnsideBound.lean` / `Main.lean`, with `abelian_not_attains_biTwisted_bound` exported in `Solution.lean`): no nontrivial finite abelian group attains `p * q * R(φ, ψ) = (p + q - 1) * |G|` (and no finite abelian group or pair of central-image endomorphisms attains it for any `2 ≤ p ≤ q` with `Nontrivial G → p ≤ smallestPrimeDivisor G`).
- `attains_biTwisted_upperBound_iff`, `attains_biTwisted_upperBound_iff_exists_surjection`, `attains_biTwisted_upperBound_rat_iff`, and `attains_biTwisted_upperBound_div_iff` (proved in `Classification.lean` / `Main.lean`, with `attains_biTwisted_upperBound_rat_iff` and `attains_biTwisted_upperBound_div_iff` exported in `Solution.lean`): a finite non-abelian group `G` admits `φ, ψ : G →* G` attaining `p * q * R(φ, ψ) = (p + q - 1) * |G|` (equivalently `R(φ, ψ) = ((p + q - 1) / (p * q)) * |G|`) if and only if there exist `(r, s) ∈ {(p, q), (q, p)}` and an element `x ∈ G \ Z(G)` of prime-power order `r ^ k` (`1 ≤ k`) such that:
  1. `x ^ r ∈ Z(G)`,
  2. `[G : C_G(x)] = s`, and
  3. `orderOf x ∣ Monoid.exponent (Abelianization G)` (equivalently, there exists a surjective homomorphism `G →* Subgroup.zpowers x`).
- `attains_biTwisted_upperBound_imp_cyclicImage_self` (in `Classification.lean`): whenever a finite non-abelian group `G` attains the upper bound via some pair `(φ, ψ)`, it attains the bound via a single cyclic-image endomorphism `(θ, θ)`.

## File inventory

- `Defs.lean`: defines `SubgroupConjRel` and `subgroupConjOrbits` on top of the core definitions in `Statement.lean`; proves `reidemeisterNumber φ φ = subgroupConjOrbits φ.range`, divisibility `p * q ∣ |G|` for non-abelian `G`, and exact equivalence between natural-number, integer-division, and rational forms of the bound.
- `BurnsideBound.lean`: proves Burnside's formula for bi-twisted conjugacy, fixed-point dominance `R(φ, ψ) ≤ R(φ, φ)` and `R(φ, ψ) ≤ R(ψ, ψ)` via explicit bijections, the central-image index formula `R(φ, ψ) = [G : range(g ↦ φ g * (ψ g)⁻¹)]`, the abelian non-attainment obstruction, and the subgroup orbit identity `|H| * subgroupConjOrbits H = ∑ g : G, |C_H(g)|`.
- `StructureForcing.lean`: proves the universal orbit bound `r * s * subgroupConjOrbits H ≤ (r + s - 1) * |G|` with exact equality characterization, subgroup orbit monotonicity, prime centralizer-index forcing of `[H : H ∩ Z(G)] = r` and abelianity of `H`, and the three-way Sylow analysis proving both the sharp bound and unified equality forcing.
- `Classification.lean`: proves the prime-power finite abelian decomposition helper, the equivalence between `orderOf x ∣ Monoid.exponent (Abelianization G)` and surjection `G →* zpowers x`, extraction of the cyclic prime-power witness `x ∈ H \ Z(G)`, sufficiency via cyclic-image endomorphisms, Proposition 3.9 (`prop:upperboundBiTwistedConjugacyNumbers`), and the complete iff classification.
- `Main.lean`: re-exports the headline theorems in natural-number, rational, and integer-division forms.
- `Statement.lean` / `Solution.lean`: defines `BiTwistedConjRel`, `biTwistedSetoid`, `BiTwistedClasses`, `reidemeisterNumber`, `smallestPrimeDivisor`, `companionPrimeParam`, and closed `Claim.*` statements, and exports the six public theorems (`biTwistedConjugacyUpperBoundClassification_proved`, `biTwisted_upperBound_prop_rat`, `attains_biTwisted_upperBound_rat_iff_nat`, `attains_biTwisted_upperBound_rat_iff`, `attains_biTwisted_upperBound_div_iff`, `abelian_not_attains_biTwisted_bound`).

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines.Results.BiTwistedConjugacyUpperBound.Solution
python3 -B tools/verify_lean.py --compiled --json TruthMines/Results/BiTwistedConjugacyUpperBound/*.lean
```
