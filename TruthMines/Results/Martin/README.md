# Proof of Marks' Conjecture 3.15 (`E_{∞T} ≰_B ≡_T^{2^ω}`)

Machine-checked Lean 4 proof of Conjecture 3.15 of A. S. Marks (*Uniformity, Universality, and
Computability Theory*, *Journal of Mathematical Logic* **17** (2017), 1750003; `arXiv:1606.01976`,
p. 35): no universal treeable countable Borel equivalence relation on a standard Borel space is
Borel reducible to Turing equivalence on Cantor space `ℕ → Bool`.

## Main Theorems

Specified in [`Statement.lean`](Statement.lean) and proved in [`Solution.lean`](Solution.lean):

- **`marks_conjecture_3_15`** (`Claim.marks_conjecture_3_15`): For every standard Borel space `α`
  and equivalence relation `E` universal for treeable countable Borel equivalence relations
  (`IsTreeableCBER`), `¬ BorelReducible E turingEquivCantor`.
- **`freeShiftF2_not_borelReducible_turingCantor`**
  (`Claim.freeShiftF2_not_borelReducible_turingCantor`): The orbit equivalence relation
  `freeShiftF2Rel` of the free Bernoulli shift `F(F_2, 2)` is not Borel reducible to Turing
  equivalence `turingEquivCantor` on `ℕ → Bool`.

## Proof Architecture

- `Statement.lean`: Public definitions (`cantorOracle`, `turingEquivCantor`, `BorelReducible`,
  `IsCBER`, `IsTreeableCBER`, `FreeShiftF2Space`, `freeShiftF2Rel`) and closed `Claim.*`
  propositions.
- `Solution.lean`: Public theorems discharging every `Claim.*` proposition in `Statement.lean`.
- `Games.lean`, `Determinacy.lean`, `RelativeRecursion.lean`, `Cone.lean`: Borel determinacy and
  Martin's Borel Cone Theorem.
- `Saturation.lean`, `FiniteFiber.lean`, `Treeable.lean`, `MarksConjecture.lean` (and supporting
  modules): Borel Turing saturation, finite-fiber lexicographic cofinal image selection, direct
  Borel reduction `twoCopyRel ≤_B F(F_2, 2)`, and completion of the proof of Marks' Conjecture 3.15.
