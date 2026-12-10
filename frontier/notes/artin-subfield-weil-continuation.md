# Frontier Note: Ramified Artin–Dedekind Reductions and Abelian Partner-Residue Barriers (`artin-subfield-weil-continuation`)

## Verified Results
- **Unconditional `ArtinConjecture → DedekindConjecture` (`PermutationDoubleCosetEulerFactor.lean`, `DedekindZetaArtinReduction.lean`)**:
  Proves at all height-one primes (ramified included) that the coset permutation module `ℂ[G/H]` has local Artin Euler factor `∏_{w ∣ v} (1 - z^{f(w/v)})`, establishes the `HeightOneSpectrum` Euler product of Mathlib's `NumberField.dedekindZeta`, and combines Maschke semisimple induction with the augmentation and pullback–difference exact sequences to prove `ArtinConjecture → DedekindQuotient ∧ DedekindCompositum` (`artinConjecture_implies_dedekindConjecture`) unconditionally on Levent Alpöge's 7 December 2026 definitions.
- **Perfect-Group Abelian Partner-Residue Barrier (`PerfectGroupPartnerDisjointnessBarrier.lean`)**:
  Proves via Goursat's lemma and `Hom(A₅, A) = 1` that every abelian base extension `E/ℚ` (including `E = ℚ(√{-d}, ζ_q) ⊃ ℚ(√5)`) decouples `Gal(L E / ℚ) ≃* A₅ × Gal(E/ℚ)`, and that global `E`-product-formula summation over `σ ∈ Gal(E/ℚ)` re-symmetrizes arbitrary embedding-asymmetric weights `κ : Gal(E/ℚ) → ℝ` onto `c_a + c_b`, leaving the `ord ζ_L = 4` conjugate dipole `![0, -1, 1, 1, 0]` undetected.
- **Subfield Non-Vanishing Cone Reduction and Fixed-Embedding Weil Projection (`SubfieldNonvanishingAndWeilTwists.lean`)**:
  Proves sufficiency and minimality within the `A₅` monomial cone inequalities (Booker 2006, Prop. 2.3) of `{n₀ + n₃ = 0, n₀ + n₄ = 0}` for `∀ i, 0 ≤ n i` and `3 ∣ icosahedralZetaOrder n`, together with representation-by-representation sign isolation for fixed-embedding Hermitian Weil trace projections.

## Remaining Frontier
- Unconditional proof of `AramataBrauerGaloisDedekindQuotient` on `NumberField.dedekindZeta` requires formalizing Brauer's induction theorem and analytic continuation of 1-dimensional Hecke `L`-functions in Mathlib.
- Breaking the `E`-product-formula re-symmetrization barrier for non-solvable Artin `L`-functions over number fields requires an archimedean / Weil explicit-formula positivity mechanism defined in a fixed complex embedding without global `ℚ`-norm or `E`-norm product-formula averaging.
