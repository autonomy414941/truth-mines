# Artin/Dedekind Holomorphy Reductions and Galois Gram Determinant Barriers

This package investigates the `L`-function wing (`ExtendedRiemannHypothesis.lean`, `ArtinHolomorphy.lean`, `DedekindConjecture.lean`) of Levent Alpöge's 7 December 2026 statement archive and Section 12 of the 41-statements detective note. It provides **non-weakening unconditional reductions** on the exact Lean definitions of those files together with **machine-checked character-cone classifications, threshold theorems, and product-formula Galois-orbit obstructions** for `ℚ`-norm Gram-determinant sign mechanisms.

## Main machine-checked results

All theorems compile under pure-kernel Lean 4 (`v4.35.0`, `-DwarningAsError=true -DautoImplicit=false`) with `0` `sorry`, `0` `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. **Unconditional local Artin Euler factor existence, uniqueness, and canonical equivalence (`ArtinEulerFactorWellDefined.lean`)**:
   - `exists_isEulerFactor`: proves the first conjunct of Alpöge's `ArtinConjecture` unconditionally for all representations `ρ` of `Gal(L/K)` and all primes `v` of `𝓞 K` (ramified primes included).
   - `isEulerFactor_unique`: proves that any two choices `(Q₁, σ₁, A₁)` and `(Q₂, σ₂, A₂)` over `v` yield the exact same polynomial `P₁ = P₂`, via Galois transitivity on primes over `v`, Frobenius congruence modulo inertia `Q.inertia`, and determinant conjugation invariance on `V^{I_Q}`.
   - `artinConjecture_iff_canonicalHolomorphy`: proves that Alpöge's universally quantified `ArtinConjecture` is unconditionally equivalent to entire continuation of the single canonical Euler product built from `canonicalEulerFactor ρ v`.
   - `isEulerFactor_trivial_one` and `isEulerFactor_prod`: proves `P(z) = 1 - z` for the trivial representation and direct-sum multiplicativity `P₁(z) P₂(z)` at all primes (ramified included).

2. **Mackey compositum multiplicity, regular-character decomposition, and Heilbronn–Stark character-order inequalities (`MackeyAndHeilbronnThresholds.lean`)**:
   - `compositum_invariants_finrank_add_eq`, `compositum_invariants_finrank_le`, and `compositum_invariants_finrank_eq_iff`: proves `V^{H₁ ⊔ H₂} = V^{H₁} ⊓ V^{H₂}`, `V^{H₁} ⊔ V^{H₂} ≤ V^{H₁ ⊓ H₂}`, and the exact dimension identity
     `finrank V^{H₁ ⊓ H₂} + finrank V^{H₁ ⊔ H₂} = finrank V^{H₁} + finrank V^{H₂} + finrank (V^{H₁ ⊓ H₂} / (V^{H₁} + V^{H₂}))`
     underlying `DedekindConjecture.Compositum`, with zero multiplicity on trivial representations (`dedekindQuotient_tower`, `trivial_representation_compositum_and_quotient_cancel`).
   - `regularChar_eq_sum_degree_mul_irrep`, `divisible_classFun_addMonoidHom_int_eq_zero`, `existsUnique_virtualCharacterOrd`, `ord_regularVirtualChar_eq_heilbronnZetaOrder`, `exists_virtualCharacterOrd_regular_pos`, and `exists_virtualCharacterOrd_simple_zero`: whereas every `ℤ`-valued additive homomorphism `(G → ℂ) →+ ℤ` on the divisible space `G → ℂ` vanishes identically, the integral virtual-character lattice `virtualCharacterLattice sys = Span_ℤ {χ_i : i ∈ ι}` is free over `ℤ` (`irrep_linearIndependent_int`), so every integer order assignment `n : ι → ℤ` extends uniquely to an additive functional `ord : virtualCharacterLattice sys →+ ℤ`. Under Burnside degree-square completeness `∑_i d_i^2 = |G|`, `regularVirtualChar sys hburnside` belongs to `virtualCharacterLattice sys`, `ord (regularVirtualChar sys hburnside) = heilbronnZetaOrder sys (fun i => ord (irrepVirtualChar sys i)) = ∑_i d_i ord (χ_i)`, positive regular-character orders exist unconditionally, and any trivial character `χ_{i₀} = 1` realizes the cyclic-Hecke-nonnegative simple-zero (`ord = 1`) functional.
   - `heilbronn_norm_le_zetaOrder`, `aramata_brauer_quotient_order_nonneg`, `heilbronn_sq_sum_le_zetaOrder_sq`, `heilbronn_all_zero_of_zetaOrder_eq_zero`, and `stark_simple_zero_holomorphy`: for any integer vector `n : ι → ℤ` satisfying `IsCyclicHeckeNonneg sys n`, proves `‖Θ(g)‖ ≤ ∑_i d_i n_i`, `∑_i n_i^2 ≤ (∑_i d_i n_i)^2`, identical vanishing `n_i = 0` when `∑_i d_i n_i = 0`, and `n_i ≥ 0` with a unique 1-dimensional carrier `d i₀ = 1` when `∑_i d_i n_i = 1`.
   - *External analytic application*: instantiating `n_i = ord_{s = s₀} L(s, χ_i)` at `s₀ ≠ 1` via classical meromorphic continuation, Artin factorization `ζ_L(s) = ∏_i L(s, χ_i)^{d_i}`, and Brauer–Hecke holomorphy of cyclic subgroup `L`-functions recovers ERH critical-line pole confinement and Stark's (1974) simple-zero holomorphy theorem.

3. **Local Frobenius-rank collapse, Galois-covariant `ℚ`-norm orbit factorization, and `A₅` threshold analysis (`GaloisGramAndIcosahedralBarriers.lean`, `IcosahedralMonomialConeClassification.lean`)**:
   - `frobenius_codim_in_nonneg_permutation_cone`, `quadratic_exact_artin_ramp_match`, `prime_order_ge_five_cyclicPermRamp_barrier`, and `icosahedral_five_cycle_weight_not_in_cyclicPermRamp_span`: proves local Frobenius non-fixed codimension decomposes into non-negative cyclic permutation Dedekind ramps (matching `1 - (-1)^h` at `e = 2`), whereas for every prime `p ≥ 5` no real linear combination of cyclic permutation ramps on `C_p` can represent any prime-power weight with `w(1) ≠ w(2)` (such as `3 - χ_{3a}(g₅^h)` on `A₅`).
   - `centralIdempotentCoeff_galois_map`, `qNormLogProduct_eq_galoisOrbitOrderSum`, `qNormLogProduct_le_galoisOrbitOrderSum_add_err`, `product_formula_cone_factors_through_galois_invariant_weights`, and `galois_invariant_cone_nonneg_on_orbit_balanced_poles`: proves Galois covariance `σ(e_i) = e_{σ • i}` of central-idempotent projections and proves that for any Galois-covariant positive archimedean Gram family `H i τ = B (τ • i)` whose single-embedding logarithmic valuation has order main term `log B(j) = α n_j` (or `≤ α n_j + err_j`), the logarithmic `ℚ`-norm `log (∏_{τ ∈ Γ} H i τ)` factors through `galoisOrbitOrderSum n i = ∑_{τ ∈ Γ} n(τ • i)`. Thus every non-negative linear combination of arithmetic functionals factoring through these `Gal(ℚ(χ_i)/ℚ)`-orbit sums collapses to a Galois-invariant non-negative weight and is blind to orbit-balanced poles.
   - **Complete `A₅ = alternatingGroup (Fin 5)` subgroup and monomial-cone classification (`IcosahedralMonomialConeClassification.lean`)**:
     * `a5_subgroup_conj_eq_canon` and `a5_cyclicSubgroup_conj_eq_canon`: classifies every subgroup `H : Subgroup (alternatingGroup (Fin 5))` up to conjugacy in `A₅` into the 9 canonical subgroups `C₁, C₂, C₃, V₄, C₅, S₃, D₁₀, A₄, A₅` (and every cyclic subgroup into `C₁, C₂, C₃, C₅`).
     * `a5_frobenius_reciprocity`, `a5_inducedMultiplicity_eq_monomialRow`, and `a5_monomialRow_realized`: proves that as `H` ranges over **all** `Subgroup (alternatingGroup (Fin 5))` and `φ` ranges over **all** `H →* ℂˣ`, the induced-character multiplicity vectors `a5InducedMultiplicity H φ` are **precisely** the 17 rows of `a5MonomialMult` (with both nontrivial linear characters of `A₄` yielding row `15`), while `(H, 1)` and `(Subgroup.zpowers g, φ)` yield precisely `a5PermutationIndices` and `a5CyclicMonomialIndices`.
     * `a5MonomialMult_eq_booker_sum`, `isA5MonomialNonneg_iff_bookerGenerators`, and `isA5MonomialNonneg_iff_forall_subgroup_linearChar`: proves that every row of `a5MonomialMult` is an explicit non-negative integer combination of Booker's 7 generators (rows `16, 15, 14, 13, 8, 9, 11`; Booker 2006, Prop. 2.3, p. 390), establishing the 3-way equivalence between quantification over all `(H ≤ A₅, φ : H →* ℂˣ)`, `IsA5MonomialNonneg`, and Booker's 7 generators.
     * `a5_all_subgroups_monomial_eliminates_poles_le_two`, `a5_all_subgroups_monomial_and_orbit_eliminates_poles_le_three`, and `a5_all_subgroups_galois_dipole_barrier_at_zetaOrder_four`: upgrades the sharp `A₅` threshold ladder (`ord ζ_L ≤ 1` cyclic, `ord ζ_L ≤ 2` full monomial, `ord ζ_L ≤ 3` full monomial + `ℚ`-rational Galois-orbit sums, and the `ord ζ_L = 4` conjugate dipole `![0, -1, 1, 1, 0]` carrying `n(χ_{3a}) = -1 < 0`) directly to universal quantification over all `H : Subgroup (alternatingGroup (Fin 5))` and `φ : H →* ℂˣ`.

## References

- E. Artin, *Über eine neue Art von L-Reihen*, Abh. Math. Sem. Univ. Hamburg **3** (1924), 89–108.
- H. Heilbronn, *On real zeros of Dedekind ζ-functions*, Canad. J. Math. **25** (1973), 870–873.
- H. M. Stark, *Some effective cases of the Brauer–Siegel theorem*, Invent. Math. **23** (1974), 135–152.
- A. R. Booker, *Artin's conjecture, Turing's method, and the Riemann hypothesis*, Exp. Math. **15** (2006), no. 4, 385–407 (Proposition 2.3, p. 390).

## Verification

```bash
python3 tools/verify_lean.py --compiled TruthMines/ArtinDedekindGramBarriers/*.lean
python3 tools/check_submission.py --diff 53e1cb866d
```
