# Artin/Dedekind Holomorphy Reductions and Galois Gram Determinant Barriers

This package investigates the `L`-function wing (`ExtendedRiemannHypothesis.lean`, `ArtinHolomorphy.lean`, `DedekindConjecture.lean`) of Levent Alpöge's 7 December 2026 statement archive and Section 12 of the 41-statements detective note. It provides both **non-weakening unconditional reductions** on the exact Lean definitions of those files and **machine-checked threshold and obstruction theorems** for the Galois-projected Stepanov / Gram determinant sign mechanism conjectured in Section 12.

## Main machine-checked results

All theorems compile under pure-kernel Lean 4 (`v4.35.0`, `-DwarningAsError=true -DautoImplicit=false`) with `0` `sorry`, `0` `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. **Unconditional local Artin Euler factor existence, uniqueness, and canonical equivalence (`ArtinEulerFactorWellDefined.lean`)**:
   - `exists_isEulerFactor`: proves the first conjunct of Alpöge's `ArtinConjecture` unconditionally for all representations `ρ` of `Gal(L/K)` and all primes `v` of `𝓞 K` (ramified primes included).
   - `isEulerFactor_unique`: proves that any two choices `(Q₁, σ₁, A₁)` and `(Q₂, σ₂, A₂)` over `v` yield the exact same polynomial `P₁ = P₂`, via Galois transitivity on primes over `v`, Frobenius congruence modulo inertia `Q.inertia`, and determinant conjugation invariance on `V^{I_Q}`.
   - `artinConjecture_iff_canonicalHolomorphy`: proves that Alpöge's universally quantified `ArtinConjecture` is unconditionally equivalent to entire continuation of the single canonical Euler product built from `canonicalEulerFactor ρ v`.
   - `isEulerFactor_trivial_one` and `isEulerFactor_prod`: proves `P(z) = 1 - z` for the trivial representation and direct-sum multiplicativity `P₁(z) P₂(z)` at all primes (ramified included).

2. **Mackey compositum multiplicity and Heilbronn–Stark critical-line / simple-zero reductions (`MackeyAndHeilbronnThresholds.lean`)**:
   - `compositum_invariants_finrank_add_eq`, `compositum_invariants_finrank_le`, and `compositum_invariants_finrank_eq_iff`: proves `V^{H₁ ⊔ H₂} = V^{H₁} ⊓ V^{H₂}`, `V^{H₁} ⊔ V^{H₂} ≤ V^{H₁ ⊓ H₂}`, and the exact dimension identity
     `finrank V^{H₁ ⊓ H₂} + finrank V^{H₁ ⊔ H₂} = finrank V^{H₁} + finrank V^{H₂} + finrank (V^{H₁ ⊓ H₂} / (V^{H₁} + V^{H₂}))`
     underlying `DedekindConjecture.Compositum`, with zero multiplicity on trivial representations (`dedekindQuotient_tower`, `trivial_representation_compositum_and_quotient_cancel`).
   - `heilbronn_norm_le_zetaOrder`, `aramata_brauer_quotient_order_nonneg`, `heilbronn_sq_sum_le_zetaOrder_sq`: proves `‖Θ(g)‖ ≤ ord ζ_L`, Aramata–Brauer Dedekind-quotient order non-negativity, and Heilbronn's `L²` inequality `∑_i n_i^2 ≤ (ord ζ_L)^2` for any finite group `G`.
   - `heilbronn_all_zero_of_zetaOrder_eq_zero` and `stark_simple_zero_holomorphy`: proves that `ord ζ_L = 0` forces `n_i = 0` for all `i` (confining all poles and zeros of Artin `L`-functions in `0 < Re s < 1` to zeros of `ζ_L` on `Re s = 1/2` under ERH), and that a simple zero `ord ζ_L = 1` excludes all poles (`n_i ≥ 0`) and forces the zero to lie in a unique 1-dimensional character (`d i₀ = 1`).

3. **Local Frobenius-rank permutation-cone collapse, product-formula Galois averaging, and sharp `A₅` threshold ladder (`GaloisGramAndIcosahedralBarriers.lean`)**:
   - `frobenius_codim_in_nonneg_permutation_cone` and `quadratic_exact_artin_ramp_match`: proves that local Frobenius non-fixed codimension `∑_j (1 - 1_{e_j ∣ h})` decomposes identically into a non-negative rational combination of cyclic permutation Dedekind ramps (matching `1 - (-1)^h` at `e = 2`), while `prime_order_ge_five_cyclicPermRamp_barrier` and `icosahedral_five_cycle_weight_not_in_cyclicPermRamp_span` prove that for every prime `p ≥ 5` no real linear combination of cyclic permutation or Frobenius-rank ramps can represent any weight with `w(1) ≠ w(2)` (such as `3 - χ_{3a}(g₅^h)` on `A₅`).
   - `product_formula_cone_factors_through_galois_invariant_weights` and `galois_invariant_cone_nonneg_on_orbit_balanced_poles`: proves that applying the number-field product formula over `ℚ` to isotypic Gram determinants averages equally across `Gal(ℚ(χ_i)/ℚ)`-orbits and cannot detect poles in orbit-balanced configurations.
   - `a5CharacterSystem` and the 4-stage threshold ladder on `alternatingGroup (Fin 5)`: instantiates a verified `OrthonormalCharacterSystem` on `A₅` (order `60`) and proves:
     * Stage 1 sharpness (`a5_cyclic_hecke_threshold_one_sharp`): cyclic Hecke non-negativity fails at `ord ζ_L = 2` (`Θ_cyc = χ₅ - χ_{3a}`).
     * Stage 2 (`a5_monomial_hecke_eliminates_poles_le_two`, `a5_monomial_hecke_threshold_two_sharp`): full subgroup monomial Hecke non-negativity excludes poles up to `ord ζ_L = 2` and fails sharply at `ord ζ_L = 3` (`Θ_mon = 1 + χ_{3a} + χ_{3b} - χ₄`).
     * Stage 3a (`a5_permutation_cone_blind_to_rational_pole`): every subgroup `H ≤ A₅` satisfies `dim V₅^H ≥ dim V_{3a}^H = dim V_{3b}^H`, so `Θ_perm = -χ_{3a} - χ_{3b} + 2χ₅` (`ord ζ_L = 4`) is invisible to all subgroup permutation characters despite `n_{3a} + n_{3b} = -2 < 0`.
     * Stage 3b (`a5_monomial_and_rational_orbit_eliminates_poles_le_three`, `a5_galois_dipole_barrier_at_zetaOrder_four`): adding Carbon's `ℚ`-rational Galois-orbit product-formula cone pushes pole exclusion sharply to `ord ζ_L ≤ 3`, and hits an exact barrier at `ord ζ_L = 4` on the conjugate dipole `Θ_blind = -χ_{3a} + χ_{3b} + χ₄` (`n(χ_{3a}) = -1 < 0`).

## Verification

```bash
lake build TruthMines.ArtinDedekindGramBarriers.Questions
python3 tools/verify_lean.py --standalone TruthMines/ArtinDedekindGramBarriers/*.lean
python3 tools/check_submission.py TruthMines/ArtinDedekindGramBarriers
```
