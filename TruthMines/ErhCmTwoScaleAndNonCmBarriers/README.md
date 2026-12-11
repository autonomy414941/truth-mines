# CM Lemniscate Theta-Derivatives, Two-Scale Ramp Identities, and Non-CM Galois / Brauer Obstructions for ERH

Pure-kernel Lean 4 formalization reconstructing the verifiable algebraic-analytic core of the CM
elliptic / theta-derivative / two-scale ramp mechanism (`rh-outline.tex`, `remark.pdf`) and
establishing a concrete virtual-character Brauer obstruction (`a5_compositum_virtual_brauer_obstruction`)
motivated by §§12 and 15 (Question 9) of Rubinstein et al.'s detective analysis
(`forty-one-statements-detective.pdf`) for Statement 1 (`ExtendedRiemannHypothesis.lean`) of Levent
Alpöge's December 7, 2026 41-file Lean 4 release. (While §15, Q9 asks more broadly whether the
announced proof passes through CM fields, the Brauer theorem here specifically rules out virtual
`ℤ`-linear decompositions induced from `1`-dimensional characters on CM/totally-real intermediate
subgroups of compatible `A₅`-compositums with nontrivial complex conjugation, leaving other uses of
CM fields open.)

## Module Overview

- `CmDerivationAndLemniscateDivisibility.lean`:
  - Coordinate-ring derivation `lemDeriv` on the lemniscate curve `Y² = 1 - X⁴` (`lemDeriv_lemMul`,
    `lemDeriv_iterate_lemMul`, `ringHom_lemniscateCoeff`), 4-fold CM grading
    (`lemniscateCoeff_eq_zero_of_mod_four_ne_one`), certified initial values
    `(A₁, A₅, A₉) = (1, -12, 3024)` (`lemniscateCoeff_small_values`), and mod-`p` Cartier
    `p`-curvature derivation / periodicity `A_{a + p - 1} ≡ A_p · A_a (mod p)`
    (`lemDeriv_prime_lemMul`, `lemDeriv_prime_X_eq_smul`, `lemniscateCoeff_periodicity_mod_prime`).
  - Finite-polynomial Hasse invariant extraction via `Y_p(X) = (1 - X⁴)^((p+1)/2)` and Wilson's
    theorem (`lemniscateCoeff_prime_mod_eq_hasse`), proving the complete prime divisibility
    dichotomy: every inert prime `p ≡ 3 (mod 4)` divides `A_n` for all `n ≥ p`
    (`lemniscate_inert_prime_dvd_all_ge`), whereas every split prime `p ≡ 1 (mod 4)` satisfies
    `A_p ≡ (-1)^((p-1)/4) · choose((p-1)/2, (p-1)/4) ≢ 0 (mod p)` and never divides
    `A_{1 + k(p-1)}` (`lemniscate_split_prime_not_dvd_orbit`).
  - Universal CM splitting-modulus quadratic reciprocity (`cm_splitting_modulus_jacobi_eq_one`:
    `16 ∣ Q'` and `d ≡ Q'/2 - 1 (mod Q')` force `J(2 | d) = 1` and `J(ℓ | d) = J(-d | ℓ) = 1` for
    every odd prime `ℓ ∣ Q'`) and minimal base modulus characterization
    `(16 ∣ Q ∧ 3 ∣ Q ∧ 5040 ∣ 3 * Q) ↔ 1680 ∣ Q` (`cm_minimal_base_modulus_1680_iff`).
- `TwoScaleRampAndSqrtOptimization.lean`:
  - Formal statement `AlpogeExtendedRiemannHypothesisStatement` matching
    `ExtendedRiemannHypothesis.lean`.
  - Unconditional partner-residue progression filter (`partner_residue_hit_count_dichotomy`),
    same-radical totient fiber factorization (`totient_eq_phiA_card_mul_totient`), exact two-scale
    ramp summation identity (`alpoge_two_scale_ramp_identity`, Proposition 10.2 of
    `rh-outline.tex`), and main-inequality remainder extraction
    (`remainder_bound_from_main_inequality`, Lemma 11.1).
  - Exact AM–GM optimum `2 √(C₀ C₂ / x)` of the linear-gain / quadratic-cost budget `C₀ / m + C₂ m / x`
    (attained at `m = √(C₀ x / C₂)`) and homogeneous determinant-power invariance `(m * E₁) / m = E₁`
    (`theta_lift_am_gm_sqrt_barrier`), together with progression-`1` character coherence uniqueness
    vs intra-family zero cancellation (`progression_one_character_coherence_uniqueness`).
- `NonCmCentralConjugationAndBrauerBarriers.lean`:
  - Galois criterion for uniform embedding-independent complex conjugation (`c₀ ∈ Z(G)`) and
    CM/totally-real intermediate fields (`isUniformComplexConjugation_iff_mem_center`,
    `center_surjective_hom_inheritance`, `cmOrTotallyRealSubgroup_normalized`).
  - Sharpening Detective Note §12's `G = S₃` benchmark (`ℚ(∛2, e^(2πi/3))`): proves non-centrality
    and partner-map collision across embeddings, **yet** proves exact CM-Hecke factorization
    `Ind_{A₃}^{S₃}(ω₃) = Ind_{⟨c₀⟩}^{S₃}(1) - 1` (`s3_partner_collision_and_cm_hecke_factorization`).
  - Compatible `A₅`-compositum virtual Brauer character obstruction
    (`a5_compositum_cm_brauer_triviality_barrier`, `a5_compositum_virtual_brauer_obstruction`):
    for every non-identity involution `cL ∈ A₅`, every auxiliary group `Γ` with `cK ∈ Z(Γ)`, and
    every compositum `G̃ ≤ A₅ × Γ` projecting surjectively onto `A₅` and containing the compatible
    complex-conjugation lift `ctilde = (cL, cK) ∈ G̃`, `G̃` contains `A₅ × {1}`, every
    CM/totally-real intermediate subgroup `H̃ ≤ G̃` (with respect to `ctilde`) contains `A₅ × {1}`,
    and every finite `ℤ`-linear virtual Brauer combination of induced CM/totally-real
    `1`-dimensional characters is constant along `A₅ × {1}`, ruling out this virtual-character
    representation for both `ζ_L(s) / ζ(s)` and `ζ_{L^{A₄}}(s) / ζ(s)` (while leaving other uses of
    CM fields open).
  - Centralizer-size Bargmann–Fock Stirling deficit barrier
    (`conjClassFinset_card_mul_centralizerFinset_card`,
    `bargmann_fock_centralizer_stirling_deficit`): proves `2 |Conj(c)| / |G| = 2 / |C_G(c)|`
    matches the leading `a log a` Stirling rate `1` iff `|C_G(c)| = 2` (holding in `S₃`) and incurs
    a strict `≥ 1 / 2` deficit whenever `|C_G(c)| ≥ 4` (specifically `1 / 2` for every involution in
    `A₅`).
- `Questions.lean`: Frontier registry for the three settled structural/obstruction theorems and the
  open `ExtendedRiemannHypothesisOpenQuestion`.
