# Prime Values of Ramanujan's `τ`-Function, Sharp `abc` Layer Exponents, and Hyperelliptic Lattice Barriers

Pure-kernel Lean 4 (`v4.35.0`) formalization in `TruthMines.RamanujanTauPrimeValuesAndAbcBounds`
advancing the prime-value counting problem
`S(X) := #{ℓ ≤ X : ℓ prime and |τ(n)| = ℓ for some n ≥ 1}` for Ramanujan's discriminant modular
form `Δ(q) = q ∏_{m ≥ 1} (1 - q^m)^{24} = ∑_{n ≥ 1} τ(n) q^n`, studied unconditionally by Boyuan
Xiong (`arXiv:2311.12073v4`, *Proc. Amer. Math. Soc.*) and conditionally under the `abc` Conjecture
by David Kurniadi Angdinata, Evan Chen, Seewoo Lee, Ken Ono, Jujian Zhang, and 19 coauthors
(`arXiv:2603.29970v3`, April 2026).

## Main Mathematical Advances

1. **Unconditional Proof of Jacobi's Triangular Cube Identity & `Proposition 6` on Canonical `Δ(q)`**
   (`JacobiCubeAndTauOddSquareParity.lean`):
   Rather than axiomatizing `Odd (τ(n)) ↔ n is an odd square`, we define `ramanujanTau` directly
   from the finite `q`-product truncations of `q ∏_{m ≥ 1} (1 - q^m)^{24}` in `ℤ[X]`, prove
   Cauchy's `q`-binomial theorem (`cauchy_qBinom_prod`), the finite Jacobi triple product
   (`finite_jacobi_triple_prod`), and Jacobi's triangular cube congruence
   `X^N ∣ (∏_{m=1}^N (1 - X^m)^3 - ∑_{j=0}^{N-1} (-1)^j (2j + 1) X^{j(j+1)/2})`
   (`jacobi_cube_mod_X_pow`) by integral-domain `q`-factorial cancellation, and deduce
   `Odd (ramanujanTau n) ↔ ∃ k : ℕ, n = (2 * k + 1) ^ 2` (`odd_ramanujanTau_iff_exists_odd_sq`) via
   Frobenius reduction `(1 - Q)^{24} = (1 - Q^8)^3` in `(ZMod 2)[X]`.

2. **Exact Base-Value Prime Coprimality, Cassini–Simson Hecke Determinants, and Universal All-Layer Floors**
   (`HeckePrimePowerAndCassiniCoprimality.lean`):
   - **Prime-power reduction & unconditional `τ(p^2) ≠ 1`**: proves `Proposition 7`
     (`prime_value_implies_odd_prime_even_pow`, instantiated directly on `ramanujanTau` with parity
     discharged unconditionally) and proves unconditionally by elementary divisor descent that
     `τ(p^2) ≠ 1` for every prime `p` (`hecke_tau_prime_sq_ne_one`).
   - **Elimination of the `d ≤ X` and `d ≤ 4 X` GCD losses**: proves `p ≠ ℓ` whenever `|τ(p^m)| = ℓ`
     is prime with `m ≥ 2` (`hecke_base_prime_ne_value_prime`), forcing `gcd(p^{11}, τ(p^2)) = 1`
     (`d = 1` at `k = 1`) and `gcd(5 p^{22}, 4 τ(p^4)) ∣ 5` for odd `p` (`d ∈ {1, 5}` at `k = 2`),
     removing the full `X`-factor GCD losses in `(3.1)` and `(3.2)` of `arXiv:2603.29970v3`.
   - **Cassini–Simson Hecke identity & universal small-eigenvalue floor**: proves
     `τ(p^{r+1})^2 - τ(p^r) τ(p^{r+2}) = p^{11(r+1)}` (`hecke_cassini_simson_identity`),
     `(τ p)^2 ∣ τ(p^{2k-1}) τ(p^{2k+1})` (`hecke_tau_prime_sq_dvd_cassini_neighbor_prod`), and the
     all-layer floor `k(k + 1) τ(p)^2 ≤ p^{11} → p^{11 k} ≤ 2 |τ(p^{2k})|`
     (`hecke_small_eigenvalue_even_pow_floor`).

3. **Universal All-Layer `O_{k, η}(X^{2/9 + η})` `abc` Bound, Halved `O_η(X^{1/10 + η})` `k = 2` Bound, and Upgrade of Theorem 1**
   (`SharpAbcLayerExponentsAndTheoremOneUpgrade.lean`):
   - **All fixed layers `k ≥ 1`**: under `AbcConjecture` alone (without Xiong's Thue bound),
     `S_k(X) = O_{k, η}(X^{2/9 + η})` for **every** `k ≥ 1`
     (`abc_all_layers_prime_value_count_bound`). At `k = 1`, this improves `O(X^{13/22})` and halves
     `E_2(X)`'s exponent `4/9 + η` (`Lemma 5(i)`); for every fixed `k ≥ 3` (`k = 3`:
     `abc_third_layer_prime_value_count_bound`), it breaks Xiong's `O(X^{1/2})` barrier.
   - **Layer `k = 2` (`τ(p^4)`)**: under `AbcConjecture` alone, `S_2(X) = O_η(X^{1/10 + η})`
     (`abc_second_layer_prime_value_count_bound`), improving `O(X^{6/11})` and halving `E_4(X)`'s
     exponent `1/5 + η` (`Lemma 5(ii)`).
   - **Upgraded `Theorem 1`**: under the hypotheses of `Theorem 1` of `arXiv:2603.29970v3` (with
     `Proposition 6` discharged unconditionally and `Proposition 9` invoked only for `k ≥ 4`),
     `S(X) = O(X^{1/2} log X)` (`ramanujanTau_theorem_one_log_upgrade`) and
     `S(X) = O_ε(X^{1/2 + ε})` for every `ε > 0` (`ramanujanTau_theorem_one_rpow_upgrade`), saving a
     full polynomial factor `X^{1/11} / log X` over the published `O(X^{13/22})` bound, together
     with the arbitrary-cutoff exponent-transfer theorem `tauPrimeValueCount_upper_of_abc_and_tail`.

4. **Unconditional `Ω(X^{13/22})` and `Ω(X^{6/11})` Hyperelliptic Lattice Barriers**
   (`HyperellipticLatticeBarriers.lean`):
   Proves unconditionally that `N_2(m^{22}) ≥ m^{13}` (`first_hyperelliptic_box_lower_at_pow`) and
   `N_4(2 m^{22}) ≥ 4 m^{12} + m` (`second_hyperelliptic_box_lower_at_pow`, via `5 x^{22} ≠ u^2` for
   `x ≥ 1`), refuting `O(X^θ)` for every `θ < 13/22` on `N_2(X)`
   (`no_sub_thirteen_twentySeconds_bound_on_first_lattice`) and every `θ < 6/11` on `N_4(X)`
   (`no_sub_six_elevenths_bound_on_second_lattice`). Thus any proof relaxing `S_1(X)` to `N_2(X)`
   (`Lemma 11`) or `S_2(X)` to `N_4(X)` (`Lemma 12`) is unconditionally trapped above `X^{13/22}`
   and `X^{6/11}` (`first_lattice_relaxation_blocks_theorem_one_upgrade`).

## Module Layout

| File | Highlights |
| :--- | :--- |
| `JacobiCubeAndTauOddSquareParity.lean` | Gaussian `q`-binomials, Cauchy `q`-binomial theorem, finite Jacobi triple product, `jacobi_cube_mod_X_pow`, canonical `ramanujanTau`, `odd_ramanujanTau_iff_exists_odd_sq` |
| `HeckePrimePowerAndCassiniCoprimality.lean` | `hecke_tau_prime_sq_ne_one`, `prime_value_implies_odd_prime_even_pow`, `hecke_base_prime_ne_value_prime`, `hecke_fourth_layer_gcd_dvd_five`, `hecke_cassini_simson_identity`, `hecke_small_eigenvalue_even_pow_floor` |
| `SharpAbcLayerExponentsAndTheoremOneUpgrade.lean` | `AbcConjecture`, `abc_all_layers_prime_value_count_bound`, `abc_second_layer_prime_value_count_bound`, `tauPrimeValueCount_upper_of_abc_and_tail`, `ramanujanTau_theorem_one_log_upgrade`, `ramanujanTau_theorem_one_rpow_upgrade` |
| `HyperellipticLatticeBarriers.lean` | `five_mul_even_pow_ne_sq`, `first_hyperelliptic_box_lower_at_pow`, `second_hyperelliptic_box_lower_at_pow`, `no_sub_thirteen_twentySeconds_bound_on_first_lattice`, `no_sub_six_elevenths_bound_on_second_lattice`, `first_lattice_relaxation_blocks_theorem_one_upgrade` |
| `Questions.lean` | `#frontier` registration of four settled results (three positive theorems + one formal refutation) and four open conjectures |

## Literature & Prior Art

- David Kurniadi Angdinata, Evan Chen, ..., Seewoo Lee, ..., Ken Ono, ..., Jujian Zhang (24 authors),
  *"ABC implies that Ramanujan's tau function misses almost all primes"*, `arXiv:2603.29970v3`
  (April 25, 2026), `https://arxiv.org/abs/2603.29970` (companion Lean 4.26.0 formalization of
  `O(X^{13/22})` at `https://github.com/AxiomMath/ramanujan-tau-misses-primes`).
- Boyuan Xiong, *"Prime values of Ramanujan's tau function"*, `arXiv:2311.12073v4` (November 3,
  2025, *Proc. Amer. Math. Soc.*), `https://arxiv.org/abs/2311.12073`.
- Jennifer S. Balakrishnan, William Craig, and Ken Ono, *"Variations of Lehmer's conjecture for
  Ramanujan's tau-function"*, *J. Number Theory* **237** (2022), 3–14.
- Nikos Lygeros and Olivier Rozier, *"Odd prime values of the Ramanujan tau function"*,
  *Ramanujan J.* **32** (2013), 269–280.
- Derrick H. Lehmer, *"The vanishing of Ramanujan's function τ(n)"*, *Duke Math. J.* **14** (1947),
  429–433; *"The primality of Ramanujan's tau-function"*, *Amer. Math. Monthly* **72** (1965), 15–18.

## Verification

All modules compile under pure-kernel Lean 4 (`v4.35.0`, `-DwarningAsError=true -DautoImplicit=false`)
with narrow `Mathlib.*` imports, zero `sorry`, zero `native_decide`, zero custom axioms beyond
`[propext, Classical.choice, Quot.sound]`, and zero digits in Lean filenames or declaration names.
