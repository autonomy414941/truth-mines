# Automorphism Group Spectrum of a Putative Symmetric `2-(81, 16, 3)` Design

Whether there exists a symmetric `2-(81, 16, 3)` design — a **triplane of order `n = k - λ = 13`** —
is a classical open problem in finite geometry and design theory; the parameters pass the
Bruck–Ryser–Chowla necessary conditions because `v = 81` is odd and `13 = 2^2 + 3^2` is a sum of
two squares.

In [*On the automorphism group of a possible symmetric `(81, 16, 3)` design*](https://arxiv.org/abs/0705.0194)
(*Utilitas Mathematica* **78**, 2009, 243–250; `arXiv:0705.0194`), A. Abdollahi, H. R. Maimani,
and R. Torabi proved (Theorem 1.4) that the automorphism group of any symmetric `2-(81, 16, 3)`
design `D` satisfies

$$|\mathrm{Aut}(D)| = 2^\alpha \cdot 3^\beta \cdot 5^\gamma \cdot 13^\sigma \quad (\gamma \le 1),$$

leaving open whether an automorphism of prime order `13` (`σ ≥ 1`, fixing `3` points and `3`
blocks) can exist.

## Main Formally Verified Results

* **Brauer's Fixed-Count Theorem & Prime Spectrum (`card_fixedPoints_eq_card_fixedBlocks81`, `no_prime_ge_17_automorphism`, `no_order_11_automorphism`, `no_order_7_automorphism`, `not_25_dvd_card_aut`)**:
  Elementary `ℕ`-double-counting proof over `(D.inc b).card` that every design automorphism fixes
  equally many points and blocks (`|F_p(α)| = |F_b(α)|`), eliminating every prime `p ∉ {2, 3, 5, 13}`
  and proving `25 ∤ |Aut(D)|` (`|F_p(α)| = 1` for order `5`, forcing an impossible `(16, 6, 3)`
  fixed structure on an elementary abelian or cyclic subgroup of order `25`).
* **Cyclic `6 × 6` `ZMod 13` Orbit Matrix Reduction (`card_fixedPoints_eq_3_of_order_13`, `exists_order13OrbitMatrix_of_order_13`)**:
  Any order-`13` automorphism fixes `3` points and `3` blocks with every fixed block containing all
  `3` fixed points, decomposing the `78` moving points and `78` moving blocks into `6` point
  `13`-orbits and `6` block `13`-orbits encoded by a `6 × 6` subset matrix over `ZMod 13`
  satisfying `IsOrder13OrbitMatrix`, with bottom-right cardinalities normalized to
  `((4, 3, 0), (0, 4, 3), (3, 0, 4))`.
* **Complete Exclusion of Order-`13` Automorphisms & `{2, 3, 5}` Group Order Spectrum (`not_isOrder13OrbitMatrix`, `no_order_13_automorphism`, `not_13_dvd_card_aut`, `prime_dvd_card_aut_mem`, `card_aut_eq_2_pow_mul_3_pow_mul_5_pow`)**:
  Proves unconditionally in pure-kernel Lean 4 (`decide +kernel`, standard axioms only) that
  `13 ∤ |Aut(D)|`, sharpening Abdollahi–Maimani–Torabi Theorem 1.4 to
  $$|\mathrm{Aut}(D)| = 2^\alpha \cdot 3^\beta \cdot 5^\gamma \quad (\gamma \le 1).$$

## Architecture

| Module | Contents |
| --- | --- |
| [`Foundations.lean`](Foundations.lean) | `SymmetricDesign`, `Triplane81163`, duality `dual81`, `DesignAutomorphism` group structure, and `card_fixedPoints_eq_card_fixedBlocks` |
| [`PrimeSpectrum.lean`](PrimeSpectrum.lean) | Prime-orbit congruence, fixed-pair double counting, exclusion of primes `p ≥ 17`, `p = 11`, `p = 7`, `25 ∤ |Aut(D)|`, and `|F_p(α)| = |F_b(α)| = 3` for `p = 13` |
| [`Order13Orbit.lean`](Order13Orbit.lean) | `IsOrder13OrbitMatrix`, row/column translation, `(ZMod 13)ˣ` generator scaling, `S₃` left-column symmetry, and `exists_order13OrbitMatrix_of_order_13` |
| [`Order13KernelEngine.lean`](Order13KernelEngine.lean) | Zero-Mathlib pure-`Nat` engine with `32`-row hex-packed chunks, static `5`-hash Bloom pre-filter, `5`-choice tagged Cuckoo hash lookup, `refuteTopHalf`, and `assignedOrbits` |
| [`Order13KernelSoundness.lean`](Order13KernelSoundness.lean) | Zero-Mathlib carry-free nibble mask lemmas and completeness proof `orbit_refuted_of_hybrid_cert` |
| `Order13Pair*.lean` | `39` zero-Mathlib `decide +kernel` certificate modules verifying table completeness, Row-`5` / Row-`4` completions, and orbit joins across all `9` shared `(p₁, p₂)` column pairs (`490` canonical Row-`3` orbits) |
| [`Order13Exclusion.lean`](Order13Exclusion.lean) | `13`-bit Horner mask & packed-difference bridge, `ZMod 13` first-moment identity, `not_isOrder13OrbitMatrix`, `not_13_dvd_card_aut`, and `card_aut_eq_2_pow_mul_3_pow_mul_5_pow` |
| [`Statement.lean`](Statement.lean), [`Solution.lean`](Solution.lean) | Separated formal claim statements and proofs (`symmetricDesign81163Order13Exclusion`, `symmetricDesign81163AutomorphismOrderSpectrum`) |
| [`Questions.lean`](Questions.lean) | Open existence / order-`5` automorphism questions |
