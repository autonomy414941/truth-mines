# unconditional-prime-gaps

Status: open

## Summary
Unconditional Lean 4 formalization advancing bounded prime gaps from the published record $H_1 \le 246$ (Polymath8b) to $H_1 \le 242$ (`DHL 49 2` and `BoundedPrimeGapAtMost 1 242`) via a probed 3-array tilted-simplex Maynard-Tao sieve with Rayleigh quotient $> 4.0003 > 4$ at dimension $K = 49$.

## Verified Progress
- **[Lean]** Rebased and verified 51 modules on branch `prime-gaps-tilted-simplex-wip` (pushed through `201b058742`, `0` `sorry`, `0` `native_decide`, standard 3 axioms `[propext, Classical.choice, Quot.sound]` only), including:
  - `ProbedOrdinarySieve.lean`: unconditional master sieve reduction `unconditional_dhl_of_canonical_probed_coordPoly_rayleigh`.
  - `ChebyshevTubeAlgebra.lean`, `BackgroundSimplexPeel.lean`, `ActiveBackgroundTree.lean`: polynomial tube algebra, 45..49-site simplex peeling (`twoArrayMarginalEnergy_symChebProfile_eq`), and 1-probe active-background tree collapse (`multiSitePairing_canonCfg1..4_symCheb`).
  - `Witness49BgCert.lean`, `Witness49BgPowers.lean`, `Witness49BgCore.lean`, `Witness49BgG0..G2c.lean`, `Witness49BgDensity.lean`, `Witness49NumBg45.lean`, `Witness49NumTubes.lean` (`dca86f35f0`): exact $S = 54$ dyadic $K = 49$ witness, GMP-primitive `SInt` kernel evaluators, and certified $S_R = 88$ background density tubes `inChebTube_bgDensity49` across all $5 \times 5 \times 5$ tags.
  - `KroneckerPolyMul.lean` and `Witness49Numerator.lean` (`201b058742`): balanced-binary-tree Peano-free Kronecker polynomial convolution (`map_toIntS_fastPolyMulGuarded`, `inChebTube_sTubeMul88K`) and unconditional certified numerator lower bound `twoArrayMarginalEnergy_49_ge : (3957655 : ℝ) / 1000000 ≤ (49 : ℝ) * twoArrayMarginalEnergy α49 β49 0 F49 U49` (`verify_lean.py` and `check_submission.py` PASS).
- **[computation + argument]** Verified denominator active-tree target `< 3957655 / 4000000 = 0.98941375` (`D_val ≈ 0.988951`, leaving `+0.000462` rigorous error budget).

## Next Concrete Steps
1. Design and verify 100% theorem-backed real-space `probe1Density` and `probe2Density` cell moment enclosures (`Probe2RealEnclosure.lean`) and multi-step `oneSiteCorrStep` interpolation error propagation (`DyadicIntervalEnclosure.lean`).
2. Prove `0 < canonicalProbedThreeArrayEnergy ...` and `canonicalProbedThreeArrayEnergy ... < 3957655 / 4000000`, closing `DHL 49 2` and `BoundedPrimeGapAtMost 1 242` in `UnconditionalPrimeGap242.lean`.
3. Remove unused weaker bundled claims per `REVIEW.md`, run all Ready and prior-art checks, push to `fork`, and open the PR.
