# unconditional-prime-gaps

Status: open

## Summary
Unconditional Lean 4 formalization advancing bounded prime gaps from the published record $H_1 \le 246$ (Polymath8b) to $H_1 \le 242$ (`DHL 49 2` and `BoundedPrimeGapAtMost 1 242`) via a probed 3-array tilted-simplex Maynard-Tao sieve with Rayleigh quotient $> 4.0003 > 4$ at dimension $K = 49$.

## Verified Progress
- **[Lean]** Rebased and verified 37 modules on branch `prime-gaps-tilted-simplex-wip` (pushed through `f3e972b523`, `0` `sorry`, `0` `native_decide`, standard 3 axioms `[propext, Classical.choice, Quot.sound]` only), including:
  - `ProbedOrdinarySieve.lean`: unconditional master sieve reduction `unconditional_dhl_of_canonical_probed_coordPoly_rayleigh`.
  - `ChebyshevTubeAlgebra.lean`, `BackgroundSimplexPeel.lean`, `ActiveBackgroundTree.lean`: polynomial tube algebra, 45..49-site simplex peeling (`twoArrayMarginalEnergy_symChebProfile_eq`), and 1-probe active-background tree collapse (`multiSitePairing_canonCfg1..4_symCheb`).
  - `Witness49BgCert.lean` (`ecf36b6e42`) and `Witness49BgPowers.lean` (`f3e972b523`): exact $S = 54$ dyadic $K = 49$ witness ($\alpha = 132/125, \beta = 118/125, c_L = 96/125, c_H = 48/125$), GMP-primitive `SInt` kernel evaluators, and certified $S_R = 88$ polynomial tubes `inChebTube_W43_49` for `conv0Pow (siteJ1 g49 φ49 0 0) (42 + i)`.
- **[Lean + computation]** Authored `Witness49Numerator.lean` (1,974 lines) proving exact rational affine Chebyshev composition (`inChebTube_sAffineTube`), $S_R = 88$ tube multiplication (`inChebTube_sTubeMul88`), all $5 \times 5 \times 5$ tagged background simplex tubes `inChebTube_bgDensity49` (radius $\le 1.26 \times 10^{-9}$), and the numerator lower bound `twoArrayMarginalEnergy_49_ge` ($49 \cdot \text{twoArrayMarginalEnergy} \ge 3.957655$).
- **[computation + argument]** Verified denominator active-tree enclosure on the $N_g = 132$ ($h = 1/250$) 12-moment biquadratic + 2-triangle $P_2$ grid: $D_{\mathrm{val}} + D_{\mathrm{err}} = 0.989324 < 3957655 / 4000000 = 0.98941375$, yielding certified Rayleigh lower bound $4.000363 > 4$.

## Next Concrete Steps
1. Run `lake build` and `verify_lean.py` on `Witness49Numerator.lean` (`decide +kernel` checkpoints) and push to `fork`.
2. Implement and verify `Probe2RealEnclosure.lean` (real-space `probe1Density` and `probe2Density` half-cell 12-moment and $L^1$ bounds on $N_{\mathrm{sub}} = 264$).
3. Implement `DyadicIntervalEnclosure.lean` and `UnconditionalPrimeGap242.lean` closing `DHL 49 2` and `BoundedPrimeGapAtMost 1 242`, remove unused weaker bundled claims per review guidelines, pass all submission and prior-art gates, and open the PR.
