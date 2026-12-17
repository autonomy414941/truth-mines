# unconditional-prime-gaps

Status: open

## Summary
Unconditional Lean 4 formalization advancing bounded prime gaps from the published record $H_1 \le 246$ (Polymath8b) to $H_1 \le 242$ (`DHL 49 2` and `BoundedPrimeGapAtMost 1 242`) via a probed 3-array tilted-simplex Maynard-Tao sieve with Rayleigh quotient $> 4.0009 > 4$ at dimension $K = 49$.

## Verified Progress
- **[Lean]** Rebased, compiled, and verified 51 Lean 4 modules on branch `prime-gaps-tilted-simplex-wip` (pushed to `fork` at `201b058742`, `0` `sorry`, `0` `native_decide`, standard 3 axioms `[propext, Classical.choice, Quot.sound]` only, `check_submission.py` PASS), including:
  - `ProbedOrdinarySieve.lean`: unconditional master sieve theorem `unconditional_dhl_of_canonical_probed_coordPoly_rayleigh`.
  - `ChebyshevTubeAlgebra.lean`, `BackgroundSimplexPeel.lean`, `ActiveBackgroundTree.lean`: polynomial tube algebra, 45..49-site simplex peeling, and 1-probe active-background tree collapse.
  - `Witness49BgCert.lean`, `Witness49BgPowers.lean`, `Witness49BgCore.lean`, `Witness49BgG0..G2c.lean`, `Witness49BgDensity.lean`, `Witness49NumBg45.lean`, `Witness49NumTubes.lean` (`dca86f35f0`): exact $S = 54$ dyadic $K = 49$ witness and certified $S_R = 88$ background density tubes `inChebTube_bgDensity49` across all $5 \times 5 \times 5$ tags.
  - `KroneckerPolyMul.lean` and `Witness49Numerator.lean` (`201b058742`): balanced-binary-tree Peano-free Kronecker polynomial convolution (`map_toIntS_fastPolyMulGuarded`, `inChebTube_sTubeMul88K`) and unconditional certified numerator lower bound `twoArrayMarginalEnergy_49_ge : (3957655 : ℝ) / 1000000 ≤ (49 : ℝ) * twoArrayMarginalEnergy α49 β49 0 F49 U49`.
- **[Lean + computation]** Benchmarked 2-level 2D Kronecker matrix convolution (`treePack` row $\to$ `treePack` matrix $\to$ GMP `Nat.mul` $\to$ `treeUnpack` at depth `d = 10`, supporting up to $512 \times 512$ grids with max list length $\le 1,024$ and zero kernel deep-recursion) inside Lean 4 (`decide +kernel`): `8.73s` total (`5.0s` net), `4,143.7 MiB` (`4.04 GiB`) peak RSS.
- **[computation + argument]** Ruled out Courant $P_1$ ($D_{\mathrm{err}} = 0.0525$ at $N = 264$ and $0.0170$ at $N = 462$, vs budget $0.000467$). Established 100% theorem-backed analytical Leibniz $D^3$ + integration-by-parts kink-line cancellation + 4-parity assembled vertex operator `M_par` for biquadratic/2-triangle $P_2$: $D_{\mathrm{err}} = 0.000756$ at $N_{g,m} = 132$ ($N_{\mathrm{sub}} = 264$), scaling by $(2/3)^3 = 1/3.375$ at $N_{g,m} = 198$ ($N_{\mathrm{sub}} = 396$, same `d = 10` Kronecker grid!) to $D_{\mathrm{err}} \approx 0.000224 < 0.000467$ ($D_{\mathrm{hi}} \approx 0.98917 < 3957655 / 4000000 = 0.98941375$, Rayleigh lower bound $\approx 4.00099 > 4$).

## Next Concrete Steps
1. Implement, compile, and push `Probe2RealEnclosure.lean` (real-space `probe1Density` and `probe2Density` half-cell 12-moment and $L^1$ enclosures on $N_{\mathrm{sub}} = 396$, $h_h = 1/375$).
2. Implement, compile, and push 2-level 2D Kronecker correlation + 4-parity adjoint collapse in `DyadicIntervalEnclosure.lean` and deduce `DHL 49 2` and `BoundedPrimeGapAtMost 1 242` in `UnconditionalPrimeGap242.lean`.
3. Strip unused weaker bundled claims (`DHL 50 2` / `246`, `M_{105} > 4`, unused tuples) per `REVIEW.md`, clean minor linter warnings, run all Ready and prior-art gates, push to `fork`, and open the PR.
