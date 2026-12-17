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
- **[Lean + computation]** Benchmarked 2-level 2D Kronecker matrix convolution (`d = 10`, max list length $\le 1,024$, supporting up to $512 \times 512$ grids including $N_{\mathrm{sub}} = 396$) in Lean 4 (`decide +kernel`): `8.73s` total, `4.04 GiB` peak RSS.
- **[argument + computation]** Derived and Laplace-verified 1D dimension-reduction identities for `probe2KernelC`:
  - `conv1Dx + conv1Dy` terms inside `probe2H2dC` cancel identically to `0` on $[0, \infty)^2$, reducing `probe2H2dC` to $-\frac{1}{2}(e \otimes b' + e' \otimes b)$ and `L3_cdiag` to a 1D integral.
  - `L1` `conv2D`, `L2_cdiag`, and `L4_part2` all collapse analytically to 1D polynomial integrals on $[0, c_{\min}]$.
  - Measured upper-triangle $0 \le Y \le X \le \alpha_{49}$ derivatives of `probe2Density` on the $N_{g,m} = 198$ vertex grid: $\max(|D_x^2|, |D_y^2|) = (7.50, 6.28)$ for `(H, H)`, $(3.10, 3.36)$ for `(L, L)`, $(4.52, 3.99)$ for `sym(L, H)`; $\max(|D_x^3|, |D_y^3|) = (414.2, 392.8)$ for `(H, H)`, $(176.6, 242.9)$ for `(L, L)`, $(269.0, 193.1)$ for `sym(L, H)`.
  - Precomputed Lean-synced $N_{g,m} = 198$ ($N_{\mathrm{sub}} = 396$, $h_h = 1/375$) base & $D^3$/IBP tensors ($v_0 = 1.0444153610$) and 1D-FFT collapse of the one-sided IBP jump line bound.

## Next Concrete Steps
1. Finish the 3-second $N_{g,m} = 198$ 5-branch tree verification from the precomputed base tensors and export the exact integer $S$-scaled certificate tables.
2. Implement, compile, and push `Probe2RealEnclosure.lean` using the 1D-collapsed `probe2KernelC` identities (`probe2H2dC` cancellation, 1D tent/quadratic reductions) and half-cell 12-moment + $L^1$ enclosures.
3. Implement, compile, and push `DyadicIntervalEnclosure.lean` + `UnconditionalPrimeGap242.lean` (`DHL 49 2` and `BoundedPrimeGapAtMost 1 242`), strip unused weaker claims per `REVIEW.md`, run all Ready and prior-art gates, and open the PR.
