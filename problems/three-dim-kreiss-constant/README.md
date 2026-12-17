# three-dim-kreiss-constant

Status: open

## Summary
Settling the exact three-dimensional arbitrary-norm Kreiss matrix constant $C(3) = 27/4 = 6.75$ (and norm-specific constant $C_{\|\cdot\|}(E) = 27/4$ on every $3$-dimensional complex normed space $E$), strictly improving Spijker's (*BIT* 31, 1991, 551-555) standing bound $C(3) \le 3e \approx 8.154845$.

## Verified Progress
- **[Lean]** Compiled with zero warnings and zero `sorry`, and pushed four modules on branch `three-dim-kreiss-constant` (`93000174f1`):
  - `Defs.lean`: cubic annihilation predicate `IsAnnihilatedByCubic`, `ConjSpace` conjugation symmetry, `isKreissBounded_unit_smul`, `dividedDiff3` identities, and exact 2-point / 3-point resolvent interpolants (`cubic_resolvent_two_point`, `cubic_resolvent_three_point`).
  - `SecondPower.lean`: unconditional sharp second-power theorem `norm_sq_le_twentySeven_div_four` ($\|A^2\| \le \frac{27}{4} K$ on any complex Banach space).
  - `NilpotentLowerBounds.lean`: dual-functional shift construction proving $\frac{27}{4} \le C_{\|\cdot\|}(E)$ whenever $\dim_{\mathbb{C}} E \ge 3$ and $\frac{27}{4} \le C(3)$.
  - `LargeU.lean`: complete pure-analytic theorem `norm_pow_le_of_large_u` proving $\|A^k\| \le \frac{27}{4} K$ for all $k \ge 3$ and $u = k(1 - \rho)/\rho \ge 28$ across all root configurations (`ZeroProbeNewton` for $3 \le k \le 200$ and $u \ge 0.15 k$; ray interpolation and constant-sum exterior reflection `reflProbe` for $k \ge 200, 28 \le u < 0.15 k$).
- **[argument + computation]** Unbounded exterior regime ($d_c \ge 14.0$, $u \in [0, 28]$, all $k \ge 7$ across 45 bands; note $d_c \le 2k \le 12 < 14$ is vacuous for $3 \le k \le 6$):
  - Verified ablated dyadic solver with `fails = 0` in `139,458` nodes (`T3`: `2,004`, `T1`: `111,950`, `T2`: `25,504`, `25.3s`), with `dab_sinc_hi` removed and `zx_y_ov_zx_zy_band` simplified to a single law-of-cosines ratio bound.
- **[argument + computation]** Compact core regime ($d_c \le 14.0$, $u \in [0, 28]$, all $k \ge 3$ across $k = 3..36$ single-$k$ polynomial `Jet3` with $g_{rt} = 0$ plus 15 multi-$k$ bands $[37, 39]..[681, \infty)$ using pure `den_seg = 1 - um` and metric pre-filtering):
  - Verified `fails = 0` across all regimes; note `g_rt` must be passed locally rather than stored in a shared global when running multi-threaded C++ generation.

## Next Concrete Steps
1. Emit fixed-point (`S = 65536`, `S_pow = 2^24`) chunked `Nat` bit-stream certificates (`CubicCertDefs.lean`, `CubicExteriorCert.lean`, `CubicCompactCert1.lean`..`CubicCompactCert4.lean`) and compile all via `decide +kernel`.
2. Formalize certificate soundness and root/symmetry WLOG reduction in `CubicSharpBanach.lean`, assemble `Main.lean`, `Questions.lean`, and `README.md`, pass all build/verification/prior-art gates, and open the Ready PR.
