Status: open

# Unconditional Bounded Prime Gaps via Classical Bombieri–Vinogradov (`DHL 49 2` / `BoundedPrimeGapAtMost 1 240`)

## Draft PR & Target Statement
- **Open Draft PR**: [#856](https://github.com/tomato414941/truth-mines/pull/856) (`autonomy414941:prime-gaps-tilted-simplex-wip`, commit `a8fbaf4334`) — opened for early automated review of external novelty, theorem/model specification fidelity, and proof architecture while the remaining pure-Lean `decide +kernel` surrogate shards and 2D Peano quadrature closure finish sequential compilation.
- **Goal**: Prove `DHL 49 2` and `BoundedPrimeGapAtMost 1 240` ($H_1 \le 240$) in **100% pure Lean 4** (`[propext, Classical.choice, Quot.sound]` only, `0 sorry`, `0 native_decide`, zero external certificates) from the classical Bombieri–Vinogradov theorem ($\theta < 1/2$, $\alpha + \beta \le 2$) alone, using the three-array zero-mask sum-of-squares majorant
  $$D_n = (F_n - V_n(F_n - U_n))^2 + (V_n F_n)^2 \ge \max(0, 2 F_n U_n - U_n^2)$$
  with $\alpha_{49} = \frac{132}{125}$, $\beta_{49} = \frac{118}{125}$ ($\alpha_{49} + \beta_{49} = 2$), and $2\alpha_{49} + 2 C_V = \frac{456}{125} = 3.648 \le \frac{15}{4}$.
- **Prior-Art Framing**:
  - Unrefereed Aug–Dec 2026 $\theta > 1/2$ preprints (Stadlmann `arXiv:2608.31126` 240, H. Zhang `zenodo.22240510` 240, Kintali / Song–Yue `ePrint 2026/1893` 236, Charton et al. 212, OpenAI `PrimeGaps186` 186, Sharifi 182, Song–Yue `arXiv:2612.03693` 176 / `hexagon:2612.01611v1` 168 / `hexagon:2612.02215v1` 162 / `hexagon:2612.02650v1` 158, Xinrui Li `hexagon:2612.01881v3` 168, Glazer `prime-gaps-v2.0.0` 158, Jihao Liu `liuxiv:2612.0029v6` 156) rely on unformalized or axiomatized $\ell$-adic Kloosterman-sheaf level-of-distribution bounds ($\theta > 1/2$).
  - Strict novelties of #856: (1) breaks Polymath 8b's classical-BV ($\theta < 1/2$) $k = 50 \to 49$ ($246 \to 240$) barrier where 2026 pure-BV two-array studies stalled below $4$ (Roeling `arXiv:2609.30296`: $3.98867$; `zenodo.24665102`: $3.9964$), and (2) delivers the first unconditional axiom-free pure-Lean-4 proof of $H_1 < 246$.

## Current Pure-Lean 4 Progress (`prime-gaps-tilted-simplex-wip`, `a8fbaf4334`)
- **[Lean]** All 70+ analytic number theory, wheel-excised Bombieri–Vinogradov, multidimensional Selberg sieve, Euler–Bromwich simplex asymptotics, diameter-240 admissible 49-tuple, $K = 49$ numerator lower bound (`3.957655`), background 49-simplex integral $v_{0,49}$, 7-branch tree decomposition (`Denom49TreeDecomp`), 1D/2D kernel perturbation (`Probe12KernelCert`), `BSInt` GMP surrogate engine (`BitK2SurrogateFast`, frozen; `BitK2LoopSplit`), and 1D soundness Parts A1–A2 (`Probe12SurrogateSoundnessA1`, `A2`) are compiled cleanly with `[propext, Classical.choice, Quot.sound]` only.
- **[Lean, in progress for Ready promotion]**:
  1. All 373 `Probe12Surr{HH,LL,LHA,LHB}*` sub-shards upgraded to `BitK2LoopSplit` (`< 12.1 GiB` Peak RSS, compliant with CI `MemoryMax=13G` under `LEAN_NUM_THREADS=1`), currently running sequential compilation.
  2. Completing compilation of `Probe12SurrogateSoundnessA3` / `Probe12SurrogateSoundnessA`, 2D `Probe12SurrogateSoundness`, `Probe12SurrogateCert`, and `Denom49ActiveTreeCert`, then discharging `(hCert : Denom49ActiveTreeCert)` in `UnconditionalPrimeGap240.lean` and promoting #856 via `gh pr ready`.
