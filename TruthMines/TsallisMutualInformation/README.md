# Order-1/2 Tsallis Mutual Information Campaign (`Conjecture 3.11` of `arXiv:2612.11578`)

## Problem Statement and Prior-Art Boundary

**Conjecture 3.11** of Javanmard, Mirrokni, and Woodruff (*A Proof of the Symmetric q-Stability Conjecture for Boolean Functions on [1/2, 9]*, `arXiv:2612.11578`, December 2026):

For any finite coordinate set $\iota$, correlation $\rho \in [-1, 1]$, crossover probability $d(\rho) := \frac{1 - |\rho|}{2}$, binary order-$1/2$ Tsallis entropy $b(p) := 2(\sqrt{p} + \sqrt{1 - p} - 1)$, and arbitrary-bias Boolean function $g : (\iota \to \mathrm{Bool}) \to \{0, 1\}$ ($f = 2g - 1 \in \{-1, 1\}$),

$$I_{1/2}^{\mathrm{Tsallis}}(g(X); Y) := b(\mathbb{E}[g]) - \mathbb{E}[b(T_\rho g)] \le b(1/2) - b(d(\rho)) \iff D(\mathbb{E}[f]) - \mathbb{E}[D(T_\rho f)] \le \sqrt{2} - D(\rho),$$

with **strict equality for $0 < |\rho| < 1$ if and only if $g$ is a coordinate dictator or anti-dictator**.

### Prior Literature vs. New Mathematical Advances in This Campaign
* **Known prior art**:
  1. The General Unbalanced Courtade–Kumar inequality $I(g(X); Y) \le \ln 2 - h_2(d(\rho))$ is known in the literature (Samorodnitsky `[26]`; Eldan–Mikulincer–Raghavendra; cited as Theorem 3.3 of `arXiv:2612.11578`). Here it appears solely as a machine-checked corollary of our relative-convexity factorization $h_2 = \Psi \circ s_1$ (Lemma 3.8).
  2. Theorem 3.10 of `arXiv:2612.11578` proved Conjecture 3.11 only in the high-correlation regime **$|\rho| \ge 9/10$** via the Gaussian isoperimetric lower profile $S_{\mathrm{iso}}$.
* **Genuinely open target & Phase 2 advance**:
  Conjecture 3.11 is **open in the literature for all $0 < |\rho| < 9/10$**. In Phase 2, we break below the $|\rho| = 9/10$ barrier all the way down to **$|\rho| = 5/7 \approx 0.714285 < 3/4 = 0.75$** (`HighCorrelation/{Cells,ClosureCerts,BaseCerts}.lean` + `HighCorrelation.lean`) by subdividing bands `3` and `4` ($D(|\rho|) \in [1.2000, 1.3050]$) into five sub-cells (`hcCell 3 .. hcCell 8`) with refitted degree-14 asymmetric profiles whose dual-symmetrized even parts $S_{\mathrm{even}}(c, m)$ simultaneously satisfy `(S2)` profile positivity, `(S3)` Bernstein closure on $\Omega$, `(S4)` 3-coordinate interval base positivity, and the Proposition A.1 cap $(r_1 - 1)(1 - S_{\mathrm{even}}(c, m)) \le \sqrt{2} - D(m)$ (`certCap_0..8`), while tracking **full strict order-$1/2$ Tsallis dictator uniqueness** via `strict_profile_criterion_implies_conjecture` and `DDeficit_lt_of_anchor_and_dissipation` in `Reductions.lean`.

## Remaining Relay Roadmap (Phase 3)

1. **Cap-bridge assembly & near-1 tail $|\rho| \in [31/32, 1)$**: connect `certCap_0..8` via `checkPT_sound` and `phi_facts` ($m^2 = 4 w(2-w)(1-w)^2$ on $w = \phi(m) \in [0, 3/10]$) to `strict_profile_criterion_implies_conjecture` on $|\rho| \in [5/7, R_{\mathrm{upper}}]$, and close the near-1 tail $|\rho| \in [31/32, 1)$ via our degree-14 polynomial geometric-mean profile replacing the transcendental $S_{\mathrm{iso}}$ lookup table.
2. **Moderate and low correlation $|\rho| \in (0, 5/7]$**: combine biased differential continuation / asymmetric profile extensions across $[1/\sqrt{3}, 5/7]$ with hypercontractive $L^4$/$L^6$ and sub-Gaussian level-1 moment dissipation (`centered_T_pow_four_le`, `centered_T_pow_six_le`, `level_one_pow_le_of_isZeroOne`, `DDeficit_lt_of_anchor_and_dissipation`) on $(0, 1/\sqrt{3}]$ (`1/√3 ≈ 0.5773`, `1/√5 ≈ 0.4472`).
