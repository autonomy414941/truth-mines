# Certified Multi-Radius Lower Bounds for Bloch's and Landau's Constants

End-to-end Lean 4 formalization of certified multi-radius lower bounds and fundamental ordering inequalities for Bloch's constant $\mathcal{B}$, the locally univalent Bloch constant $\mathcal{B}_\infty$, the univalent Bloch–Landau constant $\mathcal{B}_u$, and Landau's constant $\mathcal{L}$.

## Background and Literature Context

For holomorphic maps $f : \mathbb{C} \to \mathbb{C}$ on the open unit disk $\mathbb{D} = \mathrm{ball}(0, 1)$ normalized by $f'(0) = 1$, Bloch (1925) proved that $f(\mathbb{D})$ always contains the univalent image of an open subdomain onto an open disk of universal positive radius, and Landau (1929) introduced the associated universal constants $\mathcal{B}$, $\mathcal{B}_\infty$, $\mathcal{B}_u$, and $\mathcal{L}$.

Classical and modern bounds on $\mathcal{B}$ include:

* **Ahlfors (1938)**: $\mathcal{B} \ge \frac{\sqrt{3}}{4} \approx 0.4330127$.
* **Bonk (1990)**: sharp real-part distortion inequality $\operatorname{Re} f'(z) \ge \frac{1 - \sqrt{3}\|z\|}{(1 - \|z\|/\sqrt{3})^3}$ for Bloch-normalized derivatives on $\|z\| < 1/\sqrt{3}$, yielding $\mathcal{B} > \frac{\sqrt{3}}{4} + 10^{-14}$.
* **Chen and Gauthier (1996)**: $\mathcal{B} \ge \frac{\sqrt{3}}{4} + 2 \times 10^{-4}$ (recorded as an open formalization target in `FormalConjectures/Wikipedia/Bloch.lean`).
* **Wikström (August 2026, `arXiv:2608.17660`)**: $\mathcal{B} > \frac{\sqrt{3}}{4} + 0.0153 \approx 0.4483127$ via an unformalized C++/Arb branch-and-bound computation over $11{,}443{,}518$ parameter boxes at a single integration radius.
* **Teng Zhang (2026)**: disproved the 1937 Ahlfors–Grunsky conjecture $\mathcal{B} = \frac{\Gamma(1/3)\Gamma(11/12)}{\sqrt{1+\sqrt{3}}\,\Gamma(1/4)} \approx 0.47186165345$ by constructing a holomorphic map showing $\mathcal{B} < 0.471861652113$.

## Main Formally Verified Results

All definitions in [`Statement.lean`](Statement.lean) match the standard Mathlib / `FormalConjectures` formulations without auxiliary axioms (`0` `sorry`, `0` `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

* **Certified rational lower bound** (`blochConstant_ge_rational`, `Claim.blochConstantCertifiedRationalBound`):
  $$\mathcal{B} \ge \frac{44841271}{100000000} = 0.44841271.$$
* **Improved radical lower bound** (`blochConstant_lower_bound_improved`, `Claim.blochConstantImprovedRadicalBound`, `blochConstant_gt_wikstrom_2026`):
  $$\mathcal{B} \ge \frac{\sqrt{3}}{4} + \frac{77}{5000} = \frac{\sqrt{3}}{4} + 0.0154 > \frac{\sqrt{3}}{4} + \frac{153}{10000},$$
  strictly improving Wikström's August 2026 lower bound $\frac{\sqrt{3}}{4} + 0.0153$.
* **Chen–Gauthier formalization target** (`blochConstant_lower_bound`, `Claim.blochConstantChenGauthierBound`):
  $$\mathcal{B} \ge \frac{\sqrt{3}}{4} + 2 \times 10^{-4}.$$
* **Ordering inequalities and induced lower bounds** (`blochConstant_nonneg`, `blochConstant_le_locallyUnivalentBlochConstant`, `locallyUnivalentBlochConstant_le_one`, `blochConstant_le_univalentBlochConstant`, `univalentBlochConstant_le_one`, `blochConstant_le_landauConstant`, `landauConstant_le_one`, `ahlfors_bloch_lower_bound`, `ahlfors_landau_lower_bound`, `locallyUnivalentBlochConstant_ge_rational`, `univalentBlochConstant_ge_rational`, `landauConstant_ge_rational`):
  $$0 < \frac{\sqrt{3}}{4} < \frac{44841271}{100000000} \le \mathcal{B} \le \mathcal{B}_\infty \le 1, \qquad \mathcal{B} \le \mathcal{B}_u \le 1, \qquad \mathcal{B} \le \mathcal{L} \le 1.$$

## Multi-Radius Proof Strategy

1. **Hyperbolic maximization and Klein-four symmetry reduction** (`le_blochConstant_of_normalized`, `le_blochConstant_of_symm_normalized`): via disk automorphisms $\phi_b(w) = (w + b) / (1 + \bar{b} w)$, extremal maximization of $(1 - \|z\|^2)\|f'(z)\|$ on a concentric subdisk, and rotational plus complex-conjugation normalization, any Bloch-constant witness reduces to a Bloch-normalized holomorphic map $G$ with $G(0) = 0$, $G'(0) = 1$, $a_2(G') = -r_2$ for $r_2 \in [0, 1]$, and $a_3(G') = u_3 + i v_3$ with $u_3, v_3 \ge 0$.
2. **Universal dual-LP third-coefficient bound and radial minorants** (`norm_taylorCoeff_three_le_of_cert`, `thirdCoeffUpper_cert`, `radial_integral_ge_affine_of_cert`): $2^{160}$-scaled biased-`Nat` dual linear-programming certificates over stereographic unit-circle test rows (`DualCertificate.lean`) bound $\|a_3(G')\| \le \frac{33}{10}$ universally and produce rigorous affine lower bounds on radial real-part integrals and directional derivatives, with analytic Cauchy tail bounds beyond truncation degree $K = 220$.
3. **Four-strip multi-radius partition over $\|a_3(G')\| \in [0, 33/10]$**:
   * **Inner strip** (`InnerStripCert.lean`, $\|a_3\| \in [0, 11/50]$, integration radius $r = \frac{1467}{2500} = 0.5868$): closed-form analytic center shift (`schlicht_disk_of_analytic_strip_cert`, requiring zero 3D branch-and-bound boxes) paired with three radial positivity slice chains proving $\operatorname{Re} G'(z) > 0$ on $\mathrm{ball}(0, r)$.
   * **Low-mid strip** (`LowMidStripCert.lean`, $\|a_3\| \in (11/50, 9/20]$, radius $r = \frac{5841}{10000} = 0.5841$): closed-form analytic center shift paired with three radial positivity slice chains.
   * **High-mid strip** (`HighMidStripCert.lean`, $\|a_3\| \in (9/20, 39/50]$, radius $r = \frac{2904}{5000} = 0.5808$): $2^{40}$-scaled fixed-point 3D `(r₂, u₃, v₃)` primal branch-and-bound tree (`PPrimalTree`) with 8-octant Chebyshev unit-circle arc trees (`schlicht_disk_of_tree_strip_cert`), two radial positivity chains, and four integral-minorant triples.
   * **Outer strip** (`OuterStripCert.lean`, $\|a_3\| \in (39/50, 33/10]$, radius $r = \frac{28867513}{50000000} < \frac{1}{\sqrt{3}}$): positivity $\operatorname{Re} G'(z) > 0$ directly from Bonk's distortion theorem (`bonk_re_pos`), combined with a 3D `PPrimalTree` certificate over twelve integral-minorant triples.

## Certificate encoding

The point and integral checks use one outward-rounded power recurrence
(`buildPowerDList`). The initial power is $1$ or $r$, and the divisor at
degree $k$ is $1$ or $k+1$, respectively. Nine bisections on the thousandths grid
select the radii for `buildCauchyTableAux`, comparing the exact integer
denominators at adjacent grid points. The equality `certBTable_eq` checks that
the recurrence succeeds. Each group of up to eight dual rows stores the
exact stereographic parameters and dyadic weights. See `RowSpec.fromBlocks`
in [SharedCertData](SharedCertData.lean) for the field layout.

Each primal subtree has a type fixing the six dyadic endpoints of its
domain. `PPrimalTree.fromWords` reads a preorder traversal one hexadecimal
digit at a time, low end first. Digits 0–2 split the corresponding axis,
3 reads one box word, 4–5 exclude the lower and upper bands and 6–C
specify linear cuts. The first three 40-bit fields of a box word store
the first coordinate, the absolute value of the nonpositive second
coordinate and the radius. Remaining bits encode eight octants in order.

On each octant start at $[0,3/4]$. A low bit of zero splits the arc.
Low bits `01` reuse the previous minorant index (initially zero), while
`11` reads a new six-bit index. The depth bound is nine. Integer Newton
steps propose transverse endpoints. The kernel checks both square
inequalities, both minorant bounds and coverage on the reconstructed
trees via `decide +kernel`. The `PrimalShard` split operations combine
the verified subtrees. No correctness assumption on the encoding or the
Newton steps is required.

## Architecture (20 Modules)

| Module | Contents |
| --- | --- |
| [`Statement.lean`](Statement.lean) | Public definitions (`blochConstant`, `locallyUnivalentBlochConstant`, `univalentBlochConstant`, `landauConstant`) and the six settled `Claim.*` lower-bound propositions |
| [`Definitions.lean`](Definitions.lean) | Disk-inclusion geometry and baseline orderings $0 \le \mathcal{B} \le \mathcal{B}_u, \mathcal{L} \le 1$ |
| [`HyperbolicReduction.lean`](HyperbolicReduction.lean) | Disk automorphisms `diskAut`, Bloch derivative normalization `IsNormalizedBlochDeriv`, univalence criterion `schlicht_disk_of_pos_re_deriv`, and Ahlfors's $\frac{\sqrt{3}}{4}$ lower bounds (`ahlfors_bloch_lower_bound`, `ahlfors_landau_lower_bound`) |
| [`BonkDistortion.lean`](BonkDistortion.lean) | First-principles proof of Bonk's 1990 real-part distortion theorem (`bonk_re_lower_bound`, `bonk_re_pos`) on $\mathrm{ball}(0, 1/\sqrt{3})$ |
| [`TaylorBounds.lean`](TaylorBounds.lean) | Cauchy Taylor-coefficient estimates (`norm_taylorCoeff_le`, `norm_taylorCoeff_two_le_one`), directional real-part series, and 3D rotational/conjugation reduction (`le_blochConstant_of_symm_normalized`) |
| [`CertCore.lean`](CertCore.lean) | Kernel-reducible `Nat`/`Int` evaluators: $2^{160}$ biased dual-LP row accumulators, Cauchy tail tables, slice-chain positivity checkers, and $2^{40}$ fixed-point `PVal` / `PPrimalTree` / `POctantTrees` checkers, compact arc decoding and checked subtree composition |
| [`DualCertificate.lean`](DualCertificate.lean) | Soundness of biased-`Nat` dual-LP evaluation (`evalRowsBiasedCached_sound`), `norm_taylorCoeff_three_le_of_cert`, `radial_integral_ge_affine_of_cert`, `schlicht_disk_of_analytic_strip_cert`, and `checkSliceChainCached_sound` |
| [`PrimalTree.lean`](PrimalTree.lean) | Soundness of `PVal` interval arithmetic, 8-octant unit-circle arc covers (`checkPOctantTrees_sound`), 3D primal branch-and-bound (`checkPPrimalTree_sound`), and `schlicht_disk_of_tree_strip_cert` |
| [`SharedCertData.lean`](SharedCertData.lean) | Target rational radius $44841271 / 100000000$, degree-$220$ Cauchy tail table (`certSden_eq`, `certBTable_eq`), and universal $\|a_3\| \le 33/10$ dual certificate (`thirdCoeffUpper_cert`) |
| [`InnerStripCert.lean`](InnerStripCert.lean) | Inner-strip ($\|a_3\| \le 11/50$, $r = 1467/2500$) radial positivity slice chains (`InnerOrigin`, `LowerMid`, `Central`) and analytic-center certificate |
| [`LowMidStripCert.lean`](LowMidStripCert.lean) | Low-mid-strip ($\|a_3\| \in (11/50, 9/20]$, $r = 5841/10000$) radial positivity slice chains (`InnerOrigin`, `LowerMid`, `Central`) and analytic-center certificate |
| [`HighMidPositivity.lean`](HighMidPositivity.lean), [`HighMidMinorants.lean`](HighMidMinorants.lean), [`HighMidStripCert.lean`](HighMidStripCert.lean) | High-mid-strip ($\|a_3\| \in (9/20, 39/50]$, $r = 2904/5000$) positivity chains (`InnerOrigin`, `LowerMid`), minorant triples (`Primary`, `Boundary`, `NearSteep`, `MidSteep`), and 3D `PPrimalTree` certificate |
| [`OuterSteepMinorants.lean`](OuterSteepMinorants.lean), [`OuterWideMinorants.lean`](OuterWideMinorants.lean), [`OuterTailMinorants.lean`](OuterTailMinorants.lean), [`OuterStripCert.lean`](OuterStripCert.lean) | Outer-strip ($\|a_3\| \in (39/50, 33/10]$, $r = 28867513/50000000$) minorant triples (`Primary`, `Boundary`, `NearSteep`, `MidSteep`, `FarSteep`, `Moderate`, `Broad`, `Wide`, `Positive`, `FarPositive`, `Extreme`, `OuterTail`) and 3D `PPrimalTree` certificate |
| [`MainTheorem.lean`](MainTheorem.lean) | Assembly of all four strips into `blochConstant_ge_rational`, `blochConstant_lower_bound_improved`, `blochConstant_gt_wikstrom_2026`, `blochConstant_lower_bound`, and induced bounds on $\mathcal{B}_\infty, \mathcal{B}_u, \mathcal{L}$ |
| [`Solution.lean`](Solution.lean) | Exports machine-checked proofs for all six `Claim.*` declarations in `Statement.lean` |
