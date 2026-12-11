# Non-Geometric Subspace, Single-Approximation Roth, and Multi-Center Padé Reductions and Obstructions

This package (`TruthMines.SubspaceMultiCenterPadeBarriers`) investigates the non-geometric Diophantine
approximation block (§10 of *Forty-one statements*) from the 41 Lean 4 statement files publicly
released by Levent Alpöge on December 7, 2026, together with multi-center `{0, 1, ∞}` Hermite–Padé
determinantal mechanisms.

## Main Formalized Results

1. **Exact Global Product-Formula Deduction of All-Number-Field Linear Weak `abc` from
   `EffectiveSubspace.Statement` & Base-Field Exponent-Collapse Obstruction**
   (`EffectiveSubspaceWeakAbc.lean`):
   - `effectiveSubspace_implies_numberField_linear_weak_abc`: formalizes Alpöge's
     `EffectiveSubspace.Statement` (`exists_hyperplane_of_singleBound`) verbatim and proves via an
     exact global Product-Formula identity (`leftHandSide (abcForms K) T fI fF ![z, 1] * mulHeight₁(z)^3 = 1`
     on the variable support `T = abcFinSupport z hz0 hz1` with `listHeight (abcForms K) = 0`) and
     projective exclusion of bounded-height hyperplanes (`affineHeight y ≤ 144 < 1000 ≤ singleBound 2 3 [K:ℚ] n`)
     that `EffectiveSubspaceStatement` unconditionally implies
     $$h_K(z) \le \mathrm{singleBound}(2, 3, [K : \mathbb{Q}], 0) \cdot \bigl(1 + \log |\mathrm{discr}(K)| + [K : \mathbb{Q}] \cdot \mathrm{logarithmicRadical}(z)\bigr)$$
     for **every** algebraic number field $K$ and **every** $z \in K \setminus \{0, 1\}$.
   - `baseField_subspace_rational_exponent_collapse` and
     `baseField_subspace_roth_form_leftHandSide_collapse`: proves by Bézout's identity and
     archimedean embedding invariance that embedding a coprime rational pair
     `x_K = ![(p : K), (q : K)]` into a degree-$d$ extension $K$ preserves
     `affineHeight x_K = log max(|p|, q)` while evaluating `rothBaseForms α = (![1, 0], ![0, 1], ![1, -α])`
     with `T = ∅` and frame `![1, 2]` at a target infinite place $w_0$ (and `![0, 1]` at $w \ne w_0$)
     gives the exact normalized product
     `leftHandSide = (min(|p|, q) / max(|p|, q)) ^ (d - w₀.mult) * ((q / max(|p|, q)) ^ 2 * w₀(p / q - α)) ^ w₀.mult`,
     so at a real place `w₀.mult = 1` with `c₀ * max(|p|, q) ≤ min(|p|, q)` the Subspace decay
     hypothesis requires `c₀ ^ (d + 1) * w₀(p / q - α) ≤ max(|p|, q) ^ (-d * (2 + 1 / (n + 1)))`.

2. **Galois-Orbit Multiplicity Multiplication & Single-Point Jet Exponent Barrier for `EffectiveRoth`**
   (`SinglePointGaloisSiegelBarrier.lean`):
   - `galois_irreducible_pow_dvd_of_rootMultiplicity` and `single_point_galois_jet_exponent_barrier`:
     formalizes Alpöge's `EffectiveRoth.Statement` verbatim and proves that any nonzero integer
     polynomial jet $G \in \mathbb{Z}[X]$ (such as any Wronskian derivative $D^{(j)}(P \circ \Phi)$
     of a multivariate auxiliary polynomial pulled back along a $\mathbb{Q}$-polynomial curve)
     of degree $\le D_{\mathrm{rem}}$ vanishing at a real root $\alpha$ of an irreducible
     $f \in \mathbb{Q}[X]$ to order $\ge M_{\mathrm{rem}} \ge 1$ satisfies $f^{M_{\mathrm{rem}}} \mid G$
     in $\mathbb{Q}[X]$, forcing $\deg(f) \cdot M_{\mathrm{rem}} \le D_{\mathrm{rem}}$ and
     trapping the single-point Liouville–Taylor exponent ratio at $D_{\mathrm{rem}} / M_{\mathrm{rem}} \ge \deg(f)$.

3. **Placewise `{0, 1, ∞}` Cusp Disjointness, Multi-Center Jet Additivity, and Conditional
   Numerical Saddle-Point Inequality** (`MultiCenterPadeCuspBarrier.lean`):
   - `cusp_proximity_pairwise_disjoint_nonarch`, `cusp_proximity_pairwise_disjoint_arch`: proves that
     proximity neighborhoods to `{0, 1, ∞}` are pairwise disjoint at every finite and infinite place.
   - `multicenter_coprime_jet_dvd`: proves by pairwise coprimality across $k$ distinct centers that
     simultaneous jet vanishing adds polynomial degrees (`∑ j, M j ≤ P.natDegree` for `P ≠ 0`).
   - `multicenter_hermite_pade_saddle_point_barrier`: proves the conditional real-variable
     saddle-point inequality `min(1/6, c₀/4) * (W / log W) ≤ G_net` from the numerical hypotheses
     `∑ j, G j ≤ G_net`, `∑ j, (α j / 4) * exp(α j * m / 3) ≤ rowRatio`, and
     `(t + G_net) / (m + 1) + c₀ * rowRatio ≤ ∑ j, α j * G j`.

4. **Exact Height-6 / Height-9 Tower, Grzegorczyk–Ackermann `jump`, and Pure-`Derivation`
   `LogForms` Cotangent-Spanning Engine** (`TowerAndStepanovCotangent.lean`):
   - `tower_six_le_constantZero`, `tower_nine_le_subspace_composition`, `iterate_self_le_jump`:
     formalizes verbatim the shared `constantZero` (`derivativeConstant`) and Schmidt–Roth multi-point
     tower spine from `FueterPolyaConjecture.lean` and `EffectiveFaltingsCosets.lean`, proving
     `tower 6 (k + 4) ≤ constantZero k`, `tower 9 (N * (t + 1)) ≤ kappa31 constantZero blockSize (kappa16 N q d t)`,
     and `G^[b] b ≤ jump G b`.
   - `logCotangent_spanning_derivation_eq_on_mvPolynomial`: proves that `LogForms.Spanning` makes
     logarithmic 1-form evaluation injective on `Derivation k L L` across the coordinate polynomial
     algebra `k[x₀, ..., xᵣ]`.

5. **Multivariate Roth–Dyson Index Concentration & Logarithmic-in-Degree Variable Threshold**
   (`MultivariateIndexConcentration.lean`):
   - `cosh_le_exp_two_sq`, `card_subthresholdBox_le`, `multivariate_siegel_beats_galois_degree`:
     proves that while $m = 1$ variable is trapped by Galois conjugacy at $D \ge e M$, across
     `Fin m → Fin (D + 1)` exponential index concentration shrinks the sub-threshold multi-index set
     to $\le (D + 1)^m \exp(-m (1/2 - \vartheta)^2 / 2)$, so $m > 2 \log e / (1/2 - \vartheta)^2$
     suffices for $e \cdot \#\mathrm{subthresholdBox} < (D + 1)^m$ — explaining the polylogarithmic
     `log₂(e * (n + 1))` degree dependence of `rothExplicitThreshold e n` in `EffectiveRoth.lean`.

## Prior Work and Attribution

- **Levent Alpöge**, *41 Lean 4 statement files* (public release, Dec 7, 2026), archived at
  https://huggingface.co/datasets/nielsr/alpoge-lean-statements and compiled in
  https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf: primary source
  for `EffectiveSubspace.lean` (`singleBound`, `exists_hyperplane_of_singleBound`) and
  `EffectiveRoth.lean` (`rothExplicitThreshold`).
- **Structural analysis note**, *Forty-one statements*,
  https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf
  (§10 *The Roth block*, pp. 10–12): documents the linear-in-`T` variable-support specialization over
  `ℚ` (`Carbon`'s observation, eq. (23)), the base-field `K` vs. `K̄` linear-form typing in
  `EffectiveSubspace.lean`, and the polynomial-in-degree threshold exponent of `EffectiveRoth.lean`.
- **Héctor Pasten**, *A bound related to the $abc$ conjecture*, `arXiv:2612.02284v1` (Dec 1, 2026),
  https://arxiv.org/abs/2612.02284, and **Ruiyi Zhang**, Zenodo (Nov 20, 2026),
  https://doi.org/10.5281/zenodo.24407806: single-center auxiliary evaluation determinants for
  sub-exponential `abc`.
