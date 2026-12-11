# Buchsbaum–Eisenbud–Horrocks and Mixed-Characteristic `(0, 2)` Total Rank: Reductions and Structural Barriers

## Mathematical Overview

The **Buchsbaum–Eisenbud–Horrocks (BEH) Rank Conjecture** (Buchsbaum & Eisenbud, *Amer. J. Math.* 99 (1977), 447–485; Horrocks, 1979) predicts that if $(R, \mathfrak{m})$ is a $c$-dimensional regular local ring and $M$ is a nonzero finite-length $R$-module, then the individual Betti numbers satisfy
$$\beta_i^R(M) \;\ge\; \binom{c}{i} \qquad (0 \le i \le c).$$
Summing over $i$ yields Avramov's **Total Rank Conjecture**:
$$\sum_{i=0}^{c} \beta_i^R(M) \;\ge\; 2^c.$$

Following Walker (*Ann. of Math.* 186 (2017), settling all rings where $2$ is invertible) and VandeBogert & Walker (*Duke Math. J.* 174 (2025), `arXiv:2305.09771`, settling equicharacteristic $2$ and establishing the universal bound $\sum_i \beta_i^R(M) \ge 2^{c-1}$ when $\operatorname{char}(R/\mathfrak{m}) = 2$), **mixed characteristic $(0, 2)$ is the sole remaining open case of the Total Rank Conjecture** (for $c \ge 4$), while the individual BEH Rank Conjecture remains open in all characteristics for $c \ge 5$.

VandeBogert and Walker obtain their mixed-characteristic $(0, 2)$ bound $2^{c-1}$ (Corollary 1.10 / Corollary 4.3) by reducing a minimal $R$-free resolution $P_\bullet$ modulo a uniformizer $\pi \mid 2$ to $G_\bullet = P_\bullet / \pi P_\bullet$ over the $(c-1)$-dimensional regular ring $S = R / \pi R$ of characteristic $2$ and applying their characteristic-two Total Rank theorem ($\ge 2^{\dim S} = 2^{c-1}$) for free complexes concentrated in $[0, \dim S + 1]$ with nonzero finite-length homology.

This directory provides a pure-kernel Lean 4 formalization (`0` `sorry`, `0` `native_decide`, standard axioms only) of non-weakening positive reductions and two sharp structural obstructions governing mixed-characteristic $(0, 2)$ mod-$2$ reduction methods:

1. **Uniformizer Transfer, Bockstein Exactness & Codimension-Three Gorenstein UFD Lower Bound (`UniformizerTransferAndBockstein.lean`)**:
   - Proves that for any regular element $\pi \in \mathfrak{m}$ and minimal acyclic free resolution $P_\bullet$, the mod-$\pi$ reduction $P_\bullet / \pi P_\bullet$ is minimal, exact in all degrees $\ge 2$ (`modUniformizer_acyclic_above_degree_one`), and satisfies the Bockstein isomorphism $H_1(P_\bullet / \pi P_\bullet) \cong M[\pi]$ (`modUniformizer_firstHomology_equiv_torsion`).
   - Proves non-weakening uniformizer-power mapping-cone transfer (`untwistedUniformizerPower_beh_transfer`, `untwistedUniformizerPower_totalRank_transfer`): for every $\pi$-torsion-free finite-length quotient over $R / (\pi)$ satisfying BEH or Total Rank (including all characteristic-$2$ quotients via VandeBogert–Walker), every untwisted uniformizer-power extension by $\pi^a$ ($a \ge 1$) satisfies the full $\binom{d+1}{i}$ BEH bounds and $2^{d+1}$ Total Rank bound over $R$.
   - Proves unconditionally over any local UFD domain $(R, \mathfrak{m})$—including mixed-characteristic $(0, 2)$ regular local rings—that every minimal codimension-$3$ Gorenstein resolution satisfies $\beta_1 \ge 3$, $\beta_2 \ge 3$, and $\sum_{i=0}^3 \beta_i \ge 8 = 2^3$ (`codimThreeGorenstein_totalRank_ge_eight`).

2. **All-Codimension Symplectic-Koszul Mod-Two Bockstein Ceiling (`SymplecticKoszulModTwoCeiling.lean`)**:
   - Constructs an explicit characteristic-$2$ strong deformation retract of a lower-triangular extension of the $2r$-variable Koszul complex contracted along the degree-$(-2)$ symplectic operator $\beta$ (`symplecticKoszulEvenComplex`, `symplecticKoszulOddComplex`), using the single-step splitting homotopy $h(a, b) = (\sigma(b), 0)$ and the characteristic-$2$ boundary cancellation $\beta(v) + \beta(\sigma(\beta(v))) = 0$.
   - Proves (`modTwoBocksteinCeiling_all_codim`) that for **every** codimension $c \ge 3$ (even or odd) and **every** field $k$ of characteristic $2$, there exists an explicit strictly minimal free complex $G_\bullet$ over $k[x_1, \dots, x_{c-1}]$ concentrated in $[0, c]$ with the exact mod-$2$ Bockstein homology profile ($H_0(G_\bullet) \cong_k k$, $H_1(G_\bullet) \cong_k k$, $H_{\ge 2}(G_\bullet) = 0$) whose total Betti rank is
     $$\sum_{i=0}^{c} \operatorname{rank} G_i \;=\; 2^{c-1} + 2^{\lfloor c/2 \rfloor} \;<\; 2^c.$$
   - At $c = 3$ (`codimThreeModTwoCeiling_totalRank_eq_six`), this achieves Betti vector $(1, 2, 2, 1)$ of total rank $6 < 8$, contrasting directly with `codimThreeGorenstein_totalRank_ge_eight` ($\ge 8$) and proving that VandeBogert–Walker's $2^{c-1}$ mod-$2$ bound is asymptotically tight up to the vanishing relative factor $2^{-\lceil c/2 \rceil} \to 0$ among all purely characteristic-$2$ arguments on $P_\bullet / 2 P_\bullet$.

3. **Vandermonde–Gorenstein Mod-Two Special-Fiber Socle Blowup Barrier (`VandermondeSocleBlowupBarrier.lean`)**:
   - Proves nilpotent perturbation regularity (`nilpotentPerturbation_mul_injective`, `twistedUniformizer_isRegularSequence`) and constructs all-characteristic iterated-cone Koszul resolutions (`regularSequence_koszulResolution`, `threeVarTwistedUniformizer_totalRank_eq_sixteen`) showing that every zero-constant-term twisted mixed-characteristic $(0, 2)$ complete intersection $(x^{2s+1}, y^{2s+1}, z^{2s+1}, 2 - \tilde{f}_s)$ has an exact minimal free resolution of **constant total Betti rank $2^4 = 16$** for all $s \ge 1$.
   - Proves the Vandermonde–Hankel Gram square factorization $H_s = E_s^T E_s$ with $\det(H_s) = (\det E_s)^2 \neq 0$ (`vandermondeHankelMatrix_eq_transpose_mul`, `vandermondeHankelMatrix_det_ne_zero`) for the degree-$4s$ Macaulay-dual polynomial $f_s$ at $((\tau^r), (\tau^{(s+1)r}), 1)$ ($0 \le r < \binom{s+2}{2}$), forcing $(A_s)_{5s} \subseteq (f_s)$ inside $A_s = k[x, y, z] / (x^{2s+1}, y^{2s+1}, z^{2s+1})$.
   - Deduces (`vandermondeSocle_finrank_ge`, `charTwo_vandermondeSocle_unbounded`, `exactVandermondeLift_constantRank_and_specialFiber`) that under the functorial mod-$2$ specialization $\mathbb{Z}[t] \to \mathbb{F}_2(t)$ ($2 \mapsto 0, t \mapsto X$), the literal mod-$2$ special fibers $Q_s = \mathbb{F}_2(t)[x, y, z] / (x^{2s+1}, y^{2s+1}, z^{2s+1}, f_s)$ satisfy $\dim_k \operatorname{Soc}(Q_s) \ge \binom{s+3}{2} - \binom{s+1}{2} = 2s + 3 \to \infty$ while the mixed-characteristic $(0, 2)$ resolution maintains constant total Betti rank $16$.

4. **Frontier Registration (`Questions.lean`)**:
   - Registers all four settled reduction/barrier theorems together with the open `MixedCharTwoTotalRankConjecture` and `BuchsbaumEisenbudHorrocksRankConjecture` under `@[open_question, search_keys ...]`.

## References

- D. A. Buchsbaum and D. Eisenbud, *Algebra structures for finite free resolutions, and some structure theorems for ideals of codimension 3*, Amer. J. Math. **99** (1977), 447–485.
- R. Hartshorne, *Algebraic vector bundles on projective spaces: a problem list*, Topology **18** (1979), 117–128 (Problem 24, Horrocks's question).
- M. E. Walker, *Total Betti numbers of modules of finite projective dimension*, Ann. of Math. (2) **186** (2017), 641–646.
- S. B. Iyengar and M. E. Walker, *Examples of finite free complexes of small rank and homology*, Acta Math. **221** (2018), 143–158.
- Keller VandeBogert and Mark E. Walker, *The Total Rank Conjecture in characteristic two*, Duke Math. J. **174**, no. 2 (2025), 287–312 (`arXiv:2305.09771`).
