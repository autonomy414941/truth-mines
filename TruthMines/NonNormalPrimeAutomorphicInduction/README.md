# Target: Non-Normal Prime-Degree Automorphic Induction into $\mathrm{GL}_p(\mathbb{A}_F)$

**Target Main Theorem (for finite-order Hecke characters $\chi : \mathrm{CFT.Hecke}\,E$).** Let $F$ be an
arbitrary number field, let $p \ge 5$ be an odd prime, and let $E/F$ be a non-normal degree-$p$ extension
whose solvable Galois closure $L/F$ has Galois group
$G = \operatorname{Gal}(L/F) \cong C_p \rtimes C_d \le \mathrm{AGL}_1(\mathbb{F}_p)$ ($d \mid (p - 1)$, $d \ge 2$),
with cyclic degree-$d$ subfield $K = L^{C_p}$ and generator $\sigma$ of $C_p = \operatorname{Gal}(L/K)$.
Let $\chi : \mathrm{CFT.Hecke}\,E$ be a finite-order Hecke character of $E$ such that the relative character
$(\chi \circ N_{L/E})^{\sigma - 1}$ has order $m$ in one of:

1. **$d = 2$ ($G \cong D_{2p}$) and $m \in \{2, 3\}$ for every odd prime $p \ge 5$** (new for all $p \ge 7, m = 2$ and all $p \ge 5, m = 3$; $p = 5, m = 2$ was proved by B. Liu via $\mathrm{Sp}_4 \to \mathrm{SO}_5$);
2. **$d = 3$ ($G \cong C_p \rtimes C_3$) and $m = 2$ for every prime $p \equiv 1 \pmod 3$** (all new);
3. **$p = 5, G = F_{20} = C_5 \rtimes C_4$ and $m = 3$** (new; $m = 2$ proved by B. Liu, reproved uniformly here);
4. **$p = 7, G = \mathrm{AGL}_1(\mathbb{F}_7) = C_7 \rtimes C_6$ and $m = 2$** along $K \xrightarrow{3} K_1 = K^{C_3} \xrightarrow{2} F$ (new).

Let $S_{\mathbb{Q}}$ be the finite set of rational primes having at least one place above them where $L/F$,
$\chi$, or the cyclic descent candidate $\Pi$ ramifies, and let
$\widetilde{S} := \{v \text{ place of } F : v \mid \infty \text{ or } v \mid q \text{ for some } q \in S_{\mathbb{Q}}\}$.
Then there exists a unique unitary cuspidal automorphic representation $\Pi = \mathrm{AI}_{E/F}(\chi) \in \mathrm{Cusp}(\mathrm{GL}_p(\mathbb{A}_F))$
whose unramified local Satake parameter agrees with `SatakeParameter.induceUnramifiedHecke` of $\chi$ at
every finite place $v \notin \widetilde{S}$, satisfying
$L^{\widetilde{S}}(s, \Pi \otimes \omega) = L_E^{\widetilde{S}}(s, \chi \cdot (\omega \circ N_{E/F}))$
for every finite-order Hecke character $\omega$ of $F$.

## Relation to External Literature

- **J. Arthur & L. Clozel** (*Ann. of Math. Stud.* **120**, 1989, Ch. III, Thms. 4.2 & 6.2) and **G. Henniart** ([`arXiv:math/9611226`](https://arxiv.org/pdf/math/9611226)): global cyclic prime-degree induction/descent applies only along subnormal chains; $H = C_d \le C_p \rtimes C_d$ satisfies $N_G(H) = H$ (`stabilizer_normalizer_eq_self`).
- **M. Harris** ([`doi:10.1007/s002220050262`](https://doi.org/10.1007/s002220050262)) & **D. Goel** ([`hexagon:2612.02004v1`](https://hexagonmath.org/pdf/2612.02004v1)): require regular algebraic distinct Hodge–Tate weights, excluding finite-order weight-$0$ $\chi$.
- **H. H. Kim** (*Invent. Math.* **156** (2004), 495–502, [`doi:10.1007/s00222-003-0340-5`](https://doi.org/10.1007/s00222-003-0340-5); cf. **S. Wang**, [`arXiv:math/0301074`](https://arxiv.org/pdf/math/0301074)): non-solvable $A_5$ quintics for $\chi$ pulled back from $F$ ($m = 1$) assuming modular icosahedral $\mathrm{GL}_2$ base form.
- **D. Goel** ([`hexagon:2612.02011v1`](https://hexagonmath.org/pdf/2612.02011v1), `§6.3` p. 17 & `Thm. 6.2(3)` p. 18 exclude $D_{10}, F_{20}, D_{14}$; [`zenodo:25184837`](https://doi.org/10.5281/zenodo.25184837) covers ranks $2, 3$ only; [`hexagon:2612.05362v2`](https://hexagonmath.org/pdf/2612.05362v2) proves algebraic Weil GRH without $\mathrm{GL}_p$ automorphy).
- **B. Liu** ([`arXiv:2612.28560v1`, Cor. 38.12 & Thm. 38.13, pp. 209–210](https://arxiv.org/pdf/2612.28560#page=209)): proves $(p = 5, D_{10}/F_{20}, m = 2)$ only via $\mathrm{Sp}_4 \to \mathrm{SO}_5$ and $\Lambda^2 \mathrm{GL}_4$; scalar-power descent (`Lemma 16.1`, p. 58) fails at $j = \ell$ on non-normal monomial inductions.
- **Kaczorowski–Perelli / K. Soundararajan** (*Canad. Math. Bull.* **47** (2004), 111–121) / **D. Farmer** ([`arXiv:2101.02771`](https://arxiv.org/pdf/2101.02771)): general Selberg-class degree-$0$ uniqueness requires extra hypotheses because general ratios have indefinite log-coefficients and potential off-critical zeros/poles shifting winding numbers; here ERH for $A \otimes A^\vee$ (`MackeyEndomorphism.lean`) + $a_{p, k} \ge 0$ (`AntipodalTraceDominance.lean`) enforce zero/pole-freeness on $\operatorname{Re}(s) > 1/2$ and winding-number-$0$ boundary factors at every $p \notin S_{\mathbb{Q}}$.

## Current Machine-Checked Lean 4 Status (`5,062` lines, `0 sorry`) vs Remaining Formalization

- **Machine-Checked Now (`0 sorry`, `0 native_decide`, standard 3 axioms)**:
  1. `AntipodalTraceDominance.lean` (2,177 lines): All 6 `SatakeParameter`-level power-trace dominance and spectrum-rigidity theorems on model inert parameters.
  2. `MackeyEndomorphism.lean` (484 lines): `AffineMetacyclic` stabilizer geometry + unconditional $\operatorname{Re}(s) > 1/2$ nonvanishing of all nontrivial finite-order Hecke $L$-functions and Mackey $L$-products via Core ERH + CFT.
  3. `BoundaryPhaseComparison.lean` (978 lines): Fatou $L^2((T, 2T])$ transfer, strict uniform circle Fourier contraction `sup_n ‖f̂(n)‖ ≤ q < 1` & $\ell^1$ summability, arbitrary-$b \in \mathbb{R}$ prime-log uniqueness, and single-prime phase elimination under `hphase`.
  4. `DirichletLogElimination.lean` (1,423 lines): `BaseChange`/`RankinSelberg` power-trace & central-character twist pinning (`existsUnique_heckeBaseChangeKer_centralChar_pin`), rational-prime log-coefficient extraction (`rationalPrimeLogCoeff_eq_zero_iff`), uniform critical-line pole Poisson bound (`criticalLine_pole_bandLimited_integral_bound` for arbitrary $c_0 \in \mathbb{Z}$), $T$-independent Fejér dyadic $L^2([T, 2T])$ tail bound (`dyadic_dirichlet_tail_L2_bound`), and $C^2$ single-prime sine series elimination (`primePhaseSeries_all_coeffs_eq_zero`).
- **Not Yet Formalized (Next Lean Targets Before `Main.lean`)**:
  - Abstract meromorphic Step 5 derivation (`LandauLogPoleBound.lean` + `MeromorphicPhaseRigidity.lean`: Landau's theorem on $\operatorname{Re}(s) > 1/2$, $b_j = O(1/j) \in \ell^2$, and deriving `hphase` from meromorphic $U^{\widetilde{S}}$ + functional-equation phase law).
  - Bridge from `SatakeParameter.induceUnramifiedHecke` at inert Frobenius classes to the 6 model `SatakeParameter` shapes across all residue degrees and intermediate-field steps ($K_0$ for $F_{20}$, $K_1 = K^{C_3}$ for $\mathrm{AGL}_1(\mathbb{F}_7)$).
  - Track 1 `Core/NumberTheory/Automorphic` global interfaces: completed Rankin–Selberg functional equation, Strong Multiplicity One on $\mathrm{Cusp}(\mathrm{GL}_p(\mathbb{A}_F))$ (also providing intermediate-field Galois invariance and base-change cuspidality), and Arthur–Clozel prime-degree cyclic induction/descent.
