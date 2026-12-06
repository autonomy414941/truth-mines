# Cross-Vendor Adversarial Audit Log

This submission (`experiments/beilinson-soule-singular-lci-dichotomy/`) underwent multi-round, dual-track adversarial auditing across two independent model families (**Claude** and **Codex**) prior to commit:

- **Track A (Proof, Attribution, & Bibliography):** Line-by-line verification of Theorems A–D, Corollary A.1, Lemmas C.1–C.2, novelty separation, and 1-to-1 bibliographic verification of `README.md`, `sources.md`, and `prior-work.md`.
- **Track B (Code, Verifiers, & Mutation Testing):** Full replay under `python3 -E -B -O -W error`, mathematical fidelity audit, algorithmic independence review, hygiene checks, and in-memory adversarial mutation testing of `verify.py`, `independent.py`, and `README.md` Section 6.

All final verdicts reached **`VERDICT: ACCEPT`** with **0 Critical** and **0 Major** findings across both tracks and both model families.

---

## Final Audit Verdicts

| Track | Auditor | Final Round | Critical | Major | Minor | Verdict |
|---|---|---:|---:|---:|---:|---|
| Track A (Proof, Attribution, & Bibliography) | Codex | Round 3 | 0 | 0 | 6 | **ACCEPT** |
| Track A (Proof, Attribution, & Bibliography) | Claude | Round 3 | 0 | 0 | 7 | **ACCEPT** |
| Track B (Code, Verifiers, & Mutation Testing) | Codex | Round 5 | 0 | 0 | 3 | **ACCEPT** |
| Track B (Code, Verifiers, & Mutation Testing) | Claude | Round 5 | 0 | 0 | 0 | **ACCEPT** |

---

## Audit Progression & Substantive Fixes

### Stage 0: Blueprint Stress-Test (Pre-Drafting)
- Replaced naive linear-in-weight characteristic-$p$ connectivity with the self-contained logarithmic connectivity proof ($\lfloor \log_2 W \rfloor + 1$ via Quillen's $J$-adic filtration and Illusie décalage, credited alongside `[AB21, Theorem 8.18]`) and the graded free $\delta$-ring exact orbit-product splitting $\widetilde{\mathbb{F}}_p(j)^{\mathrm{syn}}(A_d)_{O_{w_0}} \simeq \bigoplus_{k \ge 0} LB^j_{A_d/\mathbb{F}_p}(p^k w_0)[-j]$ (retaining genuinely nonzero higher-$k$ Cartier summands such as $\mathbb{F}_2^6$ at $p = 2, d = 2, w_0 = 9, i = -5$).
- Corrected the graded Witt product exponent to $(-1)^{m-1}\varepsilon_m(d)$ and replaced the invalid single-derived-group obstruction in Theorem D(iii) with the exact weight-$2$ bar fiber $H^{i-1}(B(\mathbb{Q}, A^\star, \mathbb{Q})^{(2)}) \cong H^i_{\mathrm{mot}}(X, \mathbb{Q}(2))$.

### Round 1 (Track A & Track B — Both Vendors)
- **Verdicts:** 0 Critical across all 4 reports (`REJECT` on Majors: Codex Track A 6M, Claude Track A 3M, Codex Track B 12M, Claude Track B 5M).
- **Track A fixes:**
  - Added explicit **Novelty & Attribution** boundary separating prior results from new contributions and clarifying the open smooth frontier (including dimension $0$ over general char-$0$ fields).
  - Proved unconditional finite-type injectivity $H^i(\mathcal{F}_j(X)) \hookrightarrow H^i_{\mathrm{mot}}(X, \mathbb{Q}(j))$ ($j \ge 1, i \le 0$) via `[EM26, Theorem 4.10(2)]` and upgraded Theorem B(ii)(1) to unconditional *absolute* weight-$2$ nonvanishing.
  - Corrected exact numerical values (`eps_10(2) = 105`, `eps_6(3) = 124`, `D_n(A_2)` for `n = 2..11`), uniform asymptotic error $O(d^{(n+3)/2}/(n+1))$, valid coarse positivity ranges ($d = 2: n \ge 11$, $d = 3: n \ge 6$, $d \ge 4: n \ge 4$), twisted cubic Koszul exterior-product signs ($z_1 \wedge z_2 = -f_3 T_1T_2 + f_2 T_1T_3 - f_1 T_2T_3 = -\partial(T_1T_2T_3)$), and Hochschild–Harrison derivation of $\delta_n^\vee = [v, \ell]$.
  - Fixed Theorem C(i)(1) rational comparison defect wording, proved $D_6(W) = D_7(W) = 0$ for $W = 9 \cdot 2^k$ ($k \ge 1$) giving exact total kernel $\mathbb{F}_2^6$, tightened Bockstein strictly negative degrees to $n \ge 4$, and added the infinite length-$3$ Lyndon family $W = 3p^a$ of degree $3 + (2p - 1)a$.
  - Fixed Theorem D connected sub-cdga model ($\mathbb{Q} \cdot 1 \oplus \bigoplus_{j \ge 1} A^j \hookrightarrow A^\star$), distinguished $i \le 0$ (no weight-compatible heart) from $i < 0$ (no heart whatsoever containing $\{\mathbb{Q}(n)\}$), and audited every citation title, year, DOI/URL, and theorem locator against primary TeX/CrossRef/Numdam records.
- **Track B fixes:**
  - Upgraded `verify.py` with unguarded `rank == trace`, Hochschild commutativity $b \circ E_w = E_{w-1} \circ b$ at $w = 4, 5$, Arone–Brantner Euler characteristic checks ($p \in \{2, 3, 5\}, d \in \{2, 3\}, W \le 16$) and $E(17)/E(18)$ vanishing, programmatic 4-variable exterior algebra Cartier lift $\overline{\varphi}_2 - C^{-1} \in \mathrm{im}(d)$ (+ $C^{-1} \notin \mathrm{im}(d)$ negative control), Cartan formula across $\Omega^0, \Omega^1, \Omega^2$, and contractible-degree-$0$ weight-$2$ bar model with nontrivial Leibniz-checked product $\mu$.
  - Upgraded `independent.py` with Veronese $I \subseteq \ker$, `rows_hb * rows_f == 0`, symbolically differentiated Jacobian and $2 \times 2$ / $3 \times 3$ minors, Koszul $2$-boundary presentation of $\bigwedge^2_A H_1(K_\bullet)$, jump-combination unnormalized $\mathbb{L}\mathrm{Sym}^2$ with bitmask $d^2 = 0$, chain-complex orbit inverse, explicit $(v + t^e)^r$ expansion, and all 8 shuffle Hopf algebra axioms.

### Round 2 (Track A & Track B — Both Vendors)
- **Verdicts:** Claude Track B reached **`ACCEPT` (0C / 0M / 11m)**; Codex Track A (0C / 1M / 12m), Claude Track A (0C / 1M / 11m), and Codex Track B (0C / 6M / 4m) reported zero mathematical errors in any theorem and flagged attribution, citation, and mutation-coverage refinements.
- **Track A fixes:**
  - Expanded the **Separation of prior inputs** paragraph to credit `[Qui70]`, `[Ill71]`, `[BI23, Corollary 7.7]`, `[Avr99]`, `[AH87]`, `[Avr98]`, `[Her80/BI25, Lem. 4.6, Cor. 4.7, Thm. 4.11, Thm. 4.15]`, `[AH80]`, `[BS22]`, `[Voe11]`, `[LV12]`, `[Iwa14]`, and `[Wei97]`, explicitly crediting `[AB21, Theorem 8.18]` as already implying the logarithmic connectivity lower bound while framing Lemma C.1(1) as an independent elementary proof, and tightening the sharper Arone–Brantner lower bound to $(2p - 1)k - (p + 1)$.
  - Fixed `[Ill71, Chap. I, §4.2.2 & Prop. 4.3.2.1]`, `[Mat18, Construction 2.24 & Proposition 2.25]`, removed unused `[EM26, Corollary 4.40]` and raw TeX labels, added `[Avr98]`, `[Iwa14]`, `[Voe11]` (28/28 keys 1-to-1 synced and strictly case-insensitive alphabetical), moved the `[Bou26]` remark to the number-field clause, added the ind-smoothness justification over arbitrary char-$0$ fields $k$, derived the two-sided triangle inequality asymptotic error, defined the lift-independent $k = 0$ projection before fixing a $\delta$-lift, explicitly derived $LB^1(w) \simeq 0$, introduced $A^\star$ and $B(\mathbb{Q}, A^\star, \mathbb{Q})$ prior to Theorem D(i), corrected the fat-point structure-map/section direction, and detailed the 3-step non-unital HTT + rectification + unit-adjunction formality argument.
- **Track B fixes:**
  - Enforced explicit identity coefficient `total.get(ident) == 1` in Eulerian sum check, matrix idempotence $E^2 = E$ on all evaluated projectors in `compute_reduced_hc_weight_piece`, and $1 \le p \le w$ commutativity; added exact small-$(d,n)$ tables (`d=3: [6,6,20,60]`, `d=4: [20,36]`) and closed formulas $D_2(d), D_3(d)$; added full degree-by-degree Arone–Brantner dicts and an independent iterative bottom-up DP evaluator (no Möbius function or recursion) checking the $(2p - 1)$ bound against actual `min(dims)`; derived $\overline{\varphi}_1 = dF/p$ symbolically from $\mathbb{Z}$-lifts with $d^2 = 0$, skew-symmetry, exact pre-quotient $\overline{\varphi}_2$, and explicit 1-form primitive; upgraded the orbit shift model to genuinely noncommuting chain maps ($A_1 A_0 \neq A_0 A_1, B_1 B_0 \neq B_0 B_1$) with rank-$2$ differential; cross-checked iterated `(v + t^e)^r` multiplication against `math.comb(r, k)`; computed `dim_w6 = C(dim H_1(K)_3, 2) = 1` directly from Koszul homology; verified explicit shift signs $d_{A^2[1]} = -d_{A^2}$ and cocycle/injectivity for both $a_{-2}$ and $a_{0,1}$.

### Round 3 (Track A & Track B — Both Vendors)
- **Verdicts:**
  - **Codex Track A: `ACCEPT` (0C / 0M / 6m)**.
  - **Claude Track A: `ACCEPT` (0C / 0M / 7m)**.
  - **Claude Track B: `ACCEPT` (0C / 0M / 5m)**.
  - **Codex Track B:** `REJECT` (0C / 5M / 3m — five short nontriviality/closed-formula/closedness checks).
- **Track B fixes (for Round 4):** Added closed-formula checks $D_2(d), D_3(d)$ in `independent.py` (Modules 1 & 3d), nontriviality probe + `nonzero_lhs_count > 0` for `apply_b_dict`, exact derived $\overline{\varphi}_1$ checks + alternating diagonal $\alpha \wedge \alpha = 0$ + $\mathrm{rank}(d_0) > 0, \mathrm{rank}(d_2) > 0$ + explicit $d_2$-closedness of $C^{-1}(dx \wedge dy)$ and $\overline{\varphi}_2(dx \wedge dy)$, direct basis checks on `apply_d_chain`, odd-prime $a \ge 2$ Arone–Brantner checks at `(3, 2, 27)` and `(5, 2, 75)` plus independent Euler characteristic verification in `independent.py`, exact `math.gcd` coprime index set matching, and direct built-matrix annihilation `(M_v + M_{t^e})^r(1) == 0`.

### Round 4 & Round 5 (Track B — Both Vendors)
- **Round 4 Verdicts:** **Claude Track B: `ACCEPT` (0C / 0M / 0m)** across 41 in-memory mutations; **Codex Track B:** `REJECT` (0C / 1M / 4m — full 8-slot output comparison on `apply_d_chain`, $0 \le W \le 4$ built-matrix annihilation, `apply_d2` nontriviality probe on $x^{p-1} dy \wedge du$, full exact degree-by-degree dicts at `(3, 2, 27)` and `(5, 2, 75)`, and Section 6 wording precision).
- **Round 5 Verdicts (after addressing all 1M + 4m):**
  - **Codex Track B: `ACCEPT` (0C / 0M / 3m)**.
  - **Claude Track B: `ACCEPT` (0C / 0M / 0m)**.

---

## Automated Submission Gate

```text
python3 -E -B -O tools/check_submission.py --diff main --run-verifiers
Submission gate: PASS
Targets: experiments/beilinson-soule-singular-lci-dichotomy
Checks: privacy, verifier_asserts, lrat_checker, prior_work, lean_static, python_verifiers
Summary: 0 error(s), 0 warning(s)
```
