# Independent Adversarial Audit Log

This submission underwent three iterative rounds of independent, cross-vendor, read-only adversarial mathematical referee review by Claude (`claude -p --permission-mode dontAsk --allowedTools "Read,Grep,Glob"`), auditing `README.md`, `sources.md`, `verify.py`, and `independent.py` directly against the primary arXiv LaTeX sources (`2604.12529v2`, `2406.11787v2`, `1906.11163`, `1405.6512`). Every finding from all three rounds was addressed and re-verified.

---

## Round 1: Initial Adversarial Mathematical & Code Audit

- **Verdict:** `CONDITIONAL PASS` — No counterexample or irreparable flaw was found in the main proof chain (`Lemma 4.1 -> Proposition 4.2 -> Lemma 5.1 -> Section 5.2 Bézout splitting -> Section 6`), which the referee independently verified on test cases including $S_3, D_{10}, F_{21}, \mathbb{Z}/91 \rtimes \mathbb{Z}/3$, and $\mathbb{Z}/5 \times S_3$. Three critical proof errors in intermediate steps, nine major clarifications/script gaps, and six minor issues were identified.

### Resolutions of Round-1 Findings

1. **C1 (Step IIc — false $S \rtimes P$ identity & $Q_1$ isomorphism):**
   - *Finding:* $c_{\mathrm{free}} N_{P_K} c_{\mathrm{free}} = \mathrm{Tr}_{P_K}(c_{\mathrm{free}}) c_{\mathrm{free}}$ is false in $S \rtimes P$ (counterexample $S = \mathbb{Z}[\zeta_3], c = -\zeta$), and the $Q_1 \cong e_{\mathrm{free}} A_{K,0}$ maps were inverted.
   - *Fix:* Rewrote Step IIc using standard $KK^N$-composition $\circ$ with $\iota_{01} : A_{K,1} \to A_{K,0}$ and $\tau_{10} : A_{K,0} \to A_{K,1}$ and the invariance laws $R_g \circ \iota_{01} = \iota_{01}$, $\tau_{10} \circ R_g = \tau_{10}$, giving $q^2 = q$, $\tilde{e}_{\mathrm{free}} := N_{P_K} c_{\mathrm{free}}$ ($\tilde{e}_{\mathrm{free}}^2 = \tilde{e}_{\mathrm{free}}$), mutual inverses $a = \iota_{01} \circ q$ and $b = \tau_{10} \circ c_{\mathrm{free}} \circ \tilde{e}_{\mathrm{free}}$ establishing $Q_1 \cong \tilde{e}_{\mathrm{free}} A_{K,0}$, and split mapping cone $\Sigma((1 - e_{A_1} - \tilde{e}_{\mathrm{free}}) A_{K,0})$ for $A_{K,2}$.
2. **C2 (Step IIc — false vanishing claim for $K_*^L(A_{K,1}) \otimes \mathbb{Q}$):**
   - *Finding:* $K_*^L(A_{K,1}) \otimes \mathbb{Q}$ does not vanish off conjugates of $K, H_K$ (counterexample: $S_3, K = 1, H_K = P_2 \implies K_0^{P_3}(C(S_3/P_2)) = \mathbb{Z}$).
   - *Fix:* Replaced entirely with a purely algebraic proof inside $\mathrm{End}_{\mathfrak{B}^N[|N|^{-1}]}(A_{K,1})$ using injectivity of localization at $p$ (via Mackey $\mathbb{Z}$-freeness), the splitting $A_{K,1} = A_{K,1}^{(K)} \oplus A_{H_K}^0$ (`arXiv:2406.11787v2`, Proposition 5.5 and Lemma 5.7), the direct identity $\iota_{01}(f_{\mathrm{inv}} + q)(\frac{1}{p}\tau_{10}) = \frac{1}{p} N_{P_K}$ on $A_{K,1}^{(K)}$, and $N_N(H_K) = N_0$ (forcing centrality and injectivity of $e' = f_{\mathrm{inv}}|_{A_{H_K}^0}$ on $\mathrm{End}(A_{H_K}^0)$, hence $e' = 1$).
3. **C3 (Lemma 5.1 — submodule condition direction and $c_\Pi \mid m^{d_\Pi}$):**
   - *Finding:* $\Pi \mathcal{C} \subseteq \mathcal{C} \Pi$ was reversed for left $\mathcal{C}$-submodules $\Pi E$, and $\Pi f_B = m^{d_\Pi} f_B$ did not literally match $D f_B = m_{K,d} f_B$ when $m_{K,d}$ is not itself a power of $m_p$.
   - *Fix:* Corrected to $\mathcal{C} \Pi \subseteq \Pi \mathcal{C}$ and generalized condition (3) to $\Pi f_B = c_\Pi f_B$ for any positive integer $c_\Pi \mid m^{d_\Pi}$, setting $k_\Pi := m^{d_\Pi}/c_\Pi \in \mathbb{Z}_{>0}$ and $V_\alpha := k_\Pi \Pi (m^{d_0} v_\alpha) \in \Pi \Lambda$.
4. **M1–M6 & M9:**
   - Replaced Köhler presentation with exact universal presentation (`arXiv:2604.12529v2`, Theorem 2.7) and fixed orientation (completed in Round 2; see N1 below).
   - Added explicit Frobenius reciprocity proof for $R_a \circ \varphi = \varphi$ in Step IIb (M2), explicit $\tilde{\eta}, \tilde{\varepsilon}$, Mackey compatibility, and five-lemma in Step IIa (M3), explicit derivation of $f_{\mathrm{inv}}|_{A_{K,0}} = e_{A_1}$ (M4), Hall/Sylow conjugation in Lemma 4.1 Case B (M5), fixed choice of degree-$0$ $*$-isomorphism representatives in $\mathfrak{D}^G$ (M6), and renamed Section 8 to *Methodological Boundaries Beyond Square-Free Order* (M9).
5. **M8 & Minor 1–6 (scripts & exposition):**
   - Upgraded `verify_kp_module` in `verify.py` from rational rank checking to **true integral $\mathbb{Z}$-exactness** (exact saturated kernel via `int_nullspace_basis` + integer column HNF computing exact homology torsion order), verified rejection of `NonExact_Z_K2` (homology $\mathbb{Z}/2\mathbb{Z}$ at $M_0$ and $M_1$) in Suite 5.
   - Added genuine $\mathfrak{K}_2$-central perturbation (`z_k2_pert`) on $p_2 M$ in Suite 2, $A_1$-conjugacy check for Lemma 3.4(2) in Suite 3, full composite $\mathbb{Z}[\zeta_d] \rtimes P$ check in Suite 4, full Morita completeness $\sum u_\alpha v_\alpha = e_B$ for all 5 blocks of $D_{10}$ (including both rank-$2$ Dedekind corners $\mathbb{Z}[\frac{1+\sqrt{5}}{2}]$) in `independent.py` Part A, and dynamic `ker_z_via_saturation` for $\ker_{\mathbb{Z}}(\Phi_3)$ in `independent.py` Part B.
   - Fixed Block 2/Block 3 label order and $D_1, D_2$ notation in §7.2, fixed stale `Z/6Z` and `Z/196Z` comments, removed all scratch comments, and streamlined Lemmas 3.3(2) and 3.4(3).

---

## Round 2: Full Re-Audit Against Primary TeX Sources

- **Verdict:** `CONDITIONAL PASS` — Confirmed **C1, C2, C3, M2, M3, M4, M5, M9, integral HNF exactness, and $D_{10}$ Morita completeness are all FIXED** and that the entire main proof chain (`Lemma 4.1 -> Prop 4.2 -> Lemma 5.1 -> §5.2 -> §6`) holds without error. Identified two remaining major issues and minor notes:

### Resolutions of Round-2 Findings

1. **N1 (True geometric $W_0$-action $\psi_{\chi(w)}$ on $\mathfrak{K}_p$ and script $S$-matrices):**
   - *Finding:* Per Meyer (`arXiv:1906.11163`, eq. (5.2)), the canonical $N_0$-equivariant $*$-homomorphisms in $\Sigma C(P_K) \to C_p \to \mathbb{C} \to C(P_K)$ are $\alpha_{12}, \alpha_{20}, \alpha_{01}$ (not $\alpha_{21}$), and $t_0 \in R(P_K)$ transforms by pushforward $t_0 \mapsto t_0^{\chi(w)^{-1}}$ while $s_1 \mapsto s_1^{\chi(w)}$. Both scripts had encoded the non-geometric $\phi_{-1}$ twist instead of $\psi_{-1}$.
   - *Fix:* Corrected Lemma 3.1(1)–(2) to the exact geometric strict homomorphism $\psi_r$ (fixing $\alpha_{01}, \alpha_{10}, \alpha_{20}, \alpha_{12}$, sending $\alpha_{02} \mapsto u_{r^{-1}}(t_0)\alpha_{02}$ and $\alpha_{21} \mapsto \alpha_{21} u_r(s_1) = u_r(s_2)\alpha_{21}$, proved unique via right multiplication by $\alpha_{20}$ and left multiplication by $\alpha_{12}$), and updated `verify.py` (Suite 1 & Suite 2: `S2_CZ3 = [[1,0],[1,-1]]`, `S1_Cp3 = -T3 * S0_Cp3`, `S2_Cp3 = bdiag(S0_Cp3, S1_Cp3)`, dynamic `P_Y2`) and `independent.py` (Part A: `S2_CZ5`, `S1_Cp5 = -T5 * S0_Cp5`, `S2_Cp5 = bdiag(S0_Cp5, S1_Cp5)`) to implement the exact geometric $\psi_{-1}$ action.
2. **N2 (Shared-counter theorem numbering across primary arXiv TeX files):**
   - *Finding:* Remark/Example/Equation environments share theorem counters in `2604.12529v2`, `2406.11787v2`, `1405.6512`, and `1906.11163`.
   - *Fix:* Verified every cited label directly against the TeX `\newtheorem` definitions and renumbered every reference in `README.md` and `sources.md`.
3. **N3–N6 and Round-2 Script Refinements:**
   - Added explicit triple-product derivation using $\alpha_{10} t_0 = \alpha_{10}$ and $s_1 \alpha_{10} = \alpha_{10}$ (N3), Mackey $\mathbb{Z}$-freeness over $N$ in Step IIc (N4), degree-$0$ inner automorphism matching $\iota_{H_K}$ and $\iota_{N_0, K}$ in §5.2 (N5), 5-line proof of injectivity of $A \mapsto [\mathrm{Ind}_H^G(A)]$ on $\mathfrak{C}^H$ in §1 Setup (N6), and explicit $C^*$-algebraic mapping-cone convention (C1 note).
   - Added `z_k3_sym = N(t0_3) + N(s1_3)` to `sec_3` in `verify.py` Suite 2 so the perturbation **survives** $W_0$-averaging (`sec_3_avg != 2*(-H)` on $p_3 M$ and non-$\Lambda_{S_3}$-linear), upgraded Suite 4 to check $e b e \in R_0 e$ across the **full $\mathbb{Z}$-basis** $b = \zeta_d^k g^l$ of $\mathbb{Z}[\zeta_d] \rtimes P$, and refined §7.2 & §9 wording to match exact script behavior.

---

## Round 3: Sign-Off Verification & Final Citation Polish

- **Verdict:** **Mathematics and code clean (`N1, N3, N4, N5, N6, C1, Suite 2, Suite 4, §7.2, §9` all verified RESOLVED)**; flagged only three text-only bibliographic typos (none affecting any proof or script):
  1. `README.md` (`§2.2` -> `§2.3` in `arXiv:2604.12529v2`).
  2. `README.md` and `sources.md` (`arXiv:1906.11163`, `Theorem 5.11` in the arXiv TeX counter, noting `arXiv:2604.12529v2` Theorem 2.7 cites the published numbering Theorem 5.10).
  3. `sources.md` (credit *Homological algebra in bivariant K-theory and other triangulated categories. II* to Ralf Meyer alone, and label Theorem 57 as the `arXiv:math/0702146` preprint numbering vs. published Theorem 4.4).
  4. Optional transparency note: disclose the `ij_bound` range (`1 <= i, j <= q - 1` for $\varphi(d) \le 12$, `1 <= i, j <= min(q - 1, 2)` for $\varphi(d) > 12$, while $e b e \in R_0 e$ is checked on the full $\mathbb{Z}$-basis for all 42 pairs) in `README.md` §9 and `verify.py`.
- **Final Resolution:** All three required citation fixes and both optional clarifications were applied immediately after Round 3.

---

## Live Verification Execution Summary

Both verification scripts pass with zero errors under `python3 -E -B -O` (confirming zero bare `assert`s and stdlib-only exact arithmetic):
- `python3 -E -B -O verify.py` — **PASS** (all 5 suites, ~39s): true integral $\mathbb{Z}$-exactness HNF checks, true geometric $\psi_r$ action ($p = 3, 5, 7$), exact 74-dim $\Lambda_{S_3}$ ($914$ products, Yoneda $|\det| = 1$ on all 50 blocks, live $\mathbb{Z}/36\mathbb{Z}$-torsion Bézout splitting with surviving perturbations on both $\mathfrak{K}_2$ and $\mathfrak{K}_3$ corners + 3 negative controls), 13 non-abelian square-free groups ($54$ Case I + $63$ Case II pairs), 42 cyclotomic Galois pairs on full $\mathbb{Z}$-basis of composite $\mathbb{Z}[\zeta_d] \rtimes P$, and $A_4/A_5$/non-exact $\mathfrak{K}_2$ negative controls.
- `python3 -E -B -O independent.py` — **PASS** (both parts, ~6.5s): exact 126-dim $\Lambda_{D_{10}}$ with true geometric $\psi_{-1}$ twist (Yoneda $|\det| = 1$ on all 50 blocks, 7-dim center, all 5 Morita blocks complete including both rank-$2$ Dedekind corners $\mathbb{Z}[\frac{1+\sqrt{5}}{2}]$), and live 4-step Case I Dedekind descent + coset averaging on $R(\mathbb{Z}/7) \rtimes \mathbb{Z}/6$ over $\mathbb{Z}/1372\mathbb{Z}$ torsion + 3 negative controls.
