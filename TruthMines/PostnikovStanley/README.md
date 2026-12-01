# Single-Chain Newton Polytopes of Postnikov–Stanley Polynomials (`arXiv:2411.16654`, `arXiv:2611.37903v1`)

Machine-checked Lean 4 proof of the **all-$n$ "if" directions** of the two halves of Conjecture 6.2 (labelled (a) and (b) in Shah's Conjecture 1.1; numbered Conjecture 5.2 in `arXiv:2411.16654v1`) from Serena An, Katherine Tung, and Yuchong Zhang, *Newton polytopes of dual Schubert polynomials* (*Algebraic Combinatorics* 8(6), pp. 1459–1472, [`doi:10.5802/alco.450`](https://doi.org/10.5802/alco.450), [`arXiv:2411.16654`](https://arxiv.org/abs/2411.16654)), together with a **frozen-entry Bruhat interval isomorphism and SCNP-inheritance theorem** giving a partial result toward Open Problem 1 in Kian C. Shah, *A counterexample to the conjecture on single-chain Newton polytopes of Postnikov–Stanley polynomials*, [`arXiv:2611.37903v1`](https://arxiv.org/abs/2611.37903v1) (27 Nov 2026, `math.CO`).

## Definitions

For permutations $u \le w$ in strong Bruhat order on $S_n$ (`Equiv.Perm (Fin n)`), let $k = \ell(w) - \ell(u)$ be the Bruhat length (`invCount w - invCount u`). To each Bruhat cover step $x \lessdot x (a\, b)$ ($a < b$), associate the linear root label
$$\alpha_{a,b}(x_1, \dots, x_{n-1}) = \sum_{a \le c < b} x_c.$$
The **Postnikov–Stanley polynomial** is
$$D_u^w(x_1, \dots, x_{n-1}) = \frac{1}{k!} \sum_{C \in \mathcal{C}(u, w)} \prod_{e \in C} \alpha_e,$$
where $\mathcal{C}(u, w)$ is the set of saturated chains from $u$ to $w$ in strong Bruhat order (`postnikovStanleyPoly`).

Two formulations of the **single-chain Newton polytope (SCNP)** property are formalized in `Polynomial.lean`:
- **`HasSupportSCNP u w`** (An–Tung–Zhang, Def. 3.1; Shah, Def. 1.3): there exists $C \in \mathcal{C}(u, w)$ with equal monomial support, $\operatorname{supp}(w(C)) = \operatorname{supp}(D_u^w)$.
- **`HasSCNP u w`**: there exists $C \in \mathcal{C}(u, w)$ whose real Newton polytope in $\mathbb{R}^{n-1}$ coincides with that of $D_u^w$, $\operatorname{conv}(\operatorname{supp}(w(C))) = \operatorname{conv}(\operatorname{supp}(D_u^w))$.

By saturated-Newton-polytope results (An–Tung–Zhang, Prop. 3.3), these two SCNP formulations are equivalent; our Lean proofs rely only on the elementary implication `HasSupportSCNP u w → HasSCNP u w` (`hasSCNP_of_hasSupportSCNP`), so `¬ HasSCNP u w` directly implies `¬ HasSupportSCNP u w`. For frozen-entry inheritance, we prove inheritance directly under **both** definitions without assuming any saturated-Newton-polytope (SNP) theorem.

## Main Results Verified in Lean 4

### 1. All-$n$ Non-SCNP for `4231`- and `1324`-Containing Permutations (`PostnikovStanley4231NonSCNP`, `PostnikovStanley1324NonSCNP`)
An–Tung–Zhang (Conjecture 6.2; Conjecture 5.2 in `arXiv:2411.16654v1`, whose two halves are labelled (a) and (b) in Shah's Conjecture 1.1) conjectured that:
- (a) for $u \in S_n$, there exists $w \in S_n$ such that $D_u^w$ fails SCNP **if and only if** $u$ contains `1324`;
- (b) for $w \in S_n$, there exists $u \in S_n$ such that $D_u^w$ fails SCNP **if and only if** $w$ contains `4231`.

Shah (`arXiv:2611.37903v1`, Theorem 2.1) disproved both **"only if"** directions already at **$n = 6$** ($u = 214365, w = 541632$ for (b) and $u' = 236145, w' = 563412$ for (a)), found eight minimal bad patterns of sizes $4, 6, 7, 7, 10, 10, 10, 10$ across $n \le 10$ (and none new at $n = 11$), and noted in Open Problem 1 that *"the 'if' part of Conjecture 1.1(b) is only confirmed by the data for $n \le 10$."*

We prove both **"if"** directions for **every $n \in \mathbb{N}$**:
- **`exists_not_hasSCNP_of_contains_4231` (`PostnikovStanley4231NonSCNP`)**: For every $n$ and every $w \in S_n$ containing the pattern `4231`, there exists $u \le w$ in strong Bruhat order with `¬ HasSCNP u w` (and hence `¬ HasSupportSCNP u w`, `exists_not_hasSupportSCNP_of_contains_4231`). This also settles the $\pi = 4231$ case of Shah Open Problem 1.
- **`exists_not_hasSCNP_of_contains_1324` (`PostnikovStanley1324NonSCNP`)**: For every $n$ and every $u \in S_n$ containing the pattern `1324`, there exists $w \ge u$ in strong Bruhat order with `¬ HasSCNP u w` (and hence `¬ HasSupportSCNP u w`, `exists_not_hasSupportSCNP_of_contains_1324`).

### 2. Frozen-Entry Bruhat Interval Isomorphism and SCNP Inheritance (`FrozenEntrySCNPInheritance`)
Shah (Open Problem 1) asked whether SCNP failure (as a property of the top permutation $w$) is inherited under general permutation pattern containment. We prove a **partial result toward Open Problem 1** in the frozen-entry regime via a general reduction engine (`FrozenData.chainEquiv`, `FrozenData.not_hasSCNP`, `FrozenData.not_hasSupportSCNP`):
- Whenever active positions `ePos : Fin m ↪o Fin n` and active values `eVal : Fin m ↪o Fin n` identify $u, w \in S_n$ with $u', w' \in S_m$, and every inactive position $q \notin \operatorname{range}(\mathrm{ePos})$ satisfies $u(q) = w(q)$ and equal left-greater count $\#\{i < q \mid u(i) > u(q)\} = \#\{i < q \mid w(i) > w(q)\}$, every intermediate $z \in [u, w]$ fixes all inactive entries and the saturated chains satisfy $\mathcal{C}(u, w) \simeq \mathcal{C}(u', w')$.
- Setting inactive polynomial variables to zero projects both monomial supports and real Newton polytopes onto a supporting face of the nonnegative orthant, yielding `¬ HasSCNP u' w' → ¬ HasSCNP u w` and `¬ HasSupportSCNP u' w' → ¬ HasSupportSCNP u w` across every frozen embedding for arbitrary intervals $[u', w']$.
- Specializing to single-entry insertions `insertPerm q v` proves **`FrozenEntrySCNPInheritance`** (via `bruhatLe_and_not_hasSCNP_of_frozen_insert` and `bruhatLe_and_not_hasSupportSCNP_of_frozen_insert`), together with automatic corollaries for all four boundary insertions: prepending (`q = 0`), appending (`q = last`), inserting the minimum value (`v = 0`), and inserting the maximum value (`v = last`).

### Remaining Open Problems
Non-frozen interior insertions for arbitrary bad patterns outside `4231`/`1324` (Open Problem 1 in full generality), as well as determining whether Shah's eight minimal bad patterns for $n \le 10$ form the complete avoidance basis for SCNP (Open Problem 2), remain open.

## Proof Architecture

1. **`Bruhat.lean`** — Self-contained strong Bruhat order on `Equiv.Perm (Fin n)`: `invCount`, `BruhatCoverStep`, `invCount_of_bruhatCoverStep`, `SaturatedChain` with `Fintype`, a constructive proof of **Ehresmann's rank-matrix criterion** (`bruhatLe_iff_rankLe`), and left-reversal (`revLeft`) / reverse-complement (`revConj`) symmetries.
2. **`Polynomial.lean`** — Formalizes `stepLabel`, `chainWeight`, `postnikovStanleyPoly` in `MvPolynomial (Fin (n - 1)) ℚ`, the real Newton polytope `newtonPolytope` via `convexHull ℝ`, both `HasSCNP` and `HasSupportSCNP` (with `hasSCNP_of_hasSupportSCNP`), the **Two-Window Obstruction** (`not_hasSCNP_of_two_windows`) via half-space linear functionals on `newtonPolytope`, and left-reversal invariance `hasSCNP_revLeft_iff` / `hasSupportSCNP_revLeft_iff` (Shah, Lemma 2.3).
3. **`FrozenEmbedding.lean`** — Standard `ContainsPattern`, `pattern4231`, `pattern1324`, the **Frozen-Entry Lemma** (`frozen_entry_of_rankLe`), the general `FrozenData` Bruhat chain equivalence and supporting-face projections (`FrozenData.not_hasSCNP`, `FrozenData.not_hasSupportSCNP`), and the single-entry insertion theorems (`bruhatLe_and_not_hasSCNP_of_frozen_insert`, `bruhatLe_and_not_hasSupportSCNP_of_frozen_insert`, plus the four boundary corollaries).
4. **`Pattern4231.lean`** — Picks a `4231` occurrence `(i₁ < i₂ < i₃ < i₄)` minimizing `(i₄ - i₁, i₃ - i₂)`, defines `u = w * swap i₁ i₄ * swap i₂ i₃`, and reduces via `FrozenData` on the box `R = {q | i₁ ≤ q ≤ i₄ ∧ w i₄ ≤ w q ≤ w i₁}` to a `Canonical4231 m` interval of Bruhat length `2m - 4`. Proves the **4-Cycle Barrier** (`two_window_lower_bound`: `2m - 5 + |S_A| + |S_B| ≤ windowCount 0 (m - 2) C + windowCount 1 (m - 1) C`), constructs the left witness chain `C_L` via cyclic value shifts + Ehresmann's criterion (`windowCount 0 (m - 2) C_L = m - 3 + |S_A|`) and the right witness chain `C_R` via `revConj` (`windowCount 1 (m - 1) C_R = m - 3 + |S_B|`), closes `¬ HasSCNP` via `not_hasSCNP_of_two_windows`, and deduces the `1324` theorem via `revLeft` (plus `HasSupportSCNP` corollaries for both).
5. **`Questions.lean`** — Registers the 3 settled frontier propositions (`PostnikovStanley4231NonSCNP`, `PostnikovStanley1324NonSCNP`, `FrozenEntrySCNPInheritance`) with `search_keys`.

## Prior-art Check

- **Checked on:** `2026-12-01` (UTC, `02:30:46Z`, with direct follow-up inspection of repository hits at `03:01Z`) via `tools/check_prior_art.py` with all **8/8 venues `ok`** (`upstream_prs_issues`, `github_issues`, `github_repositories`, `github_code`, `palomar`, `lefttosolve`, `arxiv`, `openalex`), Crossref metadata verification of `doi:10.5802/alco.450`, and primary source inspection of `arXiv:2411.16654`, `arXiv:2412.02051`, and `arXiv:2611.37903v1`.
- **Queries:** `"Postnikov-Stanley"`, `"single-chain Newton polytope"`, `"2411.16654"`, `"2611.37903"`.
- **Findings:**
  - `arXiv:2411.16654` / `doi:10.5802/alco.450` (An–Tung–Zhang, *Newton polytopes of dual Schubert polynomials*, *Algebraic Combinatorics* 8(6), pp. 1459–1472) poses the two halves of Conjecture 6.2 (labelled (a) and (b) in Shah's Conjecture 1.1; Conjecture 5.2 in `arXiv:2411.16654v1`).
  - `arXiv:2611.37903v1` (Shah, 27 Nov 2026; data repo `kiancshah/scnp-counterexample`) disproves both "only if" directions at $n = 6$, confirms the `4231` "if" direction computationally only for $n \le 10$, and poses Open Problems 1–3.
  - `the-omega-institute/trureturing` (`#36304` with all comments, PR `#36316`, `Library/PermutationPatterns/shah2026scnp.md`, `Problems/shah-2026-bruhat-slide.md`, inspected directly) refutes only Shah Open Problem 3 on slides in Bruhat intervals via $[12435, 53142]$ in $S_5$; no issue or file in that repository addresses Conjecture 6.2's all-$n$ "if" directions or Open Problem 1.
  - No prior proof or Lean 4 formalization of the all-$n$ `4231`/`1324` non-SCNP theorems or the frozen-entry SCNP-inheritance theorem was found in the searched venues.
- **Scope note:** A clean search across these venues does not establish global novelty beyond the indexed sources and query date.

## Reproduce

```bash
lake build TruthMines
python3 -B tools/check_records.py
python3 tools/verify_lean.py --json \
  TruthMines/PostnikovStanley/Bruhat.lean \
  TruthMines/PostnikovStanley/Polynomial.lean \
  TruthMines/PostnikovStanley/FrozenEmbedding.lean \
  TruthMines/PostnikovStanley/Pattern4231.lean
python3 tools/verify_lean.py --json \
  TruthMines/PostnikovStanley/Questions.lean \
  --theorem TruthMines.PostnikovStanley.postnikovStanley4231NonSCNP_proved \
  --theorem TruthMines.PostnikovStanley.postnikovStanley1324NonSCNP_proved \
  --theorem TruthMines.PostnikovStanley.frozenEntrySCNPInheritance_proved
lake env lean --stdin <<'EOF'
import TruthMines
#frontier
EOF
```
