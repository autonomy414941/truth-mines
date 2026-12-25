# Free-Sum Rank of Centered Convex Polytopes (`arXiv:2611.36446v1`, Question 3.13)

Machine-checked Lean 4 example answering the literal three-law question in **Question 3.13** from Zhuang He, *Toric Fano pairs with relatively large sum of Picard ranks*, [`arXiv:2611.36446v1`](https://arxiv.org/abs/2611.36446v1) (26 Nov 2026, `math.AG` / `math.CO`).

## Problem Statement (Question 3.13)
In Section 3 of `arXiv:2611.36446v1`, Zhuang He restricts to positive-dimensional convex polytopes containing the origin in their interior (and, for the Picard-rank laws on associated toric varieties, to the corresponding lattice/Fano polytopes), proves that both the Picard rank $\rho$ and the facet complexity $\rho'$ satisfy three product laws, and asks (Question 3.13):

> Are there other nontrivial numerical invariants $f$ on convex polytopes such that for all convex polytopes $P, Q$ with the origin in their interior, the following hold?
> 1. $f(P \oplus Q) = f(P) + f(Q)$ (free sum);
> 2. $f(P \times Q) = 1$ unless $\dim P = \dim Q = 1$ (Cartesian product);
> 3. $f(P * Q) = 1$ (free join).

(In the surrounding Section 3 convention of the paper, $P$ and $Q$ are positive-dimensional.)

## Main Result Verified in Lean 4

We construct an explicit example (`TruthMines.Results.PolytopeInvariants.heQuestion3_13`, `HeQuestion3_13`) by defining the **free-sum rank** $r_\oplus(P)$ (`freeSumRank P : ℕ`) on `CenteredPolytope d` — positive-dimensional full-dimensional convex polytopes $P \subset \mathbb{R}^d$ with $0 \in \mathrm{int}(P)$ (`CenteredPolytope 0` is empty because `0 ∉ verts`), represented by their finite set of **strictly exposed extreme vertices** `verts` (every `v ∈ verts` is strictly maximized by a linear functional `φ`, so `verts` cannot contain redundant non-extreme points and is uniquely determined by $\mathrm{conv}(P)$). We define $r_\oplus(P)$ as the maximum $k \ge 1$ such that $\mathbb{R}^d = \bigoplus_{i=1}^k U_i$ is an internal direct sum of $k$ nontrivial subspaces whose union covers $V(P)$:

- **Linear-isomorphism invariance (`freeSumRank_mapLinearEquiv`)**: $r_\oplus(e(P)) = r_\oplus(P)$ for every linear isomorphism $e : \mathbb{R}^d \xrightarrow{\sim} \mathbb{R}^{d'}$.
- **(1) Free-sum additivity (`freeSumRank_freeSum`)**: $r_\oplus(P \oplus Q) = r_\oplus(P) + r_\oplus(Q)$ for all $d, e \ge 1$ (every decomposition of $P \oplus Q$ refines into independent $P$- and $Q$-subspaces).
- **(2) Cartesian product (`freeSumRank_cartProd`, `freeSumRank_cartProd_unitInterval`)**: $r_\oplus(P \times Q) = 1$ whenever $d, e \ge 1$ and $\neg (d = 1 \wedge e = 1)$, while $r_\oplus(I_1 \times I_1) = 2$ (proved via row/column non-monochromaticity and a coordinate-difference pigeonhole argument).
- **(3) Free join (`freeSumRank_freeJoin`)**: $r_\oplus(P * Q) = 1$ for all $d, e \ge 1$ (proved by decomposing the strictly positive barycentric combination of $0$ in $P$ and $Q$ across any complementary split $U \oplus W$, forcing the join axis $(0, 0, 1) \in U \cap W$).
- **Surjectivity and pentagon value (`freeSumRank_crossPolytope`, `freeSumRank_pentagon`, `pentagonPoly_card`)**: $r_\oplus$ attains every positive integer value $d \ge 1$ on the $d$-dimensional cross-polytope $\mathrm{conv}(\pm e_1, \dots, \pm e_d)$. On the 2D pentagon `pentagonPoly` $= \mathrm{conv}((1,0), (0,1), (-1,1), (-1,-1), (1,-1))$, Lean formally verifies that all 5 points are strictly exposed vertices (`pentagonPoly.verts.card = 5`) and `freeSumRank pentagonPoly = 1` (mathematically, this reflexive lattice pentagon has Picard rank $\rho = |V| - 2 = 3$ and facet complexity $\rho' = 3$, whereas $\rho$ and $\rho'$ themselves are not formalized in Lean here).

## Scope, Limitations, and Related Literature

- **What `#frontier` marks as settled**: The Lean proposition `HeQuestion3_13` registered in `#frontier` is the witness-tailored statement asserting the existence of a `GL(d, ℝ)`-invariant `f` satisfying laws (1)–(3), surjectivity onto $\mathbb{N}_{\ge 1}$, and `f pentagonPoly = 1`. It does **not** formalize the informal notions of "nontrivial" or "other" in Question 3.13, nor does it define $\rho$ or $\rho'$ in Lean. In particular, any linearly invariant solution to (1) is determined by its values $h$ on free-sum-indecomposable polytopes, and `freeSumRank` is the minimal/canonical choice $h \equiv 1$ (the number of free-sum-indecomposable summands, equivalently connected components of the linear matroid of vertices).
- **Origin dependence (`GL(d, ℝ)` on centered polytopes `(P, 0)`)**: The free sum $P \oplus Q = \mathrm{conv}(P \times \{0\}, \{0\} \times Q)$ itself depends on the designated interior origin $0 \in \mathrm{int}(P)$. Accordingly, `freeSumRank` is a **linear-isomorphism (`GL(d, ℝ)`) invariant** of centered polytopes `(P, 0)` and depends on the choice of origin (for example, $r_\oplus([-1, 1]^2) = 2$ whereas $r_\oplus([-1, 2] \times [-1, 1]) = 1$), unlike $\rho'$ which is translation-invariant.
- **Related combinatorial / abstract-polytope invariants**:
  - **Gleason–Hubard (2018)**: Ian Gleason and Isabel Hubard, *Products of abstract polytopes*, J. Combin. Theory Ser. A 157 (2018), 287–320, Corollary 5.6 ([`arXiv:1603.03585`](https://arxiv.org/abs/1603.03585)), proved unique prime factorization of abstract polytopes under direct sum (abstract free sum), yielding an additive combinatorial face-lattice factor count.
  - **Sabidussi–Vizing (dual 1-skeleton)**: By the Sabidussi–Vizing unique Cartesian prime factorization theorem for finite connected graphs (see e.g. Imrich–Peterin 2007), the number of Cartesian prime factors of the 1-skeleton of the polar dual $P^*$ also yields a combinatorial invariant satisfying the three product laws of Question 3.13 (polar duality sends free sum to Cartesian product, while the 1-skeleton of the polar dual of a Cartesian product or free join is a graph join whose only Cartesian-reducible case is $C_4$, corresponding to $\dim P = \dim Q = 1$).
  - Neither reference states or proves He's three-property package for centered polytopes together; the Lean formalization here gives a self-contained, elementary linear-algebraic construction (`freeSumRank`) directly on centered convex polytopes in $\mathbb{R}^d$.

## Prior-art Check

- **Checked on:** `2026-11-30` (UTC) via `tools/check_prior_art.py` (`upstream_prs_issues`, `github_issues`, `github_repositories`, `github_code`, `palomar`, `lefttosolve`, `arxiv`: all `ok`; `openalex` transient HTTP 429), plus manual literature verification.
- **Queries:** `"2611.36446"`, `"Toric Fano pairs with relatively large sum of Picard ranks"`.
- **Findings:** Only `arXiv:2611.36446v1` itself (submitted 26 Nov 2026, announced 30 Nov 2026) and daily arXiv RSS digests appeared; no direct prior answer or Lean 4 formalization of Question 3.13 was found, while the closely related prime-factorization theorems of Gleason–Hubard (2018) and Sabidussi–Vizing are documented above.

## Reproduce

```bash
lake build TruthMines
python3 -B tools/check_records.py
python3 tools/verify_lean.py --json \
  TruthMines/Results/PolytopeInvariants/FreeSumRank.lean \
  --theorem TruthMines.Results.PolytopeInvariants.freeSumRank_freeSum \
  --theorem TruthMines.Results.PolytopeInvariants.freeSumRank_cartProd \
  --theorem TruthMines.Results.PolytopeInvariants.freeSumRank_freeJoin
python3 tools/verify_lean.py --json \
  TruthMines/Results/PolytopeInvariants/Solution.lean \
  --theorem TruthMines.Results.PolytopeInvariants.heQuestion3_13
lake env lean --stdin <<'EOF'
import TruthMines
#frontier
EOF
```
