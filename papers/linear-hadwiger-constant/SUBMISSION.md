# Hexagon submission metadata sheet

Use this intake sheet when uploading `main.tex` and `references.bib` to Hexagon (`https://hexagonmath.org`, OpenAPI v1.13.0-beta).
Replace every `[TODO]` placeholder before submission.

## Required `SubmissionMetadata` fields (OpenAPI v1.13.0-beta)

| Field | Value |
| :--- | :--- |
| `title` | A Two-Scale Bound of 493,000 in the Linear Hadwiger Theorem |
| `authors` | Toru Tanaka (`0009-0000-1892-9641`, `https://orcid.org/0009-0000-1892-9641`) |
| `license` | `"CC BY 4.0"` |
| `mscCodes` | `["05C15", "05C83", "05C35"]` (1 to 5 assignable 5-char MSC2020 codes: `05C15` Coloring of graphs and hypergraphs; `05C83` Graph minors; `05C35` Extremal problems in graph theory) |
| `authorshipMode` | `[TODO: human submitter to confirm exact OpenAPI enum value at upload (e.g., AI-assisted / human-directed research)]` |
| `humanUnderstanding` | `[TODO: human submitter to choose "all", "some", or "none" based on line-by-line review completed before upload; if "some", also fill "provenance" specifying which informal reduction proofs vs. arithmetic scripts were reviewed by the human vs. AI]` |
| `provenance` *(required if `humanUnderstanding` is `"some"`)* | `[TODO: if selecting "some", state explicitly which sections (Propositions 3.1 and 4.1, Lemmas 5.1 and 5.2, Theorem 1.1, and the Python verifiers) were audited by AI agents vs. verified line-by-line by the human submitter]` |
| `aiSystems` | `["Claude Opus 5.5"]` *(plus any additional AI coding/reasoning models used for manuscript drafting; human submitter to verify exact model list before upload)* |
| Primary arXiv-style category | `math.CO` (Combinatorics) |
| Secondary arXiv-style category | `cs.DM` (Discrete Mathematics) |
| Standalone verification repository | `https://github.com/truth-mines/linear-hadwiger-constant` *(pending public release and Zenodo archival)* |
| Zenodo DOI | `[TODO: insert Zenodo archive DOI once minted]` |
| Build target | Standard `pdflatex main && bibtex main && pdflatex main && pdflatex main` using `main.tex` and `references.bib` |

### Mandatory Hexagon confirmations (human submitter action)

Before setting these four boolean flags to `true`, the human submitter must review each item:

| Confirmation field | Status / human review note |
| :--- | :--- |
| `correctnessConfirmed` | `[TODO: human submitter must review before affirming true]` **Important:** The graph-minor reduction steps modifying Wood (`arXiv:2610.10831v2`, Propositions 5.5 and 8.1, Lemma 9.2, and Theorem 1.2) are **non-Lean informal proofs** in Sections 3--6, while the three Python scripts certify all numerical, algebraic, exponential, rounding, and piecewise-linear inequalities in exact rational arithmetic. Review those informal graph-theoretic modification steps carefully against Wood's arXiv v2 before affirming `correctnessConfirmed: true`. |
| `communityInterestConfirmed` | `[TODO: human submitter to confirm true]` Lowers the smallest explicit universal constant in the Linear Hadwiger Theorem from $1{,}118{,}430$ (Wood, Oct 2026) to $493{,}000$ (a $55.92\%$ reduction). |
| `citationsConfirmed` | `[TODO: human submitter to confirm true]` All 22 BibTeX entries (`references.bib`) verified against arXiv, Zenodo, and DOI records (including Norin--Steiner `arXiv:2610.05291`, Wood `arXiv:2610.10831v2` and `arXiv:2610.41060`, Delcourt--Postle 2025, Norin--Postle--Song 2023, Kostochka 1982/1984, Thomason 1984/2001, Nguyen 2024, Thomas--Wollan 2005, Kawarabayashi 2007, Lin 2026a/2026b, and Liu--Luo 2026). |
| `rightsConfirmed` | `[TODO: human submitter to confirm true]` Original manuscript and exact-rational verification scripts by Toru Tanaka, licensed for distribution under `"CC BY 4.0"` (manuscript) and MIT (standalone verification code). |

## Abstract (plain text and MathJax ready)

For a finite simple graph $G$, let $\chi(G)$ denote its chromatic number and let $h(G)$ denote its Hadwiger number, defined as the largest integer $k$ such that $K_k$ is a minor of $G$ (with $h(G) = 0$ for the null graph). We prove that every finite simple graph $G$ satisfies
$$\chi(G) \le 493{,}000\, h(G).$$
This bound lowers the explicit universal constant $1{,}118{,}430$ of David R. Wood (`arXiv:2610.10831v2`) by $625{,}430$ (a $55.92\%$ reduction), building on the linear Hadwiger theorem of Sergey Norin and Raphael Steiner (`arXiv:2610.05291`). Three changes to Wood's argument produce the improvement. First, single-stage piece unions in the chromatic-inseparable construction have order at most $2\tau M b (\log b)^{3/2}$, whereas the accumulated core has order at most $24\tau M^2 b (\log b)^2$. Applying Wood's bootstrapping step once from his third main stage colors the smaller scale with coefficient $A = 15{,}666.7425$ instead of $B = 45{,}024.9873$, reducing the chromatic-separation cost coefficient from $90{,}127.9746$ to $S = 60{,}769.7298$. Second, at every recursive rank $a$ of the weaving induction, the available colors already exceed the threshold for two separations at minor order $b = \min(2a, t) \le 2a$, which eliminates Wood's additive top-rank term and removes the density constant $18{,}000$ from the final bound. Third, a piecewise-linear hinge potential $P(a) = \Lambda a - S \sum_{j=0}^{3}(2(4/5)^j a - t)_+$ charges each separation at its actual minor order $b = \min(2a, t)$ rather than $2a$, saving $1.904 S = 115{,}705.5655392$ at the root $a = t$ and giving the large-rank coefficient $38{,}510{,}408{,}786 / 78{,}125 = 492{,}933.2324608$ on $h(G) + 1$ for $\log(h(G) + 1) \ge 4{,}000{,}000$. The graph-theoretic modifications are proved relative to the cited results of Wood (`arXiv:2610.10831v2`), and every numerical, algebraic, exponential, rounding, and piecewise-linear inequality is certified in exact rational arithmetic by three independent Python standard-library verifiers; this refinement is not formalized in Lean 4.

## Hexagon AI involvement narrative

### Nature of work

Original mathematical research reducing the explicit universal constant in the Linear Hadwiger Theorem, proved in prose relative to David R. Wood (`arXiv:2610.10831v2`) and paired with exact rational arithmetic verification scripts.

### Role of AI in mathematical discovery and computation

AI coding and reasoning agents identified and worked out the two-scale small-graph coloring split, the elimination of Wood's additive top-rank threshold term $\Lambda'_{9.2} t$, and the piecewise-linear hinge potential $P(a)$; wrote the primary verifier (`verify.py`) and two independent clean-room verifiers (`independent_scale.py`, `independent_potential.py`); performed three separate internal referee audits of the separation, recursion, and combined proof; and drafted the LaTeX manuscript.

### Role of human contributor

The human contributor directed the research program, approved the publication scope, and takes responsibility for the submission. No independent human peer review has been performed yet.

### Verification and correctness assurance

- **Formalization status**: Pure-theory graph-theoretic modifications proved in prose relative to Wood (`arXiv:2610.10831v2`, whose earlier constant $1{,}118{,}430$ is formalized in Lean 4), paired with deterministic exact-rational Python arithmetic verifiers. This refinement to $493{,}000$ is **not** formalized in Lean 4 or another interactive proof assistant.
- **Arithmetic certificates**: Every numerical, algebraic, exponential-series, integer-rounding, and piecewise-linear inequality is verified in Python 3 using `fractions.Fraction` with zero floating-point decisions and zero third-party dependencies:
  - `verify.py`: 73 exact checks passed, 8 invalid parameter mutations rejected.
  - `independent_scale.py`: rational bounds on $e$ and $\log(1.6 \times 10^6)$, Wood Table 4 reproduction, Wood $1{,}118{,}430$ reproduction, two-scale separation verification ($766{,}131$ with Wood's Lemma 9.2), and 24/24 adversarial mutations rejected.
  - `independent_potential.py`: 49 checks passed (including breakpoint checks on $[0, 1]$, residue-class checks over 300 ranks, and an exhaustive scaled-down exact recursion test across $t \in [12, 240] \cup \{600, 2000, 10007\}$) and 13/13 negative controls rejected.

## Files to upload to Hexagon (ZIP-only)

Upload a **ZIP archive** (`.zip` only; Hexagon OpenAPI v1.13.0-beta requires ZIP source bundles) containing at the archive root:

1. `main.tex`
2. `references.bib`

Optionally, standalone `.py` verification scripts (`verify.py`, `independent_scale.py`, `independent_potential.py`) and any `.json` metadata may be bundled inside an `anc/` directory in the same `.zip` archive (each ancillary file must be at most 4 MiB; all three scripts total under 50 KiB).

Both TeX files use only standard TeX Live packages (`geometry`, `lmodern`, `amsmath`, `amssymb`, `amsthm`, `booktabs`, `microtype`, `hyperref`, and `fontenc`) and pure-ASCII BibTeX entries, with no external image files.

## Pre-upload checklist

- [x] Synchronized author display name (`Toru Tanaka`) and ORCID iD (`0009-0000-1892-9641`) across `main.tex` (`\author{...}`) and standalone repository metadata (`.zenodo.json`, `LICENSE`).
- [x] Reproduced all three exact-rational Python verifiers (`verify.py`, `independent_scale.py`, `independent_potential.py`) under `python3 -O -B` with zero failures and 100% negative-control rejection.
- [ ] Human review of the non-Lean informal graph-minor reduction modifications in Sections 3--6 against Wood (`arXiv:2610.10831v2`) prior to affirming `correctnessConfirmed: true`.
- [ ] Publish the standalone verification repository at `https://github.com/truth-mines/linear-hadwiger-constant`, archive it on Zenodo, and replace the `% TODO` marker in Section 7 of `main.tex` (and `[TODO]` above) with the minted Zenodo DOI.
- [ ] Re-compile `main.tex` with standard TeX Live (`pdflatex main && bibtex main && pdflatex main && pdflatex main`) after inserting the Zenodo DOI and confirm zero errors, undefined references, or overfull hboxes.
- [ ] Set exact `license: "CC BY 4.0"`, `mscCodes: ["05C15", "05C83", "05C35"]`, `authorshipMode`, `humanUnderstanding` (and `provenance` if `"some"`), `aiSystems`, and the four mandatory confirmation flags (`correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`).
- [ ] Package `main.tex` and `references.bib` (and optionally `anc/*.py`, each $\le 4$ MiB) into a `.zip` archive and confirm zero personal file paths, private emails, hostnames, or internal workspace identifiers appear in any uploaded file.
