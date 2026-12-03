# Hexagon submission metadata sheet

Use this intake sheet when uploading a ZIP source bundle (`main.tex` and `references.bib`) to Hexagon (`https://hexagonmath.org`, OpenAPI `v1.13.0-beta`).
Replace every `[TODO]` placeholder and confirm every human-attestation field before submission.

## Required `SubmissionMetadata` fields

| API field | Value / guidance |
| :--- | :--- |
| `title` | `An 86-Part Borsuk Cover in Eight Dimensions` |
| `authors` | `Toru Tanaka` (ORCID: `0009-0000-1892-9641`, `https://orcid.org/0009-0000-1892-9641`) |
| `license` | `"CC BY 4.0"` |
| `mscCodes` | `["52C17", "52A20", "52A37"]` (1--5 valid assignable 5-char MSC2020 codes: `52C17` Packing and covering in $n$ dimensions, `52A20` Convex sets in $n$ dimensions, `52A37` Other problems of combinatorial convexity) |
| Primary / secondary arXiv-style categories | `math.MG` (Metric Geometry), `math.CO` (Combinatorics) |
| `authorshipMode` | `[HUMAN CONFIRM]` Confirm the exact API enum for human-directed research with substantial AI assistance in proof discovery, exact-rational verification, and manuscript drafting |
| `humanUnderstanding` | `[HUMAN CONFIRM: "all" | "some" | "none"]` Select `"all"` if the human submitter has directly verified the complete self-contained proof (Sections 2--4); select `"some"` (and populate `provenance`) or `"none"` otherwise |
| `provenance` | Required only if `humanUnderstanding` is `"some"`: specify which sections/results were checked directly by the human submitter versus verified by `verify.py` and `independent.py` |
| `aiSystems` | `[HUMAN CONFIRM]` List the AI systems used (coding and reasoning agents assisting with decomposition discovery, rational polytope certificate formulation, verifier implementation, independent reviews, and LaTeX drafting) |
| Standalone verification repository | `https://github.com/truth-mines/borsuk-eight-dimensional-cover` *(pending public release and Zenodo archival)* |
| Zenodo DOI | `[TODO: insert Zenodo archive DOI once minted]` |

## Mandatory submission confirmations (human submitter must attest)

| API field | Required confirmation |
| :--- | :--- |
| `correctnessConfirmed` | `[HUMAN CONFIRM: true]` Confirm that the mathematical proof and rational verification scripts (`verify.py`, `independent.py`) have been verified to the submitter's satisfaction |
| `communityInterestConfirmed` | `[HUMAN CONFIRM: true]` Confirm that lowering the eight-dimensional Borsuk upper bound from $89$ to $86$ (with certified $d_{8,86}^2 \le 599{,}677/600{,}000$) is of interest to the mathematical community |
| `citationsConfirmed` | `[HUMAN CONFIRM: true]` Confirm that all prior work (Jung, Borsuk, Perkal, Eggleston, Grunbaum, Lassak, Schramm, Bourgain--Lindenstrauss, Kahn--Kalai, Bondarenko, Jenrich--Brouwer, Tolmachev--Voronov, Arman et al., Chalmers, Tolmachev, Pullagurla, and the 9D counterexample) is accurately cited |
| `rightsConfirmed` | `[HUMAN CONFIRM: true]` Confirm that the submitter holds all necessary rights to distribute the manuscript and verification code under `CC BY 4.0` / MIT |

## Abstract (plain text and MathJax ready)

Let $b(n)$ denote the $n$-dimensional Borsuk number, the least integer $m$ such that every bounded subset of $\mathbb{R}^n$ of positive diameter $D$ can be partitioned into $m$ subsets of diameter strictly less than $D$. We prove that every bounded subset of $\mathbb{R}^8$ of positive diameter $D$ can be partitioned into at most $86$ subsets, each of squared diameter at most $(599{,}677 / 600{,}000)\,D^2$. In particular, $b(8) \le 86$ and the eight-dimensional $86$-part diameter constant satisfies $d_{8,86} \le \sqrt{599{,}677 / 600{,}000} < 0.999731$. This improves Tolmachev's November 2026 bound $b(8) \le 89$ (`arXiv:2611.16775`) and Lassak's classical bound $b(8) \le 129$. Following Lassak, we enclose any rescaled unit-diameter set in the lens $L = B(0, 2/3) \cap B((2/3)e_8, 1)$ via Jung's theorem and split $L$ horizontally at height $t = 81/200$. Instead of keeping the upper cap as one piece, we partition it into eight regular-simplex normal cones in $\mathbb{R}^7$, establishing a uniform inner-product lower bound of $-7/9$ via a rank-one-shifted positive definite metric. Cutting at $t = 81/200$ increases the angular tolerance of the lower layer enough to accommodate the $78$-region normal partition of $\{\pm (59/25) e_i\}_{i=1}^7 \cup H_7$ from Tolmachev's Proposition 5.2. We prove the lower-layer angular bound $-\mu = -61/1000$ directly through an exact finite rational polytope certificate on $12$ coordinate-region vertices and $15$ half-cube vertices. Every inequality in the proof uses exact rational arithmetic and is independently checked by two standard-library Python verifiers.

## Hexagon AI involvement narrative

### Nature of work

Original mathematical research with an exact finite rational computer-verified certificate.

### Role of AI in mathematical discovery and computation

AI coding and reasoning agents assisted in identifying the lowered cut height and eight-part regular-simplex cap decomposition, formulating the exact rational polytope certificate for the lower layer, writing the two independent Python standard-library verifiers (`verify.py` and `independent.py`), performing automated independent reviews, and drafting the LaTeX manuscript.

### Role of human contributor

The human contributor directed the research program, approved the release scope, and takes responsibility for the submission. No independent human peer review has been performed yet.

### Verification and correctness assurance

The proof is completely self-contained and relies solely on elementary Euclidean geometry and exact rational arithmetic. All finite vertex enumerations ($12$ coordinate-region vertices and $15$ half-cube vertices, with all $225$ ordered bilinear pairs), all three squared-diameter inequalities, and six negative controls are verified deterministically in `verify.py` using Python 3's standard-library `fractions.Fraction`. A separately written checker (`independent.py`) reproduces the construction directly from its parameters, executing $61$ positive checks and $15$ negative controls (including exact Proposition 5.2 checks, explicit extremal pairs, meridian bounds, and seeded numerical counterexample searches). Not formalized in Lean or another interactive proof assistant.

## Linked artifacts and digests

- Primary exact rational verifier (`verify.py`):
  - SHA-256: `2b5381ba8acc0b858d14979b5590d048d7ac49089912e565b0887cea314ec8a6`
- Independent checker (`independent.py`):
  - SHA-256: `6408df66177be43b375a856b48f525d9476058ddd19d6e50eabf1cc912ea7b08`

## Source archive format (ZIP-only)

Upload a **ZIP** archive (`.zip` only, as required by Hexagon OpenAPI `v1.13.0-beta`) containing at top level:

1. `main.tex`
2. `references.bib`

Optionally, ancillary verification scripts (`.py` or `.json`, each at most 4 MiB) may be included inside an `anc/` directory in the ZIP archive (for example, `anc/verify.py` at 4 KiB and `anc/independent.py` at 32 KiB).
Both LaTeX files use only standard TeX Live packages (`geometry`, `lmodern`, `amsmath`, `amssymb`, `amsthm`, `booktabs`, `microtype`, `hyperref`, and `fontenc`) and pure-ASCII BibTeX entries, with no external image files.

## Pre-upload checklist

- [x] Synchronized author display name (`Toru Tanaka`) and ORCID iD (`0009-0000-1892-9641`) across `main.tex`, `SUBMISSION.md`, and standalone repository metadata (`.zenodo.json`, `CITATION.cff`, `LICENSE`).
- [ ] Publish the standalone verification repository at `https://github.com/truth-mines/borsuk-eight-dimensional-cover`, archive it on Zenodo, and replace the `% TODO` marker in Section 5 of `main.tex` (and in this file) with the Zenodo DOI.
- [ ] Re-compile `main.tex` with standard TeX Live (`pdflatex main && bibtex main && pdflatex main && pdflatex main`) after inserting the Zenodo DOI and confirm zero errors, zero warnings, and zero overfull hboxes.
- [x] Verified both `python3 -O -B verify.py` and `python3 -O -B independent.py` pass with exit status `0` inside the standalone repository.
- [x] Confirmed no personal file paths, private emails, hostnames, IP addresses, credential IDs, or internal workspace identifiers appear in `main.tex`, `references.bib`, `SUBMISSION.md`, or the standalone repository.
- [ ] Confirm `license: "CC BY 4.0"`, `mscCodes: ["52C17", "52A20", "52A37"]`, `authorshipMode`, `humanUnderstanding` (and `provenance` if `"some"`), `aiSystems`, and all four mandatory confirmations (`correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`).
- [ ] Package `main.tex`, `references.bib` (and optionally `anc/verify.py`, `anc/independent.py`) into a `.zip` archive and upload to `https://hexagonmath.org`.
