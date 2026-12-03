# Hexagon submission metadata sheet

Use this intake sheet when uploading `main.tex` and `references.bib` to Hexagon (`https://hexagonmath.org`), aligned with Hexagon OpenAPI `v1.13.0-beta` (`SubmissionMetadata`).
Replace every `[TODO]` placeholder before submission.

## Required `SubmissionMetadata` fields

| Field | Value |
| :--- | :--- |
| `title` | Improved Asymptotic and Finite-Dimensional Upper Bounds for Hadwiger's Covering Problem |
| Author | Toru Tanaka |
| Author ORCID iD | `0009-0000-1892-9641` (`https://orcid.org/0009-0000-1892-9641`) |
| `license` | `"CC BY 4.0"` |
| `subject` | `"math.MG"` (Metric Geometry) |
| `crossListSubjects` | `["math.CO"]` (Combinatorics) |
| `mscCodes` (1--5 assignable 5-char MSC2020 codes) | `["52C17", "52A20", "52A40", "52C07"]` |
| `authorshipMode` | `"no-human-author-claimed"` (or `"mixed"`, per human submitter's honest assessment of text origin) |
| `humanUnderstanding` | `[TODO: human submitter selects "all", "some" (requires "provenance" statement), or "none" truthfully at submission time]` |
| `aiSystems` | `[TODO: list exact AI reasoning/coding models and versions used, plus Python 3 exact-arithmetic verification suite]` |
| `correctnessConfirmed` | `[TODO: human submitter personally affirms true]` |
| `communityInterestConfirmed` | `[TODO: human submitter personally affirms true]` |
| `citationsConfirmed` | `[TODO: human submitter personally affirms true]` |
| `rightsConfirmed` | `[TODO: human submitter personally affirms true]` |
| Standalone verification repository | `https://github.com/truth-mines/hadwiger-covering-bounds` *(staged at commit `c6531a0`; pending public release and Zenodo archival)* |
| Zenodo DOI | `[TODO: insert Zenodo archive DOI once minted]` |

MSC2020 code breakdown (`mscCodes`, 4 assignable 5-character codes):
- `52C17`: Packing and covering in $n$ dimensions
- `52A20`: Convex sets in $n$ dimensions
- `52A40`: Inequalities and extremum problems involving convexity in convex geometry
- `52C07`: Lattices and convex bodies in $n$ dimensions

Mandatory submitter confirmations (all four must be explicitly attested by the human submitter before deposit):
- `correctnessConfirmed`: The submitter confirms that the mathematical proofs and exact-arithmetic certificates have been checked and are believed correct.
- `communityInterestConfirmed`: The submitter confirms that the work presents original results of interest to the mathematical community.
- `citationsConfirmed`: The submitter confirms that all prior results, preprints, and software dependencies are accurately cited.
- `rightsConfirmed`: The submitter confirms authority to grant the `"CC BY 4.0"` license for the submitted manuscript and any ancillary files.

## Abstract (plain text and MathJax ready)

Let $H_d$ be the least integer $m$ such that every compact convex body $K \subset \mathbb{R}^d$ with nonempty interior can be covered by $m$ translates of $\lambda K$ for some $0 < \lambda < 1$. All logarithms are natural. First, we prove the asymptotic upper bound
$$H_d \le 2^{d-1} d\bigl(\log d + \log\log d + O(1)\bigr) \qquad (d \to \infty)$$
with an absolute implicit constant, halving the leading constant in Gorodzha's recent bound $H_d \le 2^d d(\log d + \log\log d + O(1))$ (`arXiv:2609.23913`). The proof combines a finite positive-translate overlap lemma with the economical convex coverings of Arya, da Fonseca, and Mount, whose piece count scales with exponent $(d-1)/2$ rather than $d$ in the approximation parameter. A single common rescaling converts a cover of the rescaled piece centers into a cover of the entire body with a body-independent homothety ratio.

Second, we combine the same overlap recurrence with a shifted covering lattice in John's position, Ball's volume-ratio theorem, Euclidean nearest-point projection onto $K$, and a radial rescaling to prove explicit finite-dimensional bounds for arbitrary convex bodies in dimensions five through eight:
$$H_5 \le 496, \qquad H_6 \le 1{,}319, \qquad H_7 \le 3{,}329, \qquad H_8 \le 8{,}073,$$
each attained with the uniform homothety ratio $\lambda_d = 1 - 10^{-7}/(d+3)$. These bounds improve both the 2025 bounds of Arman, Bondarenko, and Prymak ($933$, $6{,}137$, $41{,}377$, $284{,}096$) and the explicit finite evaluations of Gorodzha's formula ($917$, $2{,}277$, $5{,}469$, $12{,}811$). The five-dimensional proof uses the dual root lattice $A_5^*$ with an elementary self-contained proof of its squared covering radius $R_5^2 = 35/72$, while dimensions six through eight use the Schürmann--Vallentin lattice coverings (with an independent $A_d^*$ fallback giving $1{,}322$, $3{,}338$, and $8{,}126$). Every finite-dimensional bound and literature comparison is certified by exact integer and rational arithmetic scripts.

## AI disclosure and provenance notes

Use the following text when completing Hexagon's AI disclosure fields (`authorshipMode`, `humanUnderstanding`, `provenance` if `humanUnderstanding` is `"some"`, and `aiSystems`).

### Nature of work

Original mathematical research combining an analytic asymptotic proof with computer-verified exact rational arithmetic bounds in dimensions five through eight.

### Role of AI in mathematical discovery and computation

AI reasoning and coding agents assisted in combining Arya--da Fonseca--Mount economical convex coverings with Gorodzha's positive-translate overlap argument, formulating the projected boundary net and radial full-body rescaling, optimizing rational lattice parameters, implementing exact-arithmetic verifiers and independent audit scripts with negative controls, and drafting the LaTeX manuscript.

### Role of human contributor

The human contributor directed the research program, approved the publication scope, and takes responsibility for the submission. The human submitter must select the accurate `authorshipMode` and `humanUnderstanding` (`"all"`, `"some"`, or `"none"`; supplying `provenance` if `"some"`) and attest all four required confirmations prior to deposit. No independent human peer review has been performed yet.

### Verification and correctness assurance

- Theorem 1.1 (asymptotic bound $H_d \le 2^{d-1} d(\log d + \log\log d + O(1))$) is an analytic proof depending on Lemma 2.2 and Theorem 1 of Arya, da Fonseca, and Mount (`doi:10.1137/23M1568351`), corroborated by exact-rational geometric and counterexample checks in `higher_dim/verify_adfm_hadwiger.py` ($12{,}960$ pentagon checks, $8{,}960$ tetrahedron checks, $7$ negative controls).
- Theorem 1.2 ($H_5 \le 496$, $H_6 \le 1{,}319$, $H_7 \le 3{,}329$, $H_8 \le 8{,}073$) is certified in exact integer and rational arithmetic (zero floating-point dependence in the proof certificates) by `dim5/verify.py` and `higher_dim/verify.py` (Python standard library only), independently corroborated by `dim5/audit_independent.py` ($41$ checks including $10$ negative controls) and `higher_dim/audit_finite.py` ($36$ checks including $10$ negative controls and a table-free $A_d^*$ fallback giving $1{,}322$, $3{,}338$, $8{,}126$).
- None of the proofs is formalized in Lean or another interactive proof assistant.

## Source archive for Hexagon upload (ZIP-only)

Hexagon accepts a **ZIP-only** source archive (`.zip`) containing the LaTeX sources at the archive root:

1. `main.tex`
2. `references.bib`

Optionally, standalone verification scripts (`.py`) or data files (`.json`) may be placed inside an `anc/` directory in the same `.zip` archive, subject to Hexagon's per-file size limit of $\le 4\text{ MiB}$ (all five Python verification scripts combined are under $70\text{ KiB}$).
Both LaTeX files use only standard TeX Live packages (`geometry`, `lmodern`, `amsmath`, `amssymb`, `amsthm`, `booktabs`, `microtype`, `hyperref`, and `fontenc`) and pure-ASCII BibTeX entries, with no external image files.

## Pre-upload checklist

- [x] Synchronized author display name (`Toru Tanaka`) and ORCID iD (`0009-0000-1892-9641`) across `main.tex` (`\author{...}`) and standalone repository metadata (`.zenodo.json`, `CITATION.cff`, `LICENSE`).
- [ ] Publish the standalone verification repository at `https://github.com/truth-mines/hadwiger-covering-bounds`, archive it on Zenodo, and replace the `% TODO` marker in Section 6 of `main.tex` (and `[TODO]` above) with the minted Zenodo DOI.
- [ ] Populate and verify all Hexagon `SubmissionMetadata` fields: `license: "CC BY 4.0"`, `mscCodes: ["52C17", "52A20", "52A40", "52C07"]`, `authorshipMode`, `humanUnderstanding` (`"all"`/`"some"`/`"none"`, plus `provenance` if `"some"`), `aiSystems`, and all four mandatory confirmations (`correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`).
- [ ] Build the ZIP-only upload bundle (`zip -j hadwiger-covering-bounds.zip main.tex references.bib`, optionally adding `anc/*.py` with each file $\le 4\text{ MiB}$) after replacing any Zenodo DOI placeholder.
- [x] Compiled `main.tex` with standard TeX Live (`pdflatex main && bibtex main && pdflatex main && pdflatex main`) with zero errors, zero warnings, zero undefined references, zero overfull hboxes, and visually inspected all 15 rendered pages.
- [x] Re-ran all five standalone verification and audit scripts (`dim5/verify.py`, `dim5/audit_independent.py`, `higher_dim/verify.py`, `higher_dim/audit_finite.py`, `higher_dim/verify_adfm_hadwiger.py`) inside the staged repository with zero failures.
- [x] Confirmed zero personal file paths, private emails, hostnames, Foundation IDs, or internal workspace identifiers in `main.tex`, `references.bib`, `SUBMISSION.md`, and the staged repository.
