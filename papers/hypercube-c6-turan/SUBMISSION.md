# Hexagon submission metadata sheet

Use this intake sheet when uploading `main.tex` and `references.bib` to Hexagon (`https://hexagonmath.org`).
Replace every `[TODO]` placeholder before submission.

## Core metadata

| Field | Value |
| :--- | :--- |
| Title | A Kernel-Verified Upper Bound of 0.358 on the Hypercube $C_6$ Edge Turán Density |
| Author | `[TODO: replace tomato414941 in main.tex with ORCID-linked author name]` |
| Author ORCID iD | `[TODO: 0000-0000-0000-0000]` |
| Suggested license | CC BY 4.0 (Creative Commons Attribution 4.0 International) |
| Primary arXiv-style category | `math.CO` (Combinatorics) |
| Secondary arXiv-style category | `cs.LO` (Logic in Computer Science) |
| MSC2020 primary | `05C35` (Extremal problems in graph theory) |
| MSC2020 secondary | `05C38` (Paths and cycles), `68V20` (Formalization of mathematics in connection with theorem provers), `68V15` (Theorem proving) |
| Standalone Lean 4 repository | `https://github.com/truth-mines/hypercube-c6-turan` *(pending public release, Zenodo archival, and Palomar registration)* |
| Palomar ID | `[TODO: insert Palomar registration ID once issued]` |
| Zenodo DOI | `[TODO: insert Zenodo archive DOI once minted]` |

## Abstract (plain text and MathJax ready)

Let $Q_n$ denote the $n$-dimensional hypercube graph on $2^n$ vertices with $n 2^{n-1}$ edges, and let $\pi_e(C_6) = \limsup_{n \to \infty} \operatorname{ex}(Q_n, C_6) / (n 2^{n-1})$ be the edge Turán density of the $6$-cycle $C_6$ in $Q_n$. We prove that every $C_6$-free subgraph $G \subseteq Q_n$ with $n \ge 4$ satisfies the explicit finite-dimension edge density bound
$$\frac{|E(G)|}{n 2^{n-1}} \le \frac{36{,}037{,}459}{100{,}663{,}296} + \frac{236{,}320{,}301}{2^{20}(n-1)} + \frac{1{,}394{,}529}{2^{20}(n-2)} + \frac{393{,}955}{2^{20}(n-3)} \le \frac{179}{500} + \frac{228}{n-3}.$$
In particular, $\pi_e(C_6) \le 36{,}037{,}459 / 100{,}663{,}296 < 179/500 = 0.358$. This bound improves both Baber's 2012 flag-algebra upper bound of $0.36577$ (at every finite dimension $n \ge 29{,}347$) and the November 2026 Lean 4 bound of $0.3649$ by `nil-commits` (at every $n \ge 33{,}047$). Our proof combines an exact pigeonhole zero-density bound for $2$-faces with at least three edges, a $Q_1$- and $Q_2$-rooted exact integer flag-algebra semidefinite programming certificate on $Q_4$, and an averaging argument over oriented $4$-subcubes of $Q_n$. The entire proof, including every finite certificate check via Kronecker-packed integer inner products, is formally verified inside the Lean 4 kernel (`decide +kernel`) using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`, with no `sorry` and no `native_decide`.

## Hexagon AI involvement intake answers

Use the following statements to fill Hexagon's AI disclosure fields (adjust wording if the submission UI updates its field labels).

### Nature of work

Original mathematical research with a complete machine-checked Lean 4 formalization.

### Role of AI in mathematical discovery and computation

AI coding and reasoning agents assisted in formulating and rounding the $Q_4$ flag-algebra SDP certificate, designing the Kronecker-packed pure-kernel verification architecture, writing the Lean 4 proof modules and standalone Python verifier, and drafting the LaTeX manuscript.

### Role of human contributor

The human contributor selected the problem, directed the proof and verification strategy, audited the formal statement definitions and proof pipeline, and takes responsibility for the submission.

### Verification and correctness assurance

Every mathematical theorem in the paper is formally verified in Lean 4 (`v4.33.1` in `truth-mines`; packaged in Lean `v4.35.0` for Palomar Comparator verification) inside the trusted kernel (`decide +kernel`, zero `sorry`, zero `native_decide`, standard axioms only).
The raw integer SDP certificate is also independently verified by a pure-Python standard-library script.

### Supplementary AI logs

Optional. Attach condensed session notes or link the standalone Lean repository commit history if desired.

## Files to upload to Hexagon

Upload a source archive (`.tar.gz` or `.zip`) containing two files:

1. `main.tex`
2. `references.bib`

Both files use only standard TeX Live packages (`geometry`, `lmodern`, `amsmath`, `amssymb`, `amsthm`, `booktabs`, `microtype`, `hyperref`, and `fontenc`) and pure-ASCII BibTeX entries, with no external image files.

## Pre-upload checklist

1. Replace `tomato414941` in `main.tex` (`\author{...}`) with the ORCID-linked author name and remove the `% TODO` comment.
2. Publish the standalone Lean 4 repository at `https://github.com/truth-mines/hypercube-c6-turan`, archive it on Zenodo, register it on Palomar, and add the Zenodo DOI and Palomar ID to Section 5 of `main.tex` before upload.
3. Verified on TeX Live 2023 (`pdflatex main && bibtex main && pdflatex main && pdflatex main`): 13 pages (Letter), zero LaTeX/BibTeX errors or warnings, zero undefined references or citations, and visually inspected Tables 1 to 4. Re-compile once after updating author/DOI placeholders.
4. Re-run the standalone Lean repository build and axiom audit on the release commit (`lake build`, `verify_lean.py`, and `verify_certificate.py`).
5. Confirm that no personal file paths, private emails, hostnames, or internal workspace identifiers appear in `main.tex` or `references.bib`.
