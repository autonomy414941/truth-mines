# Hexagon submission metadata sheet

Use this intake sheet when uploading `main.tex` and `references.bib` to Hexagon (`https://hexagonmath.org`).
Replace every `[TODO]` placeholder before submission.

## Core metadata

| Field | Value |
| :--- | :--- |
| Title | A Kernel-Verified Upper Bound of 0.358 on the Hypercube $C_6$ Edge Turán Density |
| Author | Toru Tanaka |
| Author ORCID iD | `0009-0000-1892-9641` (`https://orcid.org/0009-0000-1892-9641`) |
| Suggested license | CC BY 4.0 (Creative Commons Attribution 4.0 International) |
| Primary arXiv-style category | `math.CO` (Combinatorics) |
| Secondary arXiv-style category | `cs.LO` (Logic in Computer Science) |
| MSC2020 primary | `05C35` (Extremal problems in graph theory) |
| MSC2020 secondary | `05C38` (Paths and cycles), `68V20` (Formalization of mathematics in connection with theorem provers), `68V15` (Theorem proving) |
| Standalone Lean 4 repository | `https://github.com/truth-mines/hypercube-c6-turan` *(published at commit `7685966`; registered on Palomar as `PALOMAR-2026-12-03-000065`; Zenodo archival pending)* |
| Palomar URL | `https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000065&version=1` |
| Zenodo DOI | `[TODO: insert Zenodo archive DOI once minted]` |

## Hexagon `SubmissionMetadata` fields (OpenAPI v1.13.0-beta)

- `license`: `"CC BY 4.0"`
- `subject`: `"math.CO"`, `crossListSubjects`: `["cs.LO"]`
- `mscCodes`: `["05C35", "05C38", "68V20", "68V15"]`
- `authorshipMode`: `"no-human-author-claimed"` (or `"mixed"`, per contributor's honest assessment of text origin)
- `humanUnderstanding`: human contributor selects `"all"`, `"some"` *(requires `provenance` statement)*, or `"none"` truthfully at submission time
- `aiSystems`: list the AI reasoning/coding models used plus `Lean 4 (v4.33.1 / v4.35.0)` and `Palomar Comparator`
- `formalizations`: `[{"platform": "Palomar", "url": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000065&version=1"}]` *(do NOT upload `.lean` source files to Hexagon)*
- Mandatory boolean confirmations (human contributor must personally affirm): `correctnessConfirmed: true`, `communityInterestConfirmed: true`, `citationsConfirmed: true`, `rightsConfirmed: true`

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

The human contributor directed the research program, approved the release scope, and takes responsibility for the submission. No independent human peer review has been performed yet (matching `formalization.yaml`: `status: agent-reviewed`).

### Verification and correctness assurance

Every mathematical theorem in the paper is formally verified in Lean 4 (`v4.33.1` in `tomato414941/truth-mines` at `8f2f695`; packaged in Lean `v4.35.0` at `truth-mines/hypercube-c6-turan` for Palomar Comparator verification) inside the trusted kernel (`decide +kernel`, zero `sorry`, zero `native_decide`, standard axioms only).
In the `tomato414941/truth-mines` source repository, the raw integer SDP certificate (`experiments/hypercube-c6-turan/certificate_data.json`) is also independently verified by a pure-Python standard-library script (`verify_certificate.py`).

### Supplementary AI logs

Optional. Attach condensed session notes or link the standalone Lean repository commit history if desired.

## Files to upload to Hexagon

Upload individual files (`main.tex` and `references.bib`) or a **ZIP-only** source archive (`.zip`; Hexagon rejects `.tar.gz` archives and prohibits `.lean` files inside uploads) containing two files:

1. `main.tex`
2. `references.bib`

Both files use only standard TeX Live packages (`geometry`, `lmodern`, `amsmath`, `amssymb`, `amsthm`, `booktabs`, `microtype`, `hyperref`, and `fontenc`) and pure-ASCII BibTeX entries, with no external image files.

## Pre-upload checklist

1. ~~Decide author display name and ORCID iD~~ Synchronized `Toru Tanaka` (`0009-0000-1892-9641`) across `main.tex` (`\author{...}`) and standalone repo metadata (`.zenodo.json`, `formalization.yaml`, `LICENSE`).
2. Complete `--paranoid` Palomar Comparator verification, publish the standalone Lean 4.35.0 repository at `https://github.com/truth-mines/hypercube-c6-turan`, archive it on Zenodo, register it on Palomar, and replace the `% TODO` marker in Section 5 of `main.tex` with the Zenodo DOI and Palomar ID.
3. Re-compile with standard TeX Live (`pdflatex main && bibtex main && pdflatex main && pdflatex main`) after replacing placeholders and confirm zero errors/warnings.
4. Re-run `lake build Challenge Solution` and `lake comparator --paranoid --config comparator.json` on the standalone release commit (and confirm `8f2f695` in `tomato414941/truth-mines` for the Python verifier reference).
5. Confirm that no personal file paths, private emails, hostnames, or internal workspace identifiers appear in `main.tex` or `references.bib`.
