# Hexagon submission metadata and checklist

## Preprint metadata

- **Title**: Computer-Verified Upper Bounds on Unit-Distance-Avoiding Densities in Dimensions Two, Three, and Four
- **Author**: `tomato414941` (replace with ORCID-linked author name before upload, see `% TODO` in `main.tex`)
- **Primary category**: `math.CO` (Combinatorics)
- **Secondary categories**: `math.MG` (Metric Geometry), `math.CA` (Classical Analysis and ODEs)
- **License**: Creative Commons Attribution 4.0 International (`CC-BY-4.0`)
  - Chosen for consistency and clear attribution with point configurations adapted from Carson Crocker's archive (`doi:10.5281/zenodo.23887544`, CC BY 4.0; CC BY 4.0 requires attribution rather than ShareAlike).
- **Build target**: Standard `pdflatex main && bibtex main && pdflatex main && pdflatex main` using `main.tex` and `references.bib`.

## Abstract (plain text for intake form)

Let m_1(R^d) denote the supremum of centered-cube upper densities of Lebesgue-measurable subsets of R^d containing no two points at Euclidean distance 1. Using exact rational dual certificates verified with arbitrary-precision ball arithmetic in Arb (python-flint 0.9.0), we prove m_1(R^2) <= 1234191/5000000 = 0.2468382, m_1(R^3) <= 14843/100000 = 0.148430, and m_1(R^4) <= 44721/500000 = 0.089442. Each bound improves the corresponding bound in Carson Crocker's November 2026 Zenodo archive (doi:10.5281/zenodo.23887544). The improvements are 1.878e-5 in R^2, 2.260e-5 in R^3, and 2.076e-4 in R^4. In dimensions 3 and 4, the dual linear programs include James Davies's October 2026 radial derivative identity (arXiv:2610.12301) together with newly mined Boolean quadric inequalities (and, in R^4, the centered 600-cell shell bound). In dimension 2, the certificate combines Crocker's rescaled 23-vertex graph inequality with 19 rational planar hypermetric cuts. Point configurations adapted from Crocker's archive are attributed under CC BY 4.0. None of the three bounds crosses the next integer chromatic-number threshold (1/5, 1/7, or 1/12).

## AI usage disclosure (for Hexagon intake form)

- **Role of AI tools**: AI coding agents assisted with numerical cutting-plane search, coordinate and dual-multiplier optimization, Python and Arb verifier and test-suite implementation, independent audit scripts, and manuscript drafting under human direction.
- **Verification independence**: Correctness of all three density upper bounds does not depend on the search heuristics or AI prose. Every bound is certified directly by deterministic Python scripts (`verify.py`) checking frozen rational JSON certificates with exact rational arithmetic (`fractions.Fraction`) and 128-bit Arb midpoint-radius ball arithmetic (`python-flint 0.9.0`), corroborated by independent checkers using separate interval-enclosure methods.
- **Formalization status**: Computer-verified exact rational and Arb interval-arithmetic certificate proofs. Not formalized in Lean or another proof assistant.

## Linked artifacts and certificate digests

- Planar (`d = 2`): `experiments/planar-unit-distance-density/certificate.json`
  - SHA-256: `c6d2aa0fd12b4fa824c90faa89c56cd4aae30f80f9e6163464915d68b1f287fc`
- Three-dimensional (`d = 3`): `experiments/unit-distance-density/derivative-certificate.json` (also staged in `truth-mines/three-d-unit-distance-density`)
  - SHA-256: `79edbd4288f9c7a7efbc6d177b60aca3dea80306d3511c9f5fb7fc2faa4c3810`
- Four-dimensional (`d = 4`): `experiments/four-d-unit-distance-density/certificate.json`
  - SHA-256: `0a1c15a89e5ecdac728d7b3422a08a6e2e444c65c1fb789b219ee16f30a2ded0`

## Upload checklist

- [ ] Decide author display name and ORCID iD, and synchronize it across `main.tex` (`\author{...}`) AND standalone repo metadata (`.zenodo.json`, `CITATION.cff`, `LICENSE`) before tagging a new Zenodo release.
- [ ] **Prerequisite**: Push the staged `three-d-unit-distance-density` update (`0.148430`, commit `123df1e`) to `https://github.com/truth-mines/three-d-unit-distance-density` BEFORE uploading this paper (Section 5 states that both 3D certificates are packaged there), and replace the `% TODO` marker in Section 5 of `main.tex` with any newly minted Zenodo DOI.
- [x] Compiled `main.tex` with TeX Live 2023 `pdflatex` + `bibtex` (11 pages, Letter, zero errors/warnings, visually inspected tables and references; re-compile once after author/DOI update).
- [ ] Confirm CC BY 4.0 license selection on the Hexagon upload form and verify the attribution statement for Carson Crocker (`doi:10.5281/zenodo.23887544`).
- [ ] Fill out the Hexagon AI transparency section using the disclosure text above (and attach transcripts or repository links if requested).
- [ ] Upload `main.tex` and `references.bib` (or the compiled source bundle) to `https://hexagonmath.org`.
