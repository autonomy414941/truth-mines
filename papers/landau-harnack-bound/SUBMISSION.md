# Hexagon submission metadata sheet

Use this intake sheet when uploading the LaTeX source bundle to Hexagon (`https://hexagonmath.org`).
Replace every `[TODO]` placeholder and confirm the human-submitter disclosure fields before submission.

## Core metadata (Hexagon OpenAPI v1.13.0-beta)

| Field | Value |
| :--- | :--- |
| Title | A Lower Bound of 0.51025 for Landau's Constant via Half-Plane Harnack Monotonicity |
| Author | Toru Tanaka |
| Author ORCID iD | `0009-0000-1892-9641` (`https://orcid.org/0009-0000-1892-9641`) |
| `license` | `CC BY 4.0` |
| Primary arXiv-style category | `math.CV` (Complex Variables) |
| Secondary arXiv-style category | `math.NA` (Numerical Analysis) |
| `mscCodes` (5-char MSC2020, 1--5 codes) | `30C25`, `30D45`, `31A05`, `65G20`, `65G30` |
| Source bundle format | **ZIP only** (`.zip` containing `main.tex` and `references.bib`) |
| Standalone verification repository | `https://github.com/truth-mines/landau-harnack-bound` *(pending public release and Zenodo archival)* |
| Zenodo DOI (standalone verifier) | `[TODO: insert Zenodo archive DOI once minted]` |
| Upstream certificate archive | Frank Wikström, `doi:10.5281/zenodo.22849858` (MIT License; SHA-256 `e2ddbefbdc299389745c2eb7a3b37c09a3bcd3531ac0ac4f4649909b8a266bbf`) |

MSC2020 code descriptions:

- `30C25`: Covering theorems in conformal mapping theory (primary)
- `30D45`: Bloch functions, normal functions, normal families
- `31A05`: Harmonic, subharmonic, superharmonic functions in two dimensions
- `65G20`: Algorithms with automatic result verification
- `65G30`: Interval and finite arithmetic

## Abstract (plain text and MathJax ready)

Let $B_\infty$ denote the locally univalent Bloch constant and $L$ denote Landau's constant for normalized holomorphic functions on the unit disk $\mathbb{D}$. We prove the strict lower bound
$$L \ge B_\infty > \frac{2041}{4000} = 0.51025.$$
This improves Wikström's September 2026 computer-assisted lower bound $0.5100305329006052\ldots$ (`arXiv:2609.23236v1`) by more than $2.194 \times 10^{-4}$ without re-solving any linear program. For any locally univalent Bloch function $f$ satisfying $(1 - |z|^2)|f'(z)| \le 1$ with $f'(0) = 1$, we introduce the harmonic function $U_\phi(w) = 2\log|1 + w| - \operatorname{Re}\log f'(e^{i\phi} w / (1 + w))$ on the right half-plane $\operatorname{Re} w > 0$. The Bloch bound makes $U_\phi$ strictly positive, so the half-plane Harnack inequality forces the logarithmic excess rate $h_\phi(x) = (\log|f'(re^{i\phi})| - \log\ell(r)) / x$ in $x = r / (1 - r)$ to be nondecreasing along every ray, where $\ell(r) = e^{-2r/(1-r)} / (1 - r)^2$ is the Liu–Minda baseline. All $776$ sources in Wikström's published Zenodo archive (`doi:10.5281/zenodo.22849858`) place their $17{,}852$ certified radii inside $[1/10, 7/10]$ and fall back to $\ell$ on $[7/10, 1)$. Monotonicity of $h_\phi$ converts the certified integral excess on $[1/10, 7/10]$ into a uniform pointwise lower bound on $[7/10, 1)$ and adds an explicit boundary tail to every directional profile. Two independent exact-rational Python verifiers check the analytic constants, the archive SHA-256 digest, all $776$ radial grids, and all $1{,}179$ leaf enclosures, and we re-verify the upstream $80$-digit Arb aggregation and the weakest leaf of each partition group from raw linear programming duals.

## Hexagon AI involvement and authorship intake fields (`SubmissionMetadata`)

Confirm the submitter-attested Hexagon OpenAPI v1.13.0-beta `SubmissionMetadata` fields before uploading:

| Field | Value / Action |
| :--- | :--- |
| `license` | `"CC BY 4.0"` |
| `mscCodes` | `["30C25", "30D45", "31A05", "65G20", "65G30"]` |
| `authorshipMode` | `[TODO: select exact Hexagon enum value with human submitter, e.g. AI-assisted / human-directed research]` |
| `humanUnderstanding` | `[TODO: select one of "all", "some", or "none" as directly attested by Toru Tanaka; if "some", also fill "provenance" detailing which sections/lemmas were verified by the human contributor]` |
| `aiSystems` | `[TODO: list AI coding/reasoning systems used, matching the disclosure below]` |
| `correctnessConfirmed` | `[TODO: human submitter to confirm true after final review]` |
| `communityInterestConfirmed` | `[TODO: human submitter to confirm true]` |
| `citationsConfirmed` | `[TODO: human submitter to confirm true]` |
| `rightsConfirmed` | `[TODO: human submitter to confirm true; Wikström's Zenodo archive doi:10.5281/zenodo.22849858 is MIT-licensed and not redistributed]` |

### Nature of work

Original mathematical research combining an elementary complex-analytic monotonicity lemma (half-plane Harnack inequality) with exact-rational verification over Frank Wikström's published linear-programming certificate archive (`doi:10.5281/zenodo.22849858`).

### Role of AI in mathematical discovery and computation

AI coding and reasoning agents assisted in discovering the half-plane Harnack monotonicity lemma, writing the boundary-propagation proof, implementing the two independent exact-rational Python verifiers (`verify.py` and `independent.py`) and negative-control test suites, executing the upstream 80-digit Arb replays on the weakest leaves (leaves 44, 88, and 98), and drafting the LaTeX manuscript.

### Role of human contributor

The human contributor directed the research program, approved the release scope, and takes responsibility for the submission. No independent human peer review has been performed yet.

### Verification and correctness assurance

- **New analytic and finite steps**: Independently verified by two standard-library Python 3 scripts (`verify.py` and `independent.py`) in exact rational arithmetic (`fractions.Fraction`), checking the pinned Zenodo archive SHA-256 (`e2ddbefbdc299389745c2eb7a3b37c09a3bcd3531ac0ac4f4649909b8a266bbf`), all 776 source SHA-256 digests, all 776 `rr.npy` radial grids (17,852 binary64 dyadics inside `[1/10, 7/10]`), all 1,179 leaf enclosures and shifts across 12 shard logs, rational enclosures of $A(s)$ and $J(s)$ (via degree-64/65 Taylor polynomials, 320-bit outward-rounded range-reduced exponentials, and convex quadrature), and 9 + 39 negative controls (78 checks total in `independent.py`).
- **Upstream certificate spot-check**: Re-ran Wikström's `certify_landau_box_cover.py` at 80 decimal digits (`python-flint==0.9.0`, `numpy==2.5.1`, `scipy==1.18.0`) on the 12-shard aggregate and on the weakest leaf of each group (leaves 44, 88, and 98), matching the archived shard enclosures.
- **Formalization status**: Computer-assisted exact-rational and Arb ball-arithmetic certificate proof. Not formalized in Lean or another interactive proof assistant.

## Source archive to upload to Hexagon

Upload a **ZIP archive** (`.zip` only, per Hexagon OpenAPI v1.13.0-beta) containing:

1. `main.tex`
2. `references.bib`

Optionally, standalone ancillary scripts (such as `verify.py` and `independent.py`, `.py`/`.json` files up to 4 MiB each) may also be bundled under `anc/` inside the same `.zip` archive; Wikström's 3.06 GiB Zenodo archive is never bundled and is referenced by DOI (`10.5281/zenodo.22849858`, MIT License) and SHA-256 digest.
Both LaTeX source files use only standard TeX Live packages (`geometry`, `lmodern`, `amsmath`, `amssymb`, `amsthm`, `booktabs`, `microtype`, `hyperref`, and `fontenc`) and pure-ASCII BibTeX entries, with no external image files.

## Upload checklist

- [x] Synchronized author display name (`Toru Tanaka`) and ORCID iD (`0009-0000-1892-9641`) across `main.tex`, `SUBMISSION.md`, and standalone repository metadata (`.zenodo.json`, `CITATION.cff`, `LICENSE`).
- [ ] Publish the standalone verification repository at `https://github.com/truth-mines/landau-harnack-bound`, archive a release on Zenodo, and replace the `% TODO` marker in Section 5 of `main.tex` (and `[TODO]` above) with the minted Zenodo DOI.
- [ ] Confirm `authorshipMode`, `humanUnderstanding`, and `"CC BY 4.0"` license selection in Hexagon's submission form.
- [x] Compiled `main.tex` with standard TeX Live (`pdflatex main && bibtex main && pdflatex main && pdflatex main`) and visually audited every rendered page PNG for layout, equations, and tables.
- [x] Verified zero errors, zero undefined references, zero overfull hboxes (>5pt), and zero personal/internal leaks across `main.tex`, `references.bib`, `SUBMISSION.md`, and the staged standalone repository.
- [ ] Create a `.zip` bundle containing `main.tex` and `references.bib` and upload it to `https://hexagonmath.org`.
