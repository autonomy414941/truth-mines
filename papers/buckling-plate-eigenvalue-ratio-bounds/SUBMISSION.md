# Hexagon submission metadata sheet

Use this intake sheet when uploading the source bundle to Hexagon (`https://hexagonmath.org`).
It follows the public Hexagon OpenAPI document, version `1.13.0-beta` (`components.schemas.SubmissionMetadata` and `UploadRequest`), as served at `https://hexagonmath.org/api/v1/openapi.json` on 2026-12-03.
Replace every `[TODO]` placeholder before submission.
Nothing has been uploaded or submitted.

## `SubmissionMetadata` fields

Fields marked "required" are in the `required` list of the schema.

| Field | Value |
| :--- | :--- |
| `title` (required, at most 240 characters) | Universal Upper Bounds for the Ratio of the First Two Eigenvalues of the Buckling and Clamped Plate Problems in the Plane |
| `abstract` (required, at most 8000 characters) | The text of the section "Abstract" below (about 2,050 characters of LaTeX source) |
| `subject` (required) | `"math.SP"` (Spectral Theory) |
| `crossListSubjects` | `["math.AP", "math.OC"]` (Analysis of PDEs; Optimization and Control) |
| `mscCodes` (required, 1 to 5 five-character MSC2020 codes) | `["35P15", "35J40", "74K20", "90C22", "65G20"]` (recommended MSC2020-compliant choice; see the notes below) |
| `authors` (required, human contributors in citation order) | Toru Tanaka, ORCID iD `0009-0000-1892-9641` (`https://orcid.org/0009-0000-1892-9641`) |
| `submittingContributorIndex` (required) | `0` |
| `sponsorName` (required; the server replaces it with the authenticated account name) | Toru Tanaka |
| `license` (required) | `"CC BY 4.0"` (`https://creativecommons.org/licenses/by/4.0/`) |
| `authorshipMode` (required) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select "no-human-author-claimed" (recommended), "mixed" or "human" truthfully; the text of main.tex was drafted by Claude Opus 5.5]` |
| `humanUnderstanding` (required) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select "all", "some" (then fill provenance) or "none" truthfully; see the notes below]` |
| `provenance` | Required only if `humanUnderstanding` is `"some"`: `[HUMAN SUBMITTER REQUIRED IF "some": state which parts the human submitter checked directly]` |
| `aiSystems` (array of objects, at most 10; the schema does not fix their properties) | Claude Fable 5.2; Claude Sonnet (helper for two literature searches; version not recorded); `gpt-6.2-sol` (Codex CLI); Gemini 4 Neon; Claude Opus 5.5; `gpt-6.1-terra` (Codex CLI). Roles are in "AI disclosure and provenance notes" below. `[HUMAN SUBMITTER: enter one object per tool in the form and confirm the list before upload]` |
| `correctnessConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `communityInterestConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `citationsConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `rightsConfirmed` (required; may be `false` for a private draft, must be `true` for final submission) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `formalizations`, `palomarUrl`, `prove2Url` | none (the proof is not formalized) |
| `arxivId` | `null` (no arXiv version) |
| `comments` (optional, at most 2000 characters) | `Computer-assisted proof with exact rational certificates; verification programs and certificates in anc/.` |

Standalone verification repository: `https://github.com/tomato414941/truth-mines` (public), directory `experiments/buckling-plate-eigenvalue-ratio-bounds`, commit `b1af94d39838e39119c3044a0d65557fdd409a8f`.
On 2026-12-03 the GitHub API reported the repository as public and this commit as an ancestor of `main` (`main` is 4 commits ahead and 0 behind).
The directory has not changed between that commit and the commit on which this sheet was written.

### MSC2020 codes

Each code below was looked up on 2026-12-03 in Hexagon's catalogue (`GET https://hexagonmath.org/api/v1/msc?q=CODE&scope=assignable`, catalogue MSC2020 with 6006 assignable classes) and in the zbMATH Open classification API; all are assignable.

- `35P15`: Estimates of eigenvalues in context of PDEs (primary)
- `35J40`: Boundary value problems for higher-order elliptic equations (the buckling and clamped plate problems)
- `74K20`: Plates (both problems are plate problems: buckling of a clamped plate and vibration of a clamped plate)
- `90C22`: Semidefinite programming (the cell systems and their dual certificates)
- `65G20`: Algorithms with automatic result verification (the exact rational check)

The requested list was `["35P15", "35J40", "49R05", "90C22", "65G20"]`.
All five codes are assignable in Hexagon's catalogue, but the MSC2020 entry of `49R05` (Variational methods for eigenvalues of operators) says: "Should also be assigned at least one other classification number in Section 49-XX", and that list has no other 49-XX code.
This sheet therefore replaces `49R05` by `74K20`.
If the submitter prefers to keep `49R05`, a list that meets the note is `["35P15", "35J40", "49R05", "49Q10", "90C22"]` (`49Q10`: Optimization of shapes other than minimal surfaces, since the suprema of the two ratios over planar domains are shape optimization problems); it drops `65G20`.

### Notes for choosing `humanUnderstanding`

The proof has three parts of different kinds:

1. **Analytic part (Sections 2 to 6 of `main.tex`).** The norm and compactness lemmas (Lemmas 2.1, 2.2), the spectral decomposition and the Rayleigh--Ritz inequality (Proposition 2.3, Corollary 2.4), the similarity lemma and the normal form (Lemma 3.1, Lemma 3.2, Proposition 3.3), the moments and their identities (Definition 4.1, Lemmas 4.2 to 4.5), the overlap lemma and the Rayleigh--Ritz matrices (Lemmas 5.1, 5.2, Proposition 5.3), the validity of the cell systems (Proposition 6.2), the certificate lemma (Lemma 6.4), the pivot criterion (Lemma 6.5) and the cover test (Lemma 6.6). These are pen-and-paper proofs. They cite only the Rellich--Kondrachov theorem, the spectral theorem for compact self-adjoint operators and Sylvester's criterion; no published eigenvalue inequality is used.
2. **Computation (Proposition 6.7).** Either `verify_bounds.py` with `ratio_system.py`, `moment_forms.py` and `exact_check.py` (462 lines in all), or `independent_verify.py` (335 lines, written by a different model and sharing no code). Checking this part means reading one of these programs against Sections 4 to 6.
3. **Comparison with the literature (Sections 1 and 9).** Not part of the proof.

Selecting `"all"` means the submitter has followed parts 1 and 2. If the submitter has followed only some of them, select `"some"` and name those parts in `provenance`.

## Abstract (plain text and MathJax ready)

Let $\Omega \subset \mathbb{R}^2$ be a nonempty bounded open set. For the buckling problem $\Delta^2 u = -\Lambda\Delta u$ and the clamped plate problem $\Delta^2 u = \Gamma u$, both posed weakly for $u \in H^2_0(\Omega)$, we prove $\Lambda_2/\Lambda_1 \le 991/500 = 1.982$ and $\Gamma_2/\Gamma_1 \le 2501/500 = 5.002$. No regularity of the boundary, no connectedness, no sign condition on the first eigenfunction and no simplicity of the first eigenvalue is assumed. The best published bounds that we found are $2.5$ and $7.103$, both due to Hile and Yeh (1984); the disk gives about $1.7964$ and $4.3311$. In November 2026, Dai, Sun and Zhang showed that the disk maximizes neither ratio; together with their results, the supremum of $\Lambda_2/\Lambda_1$ over smooth bounded connected planar domains lies in $(C_2, 1.982]$ with $C_2 \approx 1.7964$ the value for the disk, and that of $\Gamma_2/\Gamma_1$ lies in $(\rho_2, 5.002]$ with $\rho_2 \approx 4.3311$. The proof normalizes a first eigenfunction $u$ by a similarity of the plane and writes exact linear identities among the integrals $\int x^i y^j \partial^\beta u\, \partial^\delta u$, obtained from integration by parts in $H^2_0(\Omega)$ and from the eigenvalue equation tested with $Pu$ for polynomials $P$. To these it adds the positivity of a Gram matrix and of a Rayleigh–Ritz matrix built from the trial functions $xu$, $yu$, $(x^2-y^2)u$ and $(x^2+y^2-\kappa)u$ on the orthogonal complement of $u$, where $\kappa := b((x^2+y^2)u, u)$ is the only parameter entering nonlinearly. We cut the real line of $\kappa$ into $35$ cells for the buckling problem and $16$ cells for the plate, upper-bounding the quadratic overlap term on each cell around its midpoint $k_0$, and for every cell we give an exact rational Farkas-type certificate that the resulting semidefinite system has no solution. Two verifiers that use only the Python standard library, one of them written separately by another AI model, check all $51$ certificates in exact rational arithmetic in a few seconds.

## AI disclosure and provenance notes

Use the following text for Hexagon's AI disclosure fields (`authorshipMode`, `humanUnderstanding`, `provenance` if `humanUnderstanding` is `"some"`, and `aiSystems`). It agrees with Section 10.5 of `main.tex`.

### Nature of work

Original mathematical research: a semidefinite relaxation of the min-max principle for the planar buckling and clamped plate problems, built from exact identities among the moments of a first eigenfunction in $H^2_0(\Omega)$, combined with 51 exact rational dual certificates on cells of one overlap parameter.

### Role of AI in mathematical discovery and computation

- **Claude Fable 5.2** (agent; the commits that added `experiments/buckling-plate-eigenvalue-ratio-bounds/` carry `Co-Authored-By: Claude Fable 5.2` trailers) developed the relaxation, the certificate search `find_certificates.py`, the exact checker (`verify_bounds.py`, `ratio_system.py`, `moment_forms.py`, `exact_check.py`), the certificates, the proof notes `README.md` and the literature notes.
- **Claude Sonnet** (helper agent; the version was not recorded) ran two of the literature searches listed in `literature-notes.md` (Semantic Scholar citations and the arXiv API).
- **`gpt-6.2-sol`** (Codex CLI, reasoning effort high) wrote `independent_verify.py` from `README.md` without importing the other modules. It reports that it read the other modules and the certificate file on three points of the format that `README.md` then left open (which functions the buckling end cells leave out, the order and sign of the exchanged null identities, and the shape of `nu`), so the second verifier is not a clean-room implementation in the strict sense. It compared the 43,082 constraint forms built by its code and by `ratio_system.py` for all 51 cells and found them equal, made twelve damaged copies of the certificate file (both verifiers reject all twelve; `verify_bounds.py` accepted three of them before its reader was made strict, and those three held the same numbers as the true file), and found no gap in steps 1 to 9 of the proof notes.
- **Gemini 4 Neon** (medium effort) reviewed steps 1 to 9 of the proof notes and the code by reading alone and found no gap.
- Both reviews concerned an earlier state of the directory. The changes made after them (the strict reader, exact numbers only in `ratio_system.py`, wording, and the cover test as the separate function `require_cover` with tests) were not sent back to the reviewers; `gpt-6.2-sol` ran both verifiers again on the final certificate file.
- **Claude Opus 5.5** drafted `main.tex`, `references.bib` and this sheet; re-ran both verifiers in the ZIP layout, two negative controls and the test suite; recomputed every number of Tables 2 and 3 of `main.tex` from the certificate file; and checked the bibliography against Crossref, arXiv and OpenAlex.
- **`gpt-6.1-terra`** (Codex CLI, read-only, reasoning effort medium) audited `main.tex`, `references.bib` and this sheet against `experiments/buckling-plate-eigenvalue-ratio-bounds/`. It confirmed the rotation/translation signs, third-derivative cancellation, Rayleigh–Ritz `+(t-1)d^2` shift, pivoting-free PD test, cover check, both verifiers under `-B -O`, multiplier count (43,082), bit lengths (88/84), minimum `c` values, SHA-256 digests, and Dai–Sun–Zhang v2 consistency (without independently re-checking all 19 primary BibTeX texts, every individual table row, disk ratios, or the live Hexagon OpenAPI JSON). Its three textual findings (fixing `(x^2+y^2-k_0)u` to orthogonal `(x^2+y^2-\kappa)u` in the abstract, clarifying the Dai–Sun–Zhang sentence in Section 9.3, and updating the audit record) were applied before final compilation (the final revision was not sent back for a second pass).
- **Gemini 4 Neon** (orchestrator, in addition to the earlier read-only review of proof notes) coordinated review, merge, cross-vendor audit integration and ZIP packaging.

### Role of human contributor

The human contributor directed the research program, approved the publication scope, and takes responsibility for the submission. The human submitter selects the accurate `authorshipMode` and `humanUnderstanding` (supplying `provenance` if `"some"`) and attests the four required confirmations before deposit. No independent human peer review has been performed yet.

### Verification and correctness assurance

- Re-run for this manuscript on 2026-12-03 from the pinned commit, in the ZIP layout with `anc/certificates.json` uncompressed (Python 3.12.3, standard library only), on a machine separate from the one where the files were written:
  - `python3 -B -O anc/verify_bounds.py anc/certificates.json` printed `buckling: 35 cells checked`, `buckling: lambda_2/lambda_1 <= 991/500 = 1.982000 on every nonempty bounded open set of the plane`, `plate: 16 cells checked`, `plate: lambda_2/lambda_1 <= 2501/500 = 5.002000 on every nonempty bounded open set of the plane`, exit status 0;
  - `python3 -B -O anc/independent_verify.py anc/certificates.json` printed the same four lines without ` = 1.982000` and ` = 5.002000`, exit status 0;
  - no `__pycache__` directory or `.pyc` file was written.
- Negative controls, re-run for this manuscript: changing the buckling `t` from `991/500` to `99/50` makes both verifiers reject the file at the first cell (`REJECTED: the combination depends on the moments`; `Rejected: buckling, cell 1: certificate has a nonzero moment coefficient`); deleting the plate cell `[33/200, 17/100]` makes both reject the cover (`REJECTED: the cells leave a gap above 33/200`; `Rejected: plate: cover has a gap between 33/200 and 17/100`).
- The repository test suite (`test_verify_bounds.py` 17 tests, `test_moment_forms.py` 7, `test_find_certificates.py` 3, `test_known_domains.py` 1 test with 2 cases): 29 passed with pytest 9.2.0, NumPy 2.5.5, SciPy 1.18.1, Clarabel 0.11.1 on Python 3.12.3.
- Every number of Tables 2 and 3 of `main.tex` (system sizes, all 51 cell ends, the constants `c` rounded down, the two smallest `c` as exact fractions, 43,082 multipliers, at most 88-bit denominators and 84-bit numerators) was produced by a script from `certificates.json.gz` and the system builder and exact check of `verify_bounds.py`.
- The floating-point values of Section 8 of `main.tex` are quoted from `README.md` of the experiment (search values) or from a run of `known_domains.py` (disk); they are labelled there as not part of the proof.
- Trust boundary: all decisions use exact rational arithmetic (`fractions.Fraction`, Python integers); no floating-point number enters a check. The certificate search (Clarabel, floating point) needs no trust.
- Bibliography: every DOI was checked against Crossref (title, authors, journal, volume, issue, pages, year), the four arXiv identifiers against the arXiv API, and the statements quoted from Ashbaugh's survey and from both preprints of Dai, Sun and Zhang (including Remark 6.1(i) of arXiv:2611.13018v2) against their arXiv sources. The full texts of the papers listed as not read in Section 9.3 of `main.tex` were not read.
- Formalization status: computer-assisted proof with exact rational certificates. Not formalized in Lean or another interactive proof assistant.

## Source archive for Hexagon upload (ZIP-only)

The `UploadRequest` schema of Hexagon OpenAPI `1.13.0-beta` says: source archives are ZIP-only; scripts and data files needed to check the results may be included in a folder named `anc/`; accepted extensions there are `.json`, `.jsonl`, `.csv`, `.tsv`, `.yaml`, `.yml`, `.log` (data) and `.py`, `.sage`, `.gp`, `.m2`, `.magma`, `.gap` (scripts); main source files and textual source assets are limited to 4 MiB each. The `/expand` route rejects nested archives.

The archive therefore holds exactly:

1. `main.tex`
2. `references.bib`
3. `anc/` with the uncompressed certificate file `certificates.json` (658,948 bytes = 643.5 KiB, below the 4 MiB limit) and the five standard-library Python programs `verify_bounds.py`, `ratio_system.py`, `moment_forms.py`, `exact_check.py`, `independent_verify.py`.

It contains no `.gz` file, no `.pyc` file, no `__pycache__` directory and no `.md` file. Both LaTeX source files are pure ASCII and use only standard TeX Live packages, with no image files.

Save the following commands as a script and run it with `bash` from the repository root. It extracts the pinned commit into a temporary directory made by `mktemp -d`, decompresses `certificates.json.gz` into `anc/certificates.json`, checks all six SHA-256 digests, runs both verifiers inside the ZIP layout with `python3 -B -O` (so that no `__pycache__` is written), checks that the layout holds exactly the expected eight files and one directory, and packs `buckling-plate-eigenvalue-ratio-bounds.zip` in the current directory:

```bash
set -euo pipefail
commit=b1af94d39838e39119c3044a0d65557fdd409a8f
exp=experiments/buckling-plate-eigenvalue-ratio-bounds
paper=papers/buckling-plate-eigenvalue-ratio-bounds
zip="$PWD/buckling-plate-eigenvalue-ratio-bounds.zip"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/pinned" "$work/zip/anc"
git archive "$commit" "$exp" | tar -x -C "$work/pinned"
cp "$paper/main.tex" "$paper/references.bib" "$work/zip/"
gzip -dc "$work/pinned/$exp/certificates.json.gz" > "$work/zip/anc/certificates.json"
(cd "$work/pinned/$exp" && cp verify_bounds.py ratio_system.py moment_forms.py \
  exact_check.py independent_verify.py "$work/zip/anc/")
(cd "$work/zip/anc" && sha256sum --check --strict --quiet) <<'SUMS'
807fade89d984b0997053bc6d657ffb8971fffb19fc564d8cacab869d7f2029f  certificates.json
78f06c3cce71ad1cf4b77e8c4e26f284a60e3789e5cea03e199aadca67ee559d  verify_bounds.py
dc8f3cbf16b13b8c64c269e54e05f8f2c33f53352f4149eaa19d7d24a92cf352  ratio_system.py
c329c17af3a27d95116b02716575c128bbfbd904188f2e0e4bdccdca5a997fc9  moment_forms.py
0562d49d9bd6a6bef21da7660053e732156342aaf4c31b8446c514c482a99cff  exact_check.py
ba415469ba65e82c885151c08e27a5f7884ac3e4ed6114e330cb12129a11f0a7  independent_verify.py
SUMS
(cd "$work/zip" && python3 -B -O anc/verify_bounds.py anc/certificates.json \
  && python3 -B -O anc/independent_verify.py anc/certificates.json)
test "$(cd "$work/zip" && find . -mindepth 1 | LC_ALL=C sort | tr '\n' ' ')" = "./anc ./anc/certificates.json ./anc/exact_check.py ./anc/independent_verify.py ./anc/moment_forms.py ./anc/ratio_system.py ./anc/verify_bounds.py ./main.tex ./references.bib "
test -z "$(find "$work/zip" -type f -size +4194303c)"
rm -f "$zip"
(cd "$work/zip" && python3 -B -m zipfile -c "$zip" main.tex references.bib anc)
python3 -B -m zipfile -l "$zip"
```

Ancillary files (`anc/`, 6 files), with their sizes and SHA-256 digests at the pinned commit (`certificates.json` is the decompressed `certificates.json.gz`):

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| `certificates.json` | 658,948 | `807fade89d984b0997053bc6d657ffb8971fffb19fc564d8cacab869d7f2029f` |
| `verify_bounds.py` | 5,200 | `78f06c3cce71ad1cf4b77e8c4e26f284a60e3789e5cea03e199aadca67ee559d` |
| `ratio_system.py` | 5,985 | `dc8f3cbf16b13b8c64c269e54e05f8f2c33f53352f4149eaa19d7d24a92cf352` |
| `moment_forms.py` | 4,635 | `c329c17af3a27d95116b02716575c128bbfbd904188f2e0e4bdccdca5a997fc9` |
| `exact_check.py` | 3,051 | `0562d49d9bd6a6bef21da7660053e732156342aaf4c31b8446c514c482a99cff` |
| `independent_verify.py` | 12,090 | `ba415469ba65e82c885151c08e27a5f7884ac3e4ed6114e330cb12129a11f0a7` |

Repository-only files (not in `anc/`; archived in the public repository at commit `b1af94d39838e39119c3044a0d65557fdd409a8f`, directory `experiments/buckling-plate-eigenvalue-ratio-bounds`). None of them is needed for the proof:

| File | Bytes | SHA-256 | Content |
| :--- | ---: | :--- | :--- |
| `certificates.json.gz` | 135,547 | `dc3214240c5d3e08d3473bc95bedb6f3e55ad78f6ee33953b5587d70526c1f31` | the certificates, compressed |
| `README.md` | 12,134 | `cb06baf3ccf61980995b931dcb7eac3d5903e80e9e55f9b9b8993196886b278c` | proof notes and file format |
| `literature-notes.md` | 6,566 | `76eb92ff6345f3b7460f959b8a210b8036c815ef846868f137acd47256d716a4` | what was read and what was not |
| `prior-work.md` | 11,951 | `f1f65555ccf87efd50b98edd651219001964f7cca292078f0776a3c0f9aaa0b5` | output of the prior-art search tool |
| `find_certificates.py` | 11,699 | `25b290cd6ee4c5e19a8e2b1cda5d7ac42d090eefe55f69af03d8a6101f6734b3` | the certificate search (NumPy, SciPy, Clarabel) |
| `pack_certificates.py` | 894 | `dfcd2b50e4beacbd9cb798526f4ff20f541b500441563f5364bd99d40938f9c1` | joins the search outputs |
| `known_domains.py` | 4,523 | `fa7ae65c7bf53902cb616ec7a3493a44017bb24b313730ce0cf0507872950eca` | floating-point check on the disk |
| `test_verify_bounds.py` | 6,259 | `0a6524792b8ab7521b34c46917aaf1dc7e7b4334c583ba0249c08db97bac1822` | tests |
| `test_moment_forms.py` | 3,287 | `9602a1ddc2ae4dd3d9da821eb6d3244a9dd7dfc338ed6814cb686e6186415434` | tests |
| `test_find_certificates.py` | 1,222 | `2a612b894122934bd6671b4de55ab7d7fcca642548ea8268af0d9bf4f21a65b4` | tests |
| `test_known_domains.py` | 758 | `326f3a4ce5f5de40fe2d121ae566101dcb877c5f4b47bf93c06a0c80fc7c9202` | tests |

## Pre-upload checklist

- [x] Author display name (`Toru Tanaka`) and ORCID iD (`0009-0000-1892-9641`) set in `main.tex` (`\author{...}`) and in this sheet; date `December 2026`.
- [x] Static checks of the LaTeX source: every `\ref` resolves to a label, every `\cite` to a BibTeX entry, and every BibTeX entry (19) is cited; pure ASCII in `main.tex` and `references.bib`.
- [x] Compiled `main.tex` with TeX Live 2023 (`pdflatex main && bibtex main && pdflatex main && pdflatex main`) in a temporary directory that was removed afterwards: 19 pages, US Letter (612 x 792 pt), zero errors, zero LaTeX or package warnings, zero BibTeX warnings, zero undefined citations or references, zero overfull or underfull boxes, all fonts embedded; rendered pages inspected visually, including Tables 1 to 4, the proof of Proposition 3.3, Section 10 and the references.
- [x] Checked every number of Tables 2 and 3 and of Section 7 against `certificates.json.gz` by script.
- [x] Re-ran both verifiers with `python3 -B -O` in the ZIP layout from the pinned commit; both accept the file and print the bounds of Theorem 1.1. Re-ran two negative controls; both verifiers reject both damaged files.
- [x] Ran the 29 tests of the repository directory; all passed.
- [x] Checked every BibTeX entry against Crossref and arXiv metadata, and the quoted statements of Ashbaugh's survey and of both preprints of Dai, Sun and Zhang against their arXiv sources.
- [x] Confirmed that the pinned commit `b1af94d39838e39119c3044a0d65557fdd409a8f` is public and contained in `main` of `https://github.com/tomato414941/truth-mines`, and computed the sizes and SHA-256 digests above from it.
- [x] Confirmed zero local file paths, private emails, hostnames, IP addresses or internal workspace identifiers in `main.tex`, `references.bib` and this sheet.
- [x] Checked the Hexagon OpenAPI `1.13.0-beta` rules: `anc/` contains only `.json` and `.py` files, the largest 643.5 KiB, with no `.gz`, `.pyc` or `.md` file and no nested archive.
- [x] Prior-art search current as of 2026-12-03 (`literature-notes.md`, `prior-work.md`, and Section 9 of `main.tex`).
- [x] Cross-vendor read-only audit of `main.tex`, `references.bib` and this sheet completed with `gpt-6.1-terra` (Codex CLI, medium reasoning effort); zero blockers; all three textual findings (abstract orthogonal trial function, Dai–Sun–Zhang prior-work clause, and audit record with scope/limitations) applied, recompiled cleanly on TeX Live 2023, and documented in Section 10.5 and above.
- [x] Selected MSC2020-compliant primary list `["35P15", "35J40", "74K20", "90C22", "65G20"]` (alternative keeping `49R05` + `49Q10` remains documented above).
- [x] Built `buckling-plate-eigenvalue-ratio-bounds.zip` after all post-audit edits, verified all 6 SHA-256 digests, ran both verifiers (`verify_bounds.py` and `independent_verify.py`) under `python3 -B -O` inside the ZIP layout, verified zero `.pyc`/`__pycache__`/`.gz`/`.md` files in `anc/`, compiled the exact ZIP contents cleanly on TeX Live 2023 (`0` errors, `0` warnings, `0` overfull/underfull boxes), and visually inspected rendered PDF pages.
- [ ] Populate the human-submitter-only Hexagon `SubmissionMetadata` fields at upload time (`authorshipMode`, `humanUnderstanding`, `provenance` if `"some"`, confirm `aiSystems`, and personally affirm `correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`).
- [ ] Upload `buckling-plate-eigenvalue-ratio-bounds.zip` to `https://hexagonmath.org` once the human submitter approves.
