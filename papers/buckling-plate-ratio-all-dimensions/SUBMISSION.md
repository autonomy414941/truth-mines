# Hexagon submission metadata sheet

Use this intake sheet when uploading the source bundle to Hexagon (`https://hexagonmath.org`).
It follows the public Hexagon OpenAPI document, version `1.13.0-beta` (`components.schemas.SubmissionMetadata` and `UploadRequest`), as served at `https://hexagonmath.org/api/v1/openapi.json` on 2026-12-03.
Fields marked `[HUMAN SUBMITTER ...]` must be filled by the human submitter at upload time.
Nothing has been uploaded or submitted.

## `SubmissionMetadata` fields

Fields marked "required" are in the `required` list of the schema.

| Field | Value |
| :--- | :--- |
| `title` (required, at most 240 characters) | Closed-Form Upper Bounds in Every Dimension for the Ratio of the First Two Eigenvalues of the Buckling and Clamped Plate Problems |
| `abstract` (required, at most 8000 characters) | The text of the section "Abstract" below (2,146 characters of LaTeX source) |
| `subject` (required) | `"math.SP"` (Spectral Theory) |
| `crossListSubjects` | `["math.AP"]` (Analysis of PDEs) |
| `mscCodes` (required, 1 to 5 five-character MSC2020 codes) | `["35P15", "35J40", "74K20", "74G60", "68V20"]` (all five assignable in Hexagon's catalogue; see below) |
| `authors` (required, human contributors in citation order) | Toru Tanaka, ORCID iD `0009-0000-1892-9641` (`https://orcid.org/0009-0000-1892-9641`) |
| `submittingContributorIndex` (required) | `0` |
| `sponsorName` (required; the server replaces it with the authenticated account name) | Toru Tanaka |
| `license` (required) | `"CC BY 4.0"` (`https://creativecommons.org/licenses/by/4.0/`) |
| `authorshipMode` (required) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select "no-human-author-claimed" (recommended), "mixed" or "human" truthfully; the text of main.tex was drafted by Claude Opus 5.5]` |
| `humanUnderstanding` (required) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select "all", "some" (then fill provenance) or "none" truthfully; see the notes below]` |
| `provenance` | Required only if `humanUnderstanding` is `"some"`: `[HUMAN SUBMITTER REQUIRED IF "some": state which parts the human submitter checked directly]` |
| `aiSystems` (array of objects, at most 10; the schema does not fix their properties) | Claude Fable 5.2; Claude Sonnet (helper for literature reading and searches; version not recorded); `gpt-6.2-sol` (reasoning effort high); Gemini 4 Neon (medium effort and orchestrator); a separate GPT run (version not recorded); Claude Opus 5.5; `gpt-6.1-terra` (Codex CLI, reasoning effort medium). Roles are in "AI disclosure and provenance notes" below. `[HUMAN SUBMITTER: enter one object per tool in the form and confirm the list before upload]` |
| `correctnessConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `communityInterestConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `citationsConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `rightsConfirmed` (required; may be `false` for a private draft, must be `true` for final submission) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `formalizations` | Leave empty at upload (see "Formalization link" below: the Lean file is in the project repository, which is not one of the four platforms the field accepts) |
| `palomarUrl`, `prove2Url` | none |
| `arxivId` | `null` (no arXiv version) |
| `comments` (optional, at most 2000 characters) | The text of the section "Comments" below (621 characters) |

### Formalization link

The Lean 4 file is
`https://github.com/tomato414941/truth-mines/blob/a1f6550285954073dd2423c8983ffd53067db2bf/TruthMines/BucklingPlateRatio/AllDimensions.lean`
(28,542 bytes, SHA-256 `eddde22b6dcf3badf6743bcd2aeaa4d203a0872c71d8de0ee76c3205fb880f14`).
**It formalizes the algebraic half of the proofs only** (step 5 of the proofs of Theorems 1 and 2, Lemmas 5 and 6, Theorem 3(a) and the comparison in Theorem 3(b), and the values for n = 2 and n = 3).
It does not formalize Sobolev spaces, weak derivatives, eigenvalues or the spectral theorem; steps 1 to 4 of both proofs are the pen-and-paper analytic half.

In the OpenAPI document, `formalizations` is an array of objects `{"platform", "url"}` with `platform` restricted to the enum `["Mathlib", "Palomar", "Prove2.me", "Tau Ceti"]`, described as "links to allowlisted formalization hosts".
The file above is in the project's own GitHub repository, not in Mathlib and not registered on Palomar, Prove2.me or Tau Ceti.
Entering it as `{"platform": "Mathlib", ...}` would misstate where it lives, and a GitHub URL is probably not on the allowlist.
This sheet therefore leaves `formalizations` empty and gives the pinned link, with the scope note, in `comments` and in Section 8 of `main.tex`.
If the file is later registered on Palomar, the entry becomes `{"platform": "Palomar", "url": "<public, version-specific Palomar record URL>"}`, with the same note that it covers the algebraic half only.
Do not upload `AllDimensions.lean` separately as part of the submission: Hexagon's public submission guidance directs Lean formalizations to external links rather than uploaded code files.

### Standalone verification repository

`https://github.com/tomato414941/truth-mines` (public), directories `experiments/buckling-plate-ratio-all-dimensions` and `TruthMines/BucklingPlateRatio`, commit `a1f6550285954073dd2423c8983ffd53067db2bf`.
On 2026-12-03 the GitHub API reported the repository as public and this commit as an ancestor of `main` (`main` is 2 commits ahead and 0 behind).
The two directories have not changed between that commit and the commit on which this sheet was written.

### MSC2020 codes

Each code was looked up on 2026-12-03 in Hexagon's catalogue (`GET https://hexagonmath.org/api/v1/msc?q=CODE&scope=assignable`; catalogue MSC2020 with 6006 assignable classes); each returned `"assignable": true`.

- `35P15`: Estimates of eigenvalues in context of PDEs (primary)
- `35J40`: Boundary value problems for higher-order elliptic equations (both problems are fourth-order)
- `74K20`: Plates (the clamped plate)
- `74G60`: Bifurcation and buckling (the buckling problem)
- `68V20`: Formalization of mathematics in connection with theorem provers (the Lean 4 formalization of the algebraic half)

### Notes for choosing `humanUnderstanding`

The proofs have four parts of different kinds:

1. **Analytic half (Sections 2 and 3 and steps 1 to 4 of Sections 5 and 6 of `main.tex`).** Propositions 1 to 3 and Corollary 2 (the facts (E1) and (E2) on H^2_0), Lemmas 1 to 4 (integration by parts without boundary terms, products with polynomials, identities (I1) to (I4) and (T1) to (T5)), and the normalization, Rayleigh-Ritz, equation and Gram steps. Pen-and-paper proofs that cite only the Riesz representation theorem, the Rellich-Kondrachov theorem on a ball and the spectral theorem for compact self-adjoint operators. Not formalized; the identities are tested on explicit polynomials in exact arithmetic.
2. **Algebraic half (step 5 of Sections 5 and 6, Lemmas 5 and 6, Section 7).** Pen-and-paper proofs with two polynomial expansions given in full; formalized in Lean 4 (16 theorems).
3. **Per-dimension constants (Table 2).** The admissibility of each listed Y is an exact rational evaluation by `verify_bounds.py` (and by `independent_check.py` in the repository).
4. **Comparison with the literature (Sections 1, 7 and 10).** Not part of the proofs of Theorems 1 and 2.

Selecting `"all"` means the submitter has followed parts 1 to 3. If the submitter has followed only some of them, select `"some"` and name those parts in `provenance`.

## Abstract (plain text and MathJax ready)

Let $n \ge 2$ and let $\Omega \subset \mathbb{R}^n$ be a nonempty bounded open set. For the buckling problem $\Delta^2 u = -\Lambda\Delta u$ and the clamped plate problem $\Delta^2 u = \Gamma u$, both posed weakly in $H^2_0(\Omega)$, we prove $$\frac{\Lambda_2}{\Lambda_1} \le 1 + \frac{4(n+4)^2}{(n+2)\bigl(\sqrt{n(n+2)} + 2\sqrt2\bigr)^2} \qquad\text{and}\qquad \frac{\Gamma_2}{\Gamma_1} \le 1 + \frac{64(n+2)}{8n^2 + 12n - 1},$$ without any regularity of the boundary, connectedness of $\Omega$, sign condition on the first eigenfunction, or simplicity of the first eigenvalue. In the plane the buckling bound is $17/8$; in $\mathbb{R}^3$ the two bounds are below $1.873$ and $427/107 < 3.991$. More generally $\Gamma_2/\Gamma_1 \le 1 + (2n+4)/Y$ for every number $Y$ that passes an exact cubic-discriminant test, which gives for instance $5.640119$ for $n = 2$ and $3.987621$ for $n = 3$. For every $n \ge 2$ both bounds are strictly smaller than those of Hile and Yeh (1984), namely $(n^2+8n+20)/(n+2)^2$ and the root $H > 1$ of $(x-1)^3 = 512x/(n^2(n+2))$; we show that this cubic is exactly the minimum over the free parameter of the plate bound of Hile and Yeh. For large $n$ the new bounds are $1 + 4/n - 16(\sqrt2 - 1)/n^2 + O(n^{-3})$ and $1 + 8/n + 4/n^2 + O(n^{-3})$, against $1 + 4/n + O(n^{-3})$ and $1 + 8/n + 16/n^2 + O(n^{-3})$. Together with the counterexamples of Dai, Sun and Zhang (2026) to the conjecture that the ball maximizes the buckling ratio, the supremum of $\Lambda_2/\Lambda_1$ over smooth bounded connected domains of $\mathbb{R}^d$ lies strictly above the value for the ball and at most at the first bound, for every $d \ge 2$. The proofs use the trial functions $x_i u$, the eigenvalue equation tested with $|x|^2 u$, and the positivity of the Gram matrices of $u$, $\Delta u$, $x\cdot\nabla u$ and of $\nabla u$, $xu$, $x\Delta u$; every identity comes from integration by parts in $H^2_0(\Omega)$ without boundary terms. The algebraic half of the proofs is formalized in Lean 4 with Mathlib (16 theorems, no sorry), and the integral identities are checked in exact rational arithmetic on explicit polynomials.

## Comments

Pen-and-paper proofs. The algebraic half (step 5 of both proofs, Lemmas 5 and 6, Theorem 3(a) and the comparison in 3(b), the values for n = 2, 3) is formalized in Lean 4 with Mathlib: https://github.com/tomato414941/truth-mines/blob/a1f6550285954073dd2423c8983ffd53067db2bf/TruthMines/BucklingPlateRatio/AllDimensions.lean (16 theorems, no sorry, axioms propext, Classical.choice and Quot.sound only). Lean covers the algebraic half only; it does not formalize Sobolev spaces or eigenvalues. The integral identities are checked in exact arithmetic on explicit polynomials by the standard-library Python programs in anc/.

## AI disclosure and provenance notes

Use the following text for Hexagon's AI disclosure fields (`authorshipMode`, `humanUnderstanding`, `provenance` if `humanUnderstanding` is `"some"`, and `aiSystems`). It agrees with Section 11.4 of `main.tex`.

### Nature of work

Original mathematical research: closed-form upper bounds, in every dimension n >= 2, for the ratio of the first two eigenvalues of the buckling problem and of the clamped plate on arbitrary bounded open sets, proved by hand from the trial functions x_i u, the eigenvalue equation tested with |x|^2 u, and Gram matrix inequalities; the algebraic half is formalized in Lean 4.

### Role of AI in mathematical discovery and computation

- **Claude Fable 5.2** (agent; the commits that added `experiments/buckling-plate-ratio-all-dimensions/` and `TruthMines/BucklingPlateRatio/` carry `Co-Authored-By: Claude Fable 5.2` trailers) found the proofs and wrote the proof notes `README.md`, the Lean file `AllDimensions.lean`, the exact checker (`verify_bounds.py`, `ratio_bounds.py`, `integral_identities.py`, `product_functions.py`, `polynomials.py`), the floating-point programs `ball_check.py` and `level_one_relaxation.py`, the tests and the literature notes.
- **Claude Sonnet** (helper agent; version not recorded) read several of the papers listed as "read by a helper" in `literature-notes.md` and made several of the searches listed there.
- **`gpt-6.2-sol`** (reasoning effort high) received the proof notes alone, without the code and the Lean file, refereed the setting, Lemmas 1 to 6 and the three proofs, and wrote `independent_check.py`. Its report found no gap and confirmed that the proofs use no boundary regularity, no connectedness, no sign of u and no simplicity of the first eigenvalue.
- **Gemini 4 Neon** (medium effort) read the proof notes, the Lean file, the notes and the scripts, ran nothing, and found no gap; it reported that the hypotheses of the main Lean theorems equal the relations of steps 1 to 4 coefficient by coefficient. After the changes requested in the two reviews (the derivation of the Hile-Yeh cubic, the per-dimension constants, the dimension-three Lean statements), it read the changes with images of pages 124 and 127 to 129 of Hile and Yeh and reported each change and the derivation correct.
- **A separate GPT run** (version not recorded), reviewing the record of the work, ran `verify_bounds.py` and `independent_check.py` after the changes; both passed. `gpt-6.2-sol` did not review the changes.
- **Claude Opus 5.5** drafted `main.tex`, `references.bib` and this sheet; re-ran both exact checks, the negative control, the floating-point programs, the 32 repository tests, the Lean build and the axiom audit from the pinned commit; wrote and ran a computer-algebra check of every identity displayed in the manuscript and every number of its Tables 1, 2 and 4; and checked the bibliography against Crossref, arXiv and publisher pages (with a subagent of the same model).
- **`gpt-6.1-terra`** (Codex CLI, read-only, reasoning effort medium) audited `main.tex`, `references.bib` and this sheet against `experiments/buckling-plate-ratio-all-dimensions/` and `TruthMines/BucklingPlateRatio/`. It re-ran `verify_bounds.py` and `independent_check.py` under `python3 -B -O` (both exit 0, all 11 table rows and `Y` values matching), verified all 20 file byte sizes and SHA-256 digests against the pinned commit, checked ASCII compliance, verified all 31 BibTeX keys cited with zero undefined/unused keys, confirmed the variational setup, Hile-Yeh Theorem 3 cubic derivation and printed table comparison (`m = 8` largest difference `0.000992` vs `m = 4` `0.000960` on page 128 of Hile-Yeh), and verified all 16 Lean theorem names and scope honesty (without re-running the Lean build, LaTeX build, ZIP recipe, floating-point scripts, full 31-entry bibliography check, or live OpenAPI JSON fetch). Its single major packaging finding (removing the optional `formal-artifact` upload suggestion for `AllDimensions.lean` to stay consistent with Hexagon's public guidance on Lean files) was applied before final compilation and ZIP assembly (the revised files were not sent back for a second pass).
- **Gemini 4 Neon** (orchestrator, in addition to the earlier read-only proof reviews) independently built and audited `TruthMines/BucklingPlateRatio/AllDimensions.lean` with `lake build` and `tools/verify_lean.py` (all 16 theorems PASS, zero `sorry`, standard axioms only), coordinated merge, cross-vendor audit integration, TeX Live compilation, visual page inspection and ZIP packaging.

### Role of human contributor

The human contributor directed the research program, approved the publication scope, and takes responsibility for the submission. The human submitter selects the accurate `authorshipMode` and `humanUnderstanding` (supplying `provenance` if `"some"`) and attests the four required confirmations before deposit. No independent human peer review has been performed yet.

### Verification and correctness assurance

Re-run for this manuscript on 2026-12-03 from a fresh copy of the pinned commit, on a machine separate from the one where the files were written (Python 3.12.3):

- `python3 -B -O anc/verify_bounds.py` in the ZIP layout printed `algebra: 15 polynomial identities checked`, `all dimensions: 4 facts checked for every n >= 2`, the four lines `dimension 2: 19 ...` to `dimension 5: 25 integral identities checked on an explicit function`, the eleven rows of the table, and `every check holds; each bound is rounded up to six decimals, and best Y is exact`; exit status 0; no `__pycache__` directory or `.pyc` file was written.
- `python3 -B -O independent_check.py` in the repository layout printed `Exact algebra: 34 identities`, `All n >= 2: 5 positive polynomials and comparison reductions`, `Exact integrals (n=2,3,4): 30, 32, 34`, the same table, the seeded sampling table, and `All independent checks passed.`; exit status 0.
- Negative control: for the function with factors `1 - x_i^2` (vanishing on the boundary to first order only), exactly 7 of the exact checks fail in each of n = 2, 3, 4, 5: (I3), (T2), (T3) and both Gram forms at the two test points other than (1, 0, 0).
- `lake build TruthMines.BucklingPlateRatio.AllDimensions` (Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` as pinned in `lake-manifest.json`, Mathlib cache from `lake exe cache get`): build completed; the only warning is a Lake note suggesting the module system for the import of `Mathlib.Tactic.Ring`. `python3 tools/verify_lean.py --compiled --json TruthMines/BucklingPlateRatio/AllDimensions.lean`: passed, 16 theorems, each with axioms `propext`, `Classical.choice`, `Quot.sound` only, no disallowed axioms, no errors.
- `ball_check.py` and `level_one_relaxation.py` (NumPy 2.5.5, SciPy 1.18.1, Clarabel 0.11.1) reproduced every floating-point number quoted in Section 9 of `main.tex` (Table 4 to all nine decimals).
- `python3 -m pytest` in the experiment directory: 32 passed (pytest 9.2.0).
- A separate computer-algebra script (SymPy 1.12, mpmath), written for this manuscript and not part of the submission, ran 334 checks with 0 failures: every identity displayed in Sections 3 to 7 of `main.tex` (Lemma 2 for n = 2 to 5 with a generic function, Lemmas 3 to 6, the forms (2), (8), (9), every evaluation point of step 5, the square identity, the cubic in s, the factorization of Lemma 6, the degree-5 polynomial of Theorem 3, the derivative and minimum of the Hile-Yeh function, the series of Theorem 3(c)); every number of Tables 1, 2 and 4, parsed from `main.tex`, against independent exact or 60-digit computations; the differences after Lemma 6; and the statements on the values printed by Hile and Yeh.
- Trust boundary: the analytic half is pen-and-paper only. The algebraic half is pen-and-paper and Lean-checked. The per-dimension constants of Table 2 rest on exact rational evaluations. Floating-point numbers appear only in Section 9 and in the "ball" columns, labelled as not part of the proofs.
- Bibliography: the 17 entries reused from the companion manuscript were checked there against Crossref, arXiv and OpenAlex; the 14 new entries were checked against Crossref, arXiv abstract pages, zbMATH, TUBITAK, MSP and Springer pages on 2026-12-03 (McHale and Ufuktepe 2001 has no DOI). The full texts of the papers listed as not read in Section 10.4 of `main.tex` were not read.
- Formalization status: algebraic half formalized in Lean 4 with Mathlib; analytic half not formalized.

## Source archive for Hexagon upload (ZIP-only)

The `UploadRequest` schema of Hexagon OpenAPI `1.13.0-beta` says: source archives are ZIP-only; scripts and data files needed to check the results may be included in a folder named `anc/`; accepted extensions there are `.json`, `.jsonl`, `.csv`, `.tsv`, `.yaml`, `.yml`, `.log` (data) and `.py`, `.sage`, `.gp`, `.m2`, `.magma`, `.gap` (scripts); main source files and textual source assets are limited to 4 MiB each.
So `anc/` cannot hold `AllDimensions.lean` or any `.md` file, and `independent_check.py` stays in the repository because it reads its expected values from the Markdown README.

The archive therefore holds exactly:

1. `main.tex`
2. `references.bib`
3. `anc/` with the five standard-library Python programs `verify_bounds.py`, `ratio_bounds.py`, `integral_identities.py`, `product_functions.py`, `polynomials.py` from the pinned commit.

It contains no `.lean`, `.md`, `.pyc` or nested archive file. Both LaTeX source files are pure ASCII and use only standard TeX Live packages, with no image files.

Save the following commands as a script and run it with `bash` from the repository root. It extracts the experiment directory of the pinned commit into a temporary directory made by `mktemp -d`, copies the five programs into `anc/`, checks their SHA-256 digests, runs the check inside the ZIP layout with `python3 -B -O` (so that no `__pycache__` is written), checks that the layout holds exactly the expected seven files and one directory, and packs `buckling-plate-ratio-all-dimensions.zip` in the current directory:

```bash
set -euo pipefail
commit=a1f6550285954073dd2423c8983ffd53067db2bf
exp=experiments/buckling-plate-ratio-all-dimensions
paper=papers/buckling-plate-ratio-all-dimensions
zip="$PWD/buckling-plate-ratio-all-dimensions.zip"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/pinned" "$work/zip/anc"
git archive "$commit" "$exp" | tar -x -C "$work/pinned"
cp "$paper/main.tex" "$paper/references.bib" "$work/zip/"
(cd "$work/pinned/$exp" && cp verify_bounds.py ratio_bounds.py integral_identities.py \
  product_functions.py polynomials.py "$work/zip/anc/")
(cd "$work/zip/anc" && sha256sum --check --strict --quiet) <<'SUMS'
c691348f100ad1b9e1fc7087f87c91eaf977b833ac510905dccecaab94d156d7  verify_bounds.py
c8270f106440431c037e72b7e0473dd2be781592a621d4fbf3bc7226017b9a57  ratio_bounds.py
bfd86dddea1ffd5357ac0911faf9f53ac9ca85e97eb9dbb3eac7531618a9fdc6  integral_identities.py
4c437fd40007d129aae505dbaf5ea57e51270e16d74f6d9e624c838f8be43a34  product_functions.py
8b21f92dfc976e7db787e8dba92ea0df71442e78df5e50791d88414b011f171b  polynomials.py
SUMS
(cd "$work/zip" && python3 -B -O anc/verify_bounds.py)
test "$(cd "$work/zip" && find . -mindepth 1 | LC_ALL=C sort | tr '\n' ' ')" = "./anc ./anc/integral_identities.py ./anc/polynomials.py ./anc/product_functions.py ./anc/ratio_bounds.py ./anc/verify_bounds.py ./main.tex ./references.bib "
test -z "$(find "$work/zip" -type f -size +4194303c)"
LC_ALL=C grep -q -P '[^\x00-\x7F]' "$work/zip/main.tex" "$work/zip/references.bib" && exit 1
rm -f "$zip"
(cd "$work/zip" && python3 -B -m zipfile -c "$zip" main.tex references.bib anc)
python3 -B -m zipfile -l "$zip"
```

Ancillary files (`anc/`, 5 files), with their sizes and SHA-256 digests at the pinned commit:

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| `verify_bounds.py` | 8,600 | `c691348f100ad1b9e1fc7087f87c91eaf977b833ac510905dccecaab94d156d7` |
| `ratio_bounds.py` | 4,617 | `c8270f106440431c037e72b7e0473dd2be781592a621d4fbf3bc7226017b9a57` |
| `integral_identities.py` | 4,441 | `bfd86dddea1ffd5357ac0911faf9f53ac9ca85e97eb9dbb3eac7531618a9fdc6` |
| `product_functions.py` | 3,414 | `4c437fd40007d129aae505dbaf5ea57e51270e16d74f6d9e624c838f8be43a34` |
| `polynomials.py` | 3,388 | `8b21f92dfc976e7db787e8dba92ea0df71442e78df5e50791d88414b011f171b` |

Repository-only files (not in `anc/`; archived in the public repository at commit `a1f6550285954073dd2423c8983ffd53067db2bf`). Paths are relative to the repository root:

| File | Bytes | SHA-256 | Content |
| :--- | ---: | :--- | :--- |
| `TruthMines/BucklingPlateRatio/AllDimensions.lean` | 28,542 | `eddde22b6dcf3badf6743bcd2aeaa4d203a0872c71d8de0ee76c3205fb880f14` | the Lean 4 formalization of the algebraic half (16 theorems) |
| `TruthMines/BucklingPlateRatio/README.md` | 2,607 | `5e707ecad097c2da3ec152315e7e62dab54bf400bbc00302ea375f5346338a64` | what the Lean file proves |
| `experiments/buckling-plate-ratio-all-dimensions/independent_check.py` | 22,077 | `edf7f87154df86e871fd6be20858e8661ecafc9dc04d3a58ef1ebf700f8299a2` | the second exact check, written by another model; reads the table of `README.md` |
| `experiments/buckling-plate-ratio-all-dimensions/README.md` | 27,993 | `5badc19de4cec20c17a25b0e62f88e75d1ab4c0f771ba311a5fe7f074be6aa28` | proof notes and expected output |
| `experiments/buckling-plate-ratio-all-dimensions/literature-notes.md` | 11,225 | `661f718a4279d42288efc0eb2c3aa5614e7928b8603322be35001d21fb41b941` | what was read and what was not |
| `experiments/buckling-plate-ratio-all-dimensions/prior-work.md` | 16,929 | `9e24da002a50a010e190566b9349f7dea6b5081f46fb91270cac81552a593b3c` | output of the prior-art search tool |
| `experiments/buckling-plate-ratio-all-dimensions/level_one_relaxation.py` | 8,511 | `909983a3370662b75bf2e88dd2371dcbdd9e5a3e659d9882745fa0355aaa537f` | floating-point semidefinite relaxation (NumPy, SciPy, Clarabel); not part of the proof |
| `experiments/buckling-plate-ratio-all-dimensions/ball_check.py` | 3,823 | `2639850defa6341694af75a95cbbf32cea9ad58c2781f6da500dfc22c10b0530` | floating-point check on the unit ball (NumPy, SciPy); not part of the proof |
| `experiments/buckling-plate-ratio-all-dimensions/test_ball_check.py` | 696 | `62d33db67cc5c04f59c19730970a752204840a5cb1b21f6404f68e31999bb397` | tests |
| `experiments/buckling-plate-ratio-all-dimensions/test_independent_check.py` | 207 | `67cce40be22e654572e2368e3f6a81b54866bdaff83d8ed55b779a1705882c3a` | tests |
| `experiments/buckling-plate-ratio-all-dimensions/test_integral_identities.py` | 1,702 | `b239aa6e782519156b48f98485507c902211b88612ee741af4c7679b85e09748` | tests, including the negative control |
| `experiments/buckling-plate-ratio-all-dimensions/test_level_one_relaxation.py` | 547 | `40b503b6a25df3afb07cc7c72327a50f8aa2a836dfb63f4f10c0522506758f29` | tests |
| `experiments/buckling-plate-ratio-all-dimensions/test_polynomials.py` | 1,151 | `0d41684684c1c95febd678df2573a960d1553c3d30d35ed579247d57469a83f9` | tests |
| `experiments/buckling-plate-ratio-all-dimensions/test_ratio_bounds.py` | 2,793 | `3e4eb6cca5c92f84606460359aa682f6d678c6b0bbcbeb50bfd70def6bcfadb4` | tests, including the grid comparison with the Hile-Yeh function |
| `experiments/buckling-plate-ratio-all-dimensions/test_verify_bounds.py` | 1,058 | `e32437ecc3b814f2b430dcebfd8543dce6c7076f837f112bf172fa3c994196b3` | tests |

To check the Lean file, from the repository root at the pinned commit: `lake exe cache get`, then `lake build TruthMines.BucklingPlateRatio.AllDimensions`, then `python3 tools/verify_lean.py --compiled TruthMines/BucklingPlateRatio/AllDimensions.lean`.

## Pre-upload checklist

- [x] Author display name (`Toru Tanaka`) and ORCID iD (`0009-0000-1892-9641`) set in `main.tex` (`\author{...}`) and in this sheet; date `December 2026`.
- [x] Static checks of the LaTeX source: every `\ref` and `\eqref` resolves to a label, every `\cite` to a BibTeX entry, and every BibTeX entry (31) is cited; pure ASCII in `main.tex` and `references.bib`.
- [x] Compiled `main.tex` with TeX Live 2023 (`pdflatex main && bibtex main && pdflatex main && pdflatex main`) in a temporary directory: 23 pages, US Letter (612 x 792 pt), zero errors, zero LaTeX or package warnings, zero BibTeX warnings, zero undefined citations or references, zero overfull or underfull boxes, all fonts embedded; rendered pages inspected, including Tables 1 to 6 and the references.
- [x] Checked every number of Tables 1, 2 and 4 and every displayed identity of Sections 3 to 7 by script (334 checks, 0 failures).
- [x] Re-ran `verify_bounds.py` with `python3 -B -O` in the ZIP layout and `independent_check.py` in the repository layout from the pinned commit; both pass. Re-ran the negative control; it fails exactly where expected.
- [x] Built the Lean file from a fresh copy of the pinned commit and audited it with `tools/verify_lean.py --compiled`: 16 theorems, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only.
- [x] Ran the 32 tests of the experiment directory; all passed.
- [x] Live-checked the five MSC2020 codes in Hexagon's catalogue; all assignable.
- [x] Checked the `formalizations` schema of OpenAPI `1.13.0-beta`; the repository link is given in `comments`, not in `formalizations` (see "Formalization link").
- [x] Confirmed that the pinned commit `a1f6550285954073dd2423c8983ffd53067db2bf` is public and contained in `main` of `https://github.com/tomato414941/truth-mines`, and computed the sizes and SHA-256 digests above from it.
- [x] Confirmed zero local file paths, private emails, hostnames, IP addresses or internal workspace identifiers in `main.tex`, `references.bib` and this sheet.
- [x] Checked the Hexagon OpenAPI `1.13.0-beta` rules: `anc/` contains only `.py` files, the largest 8,600 bytes, with no `.lean`, `.md`, `.pyc` file and no nested archive.
- [x] Ran the ZIP recipe above and compiled the exact ZIP contents cleanly.
- [x] Prior-art notes current as of 2026-12-03 (`literature-notes.md`, `prior-work.md`, and Section 10 of `main.tex`).
- [x] Cross-vendor read-only audit of `main.tex`, `references.bib` and this sheet completed with `gpt-6.1-terra` (Codex CLI, medium reasoning effort); zero mathematical errors; both exact verifiers and all 20 file sizes/SHA-256 digests independently confirmed; single packaging finding (removing the optional `formal-artifact` upload suggestion) applied, documented in Section 11.4 of `main.tex` and above, recompiled cleanly on TeX Live 2023, visually inspected, and final ZIP built.
- [ ] Populate the human-submitter-only Hexagon `SubmissionMetadata` fields at upload time (`authorshipMode`, `humanUnderstanding`, `provenance` if `"some"`, confirm `aiSystems`, and personally affirm `correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`).
- [ ] Upload `buckling-plate-ratio-all-dimensions.zip` to `https://hexagonmath.org` once the human submitter approves.
