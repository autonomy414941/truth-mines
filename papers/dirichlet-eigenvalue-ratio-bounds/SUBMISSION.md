# Hexagon submission metadata sheet

Use this intake sheet when uploading the source bundle to Hexagon (`https://hexagonmath.org`), aligned with Hexagon OpenAPI `v1.13.0-beta` (`SubmissionMetadata`).
Replace every `[TODO]` placeholder before submission.

## Required `SubmissionMetadata` fields

| Field | Value |
| :--- | :--- |
| `title` | Improved Upper Bounds for the Eigenvalue Ratios $\lambda_3/\lambda_1$ and $(\lambda_2+\lambda_3)/\lambda_1$ of the Planar Dirichlet Laplacian |
| Author | Toru Tanaka |
| Author ORCID iD | `0009-0000-1892-9641` (`https://orcid.org/0009-0000-1892-9641`) |
| `license` | `"CC BY 4.0"` (`https://creativecommons.org/licenses/by/4.0/`) |
| `subject` | `"math.SP"` (Spectral Theory) |
| `crossListSubjects` | `["math.AP", "math.OC"]` (Analysis of PDEs; Optimization and Control) |
| `mscCodes` (1--5 assignable 5-char MSC2020 codes) | `["35P15", "49R05", "49Q10", "90C22", "65G20"]` |
| `authorshipMode` | `"no-human-author-claimed"` (or `"mixed"`, per the human submitter's honest assessment of text origin) |
| `humanUnderstanding` | `[TODO: human submitter selects "all", "some" (requires "provenance"), or "none" truthfully at submission time; see the notes below]` |
| `provenance` | Required only if `humanUnderstanding` is `"some"`: `[TODO: state which parts the human submitter checked directly]` |
| `aiSystems` | `["Claude Fable 5.2", "gpt-6.2-sol (Codex CLI)", "Gemini 4 Neon", "Claude Opus 5.5", "gpt-6.1-terra (Codex CLI)"]` *(role notes: the commits that added `experiments/dirichlet-eigenvalue-ratio-bounds/` carry `Co-Authored-By: Claude Fable 5.2` trailers; Claude Fable 5.2 developed the moment relaxation, the certificate search, the exact checker `verify_cover.py` with `moment_model.py` and `exact_check.py`, the certificates, the proof notes and the literature notes. `gpt-6.2-sol`, run through the Codex CLI, reviewed the proof, derived the relations again and wrote `independent_verify.py` (added in commit `c838970`). Gemini 4 Neon performed a read-only mathematical review of the proof and orchestrated the agents. Claude Opus 5.5 drafted `main.tex`, `references.bib` and this sheet, re-ran both verifiers and the negative control, recomputed the comparison values and checked the bibliography. `gpt-6.1-terra`, run through the Codex CLI, performed a cross-vendor audit of the manuscript and metadata sheet whose findings were incorporated before final compilation. The human submitter confirms the complete list before upload)* |
| `correctnessConfirmed` | `[TODO: human submitter personally affirms true]` |
| `communityInterestConfirmed` | `[TODO: human submitter personally affirms true]` |
| `citationsConfirmed` | `[TODO: human submitter personally affirms true]` |
| `rightsConfirmed` | `[TODO: human submitter personally affirms true]` |
| Standalone verification repository | `https://github.com/tomato414941/truth-mines` (public), directory `experiments/dirichlet-eigenvalue-ratio-bounds`, commit `e2f2f73e235f18abbc277353190e9189468d38f0`. It holds the same programs, the compressed certificate file `certificates.json.gz` (277,293 bytes, SHA-256 `3d2c5bd5dbcafa9cbe34c3ac1fb1eebbe222a19ee405b7879187169f47ad3310`), the tests of the moment relations, and the literature notes. `[TODO, optional: a Zenodo DOI for the certificates, if one is created later]` |

MSC2020 code breakdown (`mscCodes`, 5 assignable 5-character codes, each checked against the official MSC2020 code list on 2026-12-03):

- `35P15`: Estimates of eigenvalues in context of PDEs (primary)
- `49R05`: Variational methods for eigenvalues of operators (the Rayleigh--Ritz trial functions)
- `49Q10`: Optimization of shapes other than minimal surfaces (the suprema of the two ratios over all planar domains are shape optimization problems)
- `90C22`: Semidefinite programming (the relaxed systems and their dual certificates)
- `65G20`: Algorithms with automatic result verification (exact rational certificates)

The MSC2020 list asks that `49R05` "should also be assigned at least one other classification number in Section 49-XX"; `49Q10` meets that note.
`35J05` (Laplace operator, Helmholtz equation, Poisson equation) and `47A75` (eigenvalue problems for linear operators) were considered; `35J05` may replace `49Q10` if the submitter prefers, in which case `49R05` should also be replaced, for example by `47A75`.

### Notes for choosing `humanUnderstanding`

The proof has four parts of different kinds. This may help the submitter decide between `"all"`, `"some"` and `"none"`:

1. **Cited theorems.** Theorem 1.1 uses the Ashbaugh--Benguria inequality $\lambda_2/\lambda_1 \le j_{1,1}^2/j_{0,1}^2$ (Ann. of Math. 1992) and Yang's first inequality (ICTP preprint 1991/1995, as stated in Ashbaugh's survey). Corollary 1.3 also uses the reciprocal-gap inequality of the unrefereed preprint arXiv:2607.01135; Theorems 1.1 and 1.2 do not.
2. **Analytic part (Sections 2--5).** Boundedness of eigenfunctions by domination with the free resolvent (Lemma 2.2), calculus in $H^1_0$ (Lemma 2.4), integration by parts (Lemma 2.5, identities (1)--(2)), the min-max inequality (Lemma 2.6), the 29 unknowns and all Gram relations (Lemma 3.1, Proposition 3.2), the auxiliary semidefinite blocks (Lemma 3.3), the energy formula (3) (Lemma 3.4), the frame (Lemma 4.1), the three inequalities (Lemma 4.2), the validity of the relaxation (Proposition 4.4), the certificate lemma (Lemma 5.2), the pivot criterion (Lemma 5.3) and the affine interpolation (Lemma 5.4). These are pen-and-paper proofs.
3. **Assembly (Section 6).** The coverage criterion (Lemma 6.1), the Bessel bounds (Lemma 6.3), Yang's bound at $x = 1.512$ (Lemma 6.4), the proof of Theorem 1.1 and the monotonicity of the reciprocal-gap bound (Lemma 6.5). Also pen-and-paper.
4. **Computation (Proposition 6.2).** Either `verify_cover.py` with `moment_model.py` and `exact_check.py` (about 540 lines), or `independent_verify.py` (about 410 lines, written by a different model and sharing no code). Checking this part means reading one of these programs against Sections 3--6.

Parts 2--4 carry the proof beyond the cited theorems. Selecting `"all"` means the submitter has followed parts 2--4. If the submitter has followed only some of them, select `"some"` and name those parts in `provenance`.

## Abstract (plain text and MathJax ready)

Let $0 < \lambda_1 < \lambda_2 \le \lambda_3 \le \cdots$ be the eigenvalues of the Dirichlet Laplacian on a bounded domain $\Omega \subset \mathbb{R}^2$. We prove that $\lambda_3/\lambda_1 \le 3775663/1024000 < 3.6872$ and $(\lambda_2+\lambda_3)/\lambda_1 \le 5400747/1024000 < 5.2742$ for every such $\Omega$. The best previously published bounds that we found are $3.83103$ (Ashbaugh and Benguria, 1996) and $5.3507$ (Chen and Zheng, 2011); the largest known values are $35/11 \approx 3.1818$, attained by a rectangle, and about $5.0775$, attained by the disk. After the normalisation $\lambda_1 = 1$, integration by parts against the first two eigenfunctions $u_1, u_2$ and a power $u_1^\beta$ yields exact affine relations among $29$ integrals, and three Rayleigh–Ritz trial functions turn the hypothesis $\lambda_3 \ge t$ into a system of semidefinite and linear constraints that is nonconvex only through three scalar parameters $(p, m, c) \in [0, \infty) \times [0, 1]^2$. We split this parameter domain into bounded cells and an unbounded tail cell and exhibit, for each cell, an exact rational Farkas-type certificate that the relaxed system is infeasible. Two certificates at the ends of an interval of $x = \lambda_2/\lambda_1$ that share their multipliers on every constraint depending on $x$ certify an affine bound $t(x)$ on the whole interval. In all, $360$ certificate pairs on $13$ intervals cover $1.512 \le x \le 2.539$; Yang's inequality and the Ashbaugh–Benguria theorem $\lambda_2/\lambda_1 \le j_{1,1}^2/j_{0,1}^2$ cover the remaining values of $x$. Two independent verifiers, which use only the Python standard library, check all certificates in exact rational arithmetic in about three seconds each. If the reciprocal-gap inequality announced by Li, Tang and Zhang in a 2026 preprint is used as well, the bound for the sum drops to $1345251/256000 < 5.2549$.

## AI disclosure and provenance notes

Use the following text when completing Hexagon's AI disclosure fields (`authorshipMode`, `humanUnderstanding`, `provenance` if `humanUnderstanding` is `"some"`, and `aiSystems`). It is consistent with Section 8.5 of `main.tex`.

### Nature of work

Original mathematical research: a semidefinite moment relaxation of the min-max principle for planar Dirichlet eigenvalues, built from exact integration-by-parts relations among the first two eigenfunctions and a power of the first, combined with 360 pairs of exact rational dual certificates on 13 intervals of $\lambda_2/\lambda_1$ and with two cited theorems (Ashbaugh--Benguria 1992, Yang 1991/1995).

### Role of AI in mathematical discovery and computation

An agent running Claude Fable 5.2 developed the moment relaxation, the certificate search, the exact checker and the certificates, and wrote the proof notes and the literature notes. A reviewing agent running `gpt-6.2-sol` through the Codex CLI derived the relations again from the definitions and wrote the second verifier `independent_verify.py`. Two reviews by language models, namely that `gpt-6.2-sol` session and a read-only mathematical review by Gemini 4 Neon, found defects in the wording and in the checker, which were fixed, and no error in the argument. Claude Opus 5.5 drafted the LaTeX manuscript and this sheet, re-ran both verifiers and a negative control, recomputed the floating-point comparison values, and checked the bibliography against Crossref and arXiv. Gemini 4 Neon also orchestrated the agents, and a `gpt-6.1-terra` session through the Codex CLI performed a cross-vendor audit of the manuscript and metadata sheet whose findings were incorporated before final compilation.

### Role of human contributor

The human contributor directed the research program, approved the publication scope, and takes responsibility for the submission. The human submitter selects the accurate `authorshipMode` and `humanUnderstanding` (supplying `provenance` if `"some"`) and attests the four required confirmations before deposit. No independent human peer review has been performed yet.

### Verification and correctness assurance

- Re-run for this manuscript from the pinned commit, with `anc/certificates.json` uncompressed exactly as in the ZIP (Python 3.12.3, standard library only): `python3 -O anc/verify_cover.py` accepts all 360 certificate pairs in about 3 s and prints `lambda3/lambda1 <= 3775663/1024000`, `(lambda2 + lambda3)/lambda1 <= 5400747/1024000`, and, with the reciprocal-gap inequality for $x \ge 281/125$, `(lambda2 + lambda3)/lambda1 <= 1345251/256000`; `python3 -O anc/independent_verify.py` finishes in about 3 s with `13 adjacent intervals, 360 pairs, 720 endpoint certificates, 2160 positive definite matrices, 13 tail cells` and the same two fractions.
- Negative control, re-run for this manuscript: lowering the single value $t_{\mathrm{lo}}$ of the first interval from `3775663/1024000` to `3774663/1024000` makes both verifiers reject the file at the first cell (`the combination depends on v`; `nonzero coefficient of m`).
- Every rational of Table 3 of `main.tex` (13 rows: $x_{\mathrm{lo}}, x_{\mathrm{hi}}, t_{\mathrm{lo}}, t_{\mathrm{hi}}, \beta, \alpha_1, b_1$, cell counts) was compared by a script with `certificates.json.gz`, and every other exact constant quoted in the text ($k_* = 367067281/144576576$, $t_{10}(281/125) = 769763/256000$, $R_{k_*}(281/125) = 52005103567/17296553587$, $D(189/125) = 21577/15625$, and the maxima) was recomputed in exact arithmetic.
- The floating-point values of Table 4 (Yang, $F$, $H(x) - x$, $G$, $R_K$) were recomputed independently from the formulas quoted by Levitin and Yagudin; they are for comparison only and not part of the proof.
- Trust boundary: all decisions use exact rational arithmetic (`fractions.Fraction`, Python integers); no floating-point number enters a check. The certificate search (Clarabel, floating point) needs no trust.
- Every BibTeX entry was checked against Crossref (DOI, title, authors, journal, volume, issue, pages, year) and, where an arXiv version exists, the arXiv API (identifier, title, authors). The 1996 SIAM proceedings paper and Yang's ICTP preprint have no DOI; their bibliographic data follow Ashbaugh's survey (arXiv:math/0008087). The value 5.3507 of Chen and Zheng is quoted from the citing papers arXiv:1104.5298 and arXiv:1810.09415 (Analysis & PDE 2021), not from the paper itself.
- Formalization status: computer-assisted proof with exact rational certificates. Not formalized in Lean or another interactive proof assistant.

## Source archive for Hexagon upload (ZIP-only)

Hexagon OpenAPI `v1.13.0-beta` (`UploadRequest.properties.kind` and `/expand`) accepts a **ZIP-only** source archive (`.zip`), rejects nested archives (`.npz`, `.gz`, `.xz`), and limits `anc/` to the extensions `.json`, `.jsonl`, `.csv`, `.tsv`, `.yaml`, `.yml`, `.log` (data) and `.py`, `.sage`, `.gp`, `.m2`, `.magma`, `.gap` (scripts), with a 4 MiB per-file limit for textual/ancillary files.

Accordingly, Section 8.1 of `main.tex` aligns the archive with these rules:

1. `main.tex`
2. `references.bib`
3. `anc/` containing **the uncompressed certificate file `certificates.json` (1,260,883 bytes = 1.20 MiB, below the 4 MiB limit) and the nine Python programs**, all at the top level of `anc/`, with zero nested archives (no `.gz`).

The verifiers find `certificates.json` next to them when `certificates.json.gz` is absent, so the two commands of Section 8.2 run unchanged inside the unpacked ZIP.
Both LaTeX source files use only standard TeX Live packages and pure-ASCII text, with no image files.

Save the following commands as a script and run it with `bash` from the repository root to build `dirichlet-eigenvalue-ratio-bounds.zip`. It decompresses `certificates.json.gz` from the pinned commit into `anc/certificates.json`, copies no `.gz` file, checks all ten SHA-256 digests, runs both verifiers inside the ZIP layout (with `-B`, so that Python writes no `__pycache__` directory there), checks that the layout holds exactly the twelve files, and packs the archive:

```bash
set -euo pipefail
commit=e2f2f73e235f18abbc277353190e9189468d38f0
exp=experiments/dirichlet-eigenvalue-ratio-bounds
paper=papers/dirichlet-eigenvalue-ratio-bounds
rm -rf build && mkdir -p build/pinned build/zip/anc
git archive "$commit" "$exp" | tar -x -C build/pinned
cp "$paper/main.tex" "$paper/references.bib" build/zip/
gzip -dc "build/pinned/$exp/certificates.json.gz" > build/zip/anc/certificates.json
(cd "build/pinned/$exp" && cp \
  moment_model.py exact_check.py verify_cover.py independent_verify.py \
  known_domains.py cell_certificate.py cover_interval.py node_values.py prove_plan.py \
  "$OLDPWD/build/zip/anc/")
test "$(find build/zip/anc -type f | wc -l)" -eq 10
test -z "$(find build/zip -name '*.gz')"
test -z "$(find build/zip/anc -type f ! -name '*.py' ! -name '*.json')"
test -z "$(find build/zip/anc -type f -size +4194303c)"
(cd build/zip/anc && sha256sum --check --strict --quiet) <<'EOF'
886859c2becfe6273811bf8a3f35383cf3ff94d5e4f935d76d8a438ff53b3e2a  certificates.json
dc32a7f953f79069136532a8e1d259d13ebc2431c3a442b83445ea586a7b15ce  moment_model.py
85729edcca1ab03d5dd1b457f0436b3388a8e67e45c070b39bd25a9062f01944  exact_check.py
9f69fbb6db02492f18ea8d48685a8ecad949566ffb6402ccabb1b338c7f7699b  verify_cover.py
aa5d302609066c9ebce92d5225883b331cde52f7eed3d0b19b4712360239a72e  independent_verify.py
d93c20d69821d16fbfbddb2ebe7db004fbcc344cc54aaa37e23d44dd24eee195  known_domains.py
fdb9aaa8fcaab39899f2a54206ecd78482d7f698b23d4dde372c7098e7d753fb  cell_certificate.py
f2fa593b7047e90121910e851f271987d81d306c5bd8fbce762c55f73b86d065  cover_interval.py
eb44db3006376d22a304544cdce03ac65a25c7d58a75b00dfa5fabec88e9ef51  node_values.py
aaf21bd19c55fb2f4b8e739285457c88ef8d36dfc330437c421e13e164f24bef  prove_plan.py
EOF
(cd build/zip && python3 -B -O anc/verify_cover.py | tail -6 && python3 -B -O anc/independent_verify.py | tail -2)
test "$(find build/zip -mindepth 1 | sort | tr '\n' ' ')" = "build/zip/anc build/zip/anc/cell_certificate.py build/zip/anc/certificates.json build/zip/anc/cover_interval.py build/zip/anc/exact_check.py build/zip/anc/independent_verify.py build/zip/anc/known_domains.py build/zip/anc/moment_model.py build/zip/anc/node_values.py build/zip/anc/prove_plan.py build/zip/anc/verify_cover.py build/zip/main.tex build/zip/references.bib "
rm -f dirichlet-eigenvalue-ratio-bounds.zip
(cd build/zip && python3 -m zipfile -c ../../dirichlet-eigenvalue-ratio-bounds.zip main.tex references.bib anc)
python3 -m zipfile -l dirichlet-eigenvalue-ratio-bounds.zip
```

Ancillary files (`anc/`, 10 files), with their bytes and SHA-256 digests at the pinned commit (`certificates.json` is the decompressed `certificates.json.gz`):

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| `certificates.json` | 1,260,883 | `886859c2becfe6273811bf8a3f35383cf3ff94d5e4f935d76d8a438ff53b3e2a` |
| `moment_model.py` | 8,866 | `dc32a7f953f79069136532a8e1d259d13ebc2431c3a442b83445ea586a7b15ce` |
| `exact_check.py` | 5,178 | `85729edcca1ab03d5dd1b457f0436b3388a8e67e45c070b39bd25a9062f01944` |
| `verify_cover.py` | 10,231 | `9f69fbb6db02492f18ea8d48685a8ecad949566ffb6402ccabb1b338c7f7699b` |
| `independent_verify.py` | 15,362 | `aa5d302609066c9ebce92d5225883b331cde52f7eed3d0b19b4712360239a72e` |
| `known_domains.py` | 6,536 | `d93c20d69821d16fbfbddb2ebe7db004fbcc344cc54aaa37e23d44dd24eee195` |
| `cell_certificate.py` | 9,855 | `fdb9aaa8fcaab39899f2a54206ecd78482d7f698b23d4dde372c7098e7d753fb` |
| `cover_interval.py` | 3,634 | `f2fa593b7047e90121910e851f271987d81d306c5bd8fbce762c55f73b86d065` |
| `node_values.py` | 1,368 | `eb44db3006376d22a304544cdce03ac65a25c7d58a75b00dfa5fabec88e9ef51` |
| `prove_plan.py` | 3,236 | `aaf21bd19c55fb2f4b8e739285457c88ef8d36dfc330437c421e13e164f24bef` |

Repository-only files (not in `anc/`; archived in the public repository at commit `e2f2f73e235f18abbc277353190e9189468d38f0`, directory `experiments/dirichlet-eigenvalue-ratio-bounds`):

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| `certificates.json.gz` | 277,293 | `3d2c5bd5dbcafa9cbe34c3ac1fb1eebbe222a19ee405b7879187169f47ad3310` |

The repository directory also holds `README.md`, `literature-notes.md`, `prior-work.md` and the tests `test_moment_model.py`, `test_exact_check.py` and `test_cell_certificate.py`, which are not part of the proof.

## Pre-upload checklist

- [x] Author display name (`Toru Tanaka`) and ORCID iD (`0009-0000-1892-9641`) set in `main.tex` (`\author{...}`) and in this sheet; date `December 2026`.
- [x] Static checks of the LaTeX source: every `\ref` resolves to a label and every `\cite` to a BibTeX entry; every BibTeX entry is cited; pure ASCII in `main.tex` and `references.bib`.
- [x] Compiled `main.tex` with TeX Live 2023 (`pdflatex main && bibtex main && pdflatex main && pdflatex main`): 21 pages, US Letter, zero errors, zero LaTeX or package warnings, zero BibTeX warnings, zero undefined citations or references, zero overfull or underfull boxes; visually inspected the rendered pages, including Tables 1--5, Proposition 3.2, Lemmas 6.3 and 6.4, Section 8 and the references.
- [x] Checked every rational of Table 3 against `certificates.json.gz` by script, and recomputed every other exact constant of the text.
- [x] Re-ran `python3 -O anc/verify_cover.py` and `python3 -O anc/independent_verify.py` from a ZIP-layout `anc/` with the uncompressed `certificates.json`; both accept the file and print the fractions of Theorem 1.1. Re-ran the negative control; both reject.
- [x] Checked every BibTeX entry against Crossref and arXiv metadata.
- [x] Confirmed that the pinned commit `e2f2f73e235f18abbc277353190e9189468d38f0` is contained in `main` of the public repository `https://github.com/tomato414941/truth-mines`, with `certificates.json.gz` of the size and SHA-256 digest listed above.
- [x] Confirmed zero personal file paths, private emails, hostnames, IP addresses or internal workspace identifiers in `main.tex`, `references.bib` and this sheet.
- [x] Checked Hexagon OpenAPI `v1.13.0-beta` (`UploadRequest.properties.kind` and `/expand`) rules: `anc/` contains only `.json` and `.py` files, the largest 1.20 MiB, with zero `.gz`/`.npz` files and zero nested archives.
- [x] Prior-art search current as of 2026-12-03 (`experiments/dirichlet-eigenvalue-ratio-bounds/literature-notes.md` and `prior-work.md`); the 2026 preprints arXiv:2607.01135 and arXiv:2611.40467 are discussed in Section 7.3.
- [x] Cross-vendor audit of `main.tex`, `references.bib` and this sheet completed with `gpt-6.1-terra` (Codex CLI); all findings (Theorem 1.2 citation for arXiv:2607.01135, Sobolev $H^1$-capacity-zero equality caveat, exact JSON-number verifier phrasing, comparison wording, Table 4 rounding caption, and AI role attribution) applied and recompiled cleanly.
- [x] Confirmed the complete `aiSystems` list and the roles of Gemini 4 Neon and `gpt-6.1-terra` against session records (Section 8.5 of `main.tex`).
- [ ] Populate all Hexagon `SubmissionMetadata` fields: `license: "CC BY 4.0"`, `subject: "math.SP"`, `crossListSubjects: ["math.AP", "math.OC"]`, `mscCodes: ["35P15", "49R05", "49Q10", "90C22", "65G20"]`, `authorshipMode`, `humanUnderstanding` (plus `provenance` if `"some"`), `aiSystems`, and the four confirmations (`correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`).
- [ ] Build `dirichlet-eigenvalue-ratio-bounds.zip` with the script above and upload it to `https://hexagonmath.org`.
