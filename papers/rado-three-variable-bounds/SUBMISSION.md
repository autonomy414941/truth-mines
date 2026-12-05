# Hexagon submission metadata sheet

Use this intake sheet when uploading the source bundle to Hexagon (`https://hexagonmath.org`).
It follows the public Hexagon OpenAPI document, version `1.13.0-beta` (`components.schemas.SubmissionMetadata` and `UploadRequest`), verified live against `https://hexagonmath.org/api/v1/openapi.json` on 2026-12-05.
Fields marked `[HUMAN SUBMITTER REQUIRED AT UPLOAD: ...]` must be filled and affirmed directly by the human submitter at upload time.
Nothing has been uploaded or committed to Hexagon.

## `SubmissionMetadata` fields

| Field | Value |
| :--- | :--- |
| `title` (required, max 240 chars) | Three-Variable Rado Boundedness: A Uniform 12-Colour Upper Bound and a 4-Regular Non-Regular Equation |
| `abstract` (required, max 8000 chars) | The text of the section "Abstract" below |
| `subject` (required) | `"math.CO"` (Combinatorics; live-verified `primaryEligible: true`) |
| `crossListSubjects` (max 8) | `["math.NT", "cs.LO"]` (Number Theory; Logic in Computer Science) |
| `mscCodes` (required, 1 to 5 assignable 5-char MSC2020 codes) | `["05D10", "11B75", "11D04", "68V15", "68V20"]` (all five live-verified assignable on Hexagon) |
| `tags` (optional, max 12) | `["ramsey-theory", "rado-boundedness", "green-problem-21", "rado-numbers", "sat-lrat", "lean4"]` |
| `authors` (required, human contributors only) | Toru Tanaka, ORCID iD `0009-0000-1892-9641` (`https://orcid.org/0009-0000-1892-9641`) |
| `submittingContributorIndex` (required) | `0` |
| `sponsorName` (required; replaced by authenticated account name) | Toru Tanaka |
| `license` (required) | `"CC BY 4.0"` (`https://creativecommons.org/licenses/by/4.0/`) |
| `authorshipMode` (required) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select "no-human-author-claimed", "mixed", or "human" truthfully; see "AI disclosure and provenance notes"]` |
| `humanUnderstanding` (required) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select "all", "some" (requires "provenance"), or "none" truthfully; see "Notes for choosing humanUnderstanding"]` |
| `provenance` | Omit unless `humanUnderstanding` is `"some"`: `[HUMAN SUBMITTER REQUIRED AT UPLOAD IF "some": state which parts the human submitter checked directly]` |
| `aiSystems` (array of objects, max 10) | The JSON array in "`aiSystems` entries" below. `[HUMAN SUBMITTER REQUIRED AT UPLOAD: confirm complete list and any missing model name for commits 22a9a8fc / e6d7badb before upload]` |
| `correctnessConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `communityInterestConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `citationsConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `rightsConfirmed` (required; must be `true` for commit) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `formalizations` | `[]` (our Lean 4 formalizations are repository/Zenodo-archived rather than on an allowlisted formalization host; pinned URLs and DOIs are placed in `comments` and Section 7 of `main.tex`) |
| `palomarUrl`, `prove2Url` | Omit both (`null`) |
| `arxivId` | Omit (no arXiv deposit) |
| `comments` (optional, max 2000 chars) | The text of the section "Comments" below |

### `aiSystems` entries

Under Hexagon OpenAPI `1.13.0-beta`, each entry in `aiSystems` uses keys `provider`, `model`, and `version`:

```json
[
  {"provider": "Anthropic", "model": "Claude Fable", "version": "5.2"},
  {"provider": "OpenAI", "model": "gpt-6.2-sol", "version": "6.2"},
  {"provider": "Google", "model": "Gemini", "version": "4 Neon"}
]
```

Commits `22a9a8fc` and `e6d7badb` (the initial 16-colour and 12-colour Lean 4 proofs) carry no `Co-Authored-By:` git trailer; the human submitter should confirm before upload whether any additional AI system entry belongs in `aiSystems`.

### MSC2020 codes

Each code was live-verified as assignable on 2026-12-05 via `GET https://hexagonmath.org/api/v1/msc?q=CODE&scope=assignable`:

- `05D10`: Ramsey theory (primary)
- `11B75`: Other combinatorial number theory
- `11D04`: Linear Diophantine equations
- `68V15`: Theorem proving (automated and interactive theorem provers, deduction, resolution, etc.)
- `68V20`: Formalization of mathematics in connection with theorem provers

### Standalone archives and pinned commits

- Uniform 12-colour upper bound and `|a_i| <= 8` 4-colour Lean 4 formalization: `https://github.com/truth-mines/rado-three-variable-bound`, tag `v2.0.0`, commit `0afde0fad400010c6d601fa13450d7553cc00916`, Zenodo DOI `10.5281/zenodo.24713080` (released 2026-12-01).
- `3x + 6y = 11z` 4-regularity SAT/LRAT certificate, Lean 4 5-colouring upper bound, and `B <= 20` 4-colouring archive: `https://github.com/truth-mines/rado-three-six-eleven`, tag `v1.0.0`, commit `8e233d6c18adca9bd7f4dd179e99a8d7c609fc98`, Zenodo DOI `10.5281/zenodo.24748314` (released 2026-12-02).
- Monorepo tree containing both `TruthMines/RadoBoundedness/` and `experiments/rado-three-variable-lower/`: `https://github.com/tomato414941/truth-mines` at commit `489e0173d5dd29e0aa7de82e3d56f1ca0f5e0a47` (verified public on 2026-12-05).

### Notes for choosing `humanUnderstanding`

The manuscript comprises four distinct mathematical parts:

1. **Uniform 12-colour upper bound (Sections 2 to 4).** Elementary pen-and-paper proof (3-fold circular $p$-adic Lemmas 5 and 6, three prime-product inequalities, two-base product and single-base logarithmic 12-colourings, and exact rational box bounds), formally verified in Lean 4 (`v4.35.0`, three standard axioms only).
2. **Exact 5-colour threshold of $3x + 6y = 11z$ (Section 5).** Pen-and-paper and Lean 4 proof of $c(3, 6, -11) \le 5$; explicit 31-class 11-adic 4-colouring of $\{1, \dots, 2661\}$ verified over all 643,721 solutions; and cube-and-conquer SAT/LRAT proof of $R_4(3x + 6y = 11z) \le 2662$ resting on `cnf.py`/`cnf2.py`, `treecheck.c`, and `lrat-check` across 4,243 leaves (outside Lean).
3. **Exhaustive 4-colourability for $|a_i| \le 8$ (Section 6.1).** Lean 4 kernel proof (`decide +kernel`) covering 183 $p$-adic class tables plus 4 hand-proved integer-base digit-count colourings.
4. **Certificate archive for $9 \le \max(a, b, c) \le 20$ (Section 6.2).** 3,153 certificates (2,966 beyond $|a_i| \le 8$) verified by `anc/check.py`, `anc/verify_padic.py`, and `anc/verify_log.py` (outside Lean).

Selecting `"all"` means the submitter has followed all four parts. If the submitter has followed only some of them, select `"some"` and name those parts in `provenance`.

## Abstract (plain text and MathJax ready)

Let $a = (a_0, a_1, a_2) \in \mathbb{Z}^3$ be a triple of integers failing Rado's columns condition, so that no nonempty subset of $\{a_0, a_1, a_2\}$ sums to zero, and let $c(a)$ denote the least number of colours required to colour $\mathbb{Z}_{>0}$ without a monochromatic solution to $a_0 x_0 + a_1 x_1 + a_2 x_2 = 0$. In 2006, Fox and Kleitman proved that $c(a) \le 24$ for every non-regular triple $a \in \mathbb{Z}^3$, while $x + 2y = 5z$ gave $c(1, 2, -5) \ge 4$, placing the sharp uniform threshold $K_3^{\mathrm{hom}} := \max_a c(a)$ (Ben Green's Open Problem 21) in $[4, 24]$. We narrow $K_3^{\mathrm{hom}}$ from both sides to $[5, 12]$ and extend the exhaustive small-coefficient classification of 4-colourable equations.

From above, we prove that $c(a) \le 12$ for every non-Rado triple $a \in \mathbb{Z}^3$, halving the Fox--Kleitman bound. The proof combines 3-fold circular strengthenings of the $p$-adic colouring lemmas of Fox and Kleitman (yielding three prime-product inequalities $Q_{\mathrm{sym}}$, $Q_{S_{12}}$, and $Q_{\mathrm{hi23}}$) with two-base product logarithmic 12-colourings ($3 \times 4$ and $4 \times 3$) and single-base logarithmic 12-colourings (including a two-sided $k = 1$ estimate), closing all five sign and size regimes without small-case enumeration. We also show that $M = 12$ is the exact degree-balance barrier for linear prime-by-prime inequalities deduced from these 3-fold circular $p$-adic lemmas alone ($12/9 + 9/6 = 17/6 < 3$ at $M = 12$, whereas $12/8 + 8/5 = 31/10 > 3$ at $M = 11$).

From below, we prove that the non-regular equation $3x + 6y = 11z$ is 4-regular with exact 4-colour Rado number $R_4(3x + 6y = 11z) = 2662$, answering the open question noted by Chang, De Loera, and Wesley (2022) of whether any non-regular homogeneous three-variable linear equation is 4-regular. The upper bound $R_4(3x + 6y = 11z) \le 2662$ is established by a 4,243-leaf cube-and-conquer SAT computation whose split tree is verified by an independent C unit-propagation checker and whose 4,243 leaves each carry an LRAT proof verified by `lrat-check`; the lower bound $R_4(3x + 6y = 11z) \ge 2662$ is witnessed by an explicit 31-class 11-adic 4-colouring of $\{1, \dots, 2661\}$. A 5-colouring of $\mathbb{Z}_{>0}$ by 11-adic unit residues up to sign yields $c(3, 6, -11) = 5$.

Finally, we prove that $c(a) \le 4$ for every non-Rado triple with $0 < |a_i| \le 8$ (187 normalized equations, extending Chang, De Loera, and Wesley's range $1 \le a, b, c \le 5$), and report Python-checked 4-colouring certificates covering 3,153 of the 3,181 normalized non-regular equations with $1 \le a \le b \le 20$ and $1 \le c \le 20$, leaving $7x + 8y = 9z$ as the sole undecided equation with coefficients at most $10$. The upper bound $c(a) \le 12$, the small-coefficient bound $c(a) \le 4$ for $|a_i| \le 8$, and the upper bound $c(3, 6, -11) \le 5$ are formally verified in Lean 4 (v4.35.0) using only standard axioms; the SAT/LRAT proof of $R_4(3x + 6y = 11z) \le 2662$ and the 4-colourings for coefficients in $[9, 20]$ are checked outside Lean.

## Comments

Narrows the sharp homogeneous three-variable Rado boundedness threshold (Ben Green Open Problem 21) from [4, 24] to [5, 12], combining: (1) a Lean 4 (v4.35.0) proof of minColours a <= 12 and minColours a <= 4 for 0 < |a_i| <= 8 (first released Dec 1, 2026, Zenodo DOI 10.5281/zenodo.24713080, https://github.com/truth-mines/rado-three-variable-bound tag v2.0.0); and (2) the first 4-regular non-regular three-variable homogeneous equation, 3x + 6y = 11z, with exact R_4 = 2662 (4,243-leaf cube-and-conquer LRAT proof outside Lean plus explicit 31-class 11-adic 4-colouring of {1..2661}) and Lean 4 proof of minColours <= 5 (first released Dec 2, 2026, Zenodo DOI 10.5281/zenodo.24748314, https://github.com/truth-mines/rado-three-six-eleven tag v1.0.0). Independent contemporaneous Lean 4 proofs of the 12-colour upper bound were posted by Sai Smaran S B (Hexagon 2612.00228v1, Dec 2, 2026) and Chris Wiseman (Palomar PALOMAR-2026-12-04-000031, Dec 4, 2026). Ancillary files anc/{check.py,verify_padic.py,verify_log.py,certificates.jsonl} use only the Python standard library; run `python3 -E -B anc/check.py 400` (without -O or PYTHONOPTIMIZE so the completeness assertions in check.py stay active). AI systems assisted with proof development, formalization, auditing, and drafting; see Section 9.

## AI disclosure and provenance notes

Use the following text when completing Hexagon's AI disclosure fields (`authorshipMode`, `humanUnderstanding`, `provenance` if `"some"`, and `aiSystems`). It agrees with Section 9 of `main.tex`.

### Nature of work

Original mathematical research narrowing Ben Green's Open Problem 21 (the sharp uniform bound for homogeneous three-variable Rado colourings) from `[4, 24]` to `[5, 12]`, proving the first 4-regular non-regular three-variable homogeneous linear equation (`3x + 6y = 11z`, `R_4 = 2662`, `minColours = 5`), and extending exhaustive 4-colourability to `|a_i| <= 8` in Lean 4 (and 3,153 of 3,181 equations up to coefficient 20 in Python-checked certificates).

### Role of AI in mathematical discovery, formalization, and verification

- AI coding and reasoning agents assisted in discovering the 3-fold circular $p$-adic strengthenings, the two-base product and two-sided logarithmic 12-colourings, and the Lean 4 formalization of Theorem 1.1 (`TruthMines/RadoBoundedness/`, commits `22a9a8fc` and `e6d7badb`).
- Claude Fable 5.2 (Anthropic) developed the 4-colouring certificate search and independent checkers for coefficients up to 20, the Lean 4 formalizations of Theorem 1.4(a) (`|a_i| <= 8`) and Proposition 5.1 (`3x + 6y = 11z` 5-colouring), and the cube-and-conquer SAT/LRAT pipeline for Theorem 1.2.
- OpenAI `gpt-6.2-sol` (via Codex CLI, reasoning effort `xhigh`) and Google Gemini 4 Neon (reasoning effort `high`) performed independent cross-vendor audits of the `3x + 6y = 11z` SAT/LRAT proof, writing independent CNF generators (matching `f.cnf` byte-for-byte) and independent tree-cover checkers, and re-certifying 23 and 25 leaves respectively (including the hardest leaves). The `gpt-6.2-sol` audit found two bugs in an earlier `treecheck.c` (64-bit cube hash comparison and null-pool empty-cube `memcpy`/`memcmp`), both fixed and covered by sanitizer-tested unit tests (`commits d27cdc49`, `25fce3c4`).
- Google Gemini 4 Neon drafted `main.tex`, `references.bib`, and this `SUBMISSION.md` from the primary Lean 4 sources, checkers, and certificate files, verified all 46 rational box bounds and both two-sided `k = 1` interval parameter sets by script, re-ran `check.py 400`, `check_colouring.py`, `cert_summary.py`, `cnf.py`/`cnf2.py` parity, `treecheck`, and `test_checkers.py`, live-checked every bibliography record, compiled the PDF cleanly, and ran the Hexagon bundle audit.

### Role of human contributor

The human contributor directed the research program, approved the publication scope, and takes responsibility for the submission. The human submitter selects the accurate `authorshipMode`, `humanUnderstanding` (supplying `provenance` if `"some"`), confirms `aiSystems`, and personally affirms the four mandatory confirmations before deposit. No independent human peer review has been performed yet.

### Verification and correctness assurance

- **Lean 4 formalization (`v4.35.0`, Mathlib):** Covers Theorem 1.1 (`avoidsColoring_twelve`, `minColours_le_twelve`), Theorem 1.4(a) (`avoidsColoring_four_of_coeff_le_eight`, `minColours_le_four_of_coeff_le_eight`), and Proposition 5.1 (`avoidsThree_three_six_eleven`, `minColours_three_six_eleven_le_five`). Static scan confirms zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms; the standalone releases (`10.5281/zenodo.24713080` and `10.5281/zenodo.24748314`) report only `[propext, Classical.choice, Quot.sound]`.
- **SAT/LRAT proof of $R_4(3x + 6y = 11z) \le 2662$ (outside Lean):** Re-verified locally on 2026-12-05: `gen.py` + `cnf.py` and `cnf2.py` produce byte-identical `f.cnf` (10,648 variables, 2,579,490 clauses, MD5 `f06e4db9ccc4ce746bbddd1743c55fb7`, SHA-256 `a11adc1a90a72c4ebb927257525697b877b0e913aec43f24e489c7c6e6111eb1`); `treecheck` compiled with `-O2` prints `split nodes 2760, kept children 7002 (4243 of them leaves), colours refuted by unit propagation 4038, leaves listed 4243` and `TREE COVERS`; `cert_summary.py` confirms all 4,243 leaves verified (`missing 0`, `total 221 h`, `largest 1246 s`); `test_checkers.py` passes all 17 unit tests (including ASan/UBSan builds of `treecheck.c`). Trust boundary: rests on `cnf.py`/`cnf2.py`, `treecheck.c`, `lrat-check`, and the recorded `cert.jsonl` verdicts (re-generating all 4,243 streamed LRAT proofs requires re-running `certify.py`, ~221 CPU-hours).
- **Explicit 4-colouring of $\{1, \dots, 2661\}$:** Re-verified on 2026-12-05: `check_colouring.py` reports `numbers 2661 colours 4 solutions 643721 monochromatic 0`, and Table 6 of `main.tex` matches `colouring_2661.txt` on all 2,661 entries.
- **Certificate archive ($B \le 20$, outside Lean beyond $B = 8$):** Re-verified on 2026-12-05 via `python3 -E -B check.py 400`: `3181 equations, 3063 p-adic and 90 logarithmic certificates, 28 open, 0 failures (brute force up to 400)`.
- **Rational box bounds of Theorem 1.1:** Independently cross-checked in Python exact `Fraction` arithmetic on 2026-12-05 (all 24 boxes of Table 4, all 10 + 12 boxes of Table 5, both rows of Table 3, and all 6 valuation patterns of Table 2 pass).
- **Bibliography:** Every one of the 19 BibTeX entries was live-verified on 2026-12-05 against Crossref, zbMATH, Springer, arXiv, DataCite, Hexagon, or Palomar.

## Source archive for Hexagon upload (ZIP-only)

Hexagon OpenAPI `1.13.0-beta` (`UploadRequest`) accepts ZIP-only source archives, allows only `.json`, `.jsonl`, `.csv`, `.tsv`, `.yaml`, `.yml`, `.log`, `.py`, `.sage`, `.gp`, `.m2`, `.magma`, `.gap` inside `anc/` (max 4 MiB per textual/ancillary file), and forbids `.lean`, `.c`, `.txt`, `.md`, `.pyc`, symlinks, and nested archives in `anc/`.

Accordingly, the Hexagon upload ZIP contains 6 files:

1. `main.tex`
2. `references.bib`
3. `anc/check.py` (2,113 B)
4. `anc/verify_padic.py` (6,431 B)
5. `anc/verify_log.py` (2,788 B)
6. `anc/certificates.jsonl` (192,892 B)

The C tree checker (`treecheck.c`), text tree/leaf/colouring artifacts, and Lean 4 sources remain in the public repositories and Zenodo archives cited above.

Build and audit the upload ZIP from the repository root (bash):

```bash
set -euo pipefail
commit=489e0173d5dd29e0aa7de82e3d56f1ca0f5e0a47
exp=experiments/rado-three-variable-lower
paper=papers/rado-three-variable-bounds
zip="$PWD/rado-three-variable-bounds.zip"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/pinned" "$work/zip/anc"
git archive "$commit" "$exp" | tar -x -C "$work/pinned"
cp "$paper/main.tex" "$paper/references.bib" "$work/zip/"
cp "$work/pinned/$exp/check.py" \
   "$work/pinned/$exp/verify_padic.py" \
   "$work/pinned/$exp/verify_log.py" \
   "$work/pinned/$exp/certificates.jsonl" \
   "$work/zip/anc/"
(cd "$work/zip/anc" && sha256sum --check --strict --quiet) <<'SUMS'
bb3b0216c4b99d06a6b812e1aed264808e24472b882c126ae85563bd94096fa2  check.py
894ef1773b89b771072b9842db6e661ef3219f26e59e76131e69100792202c60  verify_padic.py
e2de984d3e57ae0803535e9339686a01f20d351696657bbd486d9921e432c2df  verify_log.py
f0109767d8f3fb9773af499e9ba531a0656259913e0f07a1fbdfb362ea059ad7  certificates.jsonl
SUMS
(cd "$work/zip" && python3 -E -B anc/check.py 400)
test "$(cd "$work/zip" && find . -mindepth 1 | LC_ALL=C sort | tr '\n' ' ')" = "./anc ./anc/certificates.jsonl ./anc/check.py ./anc/verify_log.py ./anc/verify_padic.py ./main.tex ./references.bib "
test -z "$(find "$work/zip" -type f -size +4194303c)"
if LC_ALL=C grep -q -P '[^\x00-\x7F]' "$work/zip/main.tex" "$work/zip/references.bib"; then exit 1; fi
rm -f "$zip"
(cd "$work/zip" && python3 -E -B -m zipfile -c "$zip" main.tex references.bib anc)
python3 -E -B -m zipfile -l "$zip"
```

## Pre-upload checklist

- [x] Author display name (`Toru Tanaka`) and ORCID iD (`0009-0000-1892-9641`) set in `main.tex` and this sheet; date `December 2026`.
- [x] Pure ASCII verified across `main.tex`, `references.bib`, and `SUBMISSION.md`; every `\ref`/`\eqref` resolves to a label, every `\cite` resolves to a BibTeX entry, and all 19 BibTeX entries are cited.
- [x] Compiled `main.tex` + `references.bib` with TeX Live 2023 (`pdflatex && bibtex && pdflatex && pdflatex`): 23 pages, US Letter (`612 x 792 pt`, 611,128 bytes), zero errors, zero LaTeX/package/BibTeX warnings, zero undefined references or citations, zero overfull or underfull boxes; rendered pages visually inspected.
- [x] Re-verified `check.py 400`, `check_colouring.py`, `cert_summary.py`, `cnf.py`/`cnf2.py` byte-for-byte parity, `treecheck`, and `test_checkers.py` (17/17 tests), plus exact Python `Fraction` verification of all 46 rational boxes and Table 2 parameters.
- [x] Live-verified all 19 bibliography entries against Crossref, zbMATH, Springer, arXiv, DataCite, Hexagon, and Palomar.
- [x] Live-verified Hexagon subjects (`math.CO`, `math.NT`, `cs.LO`) and all five MSC2020 codes (`05D10`, `11B75`, `11D04`, `68V15`, `68V20`) against Hexagon OpenAPI `1.13.0-beta`.
- [x] Audited both the paper directory and the assembled Hexagon upload ZIP with `audit_bundle.py --require-ascii --metadata ...`: 0 failures, 0 warnings, 0 leak matches.
- [ ] Populate human-submitter-only fields (`authorshipMode`, `humanUnderstanding`, `provenance` if `"some"`, confirm `aiSystems`, and affirm `correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`).
- [ ] Upload `rado-three-variable-bounds.zip` to `https://hexagonmath.org` once the human submitter approves.
