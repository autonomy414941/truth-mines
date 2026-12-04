# Hexagon submission metadata sheet

Use this intake sheet when uploading the source bundle to Hexagon (`https://hexagonmath.org`).
It follows the public Hexagon OpenAPI document, version `1.13.0-beta` (`components.schemas.SubmissionMetadata` and `UploadRequest`), as served at `https://hexagonmath.org/api/v1/openapi.json` on 2026-12-04.
Fields marked `[HUMAN SUBMITTER REQUIRED AT UPLOAD: ...]` must be filled by the human submitter at upload time.
Nothing has been uploaded or submitted.

## `SubmissionMetadata` fields

Fields marked "required" are in the `required` list of the schema.

| Field | Value |
| :--- | :--- |
| `title` (required, at most 240 characters) | Bounded convex domains in C^2 whose Bergman kernels have interior zeros (if the form renders MathJax in titles: `Bounded convex domains in $\mathbb{C}^2$ whose Bergman kernels have interior zeros`, as in `main.tex`) |
| `abstract` (required, at most 8000 characters) | The text of the section "Abstract" below (1,854 characters) |
| `subject` (required) | `"math.CV"` (Complex Variables) |
| `crossListSubjects` | `[]` |
| `mscCodes` (required, 1 to 5 five-character MSC2020 codes) | `["32A25", "32A36", "32Q02", "32T15", "30H20"]` (all five assignable in Hexagon's catalogue; see below) |
| `authors` (required, human contributors in citation order) | Toru Tanaka, ORCID iD `0009-0000-1892-9641` (`https://orcid.org/0009-0000-1892-9641`) |
| `submittingContributorIndex` (required) | `0` |
| `sponsorName` (required; the server replaces it with the authenticated account name) | Toru Tanaka |
| `license` (required) | `"CC BY 4.0"` (`https://creativecommons.org/licenses/by/4.0/`) |
| `authorshipMode` (required) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select "no-human-author-claimed", "mixed" or "human" truthfully; the text of main.tex was drafted by Claude Opus 5.5 and the mathematics was found by AI agents, see "AI disclosure and provenance notes"]` |
| `humanUnderstanding` (required) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select "all", "some" (then fill provenance) or "none" truthfully; see "Notes for choosing humanUnderstanding" below]` |
| `provenance` | Required only if `humanUnderstanding` is `"some"`: `[HUMAN SUBMITTER REQUIRED AT UPLOAD IF "some": state which parts the human submitter checked directly]` |
| `aiSystems` (array of objects, at most 10) | The JSON array in "`aiSystems` entries" below. `[HUMAN SUBMITTER REQUIRED AT UPLOAD: confirm the list and the key names in the upload form]` |
| `correctnessConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `communityInterestConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `citationsConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `rightsConfirmed` (required; may be `false` for a private draft, must be `true` for final submission) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `formalizations` | `[]` (no formalization exists) |
| `palomarUrl`, `prove2Url` | `null` |
| `arxivId` | `null` (no arXiv version) |
| `comments` (optional, at most 2000 characters) | The text of the section "Comments" below (1,006 characters) |

### `aiSystems` entries

Each entry uses the keys `provider`, `model` and `version`:

```json
[
  {"provider": "OpenAI", "model": "gpt-6.2-astra", "version": "6.2 (Codex CLI, reasoning effort xhigh)"},
  {"provider": "Anthropic", "model": "Claude Opus", "version": "5.5"}
]
```

**Check the key names before upload.**
In OpenAPI `1.13.0-beta` the items of `aiSystems` are `{"type": "object"}` with no listed properties, so the schema does not fix the key names.
On 2026-12-04 the public read projection `GET https://hexagonmath.org/api/v1/works?limit=100` listed 111 tool entries (under `tools`), and all 111 use the keys `provider`, `name` and `version`, for example `{"provider": "Anthropic", "name": "Claude", "version": "Fable 5.2"}`; none uses `model`.
If the upload form or the API rejects or drops `model`, use the same values with `name` in place of `model`:

```json
[
  {"provider": "OpenAI", "name": "gpt-6.2-astra", "version": "6.2 (Codex CLI, reasoning effort xhigh)"},
  {"provider": "Anthropic", "name": "Claude Opus", "version": "5.5"}
]
```

The roles of the two systems are in "AI disclosure and provenance notes" below.

### Standalone verification repository

`https://github.com/tomato414941/truth-mines` (public), directory `experiments/lu-qi-keng-bergman-kernel-zeros`, commit `976d3183a9baa81e9bc72dc06b301f96adfe421c`.
On 2026-12-04 the GitHub API reported the repository as public and this commit as an ancestor of `main` (`main` was 3 commits ahead and 0 behind, none of them touching the experiment directory).
The experiment directory has not changed between that commit and the commit on which this sheet was written.

### MSC2020 codes

Each code was looked up on 2026-12-04 in Hexagon's catalogue (`GET https://hexagonmath.org/api/v1/msc?q=CODE&scope=assignable`; catalogue MSC2020 with 6006 assignable classes); each returned `"assignable": true`.

- `32A25`: Integral representations; canonical kernels (Szego, Bergman, etc.) (primary)
- `32A36`: Bergman spaces of functions in several complex variables
- `32Q02`: Special domains (Reinhardt, Hartogs, circular, tube, etc.) in C^n and complex manifolds (the domains are Hartogs domains)
- `32T15`: Strongly pseudoconvex domains (Theorem 1.3)
- `30H20`: Bergman spaces and Fock spaces (the weighted Bergman spaces of the disk in both proofs)

`32A07` is not an MSC2020 code (the same query returns no result); special domains such as Hartogs domains are classified under `32Q02`.

### Notes for choosing `humanUnderstanding`

The results rest on parts of different kinds:

1. **First proof (Sections 2 to 4 of `main.tex`).** Pen-and-paper: the reduction to a weighted Bergman kernel of the disk, the perturbation formula, the angular limit, the semicircle integral, and the explicit error bound of Proposition 4.5. The one computation is the sum of five products of Gaussian rationals in Table 1, which can be checked by hand. This part proves Theorem 1.2(a).
2. **Interval check (Section 4.6, `anc/verify.py`).** An exact-arithmetic interval enclosure of I(3/4) and I(1/4) that replaces the closed form of Proposition 4.4.
3. **Second proof (Section 5, `anc/independent.py`).** Pen-and-paper lemmas (boundary limit, slice integrals, the residue) plus exact rational enclosures computed by the program. This part proves Theorem 1.2(b); for e = 10^-6 it is computer-assisted.
4. **Smoothing (Section 6).** Pen-and-paper, using Ramadanov's theorem; proves Theorem 1.3.
5. **Literature and novelty (Sections 1, 7 and 9).** Not part of any proof.

Selecting `"all"` means the submitter has followed parts 1 to 4. If the submitter has followed only some of them, select `"some"` and name those parts in `provenance`.

## Abstract (plain text and MathJax ready)

We exhibit explicit bounded convex domains in $\mathbb{C}^2$ whose Bergman kernels vanish at pairs of interior points, answering Problem 5 of H. P. Boas's survey on Lu Qi-Keng's problem (2000). For $0<e<1$ let $$D_e=\bigl\{(z,w)\in\mathbb{C}^2:\ |z|+|w|<1,\ \ (1-e)|\operatorname{Im} z|+|w|<1-\tfrac34 e\bigr\},$$ the intersection of the domain $\{|z|+|w|<1\}$ of Boas, Fu and Straube with a second convex region. We prove that for every $0<e\le 2^{-256}$ the Bergman kernel satisfies $K_{D_e}((x_e,0),(-x_e,0))<0$ at $x_e=1-e^2$. Since the kernel is real at pairs of real points and positive on the diagonal, it vanishes at $((x,0),(-x,0))$ for some $0<x<x_e$. A second, independent proof, based on Cartesian slices and a residue, certifies the conclusion for $e=10^{-6}$ and $e=2^{-256}$ in exact rational arithmetic, and certifies the opposite sign when the cutoff $3/4$ is replaced by $1/4$. The first proof reduces the kernel on $\{w=0\}$ to a weighted Bergman kernel of the unit disk and shows that the perturbation of the weight changes the kernel at the nearly antipodal pair by an amount of exact order $e^{3/2}$: $$\lim_{e\to 0^+} 2\pi^2 e^{-3/2} K_{D_e}\bigl((x_e,0),(-x_e,0)\bigr)=\frac{384\sqrt2}{\pi}\,I\bigl(\tfrac34\bigr)=-\frac{722094183}{781250000},$$ where $I(a)=\int_0^a\sqrt{r(a-r)}\,(a-r)(1-r)\,\operatorname{Re}\bigl[(1-ir)^2(1+ir)^{-8}\bigr]\,dr$. The closed form $I(3/4)=-240698061\pi/(10^{11}\sqrt2)$ comes from an elementary semicircle integral. Smoothing the two defining functions yields bounded strongly convex domains with real-analytic boundary that exhaust $D_e$; by Ramadanov's theorem their Bergman kernels also have interior zeros. The proofs are elementary. Two standard-library Python programs check the sign of the key integral by interval arithmetic and the finite-parameter estimates in exact rational arithmetic.

## Comments

Answers Problem 5 of H. P. Boas, Lu Qi-Keng's problem, J. Korean Math. Soc. 37 (2000) 253-267: a bounded convex domain in C^2 whose Bergman kernel has zeros in the interior. Two independent proofs: a pen-and-paper proof through a closed-form integral (Sections 2-4, all 0 < e <= 2^-256), and a computer-assisted proof through Cartesian slices and a residue with exact rational enclosures (Section 5, e = 10^-6 and 2^-256). Section 6 gives strongly convex examples with real-analytic boundary. The ancillary programs anc/verify.py and anc/independent.py use only the Python standard library; run them as python3 -B anc/verify.py and python3 -B anc/independent.py, not with -O, because every check is an assert statement. Proof notes and the same programs: https://github.com/tomato414941/truth-mines/tree/976d3183a9baa81e9bc72dc06b301f96adfe421c/experiments/lu-qi-keng-bergman-kernel-zeros. The mathematics was found and the manuscript drafted by AI systems (gpt-6.2-astra, Claude Opus 5.5); see Section 10.

## AI disclosure and provenance notes

Use the following text for Hexagon's AI disclosure fields (`authorshipMode`, `humanUnderstanding`, `provenance` if `humanUnderstanding` is `"some"`, and `aiSystems`). It agrees with Section 10 of `main.tex`.

### Nature of work

Original mathematical research: a solution of Problem 5 of H. P. Boas's survey "Lu Qi-Keng's problem" (J. Korean Math. Soc. 37 (2000)), namely explicit bounded convex domains in C^2, and bounded strongly convex domains with real-analytic boundary in C^2, whose Bergman kernels have zeros in the interior, with two independent proofs.

### Role of AI in mathematical discovery and computation

- **`gpt-6.2-astra`** (OpenAI; agent in the Codex command-line interface, reasoning effort `xhigh`) found the domain and the first proof, wrote the proof notes `README.md` and `explicit.md`, the program `verify.py` and the literature notes, ran the prior-art search (`prior-work.md`), commissioned the reviews below, condensed the clean-room verifier into `independent.py`, wrote `replay.md`, and committed the files.
- **Claude Opus 5.5** (Anthropic), in a separate clean-room session given only the definition of the domain and the instruction to try to disprove the claim, found the second proof (Cartesian slices and a residue) and wrote the exact verifier from which `independent.py` was condensed. It could not disprove the claim.
- **Claude Opus 5.5**, in four further read-only sessions, reviewed the first proof with `verify.py` ("accept with fixes": missing references, an overstatement of the role of the verifier, the statement of the parameter range), the explicit bounds of `explicit.md` ("accept"), the smoothing argument together with the final verifier ("accept"), and `replay.md` with `independent.py` by hand algebra only ("accept").
- **Claude Opus 5.5** drafted `main.tex`, `references.bib` and this sheet; re-ran both programs from the pinned commit; wrote and ran the SymPy and mpmath check described below; and checked the bibliography against Crossref, arXiv, zbMATH, DML-CZ and publisher pages (with a subagent of the same model).

No cross-vendor review of the manuscript or of this sheet has been made.

### Role of human contributor

The human contributor directed the research program, approved the publication scope, and takes responsibility for the submission. The human submitter selects the accurate `authorshipMode` and `humanUnderstanding` (supplying `provenance` if `"some"`) and attests the four required confirmations before deposit. No independent human peer review has been performed yet.

### Verification and correctness assurance

Re-run for this manuscript on 2026-12-04 from a fresh copy of the pinned commit (Python 3.12.3):

- In the ZIP layout, `python3 -B anc/verify.py` and `python3 -B anc/independent.py` printed the lines quoted in Section 8.2 of `main.tex` and exited with status 0; no `__pycache__` directory or `.pyc` file was written.
- `python3 -B -O anc/verify.py` and `python3 -B -O anc/independent.py` printed the same output and exited with status 0. **This run checks nothing**: every check in both programs is an `assert` statement (6 in `verify.py`, 9 in `independent.py`), and `-O` removes assertions. Run the programs without `-O`.
- A separate computer-algebra script (SymPy 1.12, mpmath 1.2.1), written for this manuscript and not part of the submission, ran 137 checks with 0 failures on a separate processing machine against the files of the ZIP layout: the explicit identities and constants displayed in Sections 2 to 5 (symbolically where possible, otherwise at 40 digits, on grids or at random points); every entry of Tables 1 and 2 (Table 2 recomputed from `independent.py` with outward rounding); the exact residue coefficients for a = 3/4 and a = 1/4 by an independent binomial series; the closed form of Proposition 4.4 against 40-digit quadrature for a = 1/4, 1/2, 3/5, 3/4; claims (i) and (ii) of Theorem 1.3 at random points; the program outputs quoted in Section 8.2; the assert counts; and the sizes and SHA-256 digests of Tables 3 and 4. As a numerical sanity check not used in any proof, direct quadrature gives e^(-3/2) L_e = -0.92372... at e = 10^-4 and -0.92427... at e = 10^-6, against the limit -722094183/781250000 = -0.92428055424.
- Trust boundary: Theorem 1.2(a) and Theorem 1.3 are proved by hand (Sections 2 to 4 and 6). `verify.py` gives a second route to the sign of I(3/4) without the closed form. Theorem 1.2(b) for e = 10^-6 rests on the exact rational enclosures of `independent.py` with the hand proofs of Section 5. The SymPy and mpmath checks and the quadratures are not part of any proof.
- Bibliography: on 2026-12-04 the 12 entries with a DOI were compared with their Crossref records, the 6 arXiv identifiers with the arXiv API, Lu (1966), Ramadanov (1967) and Boas (2000) with zbMATH (Zbl 0173.33001, 0206.09002, 0981.32004), and Englis (2000) with DML-CZ; titles, authors, journals, volumes, issues, pages and years agree. The full texts of the works listed as not read in Section 9 of `main.tex` were not read; in particular, the paper of Wang and Zhong (2023) could not be read.
- Prior-art search: on 2026-12-04 an OpenAlex query for works citing Boas-Fu-Straube (1999) or Chen (2006) returned 94 records, all of whose titles were read (Section 9 of `main.tex`).
- Formalization status: none.

## Source archive for Hexagon upload (ZIP-only)

The `UploadRequest` schema of Hexagon OpenAPI `1.13.0-beta` says: source archives are ZIP-only; scripts and data files needed to check the results may be included in a folder named `anc/`; accepted extensions there are `.json`, `.jsonl`, `.csv`, `.tsv`, `.yaml`, `.yml`, `.log` (data) and `.py`, `.sage`, `.gp`, `.m2`, `.magma`, `.gap` (scripts); main source files and textual source assets are limited to 4 MiB each.
So the Markdown proof notes cannot go into `anc/`; they stay in the public repository (Table 4 of `main.tex`).

The archive therefore holds exactly:

1. `main.tex`
2. `references.bib`
3. `anc/` with the two standard-library Python programs `verify.py` and `independent.py`, byte-identical to the pinned commit and to `papers/lu-qi-keng-bergman-kernel-zeros/anc/`.

It contains no `.md`, `.pyc` or nested archive file. Both LaTeX source files are pure ASCII and use only standard TeX Live packages, with no image files.

Save the following commands as a script and run it with `bash` from the repository root. It extracts the experiment directory of the pinned commit into a temporary directory made by `mktemp -d`, copies the two programs into `anc/`, compares them with the copies in this directory and checks their SHA-256 digests, runs both programs inside the ZIP layout with `python3 -B` (assertions on, no `__pycache__` written), checks that the layout holds exactly the expected four files and one directory, and packs `lu-qi-keng-bergman-kernel-zeros.zip` in the current directory:

```bash
set -euo pipefail
commit=976d3183a9baa81e9bc72dc06b301f96adfe421c
exp=experiments/lu-qi-keng-bergman-kernel-zeros
paper=papers/lu-qi-keng-bergman-kernel-zeros
zip="$PWD/lu-qi-keng-bergman-kernel-zeros.zip"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/pinned" "$work/zip/anc"
git archive "$commit" "$exp" | tar -x -C "$work/pinned"
cp "$paper/main.tex" "$paper/references.bib" "$work/zip/"
cp "$work/pinned/$exp/verify.py" "$work/pinned/$exp/independent.py" "$work/zip/anc/"
cmp "$work/zip/anc/verify.py" "$paper/anc/verify.py"
cmp "$work/zip/anc/independent.py" "$paper/anc/independent.py"
(cd "$work/zip/anc" && sha256sum --check --strict --quiet) <<'SUMS'
5d907bf3127039b52a2a81491243049e0016cbf2567ae3231666522a5fcb3eba  verify.py
d75ea5a910b172ce0d5217a2be1f2853026888d9bad791bd921b87dfd2ab0b0e  independent.py
SUMS
(cd "$work/zip" && python3 -B anc/verify.py && python3 -B anc/independent.py)
test "$(cd "$work/zip" && find . -mindepth 1 | LC_ALL=C sort | tr '\n' ' ')" = "./anc ./anc/independent.py ./anc/verify.py ./main.tex ./references.bib "
test -z "$(find "$work/zip" -type f -size +4194303c)"
if LC_ALL=C grep -q -P '[^\x00-\x7F]' "$work/zip/main.tex" "$work/zip/references.bib"; then exit 1; fi
rm -f "$zip"
(cd "$work/zip" && python3 -B -m zipfile -c "$zip" main.tex references.bib anc)
python3 -B -m zipfile -l "$zip"
```

Ancillary files (`anc/`, 2 files), with their sizes and SHA-256 digests at the pinned commit:

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| `verify.py` | 2,397 | `5d907bf3127039b52a2a81491243049e0016cbf2567ae3231666522a5fcb3eba` |
| `independent.py` | 10,230 | `d75ea5a910b172ce0d5217a2be1f2853026888d9bad791bd921b87dfd2ab0b0e` |

Repository-only files (not in `anc/`; archived in the public repository at commit `976d3183a9baa81e9bc72dc06b301f96adfe421c`). Paths are relative to `experiments/lu-qi-keng-bergman-kernel-zeros/`:

| File | Bytes | SHA-256 | Content |
| :--- | ---: | :--- | :--- |
| `README.md` | 7,874 | `ed1c54e5ad8ae440ad38426dd7975d7dbbdfb395d46e76639c40566a1a9015cc` | the first proof and the smoothing argument |
| `explicit.md` | 2,646 | `9d7c6fa78660b522c5a9d9867db05e9ce79132660f7d31d468e06332c2cb6726` | the explicit range e <= 2^-256 |
| `replay.md` | 3,735 | `fe5c3c3569c61c36b77b5fc8124ba11308a3bd5155567ce7d15f25348083cdce` | the second proof, as replayed by `independent.py` |
| `literature.md` | 2,608 | `8631a7d659d505a105f07e00108591f9afa641de9f8e717e85b887cef9f8504f` | literature notes |
| `prior-work.md` | 3,579 | `b3bc718ea9fb97f40da145831ad6c9795e297a4112b9b622caf72b559280cd51` | output of the prior-art search |

## Pre-upload checklist

- [x] Author display name (`Toru Tanaka`) and ORCID iD (`0009-0000-1892-9641`) set in `main.tex` (`\author{...}`) and in this sheet; date `December 2026`.
- [x] Static checks of the LaTeX source: every `\ref` and `\eqref` resolves to a label, every `\cite` to a BibTeX entry, and every BibTeX entry (19) is cited; pure ASCII in `main.tex`, `references.bib` and this sheet.
- [x] Compiled the exact ZIP contents with TeX Live 2023 (`pdflatex main && bibtex main && pdflatex main && pdflatex main`) in a temporary directory: 18 pages, US Letter (612 x 792 pt), zero errors, zero LaTeX or package warnings, zero BibTeX warnings, zero undefined citations or references, zero overfull or underfull boxes, all fonts embedded; rendered pages inspected, including Tables 1 to 4, the verbatim blocks and the references.
- [x] Checked the explicit identities and constants of Sections 2 to 5, every entry of Tables 1 to 4 and the quoted program outputs by script (137 checks, 0 failures).
- [x] Re-ran `verify.py` and `independent.py` in the ZIP layout from the pinned commit with `python3 -B` (both pass) and with `python3 -B -O` (same output; assertions removed).
- [x] Live-checked the five MSC2020 codes in Hexagon's catalogue; all assignable.
- [x] Compared all 19 bibliography entries with Crossref, the arXiv API, zbMATH and DML-CZ.
- [x] Confirmed that the pinned commit `976d3183a9baa81e9bc72dc06b301f96adfe421c` is public and contained in `main` of `https://github.com/tomato414941/truth-mines`, and computed the sizes and SHA-256 digests above from it.
- [x] Confirmed zero local file paths, private emails, hostnames, IP addresses or internal workspace identifiers in `main.tex`, `references.bib`, the `anc/` programs and this sheet.
- [x] Checked the Hexagon OpenAPI `1.13.0-beta` rules: `anc/` contains only `.py` files, the largest 10,230 bytes, with no `.md`, `.pyc` file and no nested archive.
- [x] Ran the ZIP recipe above.
- [x] Prior-art notes current as of 2026-12-04 (Section 9 of `main.tex`, `literature.md`, `prior-work.md`).
- [ ] Cross-vendor read-only audit of `main.tex`, `references.bib` and this sheet (not done).
- [ ] Populate the human-submitter-only Hexagon `SubmissionMetadata` fields at upload time (`authorshipMode`, `humanUnderstanding`, `provenance` if `"some"`, confirm `aiSystems` and its key names, and personally affirm `correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`).
- [ ] Upload `lu-qi-keng-bergman-kernel-zeros.zip` to `https://hexagonmath.org` once the human submitter approves.
