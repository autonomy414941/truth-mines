# Hexagon submission metadata sheet

Use this intake sheet when uploading the source bundle to Hexagon (`https://hexagonmath.org`).
It follows the public Hexagon OpenAPI document, version `1.13.0-beta` (`components.schemas.SubmissionMetadata` and `UploadRequest`), as served at `https://hexagonmath.org/api/v1/openapi.json` on 2026-12-05.
Fields marked `[HUMAN SUBMITTER REQUIRED AT UPLOAD: ...]` must be filled by the human submitter at upload time.
Nothing has been uploaded or submitted.

## `SubmissionMetadata` fields

Fields marked "required" are in the `required` list of the schema.

| Field | Value |
| :--- | :--- |
| `title` (required, at most 240 characters) | Bounded convex domains in C^2 whose Bergman kernels have interior zeros (if the form renders MathJax in titles: `Bounded convex domains in $\mathbb{C}^2$ whose Bergman kernels have interior zeros`, as in `main.tex`) |
| `abstract` (required, at most 8000 characters) | The text of the section "Abstract" below (2,296 characters) |
| `subject` (required) | `"math.CV"` (Complex Variables) |
| `crossListSubjects` | `[]` |
| `mscCodes` (required, 1 to 5 five-character MSC2020 codes) | `["32A25", "32A36", "32Q02", "32T15", "30H20"]` (all five assignable in Hexagon's catalogue; see below) |
| `authors` (required, human contributors in citation order) | Toru Tanaka, ORCID iD `0009-0000-1892-9641` (`https://orcid.org/0009-0000-1892-9641`) |
| `submittingContributorIndex` (required) | `0` |
| `sponsorName` (required; the server replaces it with the authenticated account name) | Toru Tanaka |
| `license` (required) | `"CC BY 4.0"` (`https://creativecommons.org/licenses/by/4.0/`) |
| `authorshipMode` (required) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select "no-human-author-claimed", "mixed" or "human" truthfully; the text of main.tex was drafted by Claude Opus 5.5 and the mathematics was found by AI agents, see "AI disclosure and provenance notes"]` |
| `humanUnderstanding` (required) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select "all", "some" (then fill provenance) or "none" truthfully; see "Notes for choosing humanUnderstanding" below]` |
| `provenance` | Omit unless `humanUnderstanding` is `"some"`: `[HUMAN SUBMITTER REQUIRED AT UPLOAD IF "some": state which parts the human submitter checked directly]` |
| `aiSystems` (array of objects, at most 10) | The JSON array in "`aiSystems` entries" below. `[HUMAN SUBMITTER REQUIRED AT UPLOAD: confirm the list before upload]` |
| `correctnessConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `communityInterestConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `citationsConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `rightsConfirmed` (required; may be `false` for a private draft, must be `true` for final submission) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `formalizations` | `[{"platform": "Palomar", "url": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000038&version=1"}]` |
| `palomarUrl`, `prove2Url` | `palomarUrl`: `"https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000038&version=1"`; omit `prove2Url` |
| `arxivId` | Omit (optional; no arXiv version) |
| `comments` (optional, at most 2000 characters) | The text of the section "Comments" below (1,494 characters) |

### `aiSystems` entries

For `POST /api/v1/submissions` under Hexagon OpenAPI `1.13.0-beta`, each entry uses the keys `provider`, `model` and `version` (the public read API `GET /api/v1/works` projects `model` under `name`):

```json
[
  {"provider": "OpenAI", "model": "gpt-6.2-astra", "version": "6.2"},
  {"provider": "Anthropic", "model": "Claude Opus", "version": "5.5"},
  {"provider": "OpenAI", "model": "gpt-6.2-sol", "version": "6.2"},
  {"provider": "Google", "model": "Gemini", "version": "4 Neon"}
]
```

The roles of the four systems are in "AI disclosure and provenance notes" below.

### Standalone verification repository

`https://github.com/tomato414941/truth-mines/tree/976d3183a9baa81e9bc72dc06b301f96adfe421c/experiments/lu-qi-keng-bergman-kernel-zeros` (public repository, pinned commit `976d3183a9baa81e9bc72dc06b301f96adfe421c`).
On 2026-12-04 the GitHub API confirmed the repository as public and this commit as an ancestor of `main`, with no subsequent changes to the experiment directory.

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

We exhibit explicit bounded convex domains in $\mathbb{C}^2$ whose Bergman kernels vanish at pairs of interior points, answering Problem 5 of H. P. Boas's survey on Lu Qi-Keng's problem (2000). For $0<e<1$ let $$D_e=\bigl\{(z,w)\in\mathbb{C}^2:\ |z|+|w|<1,\ \ (1-e)|\operatorname{Im} z|+|w|<1-\tfrac34 e\bigr\},$$ the intersection of the domain $\{|z|+|w|<1\}$ of Boas, Fu and Straube with a second convex region. We prove that for every $0<e\le 2^{-256}$ the Bergman kernel satisfies $K_{D_e}((x_e,0),(-x_e,0))<0$ at $x_e=1-e^2$. Since the kernel is real at pairs of real points and positive on the diagonal, it vanishes at $((x,0),(-x,0))$ for some $0<x<x_e$. A second, independent proof, based on Cartesian slices and a residue, certifies in exact rational arithmetic that at $e=10^{-6}$ and $e=2^{-256}$ one has $K_{D_e}((x,0),(-x,0))<0$ for all $x<1$ sufficiently close to $1$ (giving an interior zero on $(0,1)$), and certifies the opposite sign in the same boundary limit when the cutoff $3/4$ is replaced by $1/4$. The first proof reduces the kernel on $\{w=0\}$ to a weighted Bergman kernel of the unit disk and shows that the perturbation of the weight changes the kernel at the nearly antipodal pair by an amount of exact order $e^{3/2}$: $$\lim_{e\to 0^+} 2\pi^2 e^{-3/2} K_{D_e}\bigl((x_e,0),(-x_e,0)\bigr)=\frac{384\sqrt2}{\pi}\,I\bigl(\tfrac34\bigr)=-\frac{722094183}{781250000},$$ where $I(a)=\int_0^a\sqrt{r(a-r)}\,(a-r)(1-r)\,\operatorname{Re}\bigl[(1-ir)^2(1+ir)^{-8}\bigr]\,dr$. The closed form $I(3/4)=-240698061\pi/(10^{11}\sqrt2)$ comes from an elementary semicircle integral. For every $e\in(0,2^{-256}]\cup\{10^{-6}\}$, smoothing the two defining functions yields bounded strongly convex domains with real-analytic boundary that exhaust $D_e$; by Ramadanov's theorem their Bergman kernels also have interior zeros for all sufficiently small smoothing parameters. The first proof is self-contained and pen-and-paper, the second uses exact rational enclosures in standard-library Python, and a companion standard-library Python script independently encloses the sign of $I(3/4)$ by interval arithmetic. Theorem 1.2(a) and Theorem 1.3 for $0<e\le 2^{-256}$ are also formally verified from first principles in Lean 4 with Mathlib (Palomar Registry PALOMAR-2026-12-05-000038).

## Comments

Answers Problem 5 of H. P. Boas, Lu Qi-Keng's problem, J. Korean Math. Soc. 37 (2000) 253-267: a bounded convex domain in C^2 whose Bergman kernel has zeros in the interior. Two independent proofs: a pen-and-paper proof through a closed-form integral (Sections 2-4, all 0 < e <= 2^-256), and a computer-assisted proof through Cartesian slices and a residue with exact rational enclosures (Section 5, e = 10^-6 and 2^-256). Section 6 gives strongly convex examples with real-analytic boundary. Theorem 1.2(a) and Theorem 1.3 for 0 < e <= 2^-256 are also formally verified in Lean 4 (v4.35.0) with Mathlib and registered on Palomar as PALOMAR-2026-12-05-000038 (https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000038&version=1; standalone repo https://github.com/truth-mines/lu-qi-keng-bergman-zeros at commit e1d3111cee2b9716dc1c6b2ac40889e870ff870c; e = 10^-6 is outside Lean scope). The ancillary programs anc/verify.py and anc/independent.py use only the Python standard library; run them as python3 -E -B anc/verify.py and python3 -E -B anc/independent.py (not with -O or PYTHONOPTIMIZE, because every check is an assert statement). Proof notes and the same programs: https://github.com/tomato414941/truth-mines/tree/976d3183a9baa81e9bc72dc06b301f96adfe421c/experiments/lu-qi-keng-bergman-kernel-zeros. The mathematics and formalization were found, drafted, and cross-vendor audited using AI systems (gpt-6.2-astra, Claude Opus 5.5, gpt-6.2-sol, Gemini 4 Neon); see Section 10.

## AI disclosure and provenance notes

Use the following text for Hexagon's AI disclosure fields (`authorshipMode`, `humanUnderstanding`, `provenance` if `humanUnderstanding` is `"some"`, and `aiSystems`). It agrees with Section 10 of `main.tex`.

### Nature of work

Original mathematical research: a solution of Problem 5 of H. P. Boas's survey "Lu Qi-Keng's problem" (J. Korean Math. Soc. 37 (2000)), namely explicit bounded convex domains in C^2, and bounded strongly convex domains with real-analytic boundary in C^2, whose Bergman kernels have zeros in the interior, with two independent proofs.

### Role of AI in mathematical discovery and computation

- **`gpt-6.2-astra`** (OpenAI, via Codex CLI) found the domain $D_{a,e}$ and the first proof (Sections 2 to 4 and 6), wrote `verify.py` and the initial proof and literature notes, and condensed the second verifier into `independent.py`.
- **Claude Opus 5.5** (Anthropic), in a separate session given only the definition of $D_{a,e}$ with instructions to attempt a counterexample or independent verification, discovered the second proof (Cartesian slices and a residue) and wrote the initial exact verifier; separate read-only sessions audited the proof notes and scripts, and drafted `main.tex`, `references.bib`, and this sheet.
- **`gpt-6.2-sol`** (OpenAI, via Codex CLI) performed an independent read-only audit of `main.tex`, `references.bib`, this sheet, and both `anc/` programs, re-deriving the formulas, checking the rational bounds and citations, and verifying the ZIP integrity; all requested fixes (almost-everywhere fiber integrability in Lemma 2.2, restricting rationality in Lemma 5.4 to rational `a`, explicit regularity in Theorem 1.3, BibTeX author formatting for Lu, and `python3 -E -B` execution) were applied before packaging.
- **Gemini 4 Neon** (Google) developed the standalone Lean 4 (`v4.35.0`) formalization of Theorem 1.2(a) and Theorem 1.3 for `0 < e <= 2^-256` (`PALOMAR-2026-12-05-000038`), audited across vendors for statement fidelity before Palomar registration.

### Role of human contributor

The human contributor directed the research program, approved the publication scope, and takes responsibility for the submission. The human submitter selects the accurate `authorshipMode` and `humanUnderstanding` (supplying `provenance` if `"some"`) and attests the four required confirmations before deposit. No independent human peer review has been performed yet.

### Verification and correctness assurance

Re-run for this manuscript on 2026-12-04 from a fresh copy of the pinned commit (Python 3.12.3):

- In the ZIP layout, `python3 -E -B anc/verify.py` and `python3 -E -B anc/independent.py` printed the lines quoted in Section 8.2 of `main.tex` and exited with status 0; `-E` ensures `PYTHONOPTIMIZE` cannot disable assertions (`__debug__` stays true) and `-B` prevents writing `__pycache__`.
- Running with `-O` prints the same output and exits with status 0 while disabling all assertions (6 in `verify.py`, 9 in `independent.py`). Always run with `-E -B` and without `-O`.
- Computational dependencies: Theorem 1.2(a) and Theorem 1.3 for `0 < e <= 2^-256` are proved by hand (Sections 2 to 4 and 6); `verify.py` provides an independent interval enclosure of `I(3/4)` without Proposition 4.4. Theorem 1.2(b) (and Theorem 1.3) for `e = 10^-6` rests on the exact rational enclosures of `independent.py` together with the hand proofs of Section 5.
- Bibliography: on 2026-12-04 the 12 entries with a DOI were compared with Crossref records, the 6 arXiv identifiers with the arXiv API, Lu (1966), Ramadanov (1967) and Boas (2000) with zbMATH, and Englis (2000) with DML-CZ. The full text of Wang and Zhong (2023) was not read (only the public abstract was checked; Section 9 of `main.tex`).
- Prior-art search: on 2026-12-04 an OpenAlex query for works citing Boas-Fu-Straube (1999) or Chen (2006) returned 94 records, all of whose titles were read (Section 9 of `main.tex`).
- Formalization status: Theorem 1.2(a) and Theorem 1.3 for `0 < e <= 2^-256` are formally verified in Lean 4 (`v4.35.0`) with Mathlib (three standard axioms only, zero `sorry`, zero `native_decide`, 96-cell integer enclosure of `I(3/4) < -1/500`), registered in the Palomar Registry as `PALOMAR-2026-12-05-000038` (`https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000038&version=1`; standalone repository `https://github.com/truth-mines/lu-qi-keng-bergman-zeros` at commit `e1d3111cee2b9716dc1c6b2ac40889e870ff870c`). The separate `e = 10^-6` case is outside Lean scope and rests on Section 5 and `anc/independent.py`.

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
(cd "$work/zip" && python3 -E -B anc/verify.py && python3 -E -B anc/independent.py)
test "$(cd "$work/zip" && find . -mindepth 1 | LC_ALL=C sort | tr '\n' ' ')" = "./anc ./anc/independent.py ./anc/verify.py ./main.tex ./references.bib "
test -z "$(find "$work/zip" -type f -size +4194304c)"
if LC_ALL=C grep -q -P '[^\x00-\x7F]' "$work/zip/main.tex" "$work/zip/references.bib"; then exit 1; fi
rm -f "$zip"
(cd "$work/zip" && python3 -E -B -m zipfile -c "$zip" main.tex references.bib anc)
python3 -E -B -m zipfile -l "$zip"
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
- [x] Re-ran `verify.py` and `independent.py` in the ZIP layout from the pinned commit with `python3 -E -B` (both pass with `__debug__ == True` and zero `__pycache__`).
- [x] Live-checked the five MSC2020 codes in Hexagon's catalogue; all assignable.
- [x] Compared all 19 bibliography entries with Crossref, the arXiv API, zbMATH and DML-CZ.
- [x] Confirmed that the pinned commit `976d3183a9baa81e9bc72dc06b301f96adfe421c` is public and contained in `main` of `https://github.com/tomato414941/truth-mines`, and computed the sizes and SHA-256 digests above from it.
- [x] Confirmed zero local file paths, private emails, hostnames, IP addresses or internal workspace identifiers in `main.tex`, `references.bib`, the `anc/` programs and this sheet.
- [x] Checked the Hexagon OpenAPI `1.13.0-beta` rules: `anc/` contains only `.py` files, the largest 10,230 bytes, with no `.md`, `.pyc` file and no nested archive.
- [x] Ran the ZIP recipe above.
- [x] Prior-art notes current as of 2026-12-04 (Section 9 of `main.tex`, `literature.md`, `prior-work.md`).
- [x] Cross-vendor read-only audit of `main.tex`, `references.bib`, `SUBMISSION.md`, and `anc/` by `gpt-6.2-sol` (`ACCEPT WITH FIXES`); all fixes incorporated and final ZIP re-compiled on TeX Live 2023.
- [ ] Populate the human-submitter-only Hexagon `SubmissionMetadata` fields at upload time (`authorshipMode`, `humanUnderstanding`, `provenance` if `"some"`, confirm `aiSystems`, and personally affirm `correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`).
- [ ] Upload `lu-qi-keng-bergman-kernel-zeros.zip` to `https://hexagonmath.org` once the human submitter approves.
