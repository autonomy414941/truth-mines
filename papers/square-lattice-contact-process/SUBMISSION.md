# Hexagon submission metadata sheet

Use this intake sheet when uploading the source bundle to Hexagon (`https://hexagonmath.org`).
It follows the public Hexagon OpenAPI document, version `1.13.0-beta` (`components.schemas.SubmissionMetadata` and `UploadRequest`), as served at `https://hexagonmath.org/api/v1/openapi.json` on 2026-12-03.
Replace every `[TODO]` placeholder before submission.
Nothing has been uploaded or submitted.

## `SubmissionMetadata` fields

Fields marked "required" are in the `required` list of the schema: `title`, `abstract`, `subject`, `mscCodes`, `authorshipMode`, `authors`, `submittingContributorIndex`, `sponsorName`, `humanUnderstanding`, `correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `license` and `rightsConfirmed`.
`crossListSubjects`, `aiSystems` and `provenance` are optional in the schema; `provenance` becomes required when `humanUnderstanding` is `"some"`.

| Field | Value |
| :--- | :--- |
| `title` (required, at most 240 characters) | A Lower Bound of 0.389000136 for the Critical Infection Rate of the Square-Lattice Contact Process (98 characters) |
| `abstract` (required, at most 8000 characters) | The text of the section "Abstract" below (1,927 characters) |
| `subject` (required) | `"math.PR"` (Probability) |
| `crossListSubjects` (optional, at most 8) | `["math.OC", "math-ph"]` (Optimization and Control, for the linear-programming certificate; Mathematical Physics, for the interacting particle system of statistical mechanics) |
| `mscCodes` (required, 1 to 5 five-character MSC2020 codes) | `["60K35", "82C22", "60J27", "90C05", "65G20"]` (see the notes below) |
| `authors` (required, human contributors in citation order) | Toru Tanaka, ORCID iD `0009-0000-1892-9641` (`https://orcid.org/0009-0000-1892-9641`) |
| `submittingContributorIndex` (required) | `0` |
| `sponsorName` (required; the server replaces it with the authenticated account name) | Toru Tanaka |
| `license` (required) | `"CC BY 4.0"` (`https://creativecommons.org/licenses/by/4.0/`) |
| `authorshipMode` (required) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select "no-human-author-claimed" (recommended), "mixed" or "human" truthfully; the text of main.tex was drafted by Claude Opus 5.5]` |
| `humanUnderstanding` (required) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select "all", "some" (then fill provenance) or "none" truthfully; see the notes below]` |
| `provenance` | Required only if `humanUnderstanding` is `"some"`: `[HUMAN SUBMITTER REQUIRED IF "some": state which parts the human submitter checked directly]` |
| `aiSystems` (array of objects, at most 10; the schema does not fix their properties) | `gpt-6.2-astra` (Codex CLI, reasoning effort `xhigh`); Claude Opus 5.5 (three separate sessions); `gpt-6.1-terra` (Codex CLI, reasoning effort `medium`); `Gemini 4 Neon`. Roles are in "AI disclosure and provenance notes" below. `[HUMAN SUBMITTER: enter one object per tool in the form and confirm the list before upload]` |
| `correctnessConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `communityInterestConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `citationsConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `rightsConfirmed` (required; may be `false` for a private draft, must be `true` for final submission) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `formalizations`, `palomarUrl`, `prove2Url` | none (the proof is not formalized) |
| `arxivId` | `null` (no arXiv version) |
| `comments` (optional, at most 2000 characters) | `Computer-assisted proof with an exact integer certificate; the certificate and two independently written verification programs are in anc/.` |

Standalone verification repository: `https://github.com/tomato414941/truth-mines` (public), directory `experiments/square-lattice-contact-process`, commit `d6d34e98e90b946246a60350c1f7a5eb9ced5a89` (`https://github.com/tomato414941/truth-mines/tree/d6d34e98e90b946246a60350c1f7a5eb9ced5a89/experiments/square-lattice-contact-process`).
On 2026-12-03 the GitHub API reported the repository as public and this commit as an ancestor of `main` (`main` was 1 commit ahead and 0 behind).
The directory has not changed between that commit and the commit on which this sheet was written.

### MSC2020 codes

Each code below was looked up on 2026-12-03 in Hexagon's catalogue (`GET https://hexagonmath.org/api/v1/msc?q=CODE&scope=assignable`, catalogue MSC2020 with 6006 assignable classes), in the zbMATH Open classification API (`https://api.zbmath.org/v1/classification/CODE`) and in the MSC2020 table `https://msc2020.org/MSC_2020.csv`.
All five are assignable.

- `60K35`: Interacting random processes; statistical mechanics type models; percolation theory (primary)
- `82C22`: Interacting particle systems in time-dependent statistical mechanics (the contact process as an interacting particle system)
- `60J27`: Continuous-time Markov processes on discrete state spaces (the graphical construction and the generator identities)
- `90C05`: Linear programming (the certificate is an integer dual certificate of a linear system)
- `65G20`: Algorithms with automatic result verification (the exact integer replay)

None of the five entries carries a pairing note of the form "Should also be assigned at least one other classification number in Section ...".
The entries of `60K35` and `82C22` carry only the cross-references "[See also 82B43, 82C43]" and "[See also 60K35]"; the second is met by the list itself.

### Notes for choosing `humanUnderstanding`

The proof has two parts of different kinds:

1. **Analytic part (Sections 2 to 4 of `main.tex`).** The graphical construction (Definition 2.1), finite ancestry (Lemma 2.2), monotonicity in the initial set and in $\lambda$ (Lemma 2.3), the upper invariant measure and its density (Proposition 2.4), the generator on local functions (Lemma 3.1), symmetrization (Lemma 3.2), the hit functional and its box bounds (Definition 3.4, Lemma 3.5), the stationary identities (Lemma 3.6), the cylinder inequalities (Lemma 3.7), the certificate criterion (Definition 4.1, Proposition 4.2), exact integer evaluation (Lemma 4.3), regularity of the margin (Lemma 4.4) and the proof of Theorem 1.1. These are pen-and-paper proofs that use only elementary properties of Poisson processes. No published bound on $\lambda_c$ is used.
2. **Computation (Proposition 5.1).** Either `verify.py` (88 lines) or `independent/verify.py` (177 lines, written separately and sharing no code). Checking this part means reading one of these programs against Sections 4 and 5.3 of `main.tex`.

Sections 6 (how the certificate was found) and 7 (prior work) are not part of the proof.
Selecting `"all"` means the submitter has followed parts 1 and 2.
If the submitter has followed only some of them, select `"some"` and name those parts in `provenance`.

## Abstract (plain text and MathJax ready)

For the nearest-neighbour contact process on the square lattice $\mathbb{Z}^2$, with recovery rate $1$ and infection rate $\lambda$ across each oriented edge, we prove that the critical rate satisfies $\lambda_c(\mathbb{Z}^2) > 48625017/125000000 = 0.389000136$. In the convention in which an occupied site infects a uniformly chosen neighbour at total rate $\beta$, this reads $\beta_c = 4\lambda_c > 1.556000544$. The best rigorous lower bound that we found in the literature is $\lambda_c \ge 0.362$, obtained by Cho (2025) with a linear program for invariant measures; the Monte Carlo estimate quoted there is $0.41220(3)$. Our proof is an explicit dual certificate for the same principle of stationarity and positivity. If the process survived at rate $\lambda$, the upper invariant measure would be a stationary law with density $\rho > 0$ that is invariant under the symmetries of the lattice. For a finite set $A$ of sites, let $H(A)$ be $\rho^{-1}$ times the probability that this law has an occupied site in $A$. Stationarity, applied to the indicator that $A$ contains an occupied site, gives a linear identity between $H(A)$ and the values of $H$ on $A$ with one site removed or one neighbour added. Inclusion--exclusion writes the probability of a cylinder event, normalized by $\rho$, as a signed sum of values of $H$, and this sum is nonnegative. A certificate with $1{,}243$ integer multipliers for the stationary identities and $9{,}433$ nonnegative integer multipliers for cylinder probabilities, on sets of at most $11$ sites, combines these relations into a linear form. Its minimum over the elementary bounds $1 \le H(A) \le |A|$ is positive at $\lambda = 389/1000$ and at $\lambda = 48625017/125000000$. The minimum depends continuously on $\lambda$, which makes the inequality strict. Two independently written Python programs expand the certificate in exact integer arithmetic, in about one second each.

## AI disclosure and provenance notes

Use the following text for Hexagon's AI disclosure fields (`authorshipMode`, `humanUnderstanding`, `provenance` if `humanUnderstanding` is `"some"`, and `aiSystems`).
It agrees with Section 8.4 of `main.tex`.

### Nature of work

Original mathematical research: a stationary-measure argument for the contact process on $\mathbb{Z}^2$, in which the hitting probabilities of a hypothetical nontrivial stationary law, normalized by its density, must satisfy exact linear identities from the generator and nonnegativity of cylinder probabilities; an explicit integer certificate with 1,243 identities and 9,433 cylinder inequalities shows that no such law exists at $\lambda = 48625017/125000000$, and continuity of the margin gives the strict bound.

### Role of AI in mathematical discovery and computation

- **`gpt-6.2-astra`** (coding and reasoning agent in the Codex CLI, reasoning effort `xhigh`) developed the method, ran the linear-programming search and rounded its multipliers to the integer certificate `certificate.json`, wrote the primary verifier `verify.py`, and assembled the experiment record (`README.md`, `verification.md`, and `prior-work.md`, the output of a prior-art search tool). The directory was committed as `b6355bef4219678a222efbf9cefcc215bd23e292` and merged as `d6d34e98e90b946246a60350c1f7a5eb9ced5a89`. The search program is not part of the archived record.
- **Claude Opus 5.5** (separate session) wrote the clean-room verifier `independent/verify.py` and its tests `independent/test_verify.py` from the mathematical specification, before seeing the primary implementation, and re-ran it on the full certificate (`verification.md`).
- **Claude Opus 5.5** (another separate session) audited `README.md`, `verify.py`, `prior-work.md` and the certificate, without access to the discovery code, and accepted the argument (`verification.md`).
- **Claude Opus 5.5** (this session) drafted `main.tex`, `references.bib` and this sheet; re-ran both verifiers, the negative controls and the test suite from the pinned commit in the ZIP layout; recomputed every number of Tables 2 and 3 of `main.tex` and the zero $\lambda_+$ of the margin from `certificate.json`; and checked the bibliography against Crossref, arXiv, OpenAlex and Semantic Scholar and the cited statements against the texts of Cho (2025), Grimmett (2010) and Konno (1997).
- **`gpt-6.1-terra`** (Codex CLI, read-only, reasoning effort `medium`) audited `main.tex`, `references.bib` and this sheet against `experiments/square-lattice-contact-process/`. It re-ran both verifiers under `-B -O` at all five rates of Table 2 and `--method transform`, confirmed entry/base counts, file sizes and SHA-256 digests, oriented-edge multiplicity, cylinder signs and Grimmett/Liggett's $0.971$ upper bound (without independently re-running the 5 temporary-directory unit tests, ZIP assembly, full 10-item primary bibliography check, or live Hexagon OpenAPI JSON fetch). Its two minor textual findings (clarifying that an empty site set $A$ inside a generator entry is rejected while an empty top-level certificate yields margin $0$, and naming $\lambda_*$ and $0.3890001361$ as the two rates differing by $10^{-10}$) were applied before final compilation (the final revision was not sent back for a second pass).
- **`Gemini 4 Neon`** (orchestrator) coordinated review, independent re-runs of both verifiers and all 10 tests, merge, cross-vendor audit integration and ZIP packaging.

### Role of human contributor

The human contributor directed the research program, approved the publication scope, and takes responsibility for the submission.
The human submitter selects the accurate `authorshipMode` and `humanUnderstanding` (supplying `provenance` if `"some"`) and attests the four required confirmations before deposit.
No independent human peer review has been performed yet.

### Verification and correctness assurance

- **Re-run for this manuscript** on 2026-12-03 from `git archive` of the pinned commit, in the ZIP layout with `python3 -B -O` (Python 3.12.3, standard library only), on a processing machine separate from the one where the files were written. The four SHA-256 digests were checked first. Results:
  - `python3 -B -O anc/verify.py anc/certificate.json` printed `rate=389/1000 generators=1243 cylinders=9433 integer_lower_bound=6375885668000`, exit status 0, about 1.0 s.
  - `python3 -B -O anc/verify.py anc/certificate.json --rate 48625017/125000000` printed `rate=48625017/125000000 generators=1243 cylinders=9433 integer_lower_bound=464289507850000`, exit status 0.
  - `python3 -B -O anc/independent/verify.py anc/certificate.json` printed `cylinder entries: 9433 on 8693 translated bases (0 by subset transform, 8693 by direct expansion)`, `classes with nonzero coefficient: 1328 (singleton constant: 6383738942000; size >= 2: 662 positive, 665 negative)`, `exact minimum of D * bracket (D = 1000): 6375885668000` and `verdict: CERTIFIED`, exit status 0; with `--rate 48625017/125000000` it printed `classes with nonzero coefficient: 7153`, `exact minimum of D * bracket (D = 125000000): 464289507850000` and `verdict: CERTIFIED`, exit status 0.
  - Negative controls: at `--rate 3890001361/10000000000` both verifiers printed `-9767989775950000` and at `--rate 3` both printed `-122485011150209317`; all four runs exited with status 1.
  - At `--rate 2606920555823903/6701592914850000` ($\lambda_+$ of Remark 4.5) both verifiers printed `0` and exited with status 1; at `--rate 2606920555823902/6701592914850000` both printed `23455575201975000` and exited with status 0.
  - `--method transform` (`8693 by subset transform`) and `--method direct` gave the same integer `6375885668000`.
  - `(cd anc/independent && python3 -B -O -m unittest -v test_verify)` reported `Ran 10 tests` and `OK`.
  - No `__pycache__` directory or `.pyc` file was written.
- **Statistics.** Every number of Tables 2 and 3 of `main.tex` was produced by a script that reads `certificate.json` directly (entry counts and sizes, weight signs, divisibility and bit lengths, translated bases and classes, patch membership of the generator sets, and the classes with nonzero coefficient). The exact zero $\lambda_+ = 2606920555823903/6701592914850000$ of the margin was computed from the coefficients produced by `independent/verify.py` at two rates, and then confirmed by both verifiers as above.
- **Trust boundary.** All decisions use Python integers; no floating-point number enters a check. The search that found the certificate needs no trust and is not archived.
- **Bibliography.** Every DOI was checked against Crossref (title, authors, journal, volume, issue, pages or article number, year, publisher). Details:
  - Cho (2025): arXiv:2505.13609v3 and the SciPost DOI resolve to the same OpenAlex work `W4415018837`. In the v3 source, Eq. (1.25) is $\lambda_{c,2} \ge 0.362$ (Section 1.3), stated with the Monte Carlo estimate $0.41220(3)$ cited to Moreira and Dickman, Phys. Rev. E 54, R3090 (1996); Section 2.4 is "LP hierarchy for the contact process on $\mathbb{Z}^2$", where level $L = 1$ gives $1/4$ and $L = 2$ gives $0.362$. The transition rate is per oriented edge, as in `main.tex`. The equation number was confirmed in the arXiv HTML rendering.
  - Grimmett (2010): read in the author's revised PDF of 23 May 2012 (`https://www.statslab.cam.ac.uk/~grg1000/books/USpgs-rev2.pdf`; its server omits an intermediate TLS certificate, which was supplied from the issuer's published certificate so that the download was still verified). Section 6.4 "The critical value", Theorem 6.7: $(2d)^{-1} \le \lambda_c(d) < \infty$, followed by "The lower bound is easily improved to $\lambda_c(d) \ge (2d-1)^{-1}$. The upper bound may be refined to $\lambda_c(d) \le d^{-1}\lambda_c(1) < \infty$".
  - Konno (1997): read in the Kobe University repository PDF (JaLC DOI `10.24546/81001053`, handle `20.500.14094/81001053`). Theorem 4.1.1 and the following remark give $\lambda_c^{(2)} = 1/(2d-1) \le \lambda_c$; Section 4.1 defines $\sigma_\lambda(A)$ as the hitting probability of the upper invariant measure; the preface says that Chapters 1 and 2 mainly study one dimension.
  - Liggett (1995): the bound $\lambda_c \le 1.942$ for the one-dimensional process was read in the abstract registered with Crossref.
  - Moreira and Dickman (1996): metadata checked with Crossref; the paper itself was not read, and `main.tex` says so.
  - Cho, Nancarrow, Tadić and Xin (2026) and Cho, Önder, Khalaf and Scheer (arXiv:2609.20927): titles, authors and abstracts read on the arXiv abstract pages.
  - Citing works of Cho (2025) on 2026-12-03: OpenAlex listed 6 (its work record reported a citation count of 7) and Semantic Scholar listed 6; their union has 7 distinct works, of which only the two above concern contact processes. A Hexagon search for `contact process` returned 0 works.
- **Formalization status.** Computer-assisted proof with an exact integer certificate. Not formalized in Lean or another interactive proof assistant.

## Source archive for Hexagon upload (ZIP only)

The `UploadRequest` schema of Hexagon OpenAPI `1.13.0-beta` says: source archives are ZIP-only; scripts and data files needed to check the results may be included in a folder named `anc/`; accepted extensions there are `.json`, `.jsonl`, `.csv`, `.tsv`, `.yaml`, `.yml`, `.log` (data) and `.py`, `.sage`, `.gp`, `.m2`, `.magma`, `.gap` (scripts); main source files and textual source assets, including ancillary files, are limited to 4 MiB each.
The `/expand` route rejects nested archives.

The archive therefore holds exactly 6 files:

1. `main.tex`
2. `references.bib`
3. `anc/certificate.json` (705,293 bytes = 688.8 KiB, uncompressed, below the 4 MiB limit)
4. `anc/verify.py`
5. `anc/independent/verify.py`
6. `anc/independent/test_verify.py`

The `anc/` files keep the layout of the repository, so that `test_verify.py` imports the clean-room `verify.py` next to it.
The archive contains no `.gz` file, no `.pyc` file, no `__pycache__` directory and no `.md` file.
Both LaTeX source files are pure ASCII and use only standard TeX Live packages, with no image files.

Save the following commands as a script and run it with `bash` from the root of a checkout that contains `papers/square-lattice-contact-process/` and the pinned commit.
It extracts the pinned commit into a temporary directory made by `mktemp -d`, checks the four SHA-256 digests, runs both verifiers and the tests inside the ZIP layout with `python3 -B -O`, checks that the layout holds exactly the expected files, and packs `square-lattice-contact-process.zip` in the current directory:

```bash
set -euo pipefail
commit=d6d34e98e90b946246a60350c1f7a5eb9ced5a89
exp=experiments/square-lattice-contact-process
paper=papers/square-lattice-contact-process
zip="$PWD/square-lattice-contact-process.zip"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/pinned" "$work/zip/anc"
git archive "$commit" "$exp" | tar -x -C "$work/pinned"
cp "$paper/main.tex" "$paper/references.bib" "$work/zip/"
(cd "$work/pinned/$exp" && cp --parents certificate.json verify.py \
  independent/verify.py independent/test_verify.py "$work/zip/anc/")
(cd "$work/zip/anc" && sha256sum --check --strict --quiet) <<'SUMS'
81870ab53667e91a4ca2199254c9a81e08669969ca941f8b4ed2c2222474e7f0  certificate.json
82a0ec5dd464a6fd2c8a2e4cadfecf23b7eb490350b1bbef0e4a6d73112f515e  verify.py
d7d26ff303f588760e393e6dff3144c8e605d3a47aa009643dbb4a8a0b77f603  independent/verify.py
c54de96d4f8cf53f63de44af8c9225a381d05550a853b90217e8870262415763  independent/test_verify.py
SUMS
(cd "$work/zip" \
  && python3 -B -O anc/verify.py anc/certificate.json \
  && python3 -B -O anc/verify.py anc/certificate.json --rate 48625017/125000000 \
  && python3 -B -O anc/independent/verify.py anc/certificate.json \
  && python3 -B -O anc/independent/verify.py anc/certificate.json --rate 48625017/125000000 \
  && (cd anc/independent && python3 -B -O -m unittest test_verify))
test "$(cd "$work/zip" && find . -mindepth 1 | LC_ALL=C sort | tr '\n' ' ')" = "./anc ./anc/certificate.json ./anc/independent ./anc/independent/test_verify.py ./anc/independent/verify.py ./anc/verify.py ./main.tex ./references.bib "
test -z "$(find "$work/zip" -type f -size +4194303c)"
test -z "$(find "$work/zip" -name '__pycache__' -o -name '*.pyc' -o -name '*.gz' -o -name '*.md')"
rm -f "$zip"
(cd "$work/zip" && python3 -B -m zipfile -c "$zip" main.tex references.bib anc)
python3 -B -m zipfile -l "$zip"
```

To replay the certificate from the unpacked ZIP, run the following script from the directory that contains `square-lattice-contact-process.zip`.
It takes a few seconds, needs only Python 3.11 or later, and writes nothing outside its temporary directory:

```bash
set -euo pipefail
zip="$PWD/square-lattice-contact-process.zip"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
python3 -B -m zipfile -e "$zip" "$work/unpacked"
cd "$work/unpacked"
python3 -B -O anc/verify.py anc/certificate.json
python3 -B -O anc/verify.py anc/certificate.json --rate 48625017/125000000
python3 -B -O anc/independent/verify.py anc/certificate.json
python3 -B -O anc/independent/verify.py anc/certificate.json --rate 48625017/125000000
if python3 -B -O anc/verify.py anc/certificate.json --rate 3890001361/10000000000; then exit 1; fi
if python3 -B -O anc/independent/verify.py anc/certificate.json --rate 3890001361/10000000000; then exit 1; fi
python3 -B -O anc/independent/verify.py anc/certificate.json --method transform
(cd anc/independent && python3 -B -O -m unittest -v test_verify)
test -z "$(find . -name '__pycache__' -o -name '*.pyc')"
echo "replay: all checks passed"
```

Ancillary files (`anc/`, 4 files), with their sizes and SHA-256 digests at the pinned commit:

| File | Lines | Bytes | SHA-256 |
| :--- | ---: | ---: | :--- |
| `certificate.json` | 10,683 | 705,293 | `81870ab53667e91a4ca2199254c9a81e08669969ca941f8b4ed2c2222474e7f0` |
| `verify.py` | 88 | 3,275 | `82a0ec5dd464a6fd2c8a2e4cadfecf23b7eb490350b1bbef0e4a6d73112f515e` |
| `independent/verify.py` | 177 | 8,179 | `d7d26ff303f588760e393e6dff3144c8e605d3a47aa009643dbb4a8a0b77f603` |
| `independent/test_verify.py` | 179 | 8,245 | `c54de96d4f8cf53f63de44af8c9225a381d05550a853b90217e8870262415763` |

Repository-only files (not in `anc/`, because Hexagon's extension rules exclude `.md`; archived in the public repository at commit `d6d34e98e90b946246a60350c1f7a5eb9ced5a89`, directory `experiments/square-lattice-contact-process`). None of them is needed for the proof:

| File | Lines | Bytes | SHA-256 | Content |
| :--- | ---: | ---: | :--- | :--- |
| `README.md` | 87 | 10,238 | `1840d07a63a02cd913199b7cc9d945f8eeb1604c7cd71b5fee0a8880709452ad` | proof notes, file format, search description and literature comparison |
| `verification.md` | 21 | 1,947 | `c46c3a5eecebb0af04585806b3757bf7945a01c3c1f25be6c17256dd8fbdc48b` | replay results, digests and audit record |
| `prior-work.md` | 31 | 2,879 | `c24f1fcac2f998d47d01ebb96639230936e9e154e063e73fd5255d1765aa7c17` | output of the prior-art search tool |

## Pre-upload checklist

- [x] Author display name (`Toru Tanaka`) and ORCID iD (`0009-0000-1892-9641`) set in `main.tex` (`\author{...}`) and in this sheet; date `December 2026`.
- [x] Static checks of the LaTeX source: every `\ref` resolves to a label, every `\cite` to a BibTeX entry, and every BibTeX entry (10) is cited; pure ASCII in `main.tex` and `references.bib`.
- [x] Compiled `main.tex` with TeX Live 2023 (`pdflatex main && bibtex main && pdflatex main && pdflatex main`) in a temporary directory that was removed afterwards: 16 pages, US Letter (612 x 792 pt), zero errors, zero LaTeX or package warnings, zero BibTeX warnings, zero undefined citations or references, zero overfull or underfull boxes, all fonts embedded; rendered pages inspected visually, including the title page, Tables 1 to 4, the proofs of Sections 2 to 4, Section 8 and the references.
- [x] Checked every number of Tables 2 and 3 of `main.tex` against `certificate.json` by script.
- [x] Re-ran both verifiers with `python3 -B -O` in the ZIP layout from the pinned commit at the five rates of Table 2, both `--method` options, and the 10 tests; all outputs agree with `main.tex`.
- [x] Checked every BibTeX entry against Crossref and arXiv metadata, and the cited statements of Cho, Grimmett and Konno against their texts.
- [x] Confirmed that the pinned commit `d6d34e98e90b946246a60350c1f7a5eb9ced5a89` is public and contained in `main` of `https://github.com/tomato414941/truth-mines`, and that GitHub serves the 7 files listed above with the sizes and SHA-256 digests given.
- [x] Confirmed zero local file paths, private emails, hostnames, IP addresses or internal workspace identifiers in `main.tex`, `references.bib` and this sheet.
- [x] Checked the Hexagon OpenAPI `1.13.0-beta` rules: `anc/` contains only `.json` and `.py` files, the largest 705,293 bytes, with no `.gz`, `.pyc` or `.md` file and no nested archive.
- [x] Built `square-lattice-contact-process.zip` with the script above from a fresh clone of the public repository, ran the replay script on the unpacked ZIP (all checks passed), and compiled the `main.tex` and `references.bib` taken from the unpacked ZIP cleanly on TeX Live 2023.
- [x] Prior-art search current as of 2026-12-03 (`prior-work.md`, `README.md`, and Section 7.3 of `main.tex`).
- [x] Selected MSC2020 codes `["60K35", "82C22", "60J27", "90C05", "65G20"]`; all assignable, no pairing notes.
- [x] Cross-vendor read-only audit of `main.tex`, `references.bib` and this sheet completed with `gpt-6.1-terra` (Codex CLI, medium reasoning effort); zero blockers, zero majors; both minor wording findings applied, recompiled cleanly on TeX Live 2023, and documented in Section 8.4 of `main.tex` and above.
- [x] Rebuilt `square-lattice-contact-process.zip` after all post-audit edits, verified all 4 SHA-256 digests, ran both verifiers (`verify.py` and `independent/verify.py`), negative controls, `--method transform`, and all 10 unit tests straight from the unpacked ZIP under `python3 -B -O`, compiled the exact ZIP contents cleanly on TeX Live 2023 (`0` errors, `0` warnings, `0` overfull/underfull boxes), and visually inspected rendered PDF pages.
- [ ] Populate the human-submitter-only Hexagon `SubmissionMetadata` fields at upload time (`authorshipMode`, `humanUnderstanding`, `provenance` if `"some"`, confirm `aiSystems`, and personally affirm `correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`).
- [ ] Upload `square-lattice-contact-process.zip` to `https://hexagonmath.org` once the human submitter approves.
