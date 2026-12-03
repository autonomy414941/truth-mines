# Hexagon submission metadata sheet

Use this intake sheet when uploading the source bundle to Hexagon (`https://hexagonmath.org`).
It follows the public Hexagon OpenAPI document, version `1.13.0-beta` (`components.schemas.SubmissionMetadata` and `UploadRequest`), as served at `https://hexagonmath.org/api/v1/openapi.json` on 2026-12-03.
Replace every `[TODO]` and `[HUMAN SUBMITTER ...]` placeholder before submission.
Nothing has been uploaded or submitted.

## `SubmissionMetadata` fields

Fields marked "required" are in the `required` list of the schema: `title`, `abstract`, `subject`, `mscCodes`, `authorshipMode`, `authors`, `submittingContributorIndex`, `sponsorName`, `humanUnderstanding`, `correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `license` and `rightsConfirmed`.
`crossListSubjects`, `aiSystems`, `comments` and `provenance` are optional in the schema; `provenance` becomes required when `humanUnderstanding` is `"some"`.

| Field | Value |
| :--- | :--- |
| `title` (required, at most 240 characters) | A Lower Bound of 7.3500037 for the Growth Constant of Fixed Polycubes (69 characters) |
| `abstract` (required, at most 8000 characters) | The text of the section "Abstract" below (1,608 characters) |
| `subject` (required) | `"math.CO"` (Combinatorics) |
| `crossListSubjects` (optional, at most 8) | `["math-ph"]` (Mathematical Physics: fixed polycubes are the site animals of the simple cubic lattice, a model of equilibrium statistical mechanics; see the notes below for why `math.PR` is not listed) |
| `mscCodes` (required, 1 to 5 five-character MSC2020 codes) | `["05B50", "05A15", "05A16", "82B41", "65G20"]` (see the notes below) |
| `authors` (required, 1 to 20 human contributors in citation order) | Toru Tanaka, ORCID iD `0009-0000-1892-9641` (`https://orcid.org/0009-0000-1892-9641`) |
| `submittingContributorIndex` (required) | `0` |
| `sponsorName` (required, at most 180 characters; the server replaces it with the authenticated account name) | Toru Tanaka |
| `license` (required; one of `"CC BY 4.0"`, `"CC BY-SA 4.0"`, `"CC0 1.0"`) | `"CC BY 4.0"` (`https://creativecommons.org/licenses/by/4.0/`) |
| `authorshipMode` (required; `"no-human-author-claimed"`, `"mixed"` or `"human"`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select truthfully; the text of main.tex was drafted by Claude Opus 5.5, so "no-human-author-claimed" is the accurate default unless the human submitter rewrites it]` |
| `humanUnderstanding` (required; `"all"`, `"some"` or `"none"`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select truthfully; see the notes below]` |
| `provenance` | Required only if `humanUnderstanding` is `"some"`: `[HUMAN SUBMITTER REQUIRED IF "some": state which parts the human submitter checked directly]` |
| `aiSystems` (array of objects, at most 10; the schema does not fix their properties) | `gpt-6.2-astra` (Codex CLI); Claude Opus 5.5 (three separate sessions); `gpt-6.1-terra` (Codex CLI); Gemini 4 Neon. Roles are in "AI disclosure and provenance notes" below. `[HUMAN SUBMITTER: enter one object per tool and confirm the list against the session records before upload; the commits that added the experiment carry no co-author trailers]` |
| `correctnessConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `communityInterestConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `citationsConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `rightsConfirmed` (required; may be `false` for a private draft, must be `true` for final submission) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `formalizations`, `palomarUrl`, `prove2Url` | none (the proof is not formalized) |
| `arxivId` | `null` (no arXiv version) |
| `comments` (optional, at most 2000 characters) | `Computer-assisted proof with an exact integer certificate. anc/ contains the control script; the two C++ verification programs are in the public repository at commit 526725a955ebc2976b11da221fd8e3c92fdb49a2, because anc/ does not accept .cpp files.` |

Standalone verification repository: `https://github.com/tomato414941/truth-mines` (public), directory `experiments/cubic-lattice-animal-growth`, commit `526725a955ebc2976b11da221fd8e3c92fdb49a2` (`https://github.com/tomato414941/truth-mines/tree/526725a955ebc2976b11da221fd8e3c92fdb49a2/experiments/cubic-lattice-animal-growth`).
This commit is the merge of the experiment into `main`.
On 2026-12-03 the GitHub API reported the repository as public and this commit as an ancestor of `main` (`main` was 1 commit ahead and 0 behind).
The directory has not changed between that commit and the commit on which this sheet was written.

### Subject and cross-list

The result is a bound on the growth constant of an enumeration sequence, proved by an injection, a transfer automaton and generating functions, so `math.CO` is the primary subject.
`math-ph` fits because cubic lattice animals are a standard model of equilibrium statistical mechanics (MSC `82B41`).
`math.PR` is not listed: the proof uses no probability, and the paper does not discuss percolation or random animals beyond citing a Monte Carlo estimate as context.

### MSC2020 codes

Each code below was looked up on 2026-12-03 in Hexagon's catalogue (`GET https://hexagonmath.org/api/v1/msc?q=CODE&scope=assignable`), which returned it with `"assignable": true`.

- `05B50`: Polyominoes (primary)
- `05A15`: Exact enumeration problems, generating functions (the transfer-matrix generating function and the return polynomials)
- `05A16`: Asymptotic enumeration (the growth constant)
- `82B41`: Random walks, random surfaces, lattice animals, etc. in equilibrium statistical mechanics (cubic lattice animals)
- `65G20`: Algorithms with automatic result verification (the exact integer certificate and its independent replay)

### Notes for choosing `humanUnderstanding`

The proof has three parts of different kinds:

1. **Analytic part (Sections 2 to 5 of `main.tex`).** Concatenation and the crude upper bound (Lemmas 2.1 and 2.2), existence of the growth constant with a proof of Fekete's lemma (Proposition 2.3), the helical quotient and the spanning-tree lift (Definitions 3.1 and 3.3, Lemmas 3.2 and 3.4, Example 3.5, Corollary 3.6), the scanning automaton as implemented in `verify.cpp` (Definitions 4.1 to 4.3), its invariant (Lemma 4.4), the no-loss lemma (Lemma 4.5), the bijection for return words (Proposition 4.6) and the generating-function inequality (Corollary 4.7), the exact machine arithmetic and the lower-bound property of the rounded iteration (Lemmas 5.1 and 5.2), the degree bound (Lemma 5.3) and the certificate criterion (Theorem 5.4). These are pen-and-paper proofs; no published bound on $\lambda_3$ is used.
2. **Computation (Proposition 5.6).** Either `verify.cpp` (224 lines) or the clean-room pair `independent/column.cpp` (602 lines) and `independent/independent.cpp` (1,139 lines), which share no code with it. Checking this part means reading one of these programs against Definitions 4.1 to 4.3 and Section 5.1 to 5.2 of `main.tex`.
3. **Final rounding (Lemma 5.7).** An integer comparison, with a two-line check by hand.

Sections 6 and 7 (verification record and prior work) are not part of the proof.
Selecting `"all"` means the submitter has followed parts 1 to 3.
If the submitter has followed only some of them, select `"some"` and name those parts in `provenance`.

## Abstract (plain text and MathJax ready)

Let $A_n$ be the number of fixed polycubes of size $n$ in three dimensions, that is, the number of translation classes of connected $n$-vertex subsets of the simple cubic lattice $\mathbb{Z}^3$, and let $\lambda_3 = \lim_{n\to\infty} A_n^{1/n}$ be their growth constant. We prove $\lambda_3 \ge \frac{147}{20}\left(\frac{10156110526823}{10156069141730}\right)^{1/8} > 7.3500037$. The best explicit lower bound that we found in the literature is $6.8942$, by Barequet and Feldman (2026), and the best rigorous upper bound that we found is $9.3835$, by Barequet and Shalah (2022); the new bound shortens the rigorous interval by $18.31\%$. The proof maps $\mathbb{Z}^3$ onto $\mathbb{Z}$ by $\pi(x,y,z) = 17x + 21y + 22z$. A spanning-tree lift shows that the connected sets with minimum $0$ in the quotient graph on $\mathbb{Z}$, whose edges have lengths $17$, $21$ and $22$, inject into the translation classes of polycubes. A transfer automaton reads these sets from left to right, keeping the last $22$ integers with at most $8$ occupied sites and at most $4$ connectivity classes; it has $210{,}922{,}790$ states. We iterate its transfer matrix at $z = 20/147$ from the start state in integer arithmetic that rounds down. After $496$ steps every coordinate is positive, and $16$ further steps multiply every coordinate by at least $10156110526823/10156069141730$. Since $16$ consecutive steps occupy at most $8$ sites, this growth certificate gives the bound. A clean-room verifier, written without access to the primary program, reproduces the state count, the certified block and the exact minimum ratio.

## AI disclosure and provenance notes

Use the following text for Hexagon's AI disclosure fields (`authorshipMode`, `humanUnderstanding`, `provenance` if `humanUnderstanding` is `"some"`, and `aiSystems`).
It agrees with Section 8.3 of `main.tex`.

### Nature of work

Original mathematical research: a lower bound for the growth constant of three-dimensional fixed polycubes, obtained from an injection of the connected sets of the helical quotient graph $G(17, 21, 22)$ on $\mathbb{Z}$ into polycube classes, a moving-window transfer automaton with $210{,}922{,}790$ states (window $22$, at most $8$ sites and $4$ components), and an exact integer growth certificate for its transfer matrix at $z = 20/147$, converted into $\lambda_3 \ge (147/20)\,c^{1/8} > 7.3500037$ by a degree bound.

### Role of AI in mathematical discovery and computation

- **`gpt-6.2-astra`** (coding and reasoning agent in the Codex CLI) found the construction and the proof, wrote the primary verifier `verify.cpp`, the control script `controls.py` and the experiment notes `README.md`, produced the replay record `replay.txt`, and ran the prior-art search recorded in `prior-work.md`. The directory was committed as `7601e0a83c85e32ef31429f37fd6ae4937d2d126` and merged as `526725a955ebc2976b11da221fd8e3c92fdb49a2`.
- **Claude Opus 5.5** (separate session) wrote the clean-room verifiers `independent/independent.cpp` and `independent/column.cpp` from the mathematical specification of the transitions, without access to `verify.cpp`, and ran them on the full instances, including the eight-site certificate.
- **Claude Opus 5.5** (another separate session) audited the proof write-up in the experiment record.
- **Claude Opus 5.5** (this session) drafted `main.tex`, `references.bib` and this sheet; re-ran the small checks from the pinned commit (below); recomputed in Python with exact integers every comparison in the paper; checked the bibliography against Crossref, DataCite, OpenAlex, arXiv abstract pages, YorkSpace, the EuroCG 2026 booklet and the OEIS, through a subagent; and checked the live Hexagon schema and the MSC codes.
- **`gpt-6.1-terra`** (Codex CLI, read-only, reasoning effort medium) audited `main.tex`, `references.bib`, this sheet and `anc/controls.py` against `experiments/cubic-lattice-animal-growth/`. It checked the analytic proof (concatenation, Fekete, lifting, winding-cycle example with 10 induced edges and displacement $(1,-5,4)$, automaton transition correspondence and 64-bit overflow guard against `verify.cpp`, return-path bound $x \le U T^{496} e_{\mathsf{s}}$, degree bound $h = 8$), independently re-verified all rational/decimal comparisons in Python (taking the recorded minimum ratios as inputs), verified all seven file SHA-256 digests, byte sizes, ASCII cleanliness and BibTeX citation consistency, and checked Melzer's thesis and Hsu--Nadler--Grassberger online (without re-running the C++ binaries, controls, LaTeX build, full line-by-line audit of the independent C++ files, or live Hexagon OpenAPI fetch). Its findings (filling author/audit placeholders, qualifying $\pi$ surjectivity with $\gcd(a,b,w) = 1$ in the introduction, writing $\approx 18.31\%$ instead of $= 18.31\%$, and displaying $6.80269\ldots$ alongside Melzer's printed $6.802$ in Table 1) were applied before final compilation and ZIP assembly (the revised files were not sent back for a second pass).
- **Gemini 4 Neon** (orchestrator) coordinated review, independent verification of the small controls (`controls.py` and `column --controls`), merge, cross-vendor audit integration, TeX Live compilation, visual inspection and ZIP packaging.

### Role of human contributor

The human contributor directed the research program, approved the publication scope, and takes responsibility for the submission.
The human submitter selects the accurate `authorshipMode` and `humanUnderstanding` (supplying `provenance` if `"some"`), fills in the author and licence fields, and attests the four required confirmations before deposit.
No independent human peer review has been performed yet.

### Verification and correctness assurance

- **Re-run for this manuscript** on 2026-12-03 from `git archive` of the pinned commit, on a Linux machine with GCC 13.3.0 and Python 3.12.3. The seven SHA-256 digests of Table 2 of `main.tex` were checked first. Results:
  - `python3 -B controls.py ./verify` printed `20 exact return polynomials; 1126 lifted translation classes; winding, single-representative, short-run, rate, and exact rounding controls passed` (about 2 s).
  - `./column --controls` printed 105 `PASS` lines, no `FAIL` line, and `ALL FORWARD AND COLUMN CONTROLS PASSED` (about 2 s).
  - `./verify 17 21 22 6 3 705 100 352` printed `states 4292166`, `certified scans 336 352 support 4292166 minimum integer gain 244` and `minimum ratio 356572/356119`, exit status 0 (about 20 s).
  - `./column 17 21 22 6 3 705 100 352` printed `RESULT accepted=1 ... states=4292166 edges=5707195 steps=352 snapshot=336 compare=352 support=4292166 margin=244 ratio=356572/356119 clamped=0 scale_bits=38`, exit status 0.
- **Not re-run for this manuscript:** the seven-site runs (41,493,568 states) and the eight-site runs (210,922,790 states, about 30 GiB of memory). Their outputs in Tables 3 and 4 of `main.tex` are those of `replay.txt` at the pinned commit, where both programs agree on the state count, block, support, least gain and least ratio.
- **Exact arithmetic checked in Python** (integers and `fractions.Fraction`): the eighth-power comparison of Lemma 5.7 on both sides of the last decimal; its hand check $10156110526823 \cdot 73499704 - 10156069141730 \cdot 73500000 = 35{,}595{,}619{,}560{,}392 > 0$; the bounds of Table 4 ($h = 6, 7, 8$ give $> 7.0514$, $> 7.3101$, $> 7.3500037$; the uniform exponent $1/8$ gives $> 7.0511$ and $> 7.3101$); the weaker exponent $1/16$ of Remark 5.8 ($> 7.3500018$, not $> 7.3500019$); the overflow guard $20 \cdot 2^{59} < 2^{64}$, $\lfloor (2^{64}-1)/2^{59} \rfloor = 31$; the increments, displacement $(1,-5,4)$ and the ten induced edges of Example 3.5; $A_{24}^{1/23} = 6.88685\ldots$ and $A_{22}^{1/21} = 6.80269134\ldots$; and the comparison numbers $7.3500037 - 6.8942 = 0.4558037$, $9.3835 - 6.8942 = 2.4893$, $9.3835 - 7.3500037 = 2.0334963$, $0.4558037 / 2.4893 = 18.3105\%$.
- **Trust boundary.** Every decision of both programs uses integer arithmetic (64-bit with an explicit guard in `verify.cpp`, 128-bit intermediates in `column.cpp`, 128-bit cross-multiplication for the least ratio). The floating-point explicit bound printed by the clean-room program is not used.
- **Bibliography.** Metadata was checked against Crossref (all DOIs except the DataCite DOIs of Asinowski et al. and of the Integers article), DataCite, arXiv abstract pages, YorkSpace and the publishers' pages. Details:
  - Barequet and Feldman (EuroCG 2026): contribution 4, pp. 4:1--4:7 = booklet pp. 35--41; Table 2 on booklet p. 40 lists $\lambda_3$: $6.6621 \to 6.8942$; $A_{24} = 18{,}813{,}985{,}802{,}083{,}290{,}357$ on p. 39. The paper also mentions an extrapolated estimate $\approx 8.31$ obtained with a chatbot, which `main.tex` does not cite.
  - Barequet, Ben-Shachar and Osegueda (2021): the abstract is not public and there is no arXiv version; the value $6.6621$ is cited as listed in Table 2 of Barequet and Feldman. The 2022 Technion seminar abstract (Mamistvalov) quotes the earlier bound as $6.6521$; `main.tex` says so.
  - Melzer (2026): YorkSpace record `hdl:10315/44210`, deposited 2026-11-06 (title page July 2026). Section 3.2.2 prints the formula $A(22)^{1/21}$ and the value $6.802$; the digits $6.80269134\ldots$ were computed from $A_{22} = 306{,}405{,}169{,}166{,}373{,}418$ (OEIS A001931).
  - Barequet and Shalah (2022): the abstract states $\lambda_3 \le 9.3835$; the arXiv version quotes $\lambda_3 \approx 8.34$, citing Guttmann (ed.), *Polygons, Polyominoes and Polycubes* (2009), which was not checked.
  - Hsu, Nadler and Grassberger (2005), Table I: $\ln\lambda_3 = 2.1218588(25)$ for site animals in $d = 3$, i.e. $\lambda_3 \approx 8.34664$. Luther and Mertens (2011), Table 6: $\ln\lambda_3 = 2.12169$ from enumeration, i.e. $\lambda_3 \approx 8.3452$. Gaunt and Peard (2000) give $1/d$-expansions without a value for $d = 3$ in the abstract and are not cited.
  - The DOI `10.1007/s00453-022-01008-9` is Barequet and Ben-Shachar, "Algorithms for counting minimum-perimeter lattice animals", Algorithmica 85(1):75--99 (2023).
  - `10.5281/zenodo.8275374` is the Zenodo concept DOI of the Integers article of Barequet, Moffie, Ribó and Rote (2006).
- **Formalization status.** Computer-assisted proof with an exact integer certificate. Not formalized in Lean or another interactive proof assistant.

## Source archive for Hexagon upload (ZIP only)

The `UploadRequest` schema of Hexagon OpenAPI `1.13.0-beta` says: source archives are ZIP-only; scripts and data files needed to check the results may be included in a folder named `anc/`; accepted extensions there are `.json`, `.jsonl`, `.csv`, `.tsv`, `.yaml`, `.yml`, `.log` (data) and `.py`, `.sage`, `.gp`, `.m2`, `.magma`, `.gap` (scripts); main source files and textual source assets, including ancillary files, are limited to 4 MiB each.

The archive therefore holds exactly 3 files:

1. `main.tex`
2. `references.bib`
3. `anc/controls.py` (6,614 bytes)

The C++ sources `verify.cpp`, `independent/column.cpp` and `independent/independent.cpp`, the notes `README.md` and `prior-work.md`, and the replay record `replay.txt` are not in `anc/`, because `.cpp`, `.md` and `.txt` are not accepted there.
They are linked at the pinned commit `526725a955ebc2976b11da221fd8e3c92fdb49a2` in Section 8.1 of `main.tex`.
`anc/controls.py` needs the `verify` executable built from `verify.cpp` at that commit.
Both LaTeX source files are pure ASCII and use only standard TeX Live packages, with no image files.

Save the following commands as a script and run it with `bash` from the root of a checkout that contains `papers/cubic-lattice-animal-growth/` and the pinned commit.
It needs `git`, a C++20 compiler and Python 3.10 or later.
It extracts the pinned commit into a temporary directory made by `mktemp -d`, checks the digest of `controls.py` and that it equals `papers/cubic-lattice-animal-growth/anc/controls.py`, builds `verify`, runs the controls inside the ZIP layout, checks that the layout holds exactly the expected files, and packs `cubic-lattice-animal-growth.zip` in the current directory:

```bash
set -euo pipefail
commit=526725a955ebc2976b11da221fd8e3c92fdb49a2
exp=experiments/cubic-lattice-animal-growth
paper=papers/cubic-lattice-animal-growth
zip="$PWD/cubic-lattice-animal-growth.zip"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/pinned" "$work/zip/anc"
git archive "$commit" "$exp" | tar -x -C "$work/pinned"
cp "$paper/main.tex" "$paper/references.bib" "$work/zip/"
cp "$work/pinned/$exp/controls.py" "$work/zip/anc/"
cmp "$work/zip/anc/controls.py" "$paper/anc/controls.py"
(cd "$work/zip/anc" && sha256sum --check --strict --quiet) <<'SUMS'
71896ab523e86efc1a232ad5a72a050ed1423af6cdb1b0391aab26b840cecae6  controls.py
SUMS
c++ -O3 -std=c++20 -fopenmp "$work/pinned/$exp/verify.cpp" -o "$work/verify"
(cd "$work/zip" && python3 -B anc/controls.py "$work/verify")
test "$(cd "$work/zip" && find . -mindepth 1 | LC_ALL=C sort | tr '\n' ' ')" = "./anc ./anc/controls.py ./main.tex ./references.bib "
test -z "$(find "$work/zip" -type f -size +4194303c)"
test -z "$(find "$work/zip" -name '__pycache__' -o -name '*.pyc' -o -name '*.cpp' -o -name '*.md' -o -name '*.txt')"
rm -f "$zip"
(cd "$work/zip" && python3 -B -m zipfile -c "$zip" main.tex references.bib anc)
python3 -B -m zipfile -l "$zip"
```

Ancillary file (`anc/`, 1 file), with its size and SHA-256 digest at the pinned commit:

| File | Lines | Bytes | SHA-256 |
| :--- | ---: | ---: | :--- |
| `controls.py` | 154 | 6,614 | `71896ab523e86efc1a232ad5a72a050ed1423af6cdb1b0391aab26b840cecae6` |

Repository-only files (not in `anc/`, because Hexagon's extension rules exclude `.cpp`, `.md` and `.txt`; archived in the public repository at commit `526725a955ebc2976b11da221fd8e3c92fdb49a2`, directory `experiments/cubic-lattice-animal-growth`):

| File | Lines | Bytes | SHA-256 | Content |
| :--- | ---: | ---: | :--- | :--- |
| `verify.cpp` | 224 | 8,708 | `7c537ce1917e4a2ebf111101e7dec86563dbe8424b91d81d92aa13907ad44ba6` | primary verifier (needed for Proposition 5.6 and for `controls.py`) |
| `independent/column.cpp` | 602 | 29,230 | `a5d9e1b041ee12dbad429b1f553407a25ffedeff7ac7c4010c17be1f94c1af15` | clean-room column verifier |
| `independent/independent.cpp` | 1,139 | 46,677 | `81d4068077a596721953206358164987e9602ecc1e2b6e09afd03f33b43e1bb5` | clean-room automaton and controls, included by `column.cpp` |
| `README.md` | 106 | 15,936 | `f3e7f4e65055b6fb83e31aad8f68402682b567bac3ddae6b661f5da2d09d1626` | proof notes and literature comparison |
| `prior-work.md` | 24 | 1,606 | `bc1a446724fcecd625aa55485f662f099ecac316f6207cb0a16467185da35021` | output of the prior-art search tool |
| `replay.txt` | 46 | 2,231 | `7f22562060b6c5017f3bb907be6e1e2a2a0dea9b76fc717173d753b5f5d7332a` | digests, build commands and selected terminal output |

## Pre-upload checklist

- [x] Author display name (`Toru Tanaka`) and ORCID iD (`0009-0000-1892-9641`) set in `main.tex` (`\author{...}`) and in `authors`; `submittingContributorIndex` (`0`), `sponsorName` (`Toru Tanaka`) and `license` (`"CC BY 4.0"`) set.
- [x] Static checks of the LaTeX source: every `\ref` resolves to a label, every `\cite` to a BibTeX entry, and every BibTeX entry (18) is cited; pure ASCII in `main.tex` and `references.bib`.
- [x] Compiled `main.tex` with TeX Live 2023 (`pdflatex main && bibtex main && pdflatex main && pdflatex main`) in a temporary directory on a processing machine that was removed afterwards: 18 pages, US Letter, zero errors, zero LaTeX or package warnings, zero BibTeX warnings, zero undefined citations or references, zero overfull or underfull boxes, all fonts embedded; rendered pages inspected visually.
- [x] Verified `anc/controls.py` against the pinned commit: SHA-256 `71896ab523e86efc1a232ad5a72a050ed1423af6cdb1b0391aab26b840cecae6`, byte-identical to `experiments/cubic-lattice-animal-growth/controls.py`.
- [x] Re-ran `controls.py`, `column --controls` and both six-site certificates from the pinned commit; all outputs agree with `replay.txt` and Section 6 of `main.tex`.
- [ ] Optional: re-run the seven- and eight-site certificates with both programs on a machine with at least 30 GiB of memory.
- [x] Recomputed every integer comparison and every percentage of `main.tex` in Python.
- [x] Checked the BibTeX entries against Crossref, DataCite, arXiv, YorkSpace, the EuroCG 2026 booklet and the OEIS (details above).
- [x] Confirmed that the pinned commit `526725a955ebc2976b11da221fd8e3c92fdb49a2` is public and contained in `main` of `https://github.com/tomato414941/truth-mines`.
- [x] Confirmed zero local file paths, private emails, hostnames, IP addresses or internal workspace identifiers in `main.tex`, `references.bib`, this sheet and `anc/controls.py`.
- [x] Checked the Hexagon OpenAPI `1.13.0-beta` rules: `anc/` contains only one `.py` file of 6,614 bytes, with no `.cpp`, `.md`, `.txt`, `.pyc` file and no nested archive.
- [x] Checked `subject` `math.CO` and `crossListSubjects` `["math-ph"]` against the schema enum, and the five MSC2020 codes against Hexagon's catalogue (all assignable).
- [x] Prior-art search current as of 2026-12-03 (`prior-work.md`, `README.md`, and Section 7.4 of `main.tex`).
- [x] Cross-vendor read-only audit of `main.tex`, `references.bib`, this sheet and `anc/controls.py` completed with `gpt-6.1-terra` (Codex CLI, medium reasoning effort); zero mathematical blockers; all four editorial findings applied, documented in Section 8.3 of `main.tex` and above, and recompiled cleanly.
- [x] Built `cubic-lattice-animal-growth.zip` after all post-audit edits, verified `anc/controls.py` SHA-256 and zero forbidden extensions/nested archives, compiled the exact ZIP contents cleanly on TeX Live 2023 (`0` errors, `0` warnings, `0` overfull/underfull boxes), and visually inspected rendered PDF pages.
- [ ] Populate the human-submitter-only Hexagon `SubmissionMetadata` fields at upload time (`authorshipMode`, `humanUnderstanding`, `provenance` if `"some"`, confirm `aiSystems`, and personally affirm `correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`).
- [ ] Upload `cubic-lattice-animal-growth.zip` to `https://hexagonmath.org` once the human submitter approves.
