# Hexagon submission metadata sheet

Use this intake sheet when uploading the source bundle to Hexagon (`https://hexagonmath.org`).
It follows the public Hexagon OpenAPI document, version `1.13.0-beta` (`components.schemas.SubmissionMetadata` and `UploadRequest`), as served at `https://hexagonmath.org/api/v1/openapi.json` on 2026-12-03.
Replace every `[HUMAN SUBMITTER ...]` placeholder before submission.
Nothing has been uploaded or submitted.

## `SubmissionMetadata` fields

Fields marked "required" are in the `required` list of the schema: `title`, `abstract`, `subject`, `mscCodes`, `authorshipMode`, `authors`, `submittingContributorIndex`, `sponsorName`, `humanUnderstanding`, `correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `license` and `rightsConfirmed`.
`crossListSubjects`, `tags`, `aiSystems`, `formalizations`, `comments`, `arxivId` and `provenance` are optional in the schema; `provenance` becomes required when `humanUnderstanding` is `"some"`.

| Field | Value |
| :--- | :--- |
| `title` (required, at most 240 characters) | Phase Coexistence in the Square-Lattice Hard-Core Model for All Activities at Least 4.745 (89 characters) |
| `abstract` (required, at most 8000 characters) | The text of the section "Abstract" below (1,680 characters) |
| `subject` (required) | `"math.PR"` (Probability) |
| `crossListSubjects` (optional, at most 8) | `["math-ph", "math.CO"]` (see the notes below) |
| `mscCodes` (required, 1 to 5 five-character MSC2020 codes) | `["82B20", "82B26", "60K35", "82B41", "65G20"]` (see the notes below) |
| `authors` (required, 1 to 20 human contributors in citation order) | Toru Tanaka, ORCID iD `0009-0000-1892-9641` (`https://orcid.org/0009-0000-1892-9641`) |
| `submittingContributorIndex` (required) | `0` |
| `sponsorName` (required, at most 180 characters; the server replaces it with the authenticated account name) | Toru Tanaka |
| `license` (required; one of `"CC BY 4.0"`, `"CC BY-SA 4.0"`, `"CC0 1.0"`) | `"CC BY 4.0"` (`https://creativecommons.org/licenses/by/4.0/`) |
| `authorshipMode` (required; `"no-human-author-claimed"`, `"mixed"` or `"human"`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select truthfully; the text of main.tex was drafted by Claude Opus 5.5, so "no-human-author-claimed" is the accurate default unless the human submitter rewrites it]` |
| `humanUnderstanding` (required; `"all"`, `"some"` or `"none"`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select truthfully; see the notes below]` |
| `provenance` (at most 12000 characters) | Required only if `humanUnderstanding` is `"some"`: `[HUMAN SUBMITTER REQUIRED IF "some": state which parts the human submitter checked directly]` |
| `aiSystems` (array of objects, at most 10; the schema does not fix their properties) | `gpt-6.2-astra` (coding and reasoning agent; the merge commit calls the run "Astra Turn 21"); Claude Opus 5.5 (separate sessions for the independent checkers, the read-only audits and this manuscript); `gpt-6.2-sol` (Codex CLI, read-only cross-vendor audit of this manuscript). Roles are in "AI disclosure and provenance notes" below. `[HUMAN SUBMITTER: enter one object per tool and confirm the list and the model names against the session records before upload; the commits that added the experiment carry no co-author trailers]` |
| `correctnessConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `communityInterestConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `citationsConfirmed` (required, must be `true`) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `rightsConfirmed` (required; may be `false` for a private draft, must be `true` for final submission) | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm]` |
| `tags` (optional, at most 12) | none |
| `formalizations`, `mathlibCommitUrl`, `palomarUrl`, `prove2Url` | none (the proof is not formalized) |
| `arxivId` | `null` (no arXiv version) |
| `comments` (optional, at most 2000 characters) | `Computer-assisted proof with an exact integer certificate. anc/ contains the geometry checker templates.py and the control script controls.py; the C++ verifier verify.cpp, the pattern catalogue corners.txt and the independent checkers are in the public repository at commit 17ca9ff46170b2a0e888dfbf8a4cb742b9cf33ff, because anc/ does not accept .cpp, .txt or .md files. The paper also identifies and repairs a gap in the fixed-window step of Lemma 3.7 of Blanca, Chen, Galvin, Randall and Tetali (2019); their conclusion is unaffected.` (535 characters) |

Standalone verification repository: `https://github.com/tomato414941/truth-mines` (public), directory `experiments/hard-square-phase-coexistence`, commit `17ca9ff46170b2a0e888dfbf8a4cb742b9cf33ff` (`https://github.com/tomato414941/truth-mines/tree/17ca9ff46170b2a0e888dfbf8a4cb742b9cf33ff/experiments/hard-square-phase-coexistence`).
This commit follows the merge `c629250` of the experiment into `main` and changes one line of `README.md` (the minimum decrease of the 4.87 run, now 10,027, with its state count).
On 2026-12-04 the GitHub API reported the repository as public and this commit as an ancestor of `main` (`main` was 1 commit ahead and 0 behind).
The directory has not changed between that commit and the commit on which this sheet was written.

### Subject and cross-list

The theorem is about Gibbs measures of a lattice gas, that is, about random fields, so `math.PR` is the primary subject.
`math-ph` fits because the hard-core lattice gas is a model of equilibrium statistical mechanics.
`math.CO` fits because the counting part of the proof is combinatorial: contours as taxi walks, a discharging argument and a finite automaton.
All three codes are in the schema enum (46 values) and are marked `primaryEligible` by `GET https://hexagonmath.org/api/v1/subjects`.
That endpoint also lists `cond-mat.stat-mech`, but it is not in the schema enum of `subject` or `crossListSubjects`, so it is not used.

### MSC2020 codes

Each code below was looked up on 2026-12-03 in Hexagon's catalogue (`GET https://hexagonmath.org/api/v1/msc?q=CODE&scope=assignable`), which returned it with `"assignable": true`.

- `82B20`: Lattice systems (Ising, dimer, Potts, etc.) and systems on graphs arising in equilibrium statistical mechanics (primary: the hard-core lattice gas on `Z^2`)
- `82B26`: Phase transitions (general) in equilibrium statistical mechanics (phase coexistence)
- `60K35`: Interacting random processes; statistical mechanics type models; percolation theory (Gibbs measures)
- `82B41`: Random walks, random surfaces, lattice animals, etc. in equilibrium statistical mechanics (Peierls contours counted as taxi walks)
- `65G20`: Algorithms with automatic result verification (the exact integer certificate and its independent replays)

### Notes for choosing `humanUnderstanding`

The proof has three parts of different kinds:

1. **Analytic part (Sections 2 to 10 of `main.tex`).** Gibbs measures, limits and positivity (Lemma 2.1) and the deletion lemma (Lemma 2.2); the contour, its simplicity, its interior and its length (Lemmas 3.1 and 3.3, Proposition 3.4), vertex types, leaves and witnesses (Lemma 3.5), gaps and the parity rule (Lemma 3.6) and the vee (Lemma 3.7); the shift and the translated window (Lemmas 4.1 and 4.2) with the fixed-window counterexample (Remark 4.3, Example 4.4); the Peierls inequality with witnesses (Proposition 5.2); the discharging bound (Definition 6.1, Lemmas 6.2 and 6.3, Proposition 6.4); the soundness of the pattern checker, including the a priori size bound that gives the threshold $m \ge 16$ (Algorithm 7.1, Lemma 7.2); the Manhattan-lattice map and the automaton (Lemmas 8.1, 8.2, 8.4, 8.6, Definitions 8.3 and 8.5, Proposition 8.7); exact arithmetic and the block criterion (Lemmas 9.1 and 9.2); pointwise monotonicity and the proof of Theorem 1.1 (Lemma 10.1, Section 10). These are pen-and-paper proofs; from BCGRT only definitions are used.
2. **Computation.** Proposition 7.3 rests on `templates.py` (133 lines, in `anc/`), and Proposition 9.3 on `verify.cpp` (227 lines, at the pinned commit). Checking this part means reading these programs against Algorithm 7.1, Definitions 8.3 and 8.5 and Section 9 of `main.tex`. The clean-room programs `independent/taxi_cert.cpp` and `independent/check_patterns.py` (with `hsgeom.py` and `cdcl.py`) corroborate them by different methods: `taxi_cert.cpp` certifies the same exponential rate $\sigma$ for an automaton that dominates the one of Definition 8.5 (Section 11.4), without computing the prefactor; the constant $2^{21}$ of Proposition 9.3 comes from `verify.cpp` only. The proof does not use these programs.
3. **Final rounding (Lemma 9.4).** Two integer comparisons, checkable by hand.

Sections 11 to 13 (verification record, prior work, reproducibility) are not part of the proof.
The schema describes `humanUnderstanding` as "whether all, some, or none of the contribution has been checked and understood by a human at submission time".
Select `"all"` only if the human submitter has checked and understood the whole contribution, including parts 1 to 3.
If the submitter has checked and understood only some of it, select `"some"` and name those parts in `provenance`; if none, select `"none"`.

## Abstract (plain text and MathJax ready)

We prove that the nearest-neighbour hard-core lattice gas on $\mathbb{Z}^2$ has at least two Gibbs measures for every activity $\lambda \ge 949/200 = 4.745$. The previous best explicit sufficient condition was $\lambda > 5.3506$, due to Blanca, Chen, Galvin, Randall and Tetali (2019), whose unweighted taxi-walk count cannot reach below $4.8771$. We keep their contours and add three ingredients. First, every concave corner of a contour forces an occupied site just outside it; on diamond-shaped volumes these witness sites are free, and a deletion argument multiplies the Peierls weight by $(\lambda/(1+\lambda))^{|F|}$, where $F$ is the set of distinct witnesses, with no independence assumption. A discharging argument bounds $|F|$ from below by a charge that depends only on the gaps between consecutive turns. Second, we exclude 2,582 signed turn patterns of up to 26 letters that cannot occur on a contour enclosing a large square. Third, we bound the weighted number of contours by an exact certificate: a product automaton with 75,206,591 states, iterated with upward rounding in integer arithmetic, contracts over a block of 16 steps. A pointwise monotonicity argument extends the bound from $4.745$ to the whole half-line, without assuming that uniqueness is monotone in $\lambda$. We also point out a gap in the fixed-window step of the earlier Peierls argument, where a shifted occupied site can land next to the observation window, and repair it by translating the window; the earlier conclusion is unaffected. A clean-room spectral verifier, an independent SAT-based check of the pattern catalogue and a separate contour checker reproduce the computational inputs.

## AI disclosure and provenance notes

Use the following text for Hexagon's AI disclosure fields (`authorshipMode`, `humanUnderstanding`, `provenance` if `humanUnderstanding` is `"some"`, and `aiSystems`).
It agrees with Section 13.3 of `main.tex`.

### Nature of work

Original mathematical research: phase coexistence for the nearest-neighbour hard-core model on $\mathbb{Z}^2$ at every activity $\lambda \ge 949/200$, obtained from the contours of Blanca, Chen, Galvin, Randall and Tetali (2019) with three additions (witness weights on diamond volumes with a discharging bound, a catalogue of 2,582 excluded signed turn patterns, and an exact block-contraction certificate for a 75,206,591-state weighted taxi-walk automaton), together with a repair of the fixed-window step of their Lemma 3.7.

### Role of AI in mathematical discovery and computation

- **`gpt-6.2-astra`** (coding and reasoning agent; `[HUMAN SUBMITTER: confirm the model name and harness]`) found the argument, wrote the primary programs `verify.cpp`, `templates.py` and `controls.py`, the catalogue `corners.txt` and the experiment notes `README.md`, and ran the prior-art search recorded in `prior-work.md` and `literature.md`. The directory was committed as `9b3c97e` and merged as `c629250`; `17ca9ff` corrected one number in `README.md`.
- **Claude Opus 5.5** (separate sessions, without access to the primary code) wrote the contour checker `independent/witnesses.py`, the SAT-based pattern checker `independent/hsgeom.py`, `independent/cdcl.py` and `independent/check_patterns.py`, and the spectral verifier `independent/taxi_cert.cpp`, as recorded in `audit.md`. A reversal of the concave/convex convention in `taxi_cert.cpp` was caught during the replay and corrected before the recorded run.
- **Claude Opus 5.5** (separate read-only sessions) audited the translated-window proof, witness sharing, the geometric exclusions, the turn orientation, the matrix criterion and the half-line argument; these audits found the fixed-window gap of Remark 4.3 in an earlier version of the argument (`audit.md`).
- **Claude Opus 5.5** (this session) drafted `main.tex`, `references.bib` and this sheet; re-ran the small checks from the pinned commit (below); recomputed in Python with exact integers and fractions every comparison in the paper; recorded the failure reasons of the pattern checker; checked the bibliography against Crossref, DataCite, OpenAlex, arXiv and, where accessible, publisher and library records, through subagents; and checked the live Hexagon schema, subject list and MSC codes.
- **`gpt-6.2-sol`** (Codex CLI, reasoning effort high, read-only) audited a draft of `main.tex`, `references.bib`, this sheet and the experiment record. It found that the draft's Lemma 7.2 claimed the interior escape test sound for every occurring word, which is false for long words (counterexample: the diamond-shaped contour of $D_{16}$ with $m = 6$); overstated descriptions of Hadas and Peled, Cannon and Perkins, and Ayuso Ventura et al.; a missing comparison between the automaton of `taxi_cert.cpp` and that of Definition 8.5; a missing `--seed 19019` in the box control command; differences in step order between Algorithm 7.1 and `templates.py`; an overstated description of the input validation of `verify.cpp`; run times and memory not present in the repository record; the `humanUnderstanding` wording; and an unsupported claim in "Limits of the method". All findings were applied (Lemma 7.2 now restricts the interior test by size and proves the size bound a priori, which raises the threshold to $m \ge 16$; the proof of Theorem 1.1 uses a much larger $m$). A second, focused pass of the same tool on the revised parts confirmed the corrected Lemma 7.2 and the threshold $m \ge 16$ (it re-measured the box, distance and rectangle bounds on all 2,582 words and re-ran the SAT/RUP replay on 10 words and the 5 controls), found no blocking defect, and asked for more precise wording of the domination argument for `taxi_cert.cpp`, the scope of that check, the notation of Lemma 7.2, the reproduction of Remark 7.4, the descriptions of Hadas and Peled and of Cannon and Perkins, the exit codes of `verify.cpp`, the provenance of run times and memory (the times were removed), and "Limits of the method". These were applied without a third pass.
- The full-size replays (Table 3 of `main.tex` and the independent checks of Section 11.4) were run on a dedicated processing node at the pinned commit; their outputs are recorded in `README.md` and `audit.md`.

### Role of human contributor

The human contributor directed the research program, approved the publication scope, and takes responsibility for the submission.
The human submitter selects the accurate `authorshipMode` and `humanUnderstanding` (supplying `provenance` if `"some"`), confirms `aiSystems`, and attests the four required confirmations before deposit.
No independent human peer review has been performed yet.

### Verification and correctness assurance

- **Full-size replay at the pinned commit** (dedicated processing node; outputs as recorded in `README.md` and `audit.md`):
  - `python3 -B templates.py corners.txt` printed `2582 templates certified, maximum 26 letters`.
  - `./verify 48 90881 100000 77409 50000 176 42 corners.txt` printed `loops 9413204 trie 83016339 states 75206591` and `accepted block 80 96 minimum decrease 31084`.
  - `./verify 48 9109 10000 15565 10000 176 42` (no catalogue, activity 4.87) printed `loops 9413204 trie 83016339 states 109522556` and `accepted block 64 80 minimum decrease 10027`. This run is not used in the proof.
  - `independent/taxi_cert.cpp` with the catalogue at $\lambda = 949/200$: 101,339,529 reachable states, 54,038,034 strongly connected components, two with a cycle (47,301,496 states and 1 state), zero violated integer rows, minimum integer slack 95,053,154,833,000,000,000,000,000. Negative control (return length 16, $\sigma = 3/2$): 15,258 violated rows in a 15,258-state component.
  - `independent/check_patterns.py corners.txt --jobs 4` printed `2582 forbidden patterns, five feasible controls, {'UNSAT': 2582, 'tangent-mismatch': 2582}`.
  - `independent/witnesses.py --n-random 1000 --seed 19019` reported 1,002 configurations, 1,501 contours, 4,426 concave turns, 3,768 witnesses and `GEOMETRY ok`; with `--domain box --n-random 100 --seed 19019` it reported `GEOMETRY FAIL (180)`, the expected negative control.
- **Re-run for this manuscript** on 2026-12-03 from `git archive` of the pinned commit, on a Linux processing machine with GCC 13.3.0 and Python 3.12.3, after checking the SHA-256 digests of Table 2 of `main.tex`:
  - `python3 -B templates.py corners.txt` printed `2582 templates certified, maximum 26 letters` (0.5 s); the copy in `anc/` prints the same line.
  - `python3 -B controls.py ./verify` printed `{'adjacent': 1063, 'concaves': 6623, 'contours': 3656, 'failure of counting each concave in full': 813, 'opposite': 4, 'triple': 57}` and `12 translated-window checks passed; all 12 fixed-window controls failed as expected`, exit status 0 (1.7 s).
  - `python3 -B independent/witnesses.py --domain box --n-random 100 --seed 19019` printed `GEOMETRY FAIL (180)`; all 180 failures are of the kind `FREE` (a witness outside the box).
- **Not re-run for this manuscript:** the two full-size `verify` runs (each needs about 10 GB of memory, as observed in the replay), `taxi_cert.cpp`, `check_patterns.py` and the diamond run of `witnesses.py`.
- **Exact arithmetic checked in Python** (integers and `fractions.Fraction`): $r^2 - t_0 = 228989/11490000000000$ and $1 + \lambda_0 - \sigma^4 = 349057000935039/6250000000000000000$ with their integer forms $90881^2 \cdot 1149 - 949 \cdot 10^{10} = 228989$ and $1149 \cdot 50000^4 - 200 \cdot 77409^4 = 69{,}811{,}400{,}187{,}007{,}800$; the failure of the adjacent five-decimal roundings; the 4.87 margins $5668147/58700000000$ and $8996188639/16000000000000$; the overflow bound (numerator below $2^{114}$); $\mu^4 - 1$ for $\mu = 1.55701$, $1.58746$, $1.58834$ ($4.87713\ldots$, $5.35054\ldots$, $5.36464\ldots$); and the tail bound of Remark 10.2 (60-digit decimal evaluation, below $1/4$ from about $m = 3.27 \times 10^6$).
- **Structural checks for this manuscript:** an instrumented copy of `templates.py` showed that for every catalogue word exactly one placement fails the tangent test and the other fails the escape tests (1,213 exterior, 1,369 interior), with bounding rectangles of $X^*$ of at most 12 sites per side and all derived sites within distance 1 of the box $Y$ (Remark 7.4; the proof uses only the a priori bound of 33 sites of Lemma 7.2(c)); for the independent SAT replay, the windows have at most 16 sites per side (Remark 7.6); a script checked that in Example 4.4 the occupied even sites of $W$ are exactly the four sites of $H$ and that $W \setminus R = H \cup \mathcal{N}(H)$; the isomorphism of Lemma 8.1 was checked on a $25 \times 25$ window.
- **Trust boundary.** Every decision of `verify.cpp` and `templates.py` uses integer arithmetic or finite set operations. `taxi_cert.cpp` uses floating point only to search for a candidate vector; acceptance depends only on integer inequalities.
- **Bibliography.** Metadata of all 24 entries was checked against Crossref, DataCite, OpenAlex, arXiv abstract pages and, where accessible, publisher and library records (some Springer, SIAM and Cambridge pages refused automated access; for those the Crossref record was used). Details:
  - BCGRT (2019) was checked against arXiv:1611.01115v2, whose numbering `main.tex` uses: Definition 1.1, Theorem 1.1, Section 2 (taxi walks, $\mu_{\rm taxi} > 1.55701$, the limit $4.8771$, the bounds $\sqrt{2} \le \mu_{\rm taxi} \le (1+\sqrt{5})/2$, the differential-approximant estimate $[1.57376, 1.57378]$), Section 3.1 (construction), Lemmas 3.3, 3.7 and 3.10. The value $\lambda_c \approx 3.796$ is quoted from its introduction, which cites Baxter, Enting and Tsang (1980) as computational support.
  - Barg, He and Wang (arXiv:2610.11042, 2026-10-08) write that on $\mathbb{Z}^2$ multiple Gibbs measures exist "starting with u >= 5.3506", citing BCGRT; `main.tex` says only that they quote 5.3506 from BCGRT.
  - The DOI first proposed for Goldberg and Novikov (2003) belonged to a different paper of the same proceedings; the entry uses `10.1109/DATE.2003.1253718` (pp. 886--891).
  - Daugherty, Ryan and Ward is the Zenodo version DOI `10.5281/zenodo.23164583` (version 1.1, 2026-10-05).
  - A 2026 arXiv preprint by Q. He on crystallization criteria for hard-core lattice systems (arXiv:2602.05294) was considered and is not cited: the comment of its current version announces a correction to its Theorem 2.3.
- **Formalization status.** Computer-assisted proof with an exact integer certificate. Not formalized in Lean or another interactive proof assistant.

## Source archive for Hexagon upload (ZIP only)

The `UploadRequest` schema of Hexagon OpenAPI `1.13.0-beta` says: source archives are ZIP-only; scripts and data files needed to check the results may be included in a folder named `anc/`; accepted extensions there are `.json`, `.jsonl`, `.csv`, `.tsv`, `.yaml`, `.yml`, `.log` (data) and `.py`, `.sage`, `.gp`, `.m2`, `.magma`, `.gap` (scripts); main source files and textual source assets, including ancillary files, are limited to 4 MiB each.

The archive therefore holds exactly 4 files:

1. `main.tex`
2. `references.bib`
3. `anc/templates.py` (4,386 bytes)
4. `anc/controls.py` (7,774 bytes)

The C++ sources `verify.cpp` and `independent/taxi_cert.cpp`, the catalogue `corners.txt`, the notes `README.md`, `audit.md`, `literature.md` and `prior-work.md` are not in `anc/`, because `.cpp`, `.txt` and `.md` are not accepted there.
The Python programs under `independent/` are not in `anc/` either: they are corroborating checks, not inputs of the proof.
All of them are linked at the pinned commit `17ca9ff46170b2a0e888dfbf8a4cb742b9cf33ff` in Sections 11.1 and 13.1 of `main.tex`.
`anc/templates.py` needs `corners.txt`, and `anc/controls.py` needs `anc/templates.py` (it imports `check_word`) and the `verify` executable built from `verify.cpp` at that commit.
Both LaTeX source files are pure ASCII and use only standard TeX Live packages, with no image files (the one figure is drawn with TikZ).

Save the following commands as a script and run it with `bash` from the root of a checkout that contains `papers/hard-square-phase-coexistence/` and the pinned commit.
It needs `git`, a C++17 compiler with `__uint128_t` (GCC or Clang) and Python 3.8 or later.
It extracts the pinned commit into a temporary directory made by `mktemp -d`, checks the digests of the two ancillary files and that they equal the copies in `papers/hard-square-phase-coexistence/anc/`, builds `verify`, runs both scripts inside the ZIP layout, checks that the layout holds exactly the expected files, and packs `hard-square-phase-coexistence.zip` in the current directory.
It does not run the full-size certificate, which needs about 10 GB of memory.

```bash
set -euo pipefail
commit=17ca9ff46170b2a0e888dfbf8a4cb742b9cf33ff
exp=experiments/hard-square-phase-coexistence
paper=papers/hard-square-phase-coexistence
zip="$PWD/hard-square-phase-coexistence.zip"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/pinned" "$work/zip/anc"
git archive "$commit" "$exp" | tar -x -C "$work/pinned"
cp "$paper/main.tex" "$paper/references.bib" "$work/zip/"
cp "$work/pinned/$exp/templates.py" "$work/pinned/$exp/controls.py" "$work/zip/anc/"
cmp "$work/zip/anc/templates.py" "$paper/anc/templates.py"
cmp "$work/zip/anc/controls.py" "$paper/anc/controls.py"
(cd "$work/zip/anc" && sha256sum --check --strict --quiet) <<'SUMS'
bf4bdce032c8f6f30619b1c5329bce15cb51710a66932bc9d93175704aae29a4  templates.py
6d4c71b4de3305189fb547fe054e239ea99e7cd11b754284f0bc5f586b3d04af  controls.py
SUMS
c++ -O3 -std=c++17 "$work/pinned/$exp/verify.cpp" -o "$work/verify"
(cd "$work/zip" && python3 -B anc/templates.py "$work/pinned/$exp/corners.txt")
(cd "$work/zip" && python3 -B anc/controls.py "$work/verify")
test "$(cd "$work/zip" && find . -mindepth 1 | LC_ALL=C sort | tr '\n' ' ')" = "./anc ./anc/controls.py ./anc/templates.py ./main.tex ./references.bib "
test -z "$(find "$work/zip" -type f -size +4194303c)"
test -z "$(find "$work/zip" -name '__pycache__' -o -name '*.pyc' -o -name '*.cpp' -o -name '*.md' -o -name '*.txt')"
rm -f "$zip"
(cd "$work/zip" && python3 -B -m zipfile -c "$zip" main.tex references.bib anc)
python3 -B -m zipfile -l "$zip"
```

Ancillary files (`anc/`, 2 files), with sizes and SHA-256 digests at the pinned commit:

| File | Lines | Bytes | SHA-256 |
| :--- | ---: | ---: | :--- |
| `templates.py` | 133 | 4,386 | `bf4bdce032c8f6f30619b1c5329bce15cb51710a66932bc9d93175704aae29a4` |
| `controls.py` | 188 | 7,774 | `6d4c71b4de3305189fb547fe054e239ea99e7cd11b754284f0bc5f586b3d04af` |

Repository-only files (not in `anc/`; archived in the public repository at commit `17ca9ff46170b2a0e888dfbf8a4cb742b9cf33ff`, directory `experiments/hard-square-phase-coexistence`):

| File | Lines | Bytes | SHA-256 | Content |
| :--- | ---: | ---: | :--- | :--- |
| `verify.cpp` | 227 | 8,733 | `1c1f86313b9b82813e9a72d869fa9bf5ca246d0458cade2284939a55d7dcb0c4` | primary verifier (Proposition 9.3; needed by `controls.py`) |
| `corners.txt` | 2,582 | 65,496 | `ca33dbe60811c3ccad1bd8c9789c7cbf798b4be34ad5540590ba25018c52ae0e` | catalogue of 2,582 signed patterns (Proposition 7.3) |
| `independent/taxi_cert.cpp` | 1,075 | 35,827 | `1b5f9b6a7696960cf35ffa1bacc38741ad8b612bfc56b0534464911d1fbe2831` | clean-room spectral verifier |
| `independent/witnesses.py` | 485 | 16,440 | `ee4bcf952206956b729652acbc4b8169454c9928d58a932f8554369bdfbe9466` | clean-room contour and witness checker |
| `independent/hsgeom.py` | 597 | 23,639 | `0d93522bc0a74822d852efabf55591847d366472f3eb3c99e3cb69e81768eab4` | clean-room SAT model of a placement |
| `independent/cdcl.py` | 352 | 11,135 | `e80ea2e9438b0ae5439b731765789523f93a9ef784d26c5cd8686adee705e59f` | CDCL solver with RUP-checked learned clauses |
| `independent/check_patterns.py` | 55 | 2,105 | `5a8e6bc1e44bb54422b6042ab10084386d9dc8c983717bc07af16dd25eda1860` | strict replay of the catalogue with the SAT model |
| `README.md` | 288 | 17,098 | `1c11cdfa435c7074faa0711a5138a97fd982ccd340980a225de6ffaf3dfc1f89` | proof notes and run record |
| `audit.md` | 110 | 5,668 | `3da6ebe9749895bd1f48668cf35ccf24bd4aeaed1842f18eebbc9413a8153cd7` | independent checks and audits |
| `literature.md` | 55 | 4,117 | `55d9c1d37ae3a748c9639165136d0d17f840543d074aafd30ec15ce6cfa27309` | literature comparison |
| `prior-work.md` | 23 | 1,395 | `98271b1213077ad84a9e641b67898148feca0edc6b675e29284f73929d2d4791` | output of the prior-art search tool |

## Pre-upload checklist

- [x] Author display name (`Toru Tanaka`) and ORCID iD (`0009-0000-1892-9641`) set in `main.tex` (`\author{...}`) and in `authors`; `submittingContributorIndex` (`0`), `sponsorName` (`Toru Tanaka`) and `license` (`"CC BY 4.0"`) set.
- [x] Static checks of the LaTeX source: every `\ref` resolves to a label, every `\cite` to a BibTeX entry, and every BibTeX entry (24) is cited; pure ASCII in `main.tex` and `references.bib`.
- [x] Compiled `main.tex` with TeX Live 2023 (`pdflatex main && bibtex main && pdflatex main && pdflatex main`) in a temporary directory on a processing machine that was removed afterwards: 24 pages, US Letter, zero errors, zero LaTeX or package warnings, zero BibTeX warnings, zero undefined citations or references, zero overfull or underfull boxes, all fonts embedded; rendered pages with the tables and the figure inspected visually.
- [x] Verified `anc/templates.py` and `anc/controls.py` against the pinned commit: byte-identical, with the SHA-256 digests above.
- [x] Re-ran `templates.py`, `controls.py` and the box control of `independent/witnesses.py` from the pinned commit; all outputs agree with `README.md`, `audit.md` and Section 11 of `main.tex`.
- [ ] Optional: re-run the two full-size `verify` runs, `independent/taxi_cert.cpp` and `independent/check_patterns.py` on a machine with at least 12 GiB of memory.
- [x] Recomputed every integer and rational comparison of `main.tex` in Python.
- [x] Cross-vendor read-only audit of `main.tex`, `references.bib`, this sheet and the experiment record by `gpt-6.2-sol` (two passes; every finding applied, see "AI disclosure and provenance notes"); the audited files were unchanged by the audit tool.
- [x] Checked the BibTeX entries against Crossref, DataCite, OpenAlex, arXiv and, where accessible, publisher and library records (details above).
- [x] Confirmed that the pinned commit `17ca9ff46170b2a0e888dfbf8a4cb742b9cf33ff` is contained in `main` of `https://github.com/tomato414941/truth-mines`.
- [x] Confirmed zero local file paths, private emails, hostnames, IP addresses or internal workspace identifiers in `main.tex`, `references.bib`, this sheet and the two `anc/` files.
- [x] Checked the Hexagon OpenAPI `1.13.0-beta` rules: `anc/` contains only two `.py` files (4,386 and 7,774 bytes), with no `.cpp`, `.md`, `.txt`, `.pyc` file and no nested archive.
- [x] Checked `subject` `math.PR` and `crossListSubjects` `["math-ph", "math.CO"]` against the schema enum, and the five MSC2020 codes against Hexagon's catalogue (all assignable).
- [x] Prior-art search current as of 2026-12-03 (`prior-work.md`, `literature.md`, and Section 12 of `main.tex`).
- [ ] Populate the human-submitter-only Hexagon `SubmissionMetadata` fields at upload time (`authorshipMode`, `humanUnderstanding`, `provenance` if `"some"`, confirm `aiSystems`, and personally affirm `correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`).
- [ ] Build `hard-square-phase-coexistence.zip` with the script above and upload it to `https://hexagonmath.org` once the human submitter approves.
