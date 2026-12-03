# Hexagon submission metadata sheet

Use this intake sheet when uploading the source bundle to Hexagon (`https://hexagonmath.org`), aligned with Hexagon OpenAPI `v1.13.0-beta` (`SubmissionMetadata`).
Replace every `[TODO]` placeholder before submission.

## Required `SubmissionMetadata` fields

| Field | Value |
| :--- | :--- |
| `title` | Improved Two-Sided Bounds for the Time Constant of Exponential First-Passage Percolation on the Square Lattice |
| Author | Toru Tanaka |
| Author ORCID iD | `0009-0000-1892-9641` (`https://orcid.org/0009-0000-1892-9641`) |
| `license` | `"CC BY 4.0"` (`https://creativecommons.org/licenses/by/4.0/`) |
| `subject` | `"math.PR"` (Probability) |
| `crossListSubjects` | `["math.CO", "math.NA"]` (Combinatorics; Numerical Analysis) |
| `mscCodes` (1--5 assignable 5-char MSC2020 codes) | `["60K35", "82B43", "60J27", "65G20", "60K37"]` |
| `authorshipMode` | `"no-human-author-claimed"` (or `"mixed"`, per the human submitter's honest assessment of text origin) |
| `humanUnderstanding` | `[TODO: human submitter selects "all", "some" (requires "provenance"), or "none" truthfully at submission time; see the notes below]` |
| `provenance` | Required only if `humanUnderstanding` is `"some"`: `[TODO: state which parts the human submitter checked directly]` |
| `aiSystems` | `["gpt-6.2-astra (Codex CLI)", "Claude Opus 5.5", "gpt-6.1-terra (Codex CLI)", "Gemini 4 Neon"]` *(the commit that added `experiments/exponential-passage-time/` carries no co-author trailer; this list follows the agent session records of the work: `gpt-6.2-astra`, run through the Codex CLI, developed the two comparison arguments, the production verifiers `upper.cpp` and `lower.cpp`, the certificates and the prior-work survey; Claude Opus 5.5 sessions wrote the clean-room verifiers under `independent/` from model specifications, reviewed the manuscript in the experiment record, and drafted this manuscript; a `gpt-6.1-terra` session through the Codex CLI performed a cross-vendor audit of the manuscript, small controls, state counts, SHA-256 digests, and recurrence correspondence (without re-running the full-size production binaries); Gemini 4 Neon orchestrated the agents. The human submitter confirms the complete list before upload)* |
| `correctnessConfirmed` | `[TODO: human submitter personally affirms true]` |
| `communityInterestConfirmed` | `[TODO: human submitter personally affirms true]` |
| `citationsConfirmed` | `[TODO: human submitter personally affirms true]` |
| `rightsConfirmed` | `[TODO: human submitter personally affirms true]` |
| Standalone verification repository | `https://github.com/tomato414941/truth-mines` (public), directory `experiments/exponential-passage-time`, commit `840452bf9773f9e07cdaa2f724bf062c6a263dce`. It holds the C++ verifiers (`upper.cpp`, `lower.cpp`, `independent/window/*`, `independent/colony/src/colony_verifier.cpp`) and their Makefiles, which lie outside Hexagon's `anc/` accepted file extensions. `[TODO, optional: a Zenodo DOI for the verifiers, if one is created later]` |

MSC2020 code breakdown (`mscCodes`, 5 assignable 5-character codes):

- `60K35`: Interacting random processes; statistical mechanics type models; percolation theory (primary; first-passage percolation and Richardson's growth model)
- `82B43`: Percolation (first-passage percolation as a percolation model)
- `60J27`: Continuous-time Markov processes on discrete state spaces (the moving-window chain and the accelerated colony chain)
- `65G20`: Algorithms with automatic result verification (exhaustive upward-rounded integer certificates)
- `60K37`: Processes in random environments (passage times as a random metric on the lattice)

### Notes for choosing `humanUnderstanding`

The proof has three parts of different kinds, and a fourth part checks the third independently. This may help the submitter decide between `"all"`, `"some"` and `"none"`:

1. **Analytic part (Sections 2--5).** The Poisson-clock representation, its regularity and strong Markov property, non-explosion and the equivalence with static passage times (Lemmas 2.1--2.3 and 2.5, Proposition 2.4); the line-hitting lemma from the shape theorem (Lemma 2.7); the monotone coupling and drift criterion for the moving window (Lemma 3.2, Proposition 3.3); the colony construction, generation weights, covering lemma and colony criterion (Lemmas 4.2--4.4, Theorem 4.5). These are pen-and-paper proofs. The shape theorem (Theorem 2.6) is quoted from the literature.
2. **Finite reductions (Sections 3.4 and 4.3--4.4).** The first-step identity, evaluation order and integer recursion with its overflow bound for the window (Lemmas 3.5--3.7); the exit factor, Bellman equation, evaluation order and integer recursion with its overflow bound for the colony (Lemmas 4.6--4.9); the logarithm enclosure (Lemma 4.11). These are also pen-and-paper proofs; they reduce each endpoint to a finite integer computation.
3. **Primary verifiers (Propositions 3.8 and 4.10).** `upper.cpp` (184 lines) and `lower.cpp` (160 lines), driven by `verify.py` (65 lines), and `small_boxes.py` (63 lines) for the exact controls and Lemma 4.11. Checking this part means reading these programs against Sections 3.4 and 4.4.
4. **Independent verifiers and controls (Section 6).** The clean-room verifiers under `independent/` (`markov_cert.hpp`, `markov_cert.cpp` and `colony_verifier.cpp`, about 1,500 lines, and about 1,300 more lines of tests and Python references), written without access to the production code, together with the small and negative controls.

Parts 1--3 carry the proof; part 4 repeats part 3 with different code. Selecting `"all"` means the submitter has followed parts 1--3. If the submitter has followed only some of them, select `"some"` and name those parts in `provenance`.

## Abstract (plain text and MathJax ready)

For first-passage percolation on the nearest-neighbour edges of $\mathbb{Z}^2$ with independent mean-one exponential passage times, let $\mu$ be the time constant in a coordinate direction. We prove $\frac{4}{11}\ln\left(\frac{63}{25}\right) < \mu \le \frac{452086}{1000000}$, that is, $0.3360941460 < \mu \le 0.452086$. The previous rigorous interval, $[0.300282, 0.503425]$, is due to Alm and Parviainen (2002); the new interval is narrower by $42.90\%$. Both bounds use the Poisson-clock representation of exponential first-passage percolation and compare the full growth with finite Markov chains under common clocks. For the upper bound, a moving window keeps the most advanced column and the two columns behind it, each restricted to $13$ rows and to at most $3$, $3$ and $2$ runs of occupied rows. An upward-rounded integer Bellman recursion over all $4{,}629{,}252{,}852$ window states produces a bounded potential whose drift per column is at most $0.452086$, and the shape theorem converts this drift into a bound on $\mu$. For the lower bound, every first exit from a $15 \times 7$ rectangle starts a new copy of the rectangle, and columns far behind the tip are filled instantly. The expected sum of the discounted, tilted exit weights is at most $0.9891384 < 1$ at discount $11/4$ and tilt $63/25$, which we check by an exact integer recursion over $3{,}198{,}156{,}672$ states. A Markov inequality over the resulting genealogy then gives the lower bound. Clean-room verifiers, written from model specifications without access to the production code, reproduce both certificates.

## AI disclosure and provenance notes

Use the following text when completing Hexagon's AI disclosure fields (`authorshipMode`, `humanUnderstanding`, `provenance` if `humanUnderstanding` is `"some"`, and `aiSystems`). It is consistent with Section 7.4 of `main.tex`.

### Nature of work

Original mathematical research: two comparisons of exponential first-passage percolation on $\mathbb{Z}^2$ with finite Markov chains under common Poisson clocks (a restricted moving three-column window for the upper bound, and discounted overlapping colonies with an accelerated rear for the lower bound), combined with exhaustive upward-rounded integer certificates at width $13$ with run caps $(3, 3, 2)$, and at the rectangle $[-1, 13] \times [-3, 3]$ with depth $4$, $\theta = 11/4$, $s = 63/25$.

### Role of AI in mathematical discovery and computation

An orchestrating agent running Gemini 4 Neon set the targets and coordinated the work. A coding and reasoning agent running `gpt-6.2-astra` through the Codex CLI developed the two comparison arguments, the production verifiers and the certificates, and compiled the prior-work survey. Separate Claude Opus 5.5 sessions wrote the clean-room verifiers of Section 6 from model specifications without access to the production code, reviewed the manuscript in the experiment record, and drafted the LaTeX manuscript. A `gpt-6.1-terra` session through the Codex CLI performed a cross-vendor audit of the manuscript, small controls, state counts, SHA-256 digests, and recurrence correspondence (without re-running the full-size production binaries), whose findings were incorporated before final compilation.

### Role of human contributor

The human contributor directed the research program, approved the publication scope, and takes responsibility for the submission. The human submitter selects the accurate `authorshipMode` and `humanUnderstanding` (supplying `provenance` if `"some"`) and attests the four required confirmations before deposit. No independent human peer review has been performed yet.

### Verification and correctness assurance

- Primary verifiers, recorded in the repository at the pinned commit: `upper 13 3 3 2 10` sweeps all $4{,}629{,}252{,}852$ transient triples and $2{,}249{,}394$ epoch states ten times; the final residuals are minimum $451{,}821$ and maximum $452{,}086$ in units of $10^{-6}$ (Table 1 of `main.tex`). `lower 1 13 7 4 11 4 63 25 10000000` evaluates $3{,}198{,}156{,}672$ states across the fourteen tip columns and bounds the exit mass at the seed by $9{,}891{,}384 / 10^7 < 1$.
- Clean-room verifiers, recorded in the repository at the pinned commit: `markov_cert 13 3 3 2 10` reproduces all ten residual pairs exactly; `colony_verifier` bounds the exit mass by $9{,}891{,}396 / 10^7 < 1$ (different units and rounding stages, explained in Section 6.4).
- Negative controls: the final window minimum $451{,}821$ minus the rounding allowance $3w+1 = 40$ shows that the restricted window chain itself needs at least $0.451781$ per column, so this window cannot certify $0.45$ (Remark 3.10); the explicit $3 \times 3$ colony has exact exit mass $1741375519/1280240640 > 1$ at $(\theta, s) = (4, 4)$; the full-size independent colony run at $L = 1$, $R = 12$, $7$ rows, $D = 4$, $\theta = 11/4$, $s = 253/100$ returns $10{,}332{,}824 / 10^7 > 1$ and is rejected (recorded in `audits.md`).
- Re-run for this manuscript from the pinned commit (Python 3.12.3, g++ 13.3.0, each well under a minute): `python3 -B small_boxes.py` prints $13/18$, the exact $3 \times 3$ masses $2781374698804907/2789424313200000$ and $1741375519/1280240640$, and the logarithm enclosure; `upper 7 2 2 1 10` and `markov_cert 7 2 2 1 10` report $66{,}816$ transient triples and $1{,}392$ epoch states and the same ten residual pairs, ending with maximum $478{,}353$; `cert_tests` reports `661 checks, 0 failures`; `run_selftests.py --skip-mc` passes all $225$ checks on $19$ boxes. The mask counts $2{,}058$, $2{,}058$ and $1{,}093$, the products $2{,}249{,}394$ and $4{,}629{,}252{,}852$, and the colony state count $\sum_{k=0}^{13} 127 \cdot 128^{\min(4, k+2) - 1} = 3{,}198{,}156{,}672$ were recomputed independently by direct enumeration in Python.
- Not re-run for this manuscript: the full-size primary and independent certificates (the primary upper verifier needs about 18 GiB of memory) and the full-size colony negative control. Their results above are taken from the repository records at the pinned commit (`README.md`, `audits.md`, and the expected values hard-coded in `verify.py`).
- Trust boundary: every weight, Bellman row and comparison that enters the proof uses integer arithmetic with upward rounding; Lemma 4.11 and the small controls use exact rational arithmetic in Python. No floating-point value is used in a decision.
- Every BibTeX entry was checked against Crossref (DOI, title, authors, journal, volume, issue, pages, year) and, where an arXiv version exists, the arXiv API (identifier, title, authors). The Alm--Deijfen axial estimate $0.4041702$ was read from Table 2 of arXiv:1412.5924v1; the value $0.402$ that also appears in their paper is an earlier simulation estimate they quote from another source, and `main.tex` attributes it that way.
- Formalization status: computer-assisted proof with exhaustive exact-integer certificates. Not formalized in Lean or another interactive proof assistant.

## Source archive for Hexagon upload (ZIP-only)

Hexagon OpenAPI `v1.13.0-beta` (`UploadRequest.properties.kind` and `/expand`) accepts a **ZIP-only** source archive (`.zip`), rejects nested archives (`.npz`, `.gz`, `.xz`), and limits `anc/` to the extensions `.json`, `.jsonl`, `.csv`, `.tsv`, `.yaml`, `.yml`, `.log` (data) and `.py`, `.sage`, `.gp`, `.m2`, `.magma`, `.gap` (scripts), with a 4 MiB per-file limit for textual/ancillary files.

Accordingly, Section 7.1 of `main.tex` aligns the archive strictly with Hexagon's ingest rules:

1. `main.tex`
2. `references.bib`
3. `anc/` containing **only the 4 Python scripts (`.py`)**, in the repository layout (each at most 10,730 bytes, zero `.cpp`/`.hpp`/`.md` files, zero nested archives, 100% accepted `.py` extension):
   - `anc/small_boxes.py`
   - `anc/verify.py`
   - `anc/independent/colony/reference/colony_reference.py`
   - `anc/independent/colony/tests/run_selftests.py`

`small_boxes.py` and `colony_reference.py` run on their own. `verify.py` and `run_selftests.py` drive the C++ programs, which reside at the pinned public repository commit `840452bf9773f9e07cdaa2f724bf062c6a263dce`.
Both LaTeX source files use only standard TeX Live packages and pure-ASCII text, with no image files.

Save the following commands as a script and run it with `bash` from the repository root to build `exponential-passage-time.zip` (and check all 4 SHA-256 digests):

```bash
set -euo pipefail
commit=840452bf9773f9e07cdaa2f724bf062c6a263dce
exp=experiments/exponential-passage-time
out="$PWD/exponential-passage-time.zip"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/pinned" "$tmp/zip/anc"
git archive "$commit" "$exp" | tar -x -C "$tmp/pinned"
cp papers/exponential-passage-time/main.tex papers/exponential-passage-time/references.bib "$tmp/zip/"
(cd "$tmp/pinned/$exp" && cp --parents \
  small_boxes.py verify.py \
  independent/colony/reference/colony_reference.py \
  independent/colony/tests/run_selftests.py \
  "$tmp/zip/anc")
test "$(find "$tmp/zip/anc" -type f | wc -l)" -eq 4
test -z "$(find "$tmp/zip/anc" -type f ! -name '*.py')"
test -z "$(find "$tmp/zip/anc" -type f -size +4194303c)"
(cd "$tmp/zip/anc" && sha256sum --check --strict --quiet) <<'EOF'
877863003c539daa0d14678d594870a1a60ebb41e8803f47da1cde474fd7580d  small_boxes.py
9e3038090fdefafb1c302e8ae2b58650bc24a781589664e250f19d5706a22814  verify.py
5823bbf13155d536b11d1954b892e984c4734343b72a0a8a05f0ad42b7b8a3f3  independent/colony/reference/colony_reference.py
fb4b2191e9c8ca1d8c7b368ccd7b7a039ff127940c27ec37c7c1889b21497e33  independent/colony/tests/run_selftests.py
EOF
rm -f "$out"
(cd "$tmp/zip" && python3 -m zipfile -c "$out" main.tex references.bib anc)
```

Ancillary files (`anc/`, 4 `.py` scripts), with their bytes and SHA-256 digests at the pinned commit:

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| `small_boxes.py` | 2,538 | `877863003c539daa0d14678d594870a1a60ebb41e8803f47da1cde474fd7580d` |
| `verify.py` | 2,804 | `9e3038090fdefafb1c302e8ae2b58650bc24a781589664e250f19d5706a22814` |
| `independent/colony/reference/colony_reference.py` | 8,286 | `5823bbf13155d536b11d1954b892e984c4734343b72a0a8a05f0ad42b7b8a3f3` |
| `independent/colony/tests/run_selftests.py` | 10,730 | `fb4b2191e9c8ca1d8c7b368ccd7b7a039ff127940c27ec37c7c1889b21497e33` |

Repository-only files (not in `anc/` due to Hexagon's extension rules; archived in the public repository at commit `840452bf9773f9e07cdaa2f724bf062c6a263dce`, directory `experiments/exponential-passage-time`):

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| `upper.cpp` | 6,732 | `1bfd6b52912115c29779f73f7e5eb27d9518222ad9742cc6f47b287c9c74eb13` |
| `lower.cpp` | 5,716 | `f2c64ec93f5671fd8878c91edd2fc6fcc5988bb349026e08178f8dae111c9d6b` |
| `independent/window/markov_cert.hpp` | 23,648 | `01129d86092402457db1cec735b60f76d7a9a16f46c976e6dc0ee0855e090a2b` |
| `independent/window/markov_cert.cpp` | 7,386 | `cec85049d72019bc02c8f2e879d9697aaecf495cdd6f94d216307a0cf7f69a9f` |
| `independent/window/cert_tests.cpp` | 30,853 | `c8d737ac1a734b7e0130cebd9c338cc6b45d2f2e17cdd5b6bcb626d550b786e5` |
| `independent/window/Makefile` | 770 | `15b74e36d803ebffc89507d1d6b8aec2666c87f53dc0f9cd274d2e2076aa1992` |
| `independent/colony/src/colony_verifier.cpp` | 31,404 | `07eccc8b64590715a7dbbfc20f0983932d78fef60ccf35bbdebb93d0b597b21a` |
| `independent/colony/Makefile` | 391 | `f8d15bd8e434fd8e8bb0b06364fc93f9d19e1930edbe38d890a39a9809a8eb5e` |

The primary and window verifiers are written in C++20; the colony verifier is C++17 (its Makefile uses `-std=c++17`) and also compiles as C++20, as `verify.py` does.

## Pre-upload checklist

- [x] Author display name (`Toru Tanaka`) and ORCID iD (`0009-0000-1892-9641`) set in `main.tex` (`\author{...}`) and in this sheet.
- [x] Static checks of the LaTeX source: every `\ref` resolves to a label and every `\cite` to a BibTeX entry; every BibTeX entry is cited; pure ASCII in `main.tex` and `references.bib`.
- [x] Compiled `main.tex` with TeX Live 2023 (`pdflatex main && bibtex main && pdflatex main && pdflatex main`), from the same bytes that the build script packs into the ZIP (SHA-256 identical): 18 pages, US Letter, zero errors, zero LaTeX or package warnings, zero undefined citations or references, zero overfull or underfull boxes; visually inspected the title page, Table 1, Section 4.1, Table 2 with the command listings, and the References.
- [x] Re-ran the small checks from the pinned commit (`small_boxes.py`, the `7 2 2 1 10` window with both verifiers, `cert_tests`, `run_selftests.py --skip-mc`); all outputs agree with Section 6 and Table 1.
- [ ] Optional: re-run the full-size primary and independent verifiers at the pinned commit (`python3 -B verify.py` and `python3 -B verify.py --primary`; the primary upper verifier needs about 18 GiB of memory).
- [x] A separate Claude Opus 5.5 referee session checked the proofs of Sections 2--4 against `upper.cpp` and `lower.cpp`. It reimplemented both recursions from the text alone and obtained the same integers on small windows and boxes, including boxes where the fill acts. It found no error affecting the theorem. Its three points are fixed: almost sure finiteness of the colony times (Lemma 4.2), loop erasure giving a no larger arrival time (Section 2.2), and the checks made by `verify.py` in each mode (Section 7.2).
- [x] Cross-vendor audit of `main.tex`, `references.bib` and this sheet completed with `gpt-6.1-terra` (Codex CLI); findings ("at or after $\tau$" fill timing, tip quantification $k \in \{0,\ldots,R\}$ in Lemma 4.9, safe `mktemp -d` build script, and accurate AI role attribution) applied and recompiled cleanly.
- [x] Checked every BibTeX entry against Crossref and arXiv metadata.
- [x] Confirmed that `https://github.com/tomato414941/truth-mines` is public and that the pinned commit holds the 12 files listed above with the sizes and SHA-256 digests given.
- [x] Confirmed zero personal file paths, private emails, hostnames, or internal workspace identifiers in `main.tex`, `references.bib`, this sheet and the 4 ancillary `.py` files.
- [x] Checked Hexagon OpenAPI `v1.13.0-beta` (`UploadRequest.properties.kind` and `/expand`): `anc/` contains only `.py` files (at most 10,730 bytes each), with zero `.cpp`/`.hpp`/`.md` files and zero nested archives.
- [x] Prior-art search current as of 2026-12-03 (`experiments/exponential-passage-time/prior-work.md`).
- [x] Confirmed the complete `aiSystems` list and the role of the `gpt-6.1-terra` session against session records (Section 7.4 of `main.tex`).
- [ ] Populate all Hexagon `SubmissionMetadata` fields: `license: "CC BY 4.0"`, `mscCodes: ["60K35", "82B43", "60J27", "65G20", "60K37"]`, `authorshipMode`, `humanUnderstanding` (plus `provenance` if `"some"`), `aiSystems`, and the four confirmations (`correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`).
- [x] Ran the build script above from a clean clone: it checks the 4 digests and produces `exponential-passage-time.zip` (34 KB) containing exactly `main.tex`, `references.bib` and the 4 `anc/` scripts.
- [ ] Upload the pre-built ZIP archive (`exponential-passage-time.zip`, 34 KB) to `https://hexagonmath.org`.
