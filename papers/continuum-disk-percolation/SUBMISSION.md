# Hexagon submission metadata sheet

Use this intake sheet when you upload the source bundle to Hexagon (`https://hexagonmath.org`). It follows Hexagon OpenAPI `v1.13.0-beta` (`SubmissionMetadata`).
Replace every `[TODO]` placeholder before submission.

## Required `SubmissionMetadata` fields

| Field | Value |
| :--- | :--- |
| `title` | A Deterministic Upper Bound for the Critical Intensity of Planar Gilbert Disk Percolation |
| Author | Toru Tanaka |
| Author ORCID iD | `0009-0000-1892-9641` (`https://orcid.org/0009-0000-1892-9641`) |
| `license` | `"CC BY 4.0"` (`https://creativecommons.org/licenses/by/4.0/`) |
| `subject` | `"math.PR"` (Probability) |
| `crossListSubjects` | `["math.CO", "math.NA"]` (Combinatorics, for the lattice exploration and the increasing events on three bits; Numerical Analysis, for the verified integer computation) |
| `mscCodes` (1--5 assignable 5-char MSC2020 codes) | `["60K35", "82B43", "60D05", "65G20", "65G30"]` |
| `authorshipMode` | `"no-human-author-claimed"` (recommended; or `"mixed"`, per the human submitter's truthful assessment of the origin of the text at upload) |
| `humanUnderstanding` | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: select "all", "some" (requires "provenance") or "none" truthfully; see the notes below]` |
| `provenance` | Required only if `humanUnderstanding` is `"some"`: `[HUMAN SUBMITTER REQUIRED IF "some": state which parts the human submitter checked directly]` |
| `aiSystems` | `["gpt-6.2-astra (Codex CLI)", "Claude Opus 5.5", "gpt-6.1-terra (Codex CLI)", "Gemini 4 Neon"]` *(Role notes: `gpt-6.2-astra` in Codex CLI developed the comparison argument, primary verifier `verify.cpp`, `small_controls.py`, experiment record `README.md`, and `prior-work.md`, committed as `95611f6` and merged as `2bbd3d0`. A separate Claude Opus 5.5 session wrote the clean-room verifier `independent/verify.py` and `independent/controls.py` from the mathematical specification without the C++ code, and another Claude Opus 5.5 session reviewed the theorem, record, and digests in `independent/AUDIT.md`. A Claude Opus 5.5 session drafted `main.tex`, `references.bib`, and this sheet, re-ran every verifier and control, and verified the bibliography against Crossref and arXiv. An independent read-only cross-vendor audit of the manuscript, bibliography, and submission sheet was performed by `gpt-6.1-terra` in Codex CLI (medium reasoning effort), catching inverted superscript signs in the manuscript's display of $\Delta^\pm$, a strictness issue after zero-truncation in Lemma 5.4, wording on how `independent/verify.py` relates to Proposition 4.3, and metadata TODOs; all four findings were fixed before final compilation. `Gemini 4 Neon` orchestrated review, independent re-runs of `verify.cpp`, `independent/verify.py`, and `independent/controls.py`, manuscript audit integration, and ZIP assembly. The human submitter confirms this list before upload.)* |
| `correctnessConfirmed` | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm true]` |
| `communityInterestConfirmed` | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm true]` |
| `citationsConfirmed` | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm true]` |
| `rightsConfirmed` | `[HUMAN SUBMITTER REQUIRED AT UPLOAD: personally affirm true]` |
| Standalone verification repository | `https://github.com/tomato414941/truth-mines` (public), directory `experiments/continuum-disk-percolation`, commit `2bbd3d0fd684a945dd275ee74af41eea1cd2c49f` (`https://github.com/tomato414941/truth-mines/tree/2bbd3d0fd684a945dd275ee74af41eea1cd2c49f/experiments/continuum-disk-percolation`). The directory holds the C++20 primary verifier `verify.cpp` and the experiment record (`README.md`, `prior-work.md`, `independent/AUDIT.md`). Their file types are not accepted in Hexagon's `anc/`. `[TODO, optional: a Zenodo DOI for the verifiers, if one is created later]` |

The MSC2020 codes in `mscCodes` are 5 assignable 5-character codes. Each was checked against the zbMATH Open classification API on 2026-12-03:

- `60K35`: Interacting random processes; statistical mechanics type models; percolation theory (primary; continuum percolation and the comparison with lattice site percolation)
- `82B43`: Percolation (the Gilbert disk model as a percolation model)
- `60D05`: Geometric probability and stochastic geometry (the Poisson point process, the Boolean model and its random geometric graph)
- `65G20`: Algorithms with automatic result verification (the exhaustive integer certificate)
- `65G30`: Interval and finite arithmetic (outward-rounded integer enclosures of the powers of the vacancy probability)

### Notes for choosing `humanUnderstanding`

The proof has four parts of different kinds. The notes below may help the submitter choose between `"all"`, `"some"` and `"none"`:

1. **Cited theorem.** The critical probability of site percolation on the triangular lattice is $1/2$ (Kesten 1982; see also the introduction of Smirnov and Werner 2001). Lemma 4.4 cites Strassen's theorem but also proves the finite case it uses.
2. **Analytic part (Sections 2--6).** This part is a pen-and-paper proof:
   - the geometry: the nine vertex tests (Lemma 2.1) and the rotated entrances (Lemma 2.2);
   - the thinning to an exact vacancy probability (Lemma 3.1) and the scores (Lemma 4.1);
   - the monotone coupling on a finite poset (Lemma 4.4), the shifted product measures (Lemma 4.5) and the domination (Corollary 4.6);
   - the exploration: the three fresh directions (Lemma 4.7), the witness chain (Lemma 4.8), the conditional-law invariant at batch boundaries (Proposition 4.9) and the one-batch law (Proposition 4.10);
   - the reduction to integers: the threshold formula (Lemma 5.1), Moebius inversion (Lemma 5.2), the grouped moments (Lemma 5.3), the decision rule (Lemma 5.4) and the 128-bit range bound (Lemma 5.5);
   - the final argument (Section 6) and the proposition on Bagchi's relay region (Proposition 8.1).
3. **Primary verifier (Proposition 4.3).** This part is `verify.cpp` (269 lines of C++20) and `small_controls.py` (79 lines). To check it, read these programs against Sections 2 and 5.
4. **Clean-room verifier and controls (Section 7).** This part is `independent/verify.py` (594 lines) and `independent/controls.py` (486 lines). They were written without the C++ code.

Parts 1--3 carry the proof, and part 4 repeats part 3 with different code. Select `"all"` only if the submitter has followed parts 2 and 3. If the submitter has followed only some of them, select `"some"` and name those parts in `provenance`.

## Abstract (plain text and MathJax ready)

Let $\lambda_c$ be the critical intensity of the planar Poisson Gilbert graph in which two points are joined when their distance is at most one. We prove $\lambda_c < 9/4$. Equivalently, the critical intensity for overlapping disks of radius one is below $9/16$, the critical mean degree $\pi\lambda_c$ is below $9\pi/4 < 7.0686$, and at unit intensity the critical connection distance is below $3/2$. The best deterministic upper bound with a complete proof that we found in the literature is the critical mean degree bound $10.526$ of Philips, Panwar and Tantawi (1989), that is, $\lambda_c < 10.526/\pi \approx 3.3505$; the new bound is $32.85\%$ smaller. Monte Carlo experiments of Balister, Bollobás and Walters place $\pi\lambda_c$ in $[4.508, 4.515]$ with $99.99\%$ confidence; the bound proved here is deterministic. The proof compares the Gilbert graph with Bernoulli site percolation on the triangular lattice above its threshold $1/2$. We tile the plane by regular hexagons of side $39/100$, cut each hexagon into $13{,}824$ equilateral microtriangles, and explore the hexagons breadth first. A hexagon reached through an entrance keeps every occupied microtriangle as a potential witness for its at most three unexplored neighbours, and its configuration is revealed only when it is processed. For each of the $13{,}824$ entrance types, an exact integer computation with outward rounding bounds the probability of each of the $18$ nontrivial increasing events on three bits, and shows that the three outgoing labels stochastically dominate independent Bernoulli variables with parameter $1001/2000$. A $269$-line C++ verifier performs this check in about ten seconds, and a clean-room Python verifier with a separate geometry and arithmetic reproduces it. We also show that, as defined in the text, the relay regions of the construction behind the bound $\lambda_c < 1.568$ claimed by Bagchi are empty, so that this bound currently lacks a proof, although the inequality itself agrees with simulations.

## AI disclosure and provenance notes

Use the following text when you complete Hexagon's AI disclosure fields: `authorshipMode`, `humanUnderstanding`, `provenance` (if `humanUnderstanding` is `"some"`) and `aiSystems`. The text agrees with Section 9.4 of `main.tex`.

### Nature of work

This is original mathematical research. The paper gives a breadth-first, delayed-revelation comparison of the planar Poisson Gilbert graph with Bernoulli site percolation on the triangular lattice. The comparison uses hexagons of side $39/100$ cut into $13{,}824$ microtriangles, with all occupied microtriangles kept as witnesses. An exhaustive outward-rounded integer certificate shows that the three outgoing labels dominate $\mathrm{Bernoulli}(1001/2000)^{\otimes 3}$ for every entrance type. The paper also gives a short proposition on the relay region in Bagchi's construction.

### Role of AI in mathematical discovery and computation

A coding and reasoning agent running `gpt-6.2-astra` through the Codex CLI did the following:

- developed the comparison argument;
- wrote the primary verifier `verify.cpp` and the exact small controls `small_controls.py`;
- wrote the experiment record and ran the prior-art check.

A separate Claude Opus 5.5 session wrote the clean-room verifier `independent/verify.py` and its control suite `independent/controls.py`. It worked from the mathematical specification and the frozen parameters, without the C++ code. Another Claude Opus 5.5 session reviewed the theorem, the experiment record, the packaged sources and their digests (`independent/AUDIT.md`). A Claude Opus 5.5 session drafted the LaTeX manuscript and this sheet. It also re-ran all verifiers and controls and checked the bibliography against Crossref, arXiv and, where accessible, the cited texts. An independent read-only cross-vendor audit of `main.tex`, `references.bib` and this sheet was then conducted with `gpt-6.1-terra` (Codex CLI, medium reasoning effort); its four findings (inverted superscript signs in the display of $\Delta^\pm$, negative-side zero-truncation strictness in Lemma 5.4, wording distinguishing clean-room domination verification from the C++-specific rounded output of Proposition 4.3, and metadata TODOs) were fixed before final compilation (the revised files were not sent back for a second pass). `Gemini 4 Neon` orchestrated review, independent re-runs of both verifiers and control suites, audit integration and ZIP packaging.

### Role of human contributor

The human contributor directed the research program, approved the publication scope, and takes responsibility for the submission. The human submitter selects the accurate `authorshipMode` and `humanUnderstanding` (and supplies `provenance` if `"some"`), and attests the four required confirmations before deposit. No independent human peer review has been performed yet.

### Verification and correctness assurance

- **Re-run for this manuscript.** All 7 commands of Section 9.2 were re-run on 2026-12-03 from a fresh `git archive` of the pinned commit, with GCC 13.3.0, Python 3.12.3 and NumPy 1.26.4. Before the runs, the SHA-256 digests of all four programs were checked against Table 4. The results:
  - `./verify 48 390 2250 96` printed `PASS ... entrances=13824 upsets=18 indexed_entrance=7006 indexed_upset=204 conditional_slack_lower=172570636878/100000000000000` and exited with status 0. It took 8.3 s with a peak resident memory of 28,192 KiB.
  - `python3 -B small_controls.py ./verify` printed `Exact enumeration agrees on 432 event intervals across 4 cases; positive and negative controls both exercised.`
  - `./verify 48 390 2230 96` printed `FAIL ... indexed_entrance=4702 indexed_upset=204 witness_slack_upper=-83749666562/100000000000000` and exited with status 1.
  - `independent/verify.py` at $9/4$ passed 248,832 of 248,832 pairs. It checked 13,824 mirror pairs and found explicit $p = 275826624187/549755813888 \approx 0.5017257066$. Its enclosure digest was `23698062518a01ded5bd1751ab40b8536a384f34eafc2e2f3ef1ad10bf98b304`. It took about 21 s with 4 workers and exited with status 0.
  - `independent/verify.py` at $223/100$ rejected 22 of 248,832 pairs. Its digest was `08ea35743a29ac3f10ff2fa503650d35b8a4c7573e0c90723e746df8cf1d737d` and it exited with status 1.
  - `independent/controls.py` reported `22/22 controls passed`. These are C1--C12, with C8 on four parameter sets and C9 on two, plus six planted-fault mutations.
  - Both digests agree with `independent/AUDIT.md`.
- **Constants.** Every constant of Sections 2--5 was recomputed in exact rational arithmetic: $\kappa$, $Z$, $\lceil\kappa^2/(2S)\rceil = 206{,}838$, $Q_{\max} = 15{,}147$, $\lambda_* = 2.24999999752\ldots$, the 20 upsets and their masks, the coefficient bound $|\gamma_T| \le 16$, the 128-bit range bound, the vertices of entrance types 7006 and 4702, and the percentages $32.8464\%$ and $33.2740\%$.
- **Trust boundary.** Every decision in `verify.cpp` uses signed 128-bit integers with outward rounding. `independent/verify.py` uses Python integers and fractions for every decision, and its NumPy histograms are exact integer sums. No floating-point value is used in a decision.
- **Bibliography.** Every BibTeX entry was checked against Crossref (DOI, title, authors, venue, volume, issue, pages, year). Where an arXiv version exists, it was also checked against the arXiv API (identifier, title, authors). Details:
  - Kong and Yeh: the bounds $\lambda_c \ge 0.7698\ldots$ and $\pi\lambda_c \ge 2.419\ldots$ were read from Corollary 2 of arXiv:math/0610751v3, at connection distance 1.
  - Balister, Bollobás and Walters: the interval $[4.508, 4.515]$ at $99.99\%$ confidence was read from the Crossref abstract.
  - Ng, Mao and Anderson: their Sections II and V.B were read in the authors' accepted version. They give $0.174$ and $0.843$ for unit-radius grains, $0.8376$ for Philips et al., and the flower-shaped-cell explanation.
  - Bagchi: §2.1, Claim 2.1, Figure 3 and Theorem 2.2 were read in arXiv:0805.4060v5, pp. 5--7. The relay region $E_r(t)$ is defined there in words, not in a displayed formula. `main.tex` says that the displayed set is its transcription. Bagchi's reference [13] for the square-lattice site threshold is Lee (arXiv:0708.0600; Phys. Rev. E 76, 027702), whose abstract describes a Monte Carlo estimate.
  - Smirnov and Werner: the statement $p_c^{\mathrm{site}}(\mathbb{T}) = 1/2$ was read in the introduction of arXiv:math/0109120.
- **Sources not opened.** Hall (1985) could not be opened: Project Euclid served an empty page and JSTOR served a bot challenge. So `main.tex` attributes $0.174$ and $0.843$ to Hall and to Meester--Roy, as Kong--Yeh and Ng--Mao--Anderson do, and does not cite a theorem number. The full text of Philips, Panwar and Tantawi (1989) was not available. Its value $10.526$ comes from the experiment record and agrees with the $0.8376 \approx 10.526/(4\pi)$ that Ng, Mao and Anderson report. `[TODO, optional: confirm the theorem number in Hall (1985) and the value 10.526 in Philips et al. (1989) from the published texts]`
- **Formalization status.** This is a computer-assisted proof with an exhaustive exact-integer certificate. It is not formalized in Lean or another interactive proof assistant.

## Source archive for Hexagon upload (ZIP only)

Hexagon OpenAPI `v1.13.0-beta` (`UploadRequest.properties.kind` and `/expand`) has these rules:

- It accepts only a ZIP source archive (`.zip`).
- It rejects nested archives (`.npz`, `.gz`, `.xz`).
- It limits `anc/` to data files (`.json`, `.jsonl`, `.csv`, `.tsv`, `.yaml`, `.yml`, `.log`) and scripts (`.py`, `.sage`, `.gp`, `.m2`, `.magma`, `.gap`).
- It allows at most 4 MiB for each textual or ancillary file.

Section 9.1 of `main.tex` follows these rules. The archive contains exactly 5 files:

1. `main.tex`
2. `references.bib`
3. `anc/`, holding only the 3 pure-Python programs in the repository layout. Each is under 30 KiB. There are no `.cpp`, `.md`, `.gz` or `.pyc` files, no `__pycache__` directories and no nested archives:
   - `anc/small_controls.py`
   - `anc/independent/verify.py`
   - `anc/independent/controls.py`

The ZIP contains the complete clean-room verifier `anc/independent/verify.py`. It independently certifies the stochastic-domination bound $\mu_i(V) - |V|/8 > 3/2000$ (with explicit $p > 1001/2000$, yielding Corollary 4.6 and Theorem 1.1) across all 248,832 entrance-upset pairs in 123-bit outward interval arithmetic without the C++ code (distinct from the C++-specific $10^{-14}$-scaled minimum output stated in Proposition 4.3). The ZIP also contains both control suites, `anc/independent/controls.py` and `anc/small_controls.py`. The two programs under `anc/independent/` need only Python 3 and NumPy. `anc/small_controls.py` takes the path of the compiled primary verifier as its argument.

The following stay in the public repository at the pinned commit, with the digests below:

- the fast 269-line C++20 primary verifier `verify.cpp`;
- the full archival record: `README.md`, `prior-work.md` and `independent/AUDIT.md`.

Both LaTeX source files use only standard TeX Live packages and pure-ASCII text, with no image files.

Save the following commands as a script and run it with `bash` from the root of a checkout that contains `papers/continuum-disk-percolation/`. It builds `continuum-disk-percolation.zip` and checks the 3 SHA-256 digests:

```bash
set -euo pipefail
commit=2bbd3d0fd684a945dd275ee74af41eea1cd2c49f
exp=experiments/continuum-disk-percolation
paper=papers/continuum-disk-percolation
out="$PWD/continuum-disk-percolation.zip"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/pinned" "$tmp/zip/anc"
git archive "$commit" "$exp" | tar -x -C "$tmp/pinned"
cp "$paper/main.tex" "$paper/references.bib" "$tmp/zip/"
(cd "$tmp/pinned/$exp" && cp --parents \
  small_controls.py independent/verify.py independent/controls.py \
  "$tmp/zip/anc")
test "$(find "$tmp/zip/anc" -type f | wc -l)" -eq 3
test -z "$(find "$tmp/zip/anc" -type f ! -name '*.py')"
test -z "$(find "$tmp/zip/anc" -type f -size +30719c)"
(cd "$tmp/zip/anc" && sha256sum --check --strict --quiet) <<'EOF'
12035e8ee650609fb4127c122c122627cffa935d70ba071e9fe6d64f40f83908  small_controls.py
f9ac03e9d0a4289705420af895ed7c36c1a00cb622c3fe6309d562af4c1dd05a  independent/verify.py
acbdee460cc8a2ce4a83de4bafe41c375103655237653d2cf806b97c8268fd64  independent/controls.py
EOF
test -z "$(find "$tmp/zip" -name '__pycache__' -o -name '*.pyc')"
rm -f "$out"
(cd "$tmp/zip" && python3 -B -m zipfile -c "$out" main.tex references.bib anc)
python3 -B -m zipfile -l "$out"
```

To replay the certificate from the unpacked ZIP and from the pinned commit, run the following optional script from the same checkout root. It takes about one minute with four workers. It needs Python 3 with NumPy and a C++20 compiler, and it writes nothing outside its temporary directory. Run it on a processing machine rather than on a workstation.

```bash
set -euo pipefail
commit=2bbd3d0fd684a945dd275ee74af41eea1cd2c49f
exp=experiments/continuum-disk-percolation
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
python3 -B -m zipfile -e continuum-disk-percolation.zip "$tmp/zip"
git archive "$commit" "$exp" | tar -x -C "$tmp"
c++ -std=c++20 -O3 "$tmp/$exp/verify.cpp" -o "$tmp/verify"
cd "$tmp/zip/anc"
"$tmp/verify" 48 390 2250 96
python3 -B small_controls.py "$tmp/verify"
if "$tmp/verify" 48 390 2230 96; then exit 1; fi
python3 -B independent/verify.py --N 48 --a 39/100 --l 9/4 --D 96 --workers 4
if python3 -B independent/verify.py --N 48 --a 39/100 --l 223/100 --D 96 --workers 4; then exit 1; fi
python3 -B independent/controls.py | tail -1
test -z "$(find "$tmp/zip" -name '__pycache__' -o -name '*.pyc')"
```

Ancillary files (`anc/`, 3 `.py` programs), with their sizes and SHA-256 digests at the pinned commit:

| File | Lines | Bytes | SHA-256 |
| :--- | ---: | ---: | :--- |
| `small_controls.py` | 79 | 3,600 | `12035e8ee650609fb4127c122c122627cffa935d70ba071e9fe6d64f40f83908` |
| `independent/verify.py` | 594 | 24,232 | `f9ac03e9d0a4289705420af895ed7c36c1a00cb622c3fe6309d562af4c1dd05a` |
| `independent/controls.py` | 486 | 19,954 | `acbdee460cc8a2ce4a83de4bafe41c375103655237653d2cf806b97c8268fd64` |

These files stay in the repository only, because Hexagon's extension rules exclude them from `anc/`. They are archived in the public repository at commit `2bbd3d0fd684a945dd275ee74af41eea1cd2c49f`, directory `experiments/continuum-disk-percolation`:

| File | Lines | Bytes | SHA-256 |
| :--- | ---: | ---: | :--- |
| `verify.cpp` | 269 | 9,982 | `84fba6235a9ebc69709ea50fbe03712fc0592cd85e5ba19c5003af68a5f78e75` |
| `README.md` | 99 | 14,654 | `81d3dc3b66637025d40207eeb41d1a2b32a3413bc9e252c353eecd335565cf91` |
| `prior-work.md` | 28 | 2,510 | `cc044bd514a68cbedaa71d5242f0d6e2476a251b3f62fb58fbcc05dac7272997` |
| `independent/AUDIT.md` | 27 | 3,496 | `43fac7967771a1787dd682bb663b03363ef92773f14ad33e2a1127cd2388e4c6` |

## Pre-upload checklist

- [x] Set the author display name (`Toru Tanaka`) and ORCID iD (`0009-0000-1892-9641`) in `main.tex` (`\author{...}`) and in this sheet, with the date `December 2026`.
- [x] Ran static checks of the LaTeX source. Every `\ref`/`\cref` resolves to a label, every `\cite` resolves to a BibTeX entry, and every BibTeX entry is cited. `main.tex` and `references.bib` are pure ASCII.
- [x] Compiled `main.tex` with TeX Live 2023 (`pdflatex main && bibtex main && pdflatex main && pdflatex main`). The result has 18 pages, US Letter, zero errors, zero LaTeX or package warnings, zero BibTeX warnings, zero undefined citations or references, and zero overfull or underfull boxes. Visually inspected the title page, Table 1, Section 4.3, Tables 2 and 3, Section 8, Table 4 with the command listings, and the references.
- [x] Re-ran all 7 commands of Section 9.2 from the pinned commit. All outputs agree with Table 3 and Section 7.
- [x] Recomputed every exact constant of Sections 2--5.
- [x] Checked every BibTeX entry against Crossref and arXiv metadata, and the quoted numbers against the accessible texts. See the two items still open below.
- [ ] Optional: confirm the theorem number of Hall (1985) and the value 10.526 in Philips, Panwar and Tantawi (1989) from the published texts.
- [x] Confirmed that `https://github.com/tomato414941/truth-mines` is public and that the pinned commit `2bbd3d0fd684a945dd275ee74af41eea1cd2c49f` is on `main` there. It holds the 7 files listed above with the sizes and SHA-256 digests given.
- [x] Confirmed that `main.tex`, `references.bib` and this sheet contain no personal file paths, private emails, hostnames, IP addresses or internal workspace identifiers.
- [x] Checked the Hexagon OpenAPI `v1.13.0-beta` rules (`UploadRequest.properties.kind` and `/expand`). `anc/` contains only 3 `.py` files, the largest 24,232 bytes. It has no `.cpp`, `.md`, `.gz` or `.pyc` files and no nested archives.
- [x] Prior-art search current as of 2026-12-03 (`experiments/continuum-disk-percolation/prior-work.md`), supplemented by the literature checks above.
- [x] Cross-vendor read-only audit of `main.tex`, `references.bib` and this sheet completed with `gpt-6.1-terra` (Codex CLI, medium reasoning effort); all four findings (flipped superscript signs in $\Delta^\pm$, negative-side truncation strictness in Lemma 5.4, clean-room vs C++-specific Proposition 4.3 wording, and metadata attribution) applied, recompiled cleanly on TeX Live 2023, and documented in Section 9.4 of `main.tex` and above.
- [x] Confirmed the complete `aiSystems` list (`["gpt-6.2-astra (Codex CLI)", "Claude Opus 5.5", "gpt-6.1-terra (Codex CLI)", "Gemini 4 Neon"]`) and each system's role against the session records.
- [ ] Populate the human-submitter-only Hexagon `SubmissionMetadata` fields at upload time (`humanUnderstanding`, `provenance` if `"some"`, confirm `authorshipMode` and `aiSystems`, and personally affirm `correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`).
- [x] Rebuilt `continuum-disk-percolation.zip` after all post-audit edits, verified all 3 SHA-256 digests and zero `.pyc`/`__pycache__`/non-`.py` files in `anc/`, compiled the exact ZIP contents cleanly on TeX Live 2023 (`0` errors, `0` warnings, `0` overfull/underfull boxes), and visually inspected the rendered PDF pages.
- [ ] Upload `continuum-disk-percolation.zip` to `https://hexagonmath.org` once the human submitter approves.
