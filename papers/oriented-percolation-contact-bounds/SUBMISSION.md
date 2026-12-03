# Hexagon submission metadata sheet

Use this intake sheet when uploading the source bundle to Hexagon (`https://hexagonmath.org`), aligned with Hexagon OpenAPI `v1.13.0-beta` (`SubmissionMetadata`).
Replace every `[TODO]` placeholder before submission.

## Required `SubmissionMetadata` fields

| Field | Value |
| :--- | :--- |
| `title` | Improved Lower Bounds for the Critical Values of the One-Dimensional Contact Process and Planar Oriented Percolation |
| Author | Toru Tanaka |
| Author ORCID iD | `0009-0000-1892-9641` (`https://orcid.org/0009-0000-1892-9641`) |
| `license` | `"CC BY 4.0"` (`https://creativecommons.org/licenses/by/4.0/`) |
| `subject` | `"math.PR"` (Probability) |
| `crossListSubjects` | `["math.CO", "math.NA"]` (Combinatorics; Numerical Analysis) |
| `mscCodes` (1--5 assignable 5-char MSC2020 codes) | `["60K35", "82C22", "82C43", "60J27", "65G20"]` |
| `authorshipMode` | `"no-human-author-claimed"` (or `"mixed"`, per the human submitter's honest assessment of text origin) |
| `humanUnderstanding` | `[TODO: human submitter selects "all", "some" (requires "provenance"), or "none" truthfully at submission time; see the notes below]` |
| `provenance` | Required only if `humanUnderstanding` is `"some"`: `[TODO: state which parts the human submitter checked directly]` |
| `aiSystems` | `["gpt-6.2-astra (Codex CLI)", "Claude Opus 5.5", "gpt-6.1-terra (Codex CLI)", "Gemini 4 Neon"]` *(the commit that added `experiments/oriented-percolation-contact-bounds/` carries no co-author trailer; this list follows the agent session records of the work: `gpt-6.2-astra`, run through the Codex CLI, developed and committed the argument, constructions, production verifiers and certificates; Claude Opus 5.5 sessions wrote the clean-room verifiers, reviewed the argument and drafted this manuscript; a `gpt-6.1-terra` session audited the finished manuscript; Gemini 4 Neon orchestrated the agents. The human submitter confirms the complete list before upload)* |
| `correctnessConfirmed` | `[TODO: human submitter personally affirms true]` |
| `communityInterestConfirmed` | `[TODO: human submitter personally affirms true]` |
| `citationsConfirmed` | `[TODO: human submitter personally affirms true]` |
| `rightsConfirmed` | `[TODO: human submitter personally affirms true]` |
| Standalone verification repository | `https://github.com/tomato414941/truth-mines` (public), directory `experiments/oriented-percolation-contact-bounds`, commit `0a3982b742a45f411e620e2111b2dc11e8a229ff`. It holds the C++ kernels, compressed small-window controls, and compressed certificates (`contact.npz`, `bond.npz`, `site.npz`) that lie outside Hexagon's `anc/` accepted file extensions and nested-archive rules. `[TODO, optional: a Zenodo DOI for the certificates, if one is created later]` |

MSC2020 code breakdown (`mscCodes`, 5 assignable 5-character codes):

- `60K35`: Interacting random processes; statistical mechanics type models; percolation theory (primary)
- `82C22`: Interacting particle systems in time-dependent statistical mechanics (the contact process)
- `82C43`: Time-dependent percolation in statistical mechanics (oriented percolation, directed percolation)
- `60J27`: Continuous-time Markov processes on discrete state spaces (the right-edge chain of the contact process and its martingale)
- `65G20`: Algorithms with automatic result verification (exhaustive exact-integer certificates)

`82B43` (equilibrium percolation) and `65G30` (interval and finite arithmetic) were considered and not used: oriented percolation is the time-dependent model, and the certificates use exact integer arithmetic with directed rounding, not interval enclosures.

### Notes for choosing `humanUnderstanding`

The proof has three parts of different kinds, and a fourth part checks the third independently. This may help the submitter decide between `"all"`, `"some"` and `"none"`:

1. **Analytic part (Sections 2--4).** The graphical constructions and monotonicity (Lemma 2.1), the filled windows and the right-edge domination (Definition 3.1, Lemmas 3.2 and 3.3, Propositions 3.4 and 3.5), and the extinction criterion (Theorem 4.2) with its second-moment estimate (Lemma 4.3), the continuity in the parameter (Lemma 4.5) and the strict inequality (Corollary 4.6). These are pen-and-paper proofs.
2. **Finite reductions (Sections 5--7).** The generator-numerator identity and the block structure for the contact process (Proposition 5.1, Lemma 5.2), the exact recursion and the upward-rounded transfer for bond percolation (Lemmas 6.1 and 6.2), and the exact quotient by availability masks, the forbidden-factor description of the masks, their count and the backward transfer for site percolation (Lemmas 7.1, 7.2, 7.3 and 7.5). These are also pen-and-paper proofs; they reduce each inequality to a finite integer computation.
3. **Primary verifiers (Propositions 5.3, 6.3 and 7.6).** `contact_verify.py` with `dotmax.cpp` (160 lines), `bond_verify.cpp` (97 lines), and `site_verify.py` with `site_transfer.cpp` (201 lines), together with `certificate.py` (81 lines), which expands the bond and site certificates. Checking this part means reading these programs against Sections 5--7.
4. **Independent verifiers and controls (Section 8).** The clean-room verifiers under `independent/` (about 2,600 lines in the verifiers proper and about 4,000 with their oracles and self-tests, written without access to the production code), the small-window calibrations, the obstruction lemma (Lemma 8.1) and the negative controls.

Parts 1--3 carry the proof; part 4 repeats part 3 with different code. Selecting `"all"` means the submitter has followed parts 1--3. If the submitter has followed only some of them, select `"some"` and name those parts in `provenance`.

## Abstract (plain text and MathJax ready)

We prove the strict lower bounds $\lambda_c(\mathbb{Z}) > 1.59$ for the critical infection rate of the nearest-neighbour contact process on the integers, $p_c^{\mathrm{bond}} > 5247/8192 = 0.6405029296875$ for oriented bond percolation and $p_c^{\mathrm{site}} > 0.7004$ for oriented site percolation on the square lattice with two forward neighbours. The previous rigorous lower bounds were $1.5517$ (Sudbury, 2001), $0.636893$ and $0.6967$ (Couronné, 2025); Finch lists $0.6383$ and $0.6977$ for the two percolation thresholds. In each model the process started from a half-line dominates the process started from the origin. Declaring occupied every site farther than a fixed distance behind the rightmost occupied site preserves this domination and turns the right edge into a Markov additive process driven by a chain on finitely many words. If the expected change of the right edge plus a bounded potential of the word is strictly negative in every state, a martingale estimate shows that the process started from the origin dies out. We construct such potentials for windows of $33$, $32$ and $31$ sites. For the contact process, a rank-$56$ factored potential with a correction depending on the $14$ sites nearest the edge is checked on all $2^{32}$ states in exact integer arithmetic. For bond percolation, a factored potential is refined by two applications of an upward-rounded integer transfer operator, and a third application proves the inequality on all $2^{31}$ states. For site percolation, rows with the same set of available sites have the same transition law; this reduces the $2^{30}$ words to $15{,}346{,}786$ words without the factor $010$, on which a backward transfer checks the inequality. Clean-room verifiers, written without access to the production code, reproduce all three certificates.

## AI disclosure and provenance notes

Use the following text when completing Hexagon's AI disclosure fields (`authorshipMode`, `humanUnderstanding`, `provenance` if `humanUnderstanding` is `"some"`, and `aiSystems`). It is consistent with Section 9.4 of `main.tex`.

### Nature of work

Original mathematical research: a right-edge domination by finite windows and a martingale extinction criterion for the one-dimensional contact process and for oriented bond and site percolation on the square lattice, combined with exhaustive exact-integer certificates at $\lambda = 159/100$, $p = 5247/8192$ and $p = 1751/2500$.

### Role of AI in mathematical discovery and computation

An orchestrating agent running Gemini 4 Neon set the targets and coordinated the work. A coding and reasoning agent running `gpt-6.2-astra` through the Codex CLI developed the right-edge argument, the three certificate constructions, the production verifiers and the certificates, and compiled the prior-work survey. Separate Claude Opus 5.5 sessions wrote the clean-room verifiers of Section 8 without access to the production code, reviewed the argument, checked the bibliography, and drafted the LaTeX manuscript. A separate `gpt-6.1-terra` session audited the finished manuscript.

### Role of human contributor

The human contributor directed the research program, approved the publication scope, and takes responsibility for the submission. The human submitter selects the accurate `authorshipMode` and `humanUnderstanding` (supplying `provenance` if `"some"`) and attests the four required confirmations before deposit. No independent human peer review has been performed yet.

### Verification and correctness assurance

- Primary verifiers, recorded in the repository at the pinned commit: the largest contact numerator over all $2^{32}$ states is $-66{,}133{,}412{,}266$ over $5 \cdot 10^{13}$; the three bond passes over all $2^{31}$ states have maxima $3926$, $594$ and $-112$ in units of $10^{-6}$; the site upper bound over all $15{,}346{,}786$ mask classes is at most $-61{,}266 / 10^{9}$.
- Clean-room verifiers, recorded in the repository at the pinned commit: the same contact maximum, located at $z = 2{,}148{,}073{,}472$; bond maxima $3921$, $587$ and $-119$ (finer rounding); site maximum $-501{,}987{,}096 / (8.192 \cdot 10^{12})$ at the mask $2{,}003{,}230{,}175$.
- Negative controls, recorded in the repository: contact with $f \equiv 0$ is rejected with maximum $+872{,}354{,}419{,}521$; bond from the zero potential fails with maxima $174{,}294$, $130{,}236$, $107{,}422$, and at $p = 5300/8192$ with $156{,}793$; site with one unit of $h$ removed at the worst mask is rejected with $+8{,}191{,}471{,}339{,}526 / (8.192 \cdot 10^{12})$; the bond self-test passes $224$ cases and detects $5$ broken builds; the site self-test passes $222$ checks and detects $14$ mutants.
- Re-run for this manuscript from the pinned commit (at most 5 s each; Python 3.12.3, NumPy 1.26.4): `independent/prefix.py selftest` prints `selftest ok`; the contact calibration at $L = 18$, $\lambda = 7759/5000$ has negative drift in all $131{,}072$ rows, maximum $-0.005321455643$; the bond calibration at $L = 10$, $p = 1979/3125$ has negative drift in all $512$ rows, maximum $-0.000002684208$; the bond control at $p = 63329/100000$ has positive drift in all $512$ rows, minimum $+0.000005474046$; `controls/contact_head.py` prints the numerators $11{,}547{,}329{,}159$ (without $f$) and $-512{,}414{,}147{,}383$ (with $f$) over $5 \cdot 10^{13}$. All agree with Sections 5.4 and 8 of `main.tex`.
- Not re-run for this manuscript: the full-size primary and independent verifiers (the full bond check needs about 26 GiB of memory and an 8 GiB temporary file) and the self-tests of the independent verifiers. Their results above are taken from the repository records at the pinned commit.
- Trust boundary: all decisions use signed integer arithmetic. The only floating-point arithmetic is in the independent contact verifier, which checks before use that every product and partial sum is an exactly representable integer. The certificate construction needs no trust.
- Every BibTeX entry was checked against Crossref (DOI, title, authors, journal, volume, issue, pages, year) and, where an arXiv version exists, the arXiv API (identifier, title, authors).
- Formalization status: computer-assisted proof with exhaustive exact-integer certificates. Not formalized in Lean or another interactive proof assistant.

## Source archive for Hexagon upload (ZIP-only)

Hexagon OpenAPI `v1.13.0-beta` (`UploadRequest.properties.kind` and `/expand`) accepts a **ZIP-only** source archive (`.zip`), rejects nested archives (`.npz`, `.gz`, `.xz`), and limits `anc/` to the extensions `.json`, `.jsonl`, `.csv`, `.tsv`, `.yaml`, `.yml`, `.log` (data) and `.py`, `.sage`, `.gp`, `.m2`, `.magma`, `.gap` (scripts), with a 4 MiB per-file limit for textual/ancillary files.

Accordingly, Section 9.1 of `main.tex` aligns the archive strictly with Hexagon's ingest rules:

1. `main.tex`
2. `references.bib`
3. `anc/` containing **only the 15 Python verification scripts (`.py`)**, in the repository layout (every file `< 25 KiB`, zero nested archives, 100% accepted `.py` extension).

All C++ kernels (`.cpp`), compressed small-window controls (`.txt.gz`), and compressed certificates (`contact.npz`, `bond.npz`, `site.npz`) reside at the pinned public repository commit `0a3982b742a45f411e620e2111b2dc11e8a229ff`.
Both LaTeX source files use only standard TeX Live packages and pure-ASCII text, with no image files.

Save the following commands as a script and run it with `bash` from the repository root to build `oriented-percolation-contact-bounds.zip` (and check all 15 SHA-256 digests):

```bash
set -euo pipefail
commit=0a3982b742a45f411e620e2111b2dc11e8a229ff
exp=experiments/oriented-percolation-contact-bounds
rm -rf build && mkdir -p build/pinned build/zip/anc
git archive "$commit" "$exp" | tar -x -C build/pinned
cp papers/oriented-percolation-contact-bounds/main.tex papers/oriented-percolation-contact-bounds/references.bib build/zip/
anc="$PWD/build/zip/anc"
(cd "build/pinned/$exp" && cp --parents \
  certificate.py contact_verify.py site_verify.py \
  controls/contact_head.py \
  independent/prefix.py \
  independent/contact/reference.py independent/contact/selftest.py independent/contact/verify.py \
  independent/bond/npz_to_raw.py independent/bond/oracle.py independent/bond/selftest.py \
  independent/site/mutate_cert.py independent/site/oracle.py independent/site/selftest.py independent/site/verify_site_drift.py \
  "$anc")
test "$(find build/zip/anc -type f | wc -l)" -eq 15
test -z "$(find build/zip/anc -type f ! -name '*.py')"
test -z "$(find build/zip/anc -type f -size +4194303c)"
(cd build/zip/anc && sha256sum --check --strict --quiet) <<'EOF'
c1d6113cb13294e8d275a61c31c40669585c5fb7dbd80b95b00d239071a00148  certificate.py
7b9ece45be369b95a5d012d197fd59ac507b70ff2fcc8ac36b73ddea96dbf3b8  contact_verify.py
39c1de1063835e87df06f830e982b2931b8291b637eb3f77b7a757d01b6325bc  site_verify.py
85d184969562c86bb66ce80f3785967a11dfa04a55f83ec9aa53830a82bd1f8e  controls/contact_head.py
b8d2d6c9ff38bae463b233d9cf59fc8f781d31974eb23a1301edd851b3d05177  independent/prefix.py
eef15ef09cfeec7a5c8bba17b2beb2f40eab87e80d853a7d0cff354c6603ffff  independent/contact/reference.py
1312220eb7e231ad6fe928454116185d5aab52ffa6456fd1f566173667d5d77e  independent/contact/selftest.py
8bfa3eaf82263a1dbce654264aceb5f88d4130be70d3f71ff8a3977444247c80  independent/contact/verify.py
270efdcfbe161ca4baa7e985ca7d1da1ce5a9c6ac4f6c9f15d87c06897877906  independent/bond/npz_to_raw.py
fd76c61a92015804ff7bb597389cdef70a34ce99f1ddc515f5b137518025866b  independent/bond/oracle.py
215bd0a63eca70f1a99d48b5b7c51cab5ae6e7f9b2946bbf243a8101d6f7ea32  independent/bond/selftest.py
16750d8f0986692e6b4ed9a31330573bf6660e36c8366179b1702e4251c32642  independent/site/mutate_cert.py
3b82216bf4bd6014f4f0a49fd4af601519caa6cdfaaf019bb9668cad9ce2e2f8  independent/site/oracle.py
b9b8c7e8385ca3829c66bc1bd93a0db03052e5ddb6266e3f2d6b83750cacf977  independent/site/selftest.py
061ba81cddf89ba3b9dc7b6066d0a3897ca2a0930b7dea62cd296e57fa6c84bd  independent/site/verify_site_drift.py
EOF
(cd build/zip && python3 -m zipfile -c ../../oriented-percolation-contact-bounds.zip main.tex references.bib anc)
```

Ancillary files (`anc/`, 15 `.py` scripts), with their bytes and SHA-256 digests at the pinned commit:

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| `certificate.py` | 3,279 | `c1d6113cb13294e8d275a61c31c40669585c5fb7dbd80b95b00d239071a00148` |
| `contact_verify.py` | 5,444 | `7b9ece45be369b95a5d012d197fd59ac507b70ff2fcc8ac36b73ddea96dbf3b8` |
| `site_verify.py` | 1,875 | `39c1de1063835e87df06f830e982b2931b8291b637eb3f77b7a757d01b6325bc` |
| `controls/contact_head.py` | 1,478 | `85d184969562c86bb66ce80f3785967a11dfa04a55f83ec9aa53830a82bd1f8e` |
| `independent/prefix.py` | 20,269 | `b8d2d6c9ff38bae463b233d9cf59fc8f781d31974eb23a1301edd851b3d05177` |
| `independent/contact/reference.py` | 2,916 | `eef15ef09cfeec7a5c8bba17b2beb2f40eab87e80d853a7d0cff354c6603ffff` |
| `independent/contact/selftest.py` | 11,127 | `1312220eb7e231ad6fe928454116185d5aab52ffa6456fd1f566173667d5d77e` |
| `independent/contact/verify.py` | 20,667 | `8bfa3eaf82263a1dbce654264aceb5f88d4130be70d3f71ff8a3977444247c80` |
| `independent/bond/npz_to_raw.py` | 3,238 | `270efdcfbe161ca4baa7e985ca7d1da1ce5a9c6ac4f6c9f15d87c06897877906` |
| `independent/bond/oracle.py` | 5,080 | `fd76c61a92015804ff7bb597389cdef70a34ce99f1ddc515f5b137518025866b` |
| `independent/bond/selftest.py` | 15,756 | `215bd0a63eca70f1a99d48b5b7c51cab5ae6e7f9b2946bbf243a8101d6f7ea32` |
| `independent/site/mutate_cert.py` | 2,298 | `16750d8f0986692e6b4ed9a31330573bf6660e36c8366179b1702e4251c32642` |
| `independent/site/oracle.py` | 6,993 | `3b82216bf4bd6014f4f0a49fd4af601519caa6cdfaaf019bb9668cad9ce2e2f8` |
| `independent/site/selftest.py` | 16,235 | `b9b8c7e8385ca3829c66bc1bd93a0db03052e5ddb6266e3f2d6b83750cacf977` |
| `independent/site/verify_site_drift.py` | 13,386 | `061ba81cddf89ba3b9dc7b6066d0a3897ca2a0930b7dea62cd296e57fa6c84bd` |

Repository-only files (not in `anc/` due to Hexagon's extension and nested-archive rules; archived in the public repository at commit `0a3982b742a45f411e620e2111b2dc11e8a229ff`):

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| `dotmax.cpp` | 1,108 | `5f93880a846f260f53789002bc1afa6c30c7e2065f9919c57b2e8e346feb7916` |
| `bond_verify.cpp` | 3,375 | `3356f55e03bb2ddca4a05c201ce3f7ef7f2e0a4ef460a3fd057e4333494c97ee` |
| `site_transfer.cpp` | 5,112 | `8fd017b477244a6299955a3ec15bf292f0f01a5c0f17771d1c05f6de47bdca3a` |
| `independent/contact/engine.cpp` | 15,788 | `1a5bcd23a86265bef0bb0b0ccd8b20b7822a110484e4e70604bd5ca862fae0e3` |
| `independent/bond/bond_edge_verify.cpp` | 27,986 | `2f1a05debc1fe74622d9ad1ca9c4884f93ed32a9e6ec24efd1ece7d1417a7a47` |
| `controls/contact-fixed.txt.gz` | 670,895 | `0fe2a62644d37ae0ab9b997c7e9fd038df8b89e687aac6a7e347be17c8e126a2` |
| `controls/bond-fixed.txt.gz` | 2,846 | `b690ef52ae3d530f9467196234a956a06cb770d6d73b5759422ae0438e162d9b` |
| `controls/bond-negative.txt.gz` | 2,861 | `180f1e29148599b0aef1fd8bc877788ee70a99b45b180ec433507e7ae28b15b1` |
| `certificates/contact.npz` | 50,125,070 | `dfa2894c8408a356701393a917b66ccdf75002d9d5952a62a49a363bbe92ee39` |
| `certificates/bond.npz` | 34,856,399 | `d5c55ab1f12c500d741e70ded2fc4194f9a4dcab86a087b0b632672f4c3adb18` |
| `certificates/site.npz` | 2,989,014 | `c04e83f06b6922effd2060a7eafcbffb2167c9f09a5f7e81e384e9eb1b7dd479` |

## Pre-upload checklist

- [x] Author display name (`Toru Tanaka`) and ORCID iD (`0009-0000-1892-9641`) set in `main.tex` (`\author{...}`) and in this sheet.
- [x] Static checks of the LaTeX source: balanced braces, environments and math delimiters; every `\ref` resolves to a label and every `\cite` to a BibTeX entry; every BibTeX entry is cited; pure ASCII in `main.tex` and `references.bib`.
- [x] Compiled `main.tex` from the exact upload ZIP with TeX Live 2023 (`pdflatex main && bibtex main && pdflatex main && pdflatex main`): 18 pages, US Letter, zero errors, zero LaTeX or package warnings, zero undefined citations or references, zero overfull or underfull boxes; visually inspected key rendered pages including Tables 1--3, Lemmas 3.3 and 4.5, Section 9.1--9.4, and References.
- [x] Cross-vendor audited `main.tex`, `references.bib`, and `SUBMISSION.md` with `gpt-6.1-terra`; fixed the off-by-one tail index ($j \ge L + 1$) in Lemma 3.3 and Lemma 4.5 and verified the fixed Lemma 4.5 identity numerically across all $L \in \{2, 3, 4\}$ bond and site words.
- [x] Re-ran the small-window checks from the pinned commit (`independent/prefix.py selftest`, the two calibrations, the bond control and `controls/contact_head.py`); all outputs agree with Sections 5.4 and 8.
- [ ] Optional: re-run the full-size primary and independent verifiers at the pinned commit (Section 9.2 of `main.tex`; the bond check needs about 26 GiB of memory) and the self-tests of the independent verifiers.
- [x] Checked every BibTeX entry against Crossref and arXiv metadata.
- [x] Confirmed that `https://github.com/tomato414941/truth-mines` is public and that the pinned commit holds `contact.npz`, `bond.npz`, `site.npz`, the C++ kernels, and the compressed controls with the sizes and SHA-256 digests listed above.
- [x] Confirmed zero personal file paths, private emails, hostnames, or internal workspace identifiers in `main.tex`, `references.bib`, this sheet and the 15 ancillary `.py` files.
- [x] Checked Hexagon OpenAPI `v1.13.0-beta` (`UploadRequest.properties.kind` and `/expand`): `anc/` contains only `.py` files (`< 25 KiB` each), with zero `.npz`/`.gz`/`.cpp`/`.md` files and zero nested archives.
- [x] Prior-art search current as of 2026-12-03 (`experiments/oriented-percolation-contact-bounds/prior-work.md`).
- [ ] Confirm the complete `aiSystems` list (the experiment commit carries no co-author trailer).
- [ ] Populate all Hexagon `SubmissionMetadata` fields: `license: "CC BY 4.0"`, `mscCodes: ["60K35", "82C22", "82C43", "60J27", "65G20"]`, `authorshipMode`, `humanUnderstanding` (plus `provenance` if `"some"`), `aiSystems`, and the four confirmations (`correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`).
- [ ] Upload the pre-built ZIP archive (`oriented-percolation-contact-bounds.zip`, 72 KB) to `https://hexagonmath.org`.
