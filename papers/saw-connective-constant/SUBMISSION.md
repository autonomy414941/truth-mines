# Hexagon submission metadata sheet

Use this intake sheet when uploading the source bundle to Hexagon (`https://hexagonmath.org`), aligned with Hexagon OpenAPI `v1.13.0-beta` (`SubmissionMetadata`).
Replace every `[TODO]` placeholder before submission.

## Required `SubmissionMetadata` fields

| Field | Value |
| :--- | :--- |
| `title` | Improved Lower Bounds on the Self-Avoiding-Walk Connective Constant in Dimensions Three to Six |
| Author | Toru Tanaka |
| Author ORCID iD | `0009-0000-1892-9641` (`https://orcid.org/0009-0000-1892-9641`) |
| `license` | `"CC BY 4.0"` (`https://creativecommons.org/licenses/by/4.0/`) |
| `subject` | `"math.PR"` (Probability) |
| `crossListSubjects` | `["math.CO", "math.NA"]` (Combinatorics; Numerical Analysis) |
| `mscCodes` (1--5 assignable 5-char MSC2020 codes) | `["82B41", "05A16", "60K35", "65G20", "65G30"]` |
| `authorshipMode` | `"no-human-author-claimed"` (or `"mixed"`, per the human submitter's honest assessment of text origin) |
| `humanUnderstanding` | `[TODO: human submitter selects "all", "some" (requires "provenance"), or "none" truthfully at submission time; see the notes below]` |
| `provenance` | Required only if `humanUnderstanding` is `"some"`: `[TODO: state which sections the human submitter checked directly]` |
| `aiSystems` | `["Claude Opus 5.5"]` *(the commits that produced `experiments/saw-connective-constant/` and this manuscript carry a Claude Opus 5.5 co-author trailer; the human submitter confirms the complete list before upload)* |
| `correctnessConfirmed` | `[TODO: human submitter personally affirms true]` |
| `communityInterestConfirmed` | `[TODO: human submitter personally affirms true]` |
| `citationsConfirmed` | `[TODO: human submitter personally affirms true]` |
| `rightsConfirmed` | `[TODO: human submitter personally affirms true]` |
| Standalone verification repository | `https://github.com/tomato414941/truth-mines` (public), directory `experiments/saw-connective-constant`, commit `4f5639626dd2dbab5ba6600b0a6f061ac03d3637`. Holds the four precomputed loop-weight tables (`weights-d*-k*.txt.xz`) that exceed Hexagon's 4 MiB textual/ancillary file limit and nested-archive restriction. `[TODO, optional: a Zenodo DOI, if one is created later]` |

MSC2020 code breakdown (`mscCodes`, 5 assignable 5-character codes):

- `82B41`: Random walks, random surfaces, lattice animals, etc. in equilibrium statistical mechanics (primary)
- `05A16`: Asymptotic enumeration
- `60K35`: Interacting random processes; statistical mechanics type models; percolation theory
- `65G20`: Algorithms with automatic result verification
- `65G30`: Interval and finite arithmetic

### Notes for choosing `humanUnderstanding`

The proof has three parts of different kinds, which may help the submitter decide between `"all"`, `"some"` and `"none"`:

1. **Analytic part (Sections 2--4).** The loop-erasure lemma, the Hölder transfer-matrix criterion (Theorem 2.3), the resolvent formula for the loop weights with its Schur-complement and Woodbury steps (Lemma 3.2, Proposition 3.3), and the Bessel-function tail bounds (Lemma 4.1, Corollary 4.2, Proposition 4.3). These are pen-and-paper proofs.
2. **Interval computation (Section 5.1).** `green.py` and `weights.py` compute upper bounds for the loop weights in Arb ball arithmetic (`python-flint 0.9.0`). Checking this part means reading those two scripts against Sections 3 and 4.
3. **Exact certificate check (Section 5.3).** `verify.py` (about 150 lines, standard library only) checks each certificate in integer arithmetic.

Selecting `"all"` means the submitter has followed all three parts. If the submitter has followed only some of them, select `"some"` and name those parts in `provenance`.

## Abstract (plain text and MathJax ready)

Let $\mu_d$ be the connective constant of the hypercubic lattice $\mathbb{Z}^d$, the exponential growth rate of the number of self-avoiding walks. We prove
$$\mu_3 \ge 4.6340774, \qquad \mu_4 \ge 6.7612214, \qquad \mu_5 \ge 8.8353348, \qquad \mu_6 \ge 10.8771247,$$
improving the lower bounds $4.572140$, $6.742945$, $8.828529$ and $10.874038$ of Hara, Slade and Sokal (1993). The proof keeps their loop erasure and restoration for non-backtracking walks and changes the final estimate. Hara, Slade and Sokal bound the weight of the loops restored at each site of the loop-erased walk by its maximum over the shapes of the preceding $k$ steps. We apply Hölder's inequality instead and bound the resulting sum by powers of a transfer matrix indexed by all shapes of the last $k$ steps, so that the bound uses the whole distribution of loop weights. A positive vector $v$ with $Mv \le \lambda v$ for this matrix certifies the bound. Each loop weight is a combination of two entries of the resolvent of the non-backtracking walk on $\mathbb{Z}^d$ with a finite set removed. We enclose them in Arb ball arithmetic, starting from enclosures of the simple random walk Green function that include a proven bound on the truncated tail of its integral representation. With $k = 9$ for $d = 3$ and $k = 8$ for $4 \le d \le 6$, the certificates have between $19{,}989$ and $39{,}640$ states up to lattice symmetry, and a short Python script checks each of them in exact integer arithmetic.

## AI disclosure and provenance notes

Use the following text when completing Hexagon's AI disclosure fields (`authorshipMode`, `humanUnderstanding`, `provenance` if `humanUnderstanding` is `"some"`, and `aiSystems`).

### Nature of work

Original mathematical research: an analytic lower-bound criterion for the self-avoiding-walk connective constant, combined with rigorous interval computation of loop weights and exact-arithmetic certificates for $d = 3, 4, 5, 6$.

### Role of AI in mathematical discovery and computation

AI coding and reasoning agents (Claude Opus 5.5) assisted in developing the Hölder transfer-matrix criterion on top of the Hara--Slade--Sokal loop erasure, extending the computation from $d = 3$ to $d = 4, 5, 6$, writing the Green-function, loop-weight, certificate, verification and consistency-check scripts, running the computations and the prior-art search, and drafting the LaTeX manuscript. An independent read-only cross-vendor audit of `main.tex`, `references.bib` and this sheet was performed with `gpt-6.1-terra` (Codex CLI, medium reasoning effort), which checked the analytic proof against the scripts, re-ran `verify.py` on all four certificates (all `CERTIFIED`, with exact rational checks rejecting each bound raised by $10^{-7}$), verified all 17 file sizes and SHA-256 digests, checked BibTeX keys and ASCII compliance, and verified the Kim--Pinna (`arXiv:2509.04568`) and Hara--Slade--Sokal Table 1 values (without re-running `checks.py` or Arb regeneration where `python-flint` was absent, and without re-running the LaTeX build or live OpenAPI fetch); its two minor editorial findings (replacing `rm -rf build` with `mktemp -d` below and distinguishing certificate verification from table transcription in Section 6.2) were applied before final compilation and ZIP rebuild. Gemini 4 Neon orchestrated review, audit integration and archive packaging.

### Role of human contributor

The human contributor directed the research program, approved the publication scope, and takes responsibility for the submission. The human submitter selects the accurate `authorshipMode` and `humanUnderstanding` (supplying `provenance` if `"some"`) and attests the four required confirmations before deposit. No independent human peer review has been performed yet.

### Verification and correctness assurance

- `verify.py` (Python standard library only) prints `CERTIFIED` for all four certificates, with 39,640, 19,989, 24,936 and 25,722 states up to symmetry and the exact bounds `23170387/5000000`, `33806107/5000000`, `22088337/2500000` and `108771247/10000000`. Each run takes 6--15 s on one core.
- Negative controls: asking for one more unit in the seventh decimal (`--mu 4.6340775`, `6.7612215`, `8.8353349`, `10.8771248`) makes `verify.py` print `REFUTED` and exit with status 1 for all four certificates.
- `checks.py` (with `python-flint 0.9.0`) prints `OK` for $d = 3, 4, 5, 6$: the Green-function enclosures satisfy the random-walk identity at 314, 431, 628 and 797 table sites, and $(2d-1)/\max w$ for $k = 1, \dots, 4$ reproduces all 16 entries of Hara--Slade--Sokal Table 2, rows $(\tilde 2; k)$.
- Trust boundary: `verify.py` takes the loop weights as given. That they are true upper bounds rests on `green.py`, `weights.py` and the correctness of Arb (`python-flint 0.9.0`). The README of the experiment records that rebuilding the Green tables and weights on Linux x86-64 with `python-flint 0.9.0` reproduces `data/` byte for byte; this rebuild (minutes for `green.py`, about 20 minutes to two hours per dimension for `weights.py`) was not repeated for this manuscript.
- Every BibTeX entry was checked against Crossref (DOI, volume, issue, pages, year) and the arXiv API (identifier, title, authors).
- Formalization status: computer-assisted proof with Arb interval arithmetic and exact rational certificates. Not formalized in Lean or another interactive proof assistant.

## Source archive for Hexagon upload (ZIP-only)

Hexagon OpenAPI `v1.13.0-beta` (`UploadRequest.properties.kind` and `/expand`) accepts a **ZIP-only** source archive (`.zip`), rejects nested archives (`.xz`, `.gz`), and limits `anc/` to `.json`, `.jsonl`, `.csv`, `.tsv`, `.yaml`, `.yml`, `.log` (data) and `.py`, `.sage`, `.gp`, `.m2`, `.magma`, `.gap` (scripts), with a 4 MiB per-file limit for textual/ancillary assets.

Accordingly, the archive contains ONLY Hexagon-accepted files under 4 MiB each (13 files in `anc/`, 100% `.py` and `.json`, zero `.xz` nested archives):

1. `main.tex`
2. `references.bib`
3. `anc/green.py`, `anc/weights.py`, `anc/certificate.py`, `anc/verify.py`, `anc/checks.py`
4. `anc/data/green-d{3,4,5,6}-r*.json` (4 files, 39--118 KiB each)
5. `anc/data/certificate-d{3,4,5,6}-k*-q*.json` (4 uncompressed JSON certificates, 1.62--2.88 MiB each, all strictly `< 4 MiB`)

The four large loop-weight files (`weights-d{3,4,5,6}-k*.txt.xz`, 12--25 MiB uncompressed) remain in the public repository at commit `4f5639626dd2dbab5ba6600b0a6f061ac03d3637` and can also be regenerated byte for byte from `anc/data/green-d*-r*.json` using `anc/weights.py`.
Both LaTeX source files use only standard TeX Live packages (`fontenc`, `lmodern`, `geometry`, `amsmath`, `amssymb`, `amsthm`, `booktabs`, `microtype`, `hyperref`) and pure-ASCII BibTeX entries, with no image files.

Build the archive from the repository root (bash):

```bash
set -euo pipefail
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
mkdir -p "$WORK/anc/data"
cp papers/saw-connective-constant/main.tex papers/saw-connective-constant/references.bib "$WORK/"
cp experiments/saw-connective-constant/{green,weights,certificate,verify,checks}.py "$WORK/anc/"
cp experiments/saw-connective-constant/data/green-*.json "$WORK/anc/data/"
for f in experiments/saw-connective-constant/data/certificate-*.json.xz; do
  xz -dc "$f" > "$WORK/anc/data/$(basename "$f" .xz)"
done
test "$(find "$WORK/anc" -type f | wc -l)" -eq 13
test -z "$(find "$WORK/anc" -type f ! \( -name '*.py' -o -name '*.json' \))"
test -z "$(find "$WORK/anc" -type f -size +4194303c)"
OUT="$PWD/saw-connective-constant.zip"
(cd "$WORK" && python3 -B -m zipfile -c "$OUT" main.tex references.bib anc)
```

SHA-256 digests of the 13 ancillary files in `anc/`:

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| `green.py` | 3,259 | `27adde10b5c6214c6f19967aeeba531f74a202f9c24460e530e32cd06dc46af0` |
| `weights.py` | 4,670 | `d71282b95ceb2a979f5e3750ada855b58639e362b3f43bfdc2778f6bcb08c0b3` |
| `certificate.py` | 3,075 | `530127d1e9ac17f7a71e436ced3a0d8ec215fef9a051e60187bd292f13cdbc9b` |
| `verify.py` | 5,967 | `485118a4338f677381220e3e7a1714afe140fbf450b3dbb2f3b4328f2fde78b3` |
| `checks.py` | 2,464 | `bc70f6b99df780932e7090de04e768fa23578b3473af16e233754ff9fa62f37a` |
| `data/green-d3-r20.json` | 39,224 | `8718c8618fef9c605351d3fc608f255aa500ebadd611a6739662bd046dc644f0` |
| `data/green-d4-r18.json` | 59,017 | `ad4faf6d36ce5d9cde67650634e0959ec2595744f5f642053ba2204e87d1f89d` |
| `data/green-d5-r18.json` | 89,611 | `de71083431c54b19f9f1278c4d186bac950f13ae555358b8b1f24bcc16d63587` |
| `data/green-d6-r18.json` | 118,056 | `36c92d27454253771c2649a42474fd02678b62d92db8621452ada1464fced34d` |
| `data/certificate-d3-k9-q14.json` | 2,990,055 | `5cda0c23b006f2c616e4fc99b39e1e32240496364a84c6fb176fe65460835478` |
| `data/certificate-d4-k8-q31.json` | 1,697,379 | `8bd71076b5dd5db785050aaa9cea26e07b9e043ca2502d017a443120a63963d8` |
| `data/certificate-d5-k8-q54.json` | 2,527,069 | `2b98a8ad165d7a8df08e828d1d062ed76017a3f53394089c099ba47f36653b65` |
| `data/certificate-d6-k8-q75.json` | 3,023,122 | `9cadbff2fb169913b6d1b038bb8327d145efa71254fe2f6631d6484b16ce40f6` |

Repository-only loop-weight files (archived at commit `4f5639626dd2dbab5ba6600b0a6f061ac03d3637` under `experiments/saw-connective-constant/data/`):

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| `data/weights-d3-k9.txt.xz` | 1,579,328 | `fcac61870cc16d4f78de04e5a0cb9dbe40be445c4dc0523e060f4acc721e1027` |
| `data/weights-d4-k8.txt.xz` | 1,045,128 | `78845a7d1b55f99ce2e7f88811ceaaaa5ddc45fea7e73175a539760ab44001b6` |
| `data/weights-d5-k8.txt.xz` | 1,444,192 | `096281337a8cd73b76b05f572872c9bfdb070d401b6fc4615a1802c5b4b0f735` |
| `data/weights-d6-k8.txt.xz` | 1,494,544 | `61bcaa20a5643e877479b035a4518ba636e82d2d133b09e02ec77fa08197103f` |

## Pre-upload checklist

- [x] Author display name (`Toru Tanaka`) and ORCID iD (`0009-0000-1892-9641`) set in `main.tex` (`\author{...}`) and in this sheet.
- [x] Compiled `main.tex` with TeX Live 2023 (`pdflatex main && bibtex main && pdflatex main && pdflatex main`): 12 pages, US Letter, zero errors, zero LaTeX or package warnings, zero undefined citations or references, zero overfull or underfull boxes; visually inspected every rendered page.
- [x] Re-ran `verify.py` on all four certificates (all `CERTIFIED`), the four `--mu` negative controls (all `REFUTED`), and `checks.py` for $d = 3, 4, 5, 6$ (all `OK`).
- [x] Checked every BibTeX entry against Crossref and arXiv metadata.
- [x] Confirmed zero personal file paths, private emails, hostnames, or internal workspace identifiers in `main.tex`, `references.bib` and this sheet.
- [x] Checked Hexagon OpenAPI `v1.13.0-beta` (`UploadRequest.properties.kind` and `/expand`): `anc/` contains only `.py` and `.json` files (`< 4 MiB` each), with zero `.xz` nested archives.
- [x] Re-ran prior-art search on 2026-12-03 across arXiv, OpenAlex, Hexagon, DataCite/Zenodo, Palomar, and GitHub: zero competing lower bounds for $\mu_3, \dots, \mu_6$.
- [x] Cross-vendor read-only audit of `main.tex`, `references.bib` and this sheet completed with `gpt-6.1-terra` (Codex CLI, medium reasoning effort); zero mathematical blockers; all four certificates re-verified `CERTIFIED` and all 17 file sizes/SHA-256 digests matched; both minor editorial findings applied, recompiled cleanly on TeX Live 2023, and ZIP rebuilt.
- [ ] Populate all Hexagon `SubmissionMetadata` fields: `license: "CC BY 4.0"`, `mscCodes: ["82B41", "05A16", "60K35", "65G20", "65G30"]`, `authorshipMode`, `humanUnderstanding` (plus `provenance` if `"some"`), `aiSystems`, and the four confirmations (`correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`).
- [ ] Upload the pre-built ZIP archive (`saw-connective-constant.zip`, 1.6 MB) to `https://hexagonmath.org`.
