# Conway Thrackle Audit Workspace (branch `conway-thrackle-audit`, no PR)

Independent audit of the external `brian-egra/conway-thrackle-50-41` SAT census
and new refutations of `DB(6,14,0) = C6 vee C14` / `DB(8,12,0) = C8 vee C12`,
prepared for the `conway-thrackle` problem card. This branch makes **no Lean
claim** and is not a submission: it preserves reproducible computation for the
next worker. Large CNF/DRAT artifacts are deliberately not committed; exact
final CNFs are reconstructible from `upstream/` encoder + laws (hash-pinned),
`results/seed_*.txt`, and per-job learned-pair JSONs in `results/`.

## Layout

- `cyc.c` — from-scratch enumerator of signed thrackle maps of `C_n`
  (dart/rotation face tracing). `gcc -O2 -std=c11 -o cyc cyc.c && ./cyc 6`
  reproduces the `C_6` census: 16 genus-0 maps, face multisets
  `(3^8,8^3)x4, (3^5,4^3,7^3)x8, (3^2,4^6,6^3)x4` (`results/c6dump.txt`).
- `anneal.c` — simulated-annealing musquash finder for `C_n`
  (`results/anneal_found.txt`: `C_7 x2, C_8 x1`).
- `audit_diff.py` — independent genus evaluator + differential test vs upstream
  `eval_map_genus` (40,224 evaluations, 0 mismatches; `C_5` exhaustive).
- `audit_sound.py` — exhaustive reclassification of all 88,398 4-edge template
  states with the independent evaluator + clause-soundness check.
- `audit_transfer.py`, `audit_transfer2.py` — genus-0 patterns (independent)
  must satisfy every `FourEdgeCNFBuilder` clause incl. lazy `4K_2` (32 patterns, 0 violations).
- `audit_iso.py` — canonical map codes: 16 `C_6` maps form 3 classes (4/8/4).
- `cegar2.py` — lazy-`4K_2` CEGAR driver (system `cadical` + Python LUT +
  `drat-trim` verification; no PySAT/fast_lut). Supports seed clauses pooled
  across cubes of the same graph.
- `decode_model.py` — decode a terminal SAT model to a pattern + independent genus.
- `upstream/` — verbatim external files (MIT, github.com/brian-egra/conway-thrackle-50-41):
  `thrackle_encoder.py`, `extract_4edge_laws.py`, `laws_4edge.json`
  (SHA-256 `2ae9ef5721a65ceb31694ea025362db3b5c15094af711a100148a5568d400b17`),
  `manifest.json`. Regeneration `python3 upstream/extract_4edge_laws.py` reproduces
  the laws file byte-identically (run where `thrackle_encoder` imports resolve).

## Verified endpoints (this turn)

- `DB(6,6,0)`: rebuilt CNF SHA-256 `2cde3d023e7553f9a7d086e31f2c509cf3006857d470a6ef7518cb6ab9e7db09`
  = upstream manifest; own CaDiCaL proof and upstream bundled core
  (`54cdba0c...c3e1d`, from `proofs_n_le_14.tar.xz`) both `drat-trim VERIFIED`.
- `DB(6,8,0)`: upstream final CNF reconstructed from base + 112 pair indices,
  SHA-256 `f65b195117b2a6cc1a4f0b936b6fa7a7d05e7d7f81ee6e89cf0dc2229818f510` = manifest;
  upstream core (`390fa301...2dfd`) `drat-trim VERIFIED`; independent CEGAR
  refutations also `UNSAT-VERIFIED` (100 / 445 learned clauses by selection rule).
- `DB(6,14,0)` / `DB(8,12,0)` (new, `n=19`): UNFINISHED at turn cutoff
  (no verdict; see `results/turn_log.md` for per-cube iters/learned counts).
  Resume with `results/seed3_*.txt` via `cegar_inc.py` (fastest) or
  `cegar2.py` split4. Audit cubes `DB(6,12,0)[s4_0]` / `DB(8,10,0)[s4_0]`
  likewise unfinished (stopped to free cores).

## Trust boundary

Encoder/law soundness and the listed finite refutations are audited as above.
The external 50/41 discharging proof and its Lean arithmetic were **not**
audited here. UNSAT conclusions from `cegar2.py` are sound provided the
template clauses are valid necessary conditions (exhaustively checked against
the independent evaluator) and the cube partitions are exhaustive (reflection
unit + `split4` sign cubes). A future mergeable result needs a Lean LRAT
streaming checker (Filkovic style, arXiv:2612.01414) rather than raw DRAT.
