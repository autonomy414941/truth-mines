# conway-thrackle — w-6 turn log, 17 Dec 2026

Resume of parked card (last worker gemini-a717). Per resume rule, independently
re-checked the card's central computation (C6 census) before building on it.
Code preserved on fork branch `conway-thrackle-audit` under `thrackle-audit/`
(no PR; see card for why). External code under audit:
github.com/brian-egra/conway-thrackle-50-41 (MIT), files hash-pinned below.
Tools: gcc 13.3, Python 3.12, CaDiCaL 3.1.0 (system binary), drat-trim (system).

## Prior-art / frontier (argument, sources read directly)
- Filkovic arXiv:2612.01414v1 abstract + HTML skim: m<=n for n<=16 (244 minimal
  C4-free figure-eight/dumbbell/theta graphs, Lemma 3.1), 5/4 bound optimal
  from threshold 16 alone; frontier p+q>=9: C6vC12, C8vC10 smallest.
- brian-egra README + manifest.json (338 jobs, 183 graphs): claims 50/41 bound,
  DB(6,12,0), DB(8,10,0) at n=17 (split4), DB(10,10,0) at n=19 (48 cubes).
  Census lists extracted: even-even DB(a,b,0) covered there:
  (6,6),(6,8),(6,10),(6,12),(8,8),(8,10),(10,10). Missing at a+b=20:
  (6,14),(8,12) -> this turn's new targets.
- tools/check_prior_art.py run for "Conway thrackle conjecture figure eight"
  (hits consistent with above; no upstream PR/issue duplication).

## Independent C6 census [computation] — cyc.c
From-scratch C enumerator (darts, rotation systems, face tracing; conventions
documented in source). Sanity: C3:1 map (faces 3,3); C4:0 (C4 not thrackleable,
cf. Filkovic ref [15] Lemma 2.1(i)); C5:2 (pentagram+mirror, faces 3^5,5,10).
C6: all 6^6*2^9=23,887,872 patterns in 6.6s -> GENUS0=16;
(3^8,8^3)x4, (3^5,4^3,7^3)x8, (3^2,4^6,6^3)x4. Exact match with prior card.
Iso classes [computation] — audit_iso.py: canonical (alpha,sigma) codes with
mirror minimization -> 3 classes sizes 4,8,4, separated by face multiset.

## Evaluator / laws / transfer audit [computation]
- audit_diff.py: independent Python genus evaluator vs upstream
  BaseThrackleModel.eval_map_genus: 40,224 evals, 0 mismatches
  (C5 exhaustive 1024; C6 16000; C7 8000; DB(6,6,0) 6000; Theta(2,3,4) 6000;
  DB(6,8,0) 3200; full + random 4-edge subsets; disconnected-planarization
  subsets skipped since upstream evaluator assumes connected).
  Sign convention: upstream sign_var True == independent sign -1 (verified by tests).
- Laws regeneration: extract_4edge_laws.py -> byte-identical laws_4edge.json,
  SHA-256 2ae9ef5721a65ceb31694ea025362db3b5c15094af711a100148a5568d400b17
  = manifest laws_sha256 and downloaded file. 88,398 states, 52s.
- audit_sound.py: exhaustive pattern enumeration per template classified by
  INDEPENDENT evaluator: good counts identical (star 6, C4 0, paw 2, fork 8,
  P5 6, C3_K2 12, K13_K2 48, P4_K2 80, P3_P3 52, P3_2K2 928, 4K2 16128);
  exhaustive soundness good=>satisfies-all-clauses: 0 violations;
  bad-blocking sampled (<=4000/template): 0 unblocked. (Upstream generator also
  self-verifies soundness+completeness exhaustively; re-executed in regen.)
- audit_transfer.py + audit_transfer2.py + anneal.c: 32 independent genus-0
  patterns satisfy ALL FourEdgeCNFBuilder clauses incl. lazy 4K2 instances:
  C5x4, all 16 C6 census, C7x2 annealed, C8x1 annealed (n_4k2=2), forkx4,
  C3+3pendantsx3, double-star-deg4x2 (cyc vars=2). 0 violations.
  Failed searches (inconclusive, NOT non-thrackleability): Python hill-climb
  found no genus-0 pattern for C7/C8/C9/subdiv-star/C5+pendant/C6+pendants;
  C annealing found C7/C8 but not C9/C10 within budgets tried.

## SAT censuses of cycles [computation] — census_sat.py
Encoder-model enumeration + independent genus filter (lazy 4K2 handled).
- C6: 16 models, all genus 0, set-equal to brute-force census (pipeline check).
- C7: 184 models, ALL genus 0 (no spurious models), census complete (UNSAT
  after blocking). Iso classes: 10 (sizes 28,28,28,28,14,14,14,14,14,2);
  face multisets separate classes (full list in branch results/c7_sat.txt
  analysis; sizes-2 class faces (3^7,4^7,7,14) = dihedrally symmetric map).
  Caveat: completeness relies on encoder soundness (audited above), unlike
  C6 brute force. So: 4-edge laws exactly characterize C_n thrackle maps at
  n=6,7 [computation modulo encoder audit].
- C8: 5088 models, ALL genus 0, extra4k2=0, wall 856s. Iso classes: 159, every
  class size 32 (=|D8 x Z2|, all maps asymmetric); 75 face multisets (shared
  across classes, unlike C6/C7). Canonical-code sanity: rotation invariance
  holds only with sign negation on index-wrapping pairs (pair-order swap);
  initial test without it failed as expected, fixed test passes (code correct).

## Upstream Theta(5,5,7) artifact audit [computation]
- proofs_n15_18_part33.tar.xz contains only Theta(5,5,7) (n=16, single).
  Core (109,310,416 B) + pairs (2,791) SHA-256 == manifest. Final CNF
  reconstructed (base 658,186 + pairs in order): SHA
  c3d299b7f949676c81b06e00d72dae496c316e70f225e7c14ec4e1aa8b1313d5 == manifest.
  drat-trim: s VERIFIED, verification time 580.7s.

## End-to-end reproductions [computation]
- DB(6,6,0): rebuilt base CNF SHA-256
  2cde3d023e7553f9a7d086e31f2c509cf3006857d470a6ef7518cb6ab9e7db09 == manifest
  cnf_sha256 (426 vars, 131404 clauses). CaDiCaL UNSAT (0.3s); own DRAT
  drat-trim VERIFIED. Upstream bundled core from proofs_n_le_14.tar.xz:
  DB_6_6_0.core.drat SHA == manifest 54cdba0cf0079ec7...c3e1d (49,419 B);
  drat-trim VERIFIED as-is (0.32s).
- DB(6,8,0): upstream final CNF reconstructed (base + 112 pairs from
  DB_6_8_0.4k2.json, file SHA == manifest) -> CNF SHA
  f65b195117b2a6cc1a4f0b936b6fa7a7d05e7d7f81ee6e89cf0dc2229818f510 == manifest;
  upstream core (390fa301...2dfd, 1,652,908 B) drat-trim VERIFIED (4.3s).
  Independent CEGAR (cegar.py v1: 13 iters, 100 learned, wall 38.6s;
  cegar2.py multi-clause: 13 iters, 445 learned, wall 37.8s): both
  UNSAT + drat-trim VERIFIED.
- verify_drat_bwd.c SHA == manifest verifier_src_sha256 (448ded23...54ac);
  not compiled/run (drat-trim sufficed independently).

## New / audit cubes [computation] — cegar2.py, split4, pooled seeds
Method: reflection unit + 2 sign-var cubes (upstream build_cube_model split4);
lazy 4K2 CEGAR with Python LUT (first-falsified + up to K=24 falsified clauses
per violated instance, shortest-first); learned pairs pooled across cubes of
same graph as seed clauses after an initial 8-minute v1 run (seed sizes:
DB(6,14,0) 1955, DB(8,12,0) 1734, DB(6,12,0) 404 clauses; DB(8,10,0) seed empty,
CNF was mid-write at kill). Final static CNF = base(+cube units)+seeds+learned;
CaDiCaL DRAT checked by drat-trim inside driver, re-checked by collect.py.
INTERIM 14:47 UTC: no cube finished yet. v3 (seed2 pools: 6,14:13757,
8,12:16956, 6,12:3577, 8,10:6474 seed clauses; K=1) progress: DB(6,14,0) cubes
iters 7-12 learned 13961-14089; DB(8,12,0) iters 19-22 learned 17444-17616;
DB(6,12,0)[s4_0] iter 8 learned 3865 (in long solve since 14:40);
DB(8,10,0)[s4_0] iter 32 learned 7134. Solves 40-230s/round and lengthening.
Final per-cube table (learned, iters, wall, cnf_sha256, drat MB, VERIFIED)
to be filled on completion; unfinished cubes will be handoff-preserved via
learned_sofar pair dumps + seed files on branch, with no UNSAT claim.

## What was NOT done / not claimed
- 50/41 discharging bridge + upstream Lean file: not audited. Do not cite
  constant as verified on this card's authority.
- Prior-session beta-triangle / (T)(K) ablation claims: not re-run (Filkovic
  text has no "beta" term; definition was prior session's). Marked as such on card.
- No Lean formalization this turn; no PR (finite cases + audit do not meet
  AGENTS.md bar without uniform-family argument / Lean-checkable packaging).
