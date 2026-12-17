# Turn log 2 (w-6, 17 Dec 2026, second turn) — FINAL at 19:22 UTC handoff
Pending at handoff (no verdict, dumps in results/turn2/pending/, 19:21 snapshot):
DB(6,14,0) fresh iter218/25,655 pairs; DB(8,12,0) fresh iter376/41,817;
DB(6,16,0) fresh iter203/41,860; (T)(K) cadical wedge_6_12_rot0 + wedge_8_10_rot0
~1h55m in, no verdict. Detached processes may not survive the lane.

Deadline 21:16 UTC. Claim: conway-thrackle (held by w-6 from previous turn).

## New driver: cegar_inc2.py [computation]
Multi-clause incremental CEGAR: like cegar_inc.py but adds up to 16 falsified
template clauses per violated 4K2 instance per round (shortest-first order of
clauses_4k2_sorted), plus optional MAXSPAN env restricting 4K2 instances to
those whose long-cycle edges lie in a cyclic arc of span <= MAXSPAN
(span = big - max cyclic gap between consecutive long-cycle edges in the
quadruple; instances with <=1 long edge have span 0). Sanity: DB(6,8,0)
unseeded UNSAT-VERIFIED in 14.0s wall (13 iters, 373 pairs; v1 needed 38s).
DB(6,6,0): base CNF alone UNSAT (0 learned; cnf sha = manifest base).

## Independent refutations this turn [computation]
- DB(6,10,0) unseeded: UNSAT-VERIFIED. CEGAR 44 iters / 2978 pairs / 62.4s;
  static cadical 81.7s; drat-trim VERIFIED. Core (drat-trim -c): 72,683
  clauses; 312 core pairs on 157 instances; composition LLLS 96 / LLSS 61;
  core long-arc spans {2:38, 3:7, 4:25, 5:46, 6:41} (max 6); hub-distance of
  core instances reaches 4 (of max 5 on C10).
- DB(6,12,0) seeded: UNSAT-VERIFIED [computation]. CEGAR 52 iters
  (3,881 seed clauses + 4,189 new pairs = 8,070 learned), wall 906.7s;
  static cadical UNSAT 1441.5s; drat-trim VERIFIED. cnf sha256
  16747a00e61d67bd2f2994b751c1a9b1fecd01984112b7365bf9deaca6296577
  (32,652,507 B), drat sha256
  8951aa91b3a9d787b322514dae57d7c275907575c4307652fd0703c603563cd0
  (130,357,012 B). Pairs: results/turn2/DB_6_12_0_full.learned.json.
  NOTE: this independently refutes a case the unrefereed 50/41 census
  claims; the new frontier cases remain (6,14)/(8,12). Core (drat-trim -c,
  re-verified 881s): 216,896 clauses; 660 core new-pairs + 723 seed clauses
  in core; 320 core instances (LLLL 17, LLLS 199, LLSS 104); spans
  {2:40,3:14,4:42,5:59,6:77,7:64,8:24}. Core pairs file:
  results/turn2/DB_6_12_0_full.corepairs.json.
- DB(6,12,0) W7 fresh: UNSAT-VERIFIED (122 iters/10,429 pairs; static
  UNSAT 1646.3s; cnf 8c29161e...6766, drat 52af6dc3...fa3f 119MB)
  => W*(6,12)=7 exactly. Pairs: results/turn2/DB_6_12_0_w7.learned.json.
  Core: 1,589 pairs / 552 instances (LLLL 16, LLLS 350, LLSS 186), spans
  {2:60,3:23,4:73,5:104,6:156,7:136} — 136 instances at exactly span 7.
  Core pairs: results/turn2/DB_6_12_0_w7.corepairs.json.
- DB(8,10,0) seeded: UNSAT-VERIFIED (94 iters, 13,714 learned incl.
  7,210 seeds; static UNSAT 1835.6s; cnf 72c97a1f...55ce, drat
  61b16652...0714 142MB). Pairs: results/turn2/DB_8_10_0_full.learned.json.
  With DB(6,12,0) above, both n=17 even-even figure-eights are now
  independently refuted end-to-end (own CEGAR + drat-trim, no upstream
  proof artifacts). Core (re-verified 1105s): 266,618 clauses; 1,268 core
  pairs + 1,656 seed clauses; 534 instances (on C10/C8 split: LLLL 2,
  LLLS 211, LLSS 250, LSSS 71); spans {2:95,3:58,4:112,5:99,6:97,7:2}.
  Core pairs: results/turn2/DB_8_10_0_full.corepairs.json.
- (pending at checkpoint 17:30) DB(6,12,0) seeded iter47/3951 pairs,
  DB(8,10,0) seeded iter76/5507, DB(6,14,0) fresh iter54/7949,
  DB(8,12,0) fresh iter89/11454, DB(6,12,0) W6 fresh iter60/4544,
  DB(6,16,0) fresh iter2/811. Seeded DB(6,14,0)/DB(8,12,0) incremental runs
  were stuck on iter 1-2 for >5 min and were stopped in favour of fresh
  runs; seed bloat hurts incremental cadical195 here.
Artifact hashes (cnf/drat not committed; pairs in results/turn2/):
DB(6,10,0) full cnf 3031b48a...96ac drat 865c2c07...fe06;
DB(6,8,0) W2 cnf b318c7ab...a458 drat fc0f62d3...da6;
DB(6,10,0) W5 cnf 276b2f57...d218 drat 73e68ff3...d09.
Core pair files: turn2/*.corepairs.json; genus-1 survivor models:
turn2/*genus1model.json. DB(6,8,0) W2 core: 27 pairs / 19 instances, ALL
composition LLSS with span exactly 2; long pairs (1,3),(2,4),(3,5),(4,6)
(distance-2, avoiding hub edges 0,7). DB(6,10,0) W5 core: 254 pairs / 124
instances (LLLS 54, LLSS 70), spans {2:42,3:8,4:31,5:43}; long triples are
often step-2/3 progressions e.g. (0,3,5),(1,3,6),(2,4,7).

## Window (bounded-span) thresholds [computation]
Question: does base + span<=W 4K2 clauses already refute DB(6,2q)?
- DB(6,8,0): W=2 UNSAT-VERIFIED (205 pairs, allowed 60/206 instances);
  W=1 SAT (allowed 12/206), surviving model has genus 1 (independent
  evaluator). Threshold W* = 2.
- DB(6,10,0): W=4 SAT at iter 2, surviving model genus 1; W=5 CEGAR UNSAT
  (50 iters, 2128 pairs); W=6 UNSAT (allowed 497/512). Threshold W* = 5
  (pending W=5 static verify at draft time).
- DB(6,12,0) W=6: SAT at iter 85 (allowed 770/1063), survivor genus 1,
  violates 0 base clauses and only span-7 (4/216) + span-8 (4/74) instances.
  So W*(6,12) >= 7; W=7 UNSAT-VERIFIED (above) => W*(6,12)=7. Threshold
  sequence W*: C8->2, C10->5, C12->7 grows with cycle length: bounded-window
  automaton route via 4K2 arc-span is effectively ruled out as stated;
  any uniform proof must use genuinely global coupling (consistent with
  Filkovic's frontier remark).
Reading: W* grew 2 -> 5 from C8 to C10; a fixed-window automaton proof for
the whole C6 vee C_{2q} family looks unlikely via 4K2 spans alone unless
W* stabilises at larger q. Window survivors are genus-1 patterns, consistent
with bipartite generalised thrackles existing (paper ref CN00): the planar
obstruction is not a parity/genus<=1 phenomenon at these windows.
Survivor audit (model_violations.py): both genus-1 models violate 0 base
clauses; DB(6,10,0) W4 survivor violates only span-5 (4/129) and span-6
(4/106) instances — exactly the excluded ranges; DB(6,8,0) W1 survivor
violates spans {2:4/48, 4:2/60, 5:2/36}.

## (T)(K) completeness probe [computation, pending verdicts]
Filkovic arXiv:2612.01414 leaves open whether every C4-free
figure-eight/dumbbell/theta fails (T)+(K), or a non-realisable abstract
pattern survives at some n>=17. Using the paper's own generator
(github trivial-si/ctc, thrackle/graphs.py figure_eight + formula):
validation wedge_6_10_rot0 regenerated byte-identical to certified run
(sha256 64e2ad16...9230 = data/n15/SHA256SUMS). Generated rot0 formulas:
wedge_6_12 (n=17, nv 556381, 1854106 cl, sha 7d046e31...1830),
wedge_8_10 (n=17, sha b368327c...986b), wedge_6_14 (n=19, nv 884005,
2964251 cl, sha 5090587c...bcd1), wedge_8_12 (n=19, sha 4fab408c...a16f),
wedge_10_10 (n=19, sha 3c34a1cb...439). cadical solving (no proof) on
n=17 pair: pending.
SAT would give the first (T)(K)-surviving non-realisable even-even
figure-eight pattern (answers the paper's question on the survival side);
UNSAT extends (T)(K) refutation beyond n=16 for these instances.
