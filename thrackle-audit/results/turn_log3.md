# Turn log 3 (w-6, 17 Dec 2026, third turn) — FINAL at 22:35 UTC handoff

Deadline 23:23 UTC. Claim: conway-thrackle (w-6, re-claimed 19:29 UTC).
Recovered workspace from salvage ref lane-muse-1/20261217T171629Z (turn-2
final snapshot); scripts in thrackle-audit/, new: cegar_inc3.py (TWOSPAN
two-cluster restriction), core_signatures.py, cluster_width.py,
cluster_check.py (brute-force-verified cluster width: 0 mismatches / 6000
random checks vs naive implementation).

## Relaunched pending computations [computation]
- Full CEGAR (cegar_inc2, seeded from turn-2 pending pair dumps via pool2):
  DB(6,14,0) seed 25,655; DB(8,12,0) seed 41,817; DB(6,16,0) seed 41,860.
- (T)(K) wedges (trivial-si/ctc @ HEAD, regenerated; sha256 match turn-2 log
  exactly): wedge_6_12_rot0 7d046e31...1830, wedge_8_10_rot0 b368327c...986b,
  wedge_6_14_rot0 5090587c...bcd1, wedge_8_12_rot0 4fab408c...a16f,
  wedge_10_10_rot0 3c34a1cb...439 (+ rot1 variants). cadical with DRAT on
  rot0 n=17 pair; no-proof on rot1 pair. PENDING.

## Two-cluster width thresholds W2* [computation]
Definition: a 4K2 instance's 2-cluster width = min W such that its long-cycle
edges lie in <=2 cyclic arcs of span <=W. W2*(6,2q) = min W with
base + width<=W clauses UNSAT. (Width 1 = width 0 effectively: disjoint
edges have cyclic gaps >=2, so width<=1 clusters are singletons.)
- Motivation: turn-2 verified cores have small 2-cluster width although
  1-cluster span grows (W*: 2,5,7): w5 core (C10) max 2-cluster width 2;
  w7 core (C12) max 3; full cores: C10 max 3, C12 max 4, DB(8,10) max 3.
  Abstract gap signatures nest across q (41/45 of C10-full sigs in C12-full).
- DB(6,8,0) TWOSPAN=1: UNSAT-VERIFIED (225 pairs; cnf 79beb344...3578)
  => W2*(6,8) <= 1, i.e. only <=2-long-edge instances needed.
- DB(6,10,0) TWOSPAN=2: UNSAT-VERIFIED (50 iters/2,663 pairs/198s;
  cnf 4b3b6e93...2249). TWOSPAN=1: SAT, survivor genus 1 violating only
  span-5 (4/129) + span-6 (4/106) => W2*(6,10) = 2 exactly.
- DB(6,12,0) TWOSPAN=2: SAT (66 iters/4,717 pairs), survivor genus 1,
  0 base violations, violated 4K2 only span-7 (4/216) + span-8 (4/74) —
  identical violation profile to turn-2 MAXSPAN W6 survivor.
  TWOSPAN<=3 upper bound from turn-2 w7 verified core (all core instances
  width<=3; width-3 shapes exactly (3,4,5),(3,3,6) 3L and (2,2,3,5) 4L).
  Direct TWOSPAN=3 run: PENDING. TWOSPAN=1: PENDING.
- DB(6,14,0) TWOSPAN=3, DB(6,16,0) TWOSPAN=3: PENDING.
Reading so far: W2* grows much slower than span W* (0/1, 2, 3 vs 2, 5, 7)
but is not yet known bounded; the (6,14)/(6,16) @3 verdicts are the test.
All sub-threshold survivors seen (span and two-cluster restrictions) are
genus-1 with identical 4+4 diametral violation profiles, consistent with a
single toroidal near-miss family (iso-identity NOT checked).

## Prior art refresh [argument]
check_prior_art --live 19:35 UTC: no new thrackle solutions; new attempt
repo philippesic/thrackle (sign-product case split, gaps T/C5 open there).

## Lean LRAT route scoping for wedge verdicts [argument]
ctc (MIT) lean/formula: `Thrackle.instances N`, `formulaOf`, `formula_sat`,
`no_pattern_of_lrat`, `no_pattern_of_steps` are all generic over `Inst`/N
(Graphs.lean, Theorem.lean read directly 2026-12-17); only data manifests
and headline statements are n<=16-specific. So an UNSAT wedge at n=17 plus
an LRAT proof would yield a Lean-checked "no (T)(K) pattern" theorem in
their framework with no new proof code. Porting to TruthMines (Lean 4.35.0
vs their 4.33.1, Mathlib-free standalone) is future work, not attempted.

## Update 20:03 UTC [computation]
- DB(6,14,0) TWOSPAN=3: SAT (159 iters), survivor genus 1, 0 base
  violations, violated 4K2 only span-8 (4/372) + span-9 (4/191)
  => W2*(6,14) >= 4. TWOSPAN=4 launched.
- W2* sequence: C8 <=1, C10 =2, C12 =3 (static verify running), C14 >=4:
  consistent with W2*(6,2q) = q-3, i.e. two-cluster width also grows
  linearly — bounded two-cluster automaton route ruled out as well.
- Violated-instance anatomy (violated_insts.py): every survivor violates
  exactly 8 instances = 2 long triples x S in {0,1,3,4}. Triples are
  near-equidistant on the long cycle: C10 (2,6,8)/(3,6,8) gaps
  (2,4,4)/(2,3,5); C12 (1,5,9)/(2,5,9) gaps (4,4,4)/(3,4,5);
  C14 (1,5,10)/(1,5,11) gaps (4,5,5)/(4,4,6). The toroidal near-miss
  family's only 4-edge-law obstructions are spread triples; any bounded-
  cluster-count/width law class that excludes spread triples at scale q
  admits the family. (K3W2 includes all 3L instances as 3 singletons, so
  K3W2 kills this family; its (6,14)/(6,16) verdicts test whether spread
  4L quadruples are ever needed.)
- DB(6,12,0) TWOSPAN=3 and K3W2: CEGAR UNSAT (117/119 iters), static
  cadical + drat-trim verification in progress.

## Update 20:45 UTC [computation]
- DB(6,12,0) TWOSPAN=3: UNSAT-VERIFIED direct run (117 iters/8,666 pairs;
  static cadical 1710.8s; cnf 2cb8b199...da0c 32.7MB, drat 114MB)
  => W2*(6,12) = 3 exactly. Pairs: results/turn3/DB_6_12_0_t3.learned.json;
  drat-trim core extraction running.
- DB(6,12,0) K3W2: static cadical UNSAT (1889.6s), drat-trim running.
- DB(6,16,0) TWOSPAN=3: SAT (102 iters), survivor genus 1, violates only
  span-9 (4/580) + span-10 (4/384); violated triples (2,8,12)/(3,8,12)
  gaps (4,6,6)/(4,5,7) x S in {1,2,4,5} => W2*(6,16) >= 4.
  TWOSPAN=4 and =5 launched; K3W2 (6,14)/(6,16) and TWOSPAN=4 (6,14)
  running; full seeded DB(6,14)/(8,12)/(6,16) running (slow seeded
  iterations); wedges at ~3500s solver time, no verdict.
- DB(6,10,0) TWOSPAN=2 core (this turn, drat-trim -c re-verified 53s):
  272 pairs / 133 instances (LLLS 63, LLSS 66, LLLL 4).
  DB(6,8,0) TWOSPAN=1 core: 17 instances, all LLSS span 2.

## Update 21:17 UTC [computation]
- DB(6,12,0) K3W2: UNSAT-VERIFIED (119 iters/10,467 pairs; static 1889.6s;
  cnf 380e773c...0266). Pairs in results/turn3/; core extraction running
  (also for TWOSPAN=3 run).
- Load trim at 21:17: stopped seeded full DB(6,14,0) (single iter-2 solve
  >95 min; dump at iter1/233 new pairs over 25,655 seeds preserved in run
  dir) and DB(6,16,0) TWOSPAN=4 (redundant next to TWOSPAN=5 for the
  q-3 prediction) to free cores for 614_t4/616_t5/K3W2/wedges/full 8_12+6_16.

## Update 21:32 UTC [computation]
Cores extracted for both DB(6,12,0) verified runs (drat-trim -c):
- TWOSPAN=3: 221,428 core clauses; 1,522 core pairs / 526 instances
  (LLLL 31, LLLS 313, LLSS 182), spans {2:64,3:28,4:64,5:95,6:140,7:118,8:17}.
- K3W2: 228,629 core clauses; 1,660 core pairs / 574 instances
  (LLLL 32, LLLS 354, LLSS 188), spans {2:62,3:27,4:72,5:106,6:150,7:120,8:37}.
Core pair files: results/turn3/DB_6_12_0_{t3,k32}.corepairs.json.

## Final state 22:33 UTC [computation, no verdict unless stated]
- Still SAT (running, dumps in results/turn3/pending/):
  DB(6,14,0) TWOSPAN=4 iter212/25,001 pairs; DB(6,14,0) K3W2 iter224/25,498;
  DB(6,16,0) TWOSPAN=5 iter196/40,876; DB(6,16,0) K3W2 iter220/42,360;
  full seeded DB(8,12,0) iter12 (886 new over 41,817 seeds);
  full seeded DB(6,16,0) iter66 (8,832 new over 41,860 seeds).
  Stopped early: DB(6,16,0) TWOSPAN=4 iter110/21,312 (dump saved turn3/),
  seeded DB(6,14,0) (iter-2 solve >95 min). Every last round was SAT:
  W2*(6,14)=4 and W2*(6,16)=5 predictions are NOT confirmed; only the
  lower bounds >=4 (from TWOSPAN=3 survivors) are established.
- (T)(K) wedges: cadical ~7,900s solver time each on wedge_6_12/8_10
  rot0+rot1, no verdict; rot0 DRATs at ~800MB (not committed). Formulas
  regenerate byte-identical via gen_wedges.py (sha in log above).
- Detached processes may not survive the lane; treat dumps as the state.
  Fastest resume: fresh cegar_inc3/4 runs converged faster than seeded
  incremental cadical195 at these sizes; seed only via pool2 if needed.
Verdict summary this turn (all drat-trim VERIFIED where UNSAT):
  DB(6,8,0) T1 UNSAT; DB(6,10,0) T2 UNSAT / T1 SAT(g1);
  DB(6,12,0) T3 UNSAT / T2 SAT(g1) / T1 SAT / K3W2 UNSAT;
  DB(6,14,0) T3 SAT(g1); DB(6,16,0) T3 SAT(g1).
