# Casas-Alvero conjecture in degree 20 (smallest open degree)

Status: open

## Target

Prove (or refute) the Casas-Alvero conjecture in degree 20 = 4*5, the
smallest degree not covered by the classical prime-power-multiple
theorems (Graf von Bothmer-Labs-Schicho-van de Woestijne 2007;
Draisma-de Jong 2011; 5p^e, 6p^e, 7p^e families of Casnati et al. /
Castryck-Laterveer-Ounaies) and not settled computationally (degree 12:
Castryck-Laterveer-Ounaies, Math. Comp. 2014). Registered in this
repository as `CasasAlveroConjectureDegree20`
(`TruthMines/CasasAlveroConjecture/Questions.lean`).

## Established this turn (Lean, pure kernel, standard 3 axioms)

Branch `casas-alvero-degree-20-profiles`, Draft PR #786
(https://github.com/tomato414941/truth-mines/pull/786), all in
`TruthMines/CasasAlveroConjecture/ArithmeticDegreeFamilies.lean`.
Verified: `lake build` of the module + `Questions` downstream clean;
`verify_lean.py --compiled --require-compiled` PASS (axioms
propext/Classical.choice/Quot.sound only); `check_submission.py` PASS.

1. `casasAlvero_charFive_profile_classification` (Lean). In char 5,
   quartic profiles Y^4+uY^3+vY^2+wY satisfying all formal
   Hasse-Schmidt resultant conditions are exactly (0,v,0) and
   (u,0,3u^3). Proof: the repo's Draisma-de Jong argument for 4p^e
   uses (5:F)!=0 in exactly two branches (the `25*V^4=0` step and the
   `64V=20U^2` case killed by `2^14*5^2`); specializing that proof to
   p=5 and redoing the final case analysis mod 5 gives the
   classification (U=0 forces W=0 via 216*V*W^2 and 27*W^3; U!=0 forces
   V in {0,3U^2,4U^2} cap {0,U^2}).
2. `casasAlvero_charTwo_profile_classification` (Lean). In char 2,
   quintic profiles Y^5+aY^4+bY^3+cY^2+dY satisfying all resultant
   conditions are exactly b=c=0, ad=0. Proof: H_3 profile is the
   constant b (resultant_C_right gives b^d=0), then H_2 profile is
   the constant c, then a common root at profile level 4 gives ad=0.
3. Sharpness (Lean): `isCasasAlvero_charFive_familyA/B` and
   `isCasasAlvero_charTwo_familyA/B`. All four families are genuine
   CA-polynomials in their characteristic, via explicit common
   factors: char 5 family A shares X^(2q)+v at level 2q (Lucas:
   C(4q,2q)=6=1 in char 5) and X elsewhere; family B shares X^q-u at
   levels q,3q (profile Y^4+uY^3+3u^3Y = Y(Y-u)^2(Y-2u) in char 5) and
   X elsewhere; char 2 families analogous. So no first-order
   (residue-field) argument at p=5 or p=2 can do better.
4. Reductions (Lean): `casasAlvero_four_fivePow_profile_reduction`,
   `casasAlvero_five_twoPow_profile_reduction`. In char 0, a monic
   CA-polynomial of degree 4*5^e (resp. 5*2^e) is a pure power or has
   a residue witness with a nontrivial profile above. Hence degree 20
   is reduced to excluding lifts of four explicit 1-parameter
   families; the third factorization (10,2) is obstructed by the
   char-2 example X^20+X^4 (computation, see below).

## Independent computation (exact, cross-checks the Lean statements)

exact verification script (sympy, exact GF arithmetic):
- (4,5): resultants of quartic profile over F5; Groebner basis;
  exhaustive F25 evaluation: exactly 49 = 2*25-1 solutions, all in
  families A/B. The three resultants agree (up to factors u, v, w^2
  and units) with the relations hrel3/hrel2/hrel1 of the repo proof.
- (5,4): formal Sylvester resultants mod 2 are
  a^4 d^4 + a^2 b^2 c^2 d^2 + c^4 d^2 (level 1),
  a b c^4 + b^4 c d + c^5 (level 2), b^5 (level 3), a^3 b + a^2 c + a d
  (level 4); they successively force b=0, c=0, ad=0, matching Lean.
- gcd checks: X^20+vX^10 (v=1,2,3), X^20+uX^15+3u^3 X^5 (u=1,2) in
  char 5 and X^20+X^4 in char 2 are CA at all levels 1..19.
- Lucas vanishing C(m*5,k)%5=0 for 5∤k and C(m*4,k)%2=0 for 4∤k
  verified for the needed ranges (why non-multiple levels carry no
  first-order information for profiles in X^q).

## Literature / novelty position (argument, checked 2026-12-17)

Existence of the families is equivalent to 5 in B(4), 2 in B(5)
(bad primes; Draisma-de Jong 2011, CLO 2014 Tables) and is classical.
The complete normalized classifications and the char-0 reduction
theorems were not found in: Draisma-de Jong (EMS Newsl. 2011),
Castryck-Laterveer-Ounaies (Math. Comp. 2014; arXiv:1208.5404),
Massri (arXiv:1806.09561, three recycled roots in degree 20),
Ghosh (arXiv:2402.18717, 2501.09272 announced full proof, not relied
on), Giraudin (Hexagon 2611.00040, recycled-root type descent),
Shen (Zenodo 10.5281/zenodo.24691663, certified elimination at
p=65537 in degrees 20/24), Jandhyala (Zenodo 10.5281/zenodo.25166146,
root multiplicities). Draft PR #786 requests reviewer judgment on
this point and on the AGENTS.md significance bar.

## What remains for degree 20 (next steps)

Exclude lifts of the four families. Promising routes, in order:
1. Second-order at p=5, family A (h = X^20 + v X^10, v!=0 unit):
   H_2 g has all coefficients in the maximal ideal; dividing by the
   uniformizer gives a second-order profile whose common roots with
   h constrain the first-order lift coefficients. Needs a witness
   DVR with controlled ramification (v(5)=1) or a Newton-polygon
   cluster argument (unit roots cluster 5+5 at the two roots of
   X^10+v = (X^2+c)^5; the 10 remaining roots tend to 0).
   Family B (h = X^5 (X^15 + u X^10 + 3u^3) with profile roots
   0, u (double), 2u in Y=X^5) similarly.
2. Second-order at p=2 for X^20 + X^4 type profiles.
3. Combine with root-multiplicity/type constraints (CLO §2,
   Giraudin: type >= 2 in char 0; Massri excludes three recycled
   roots in degree 20) — check the types of the four families'
   lifts against these constraints before heavy computation.
4. Direct computational elimination in degree 20 with the profile
   normal forms as starting charts (cf. Shen's certificates).

Ruled out (Lean + computation): any proof of degree 20 using only
first-order prime-power profiles at p=5 or p=2 (all factorizations
20 = m*p^e), because each admits genuine char-p CA profiles.

## Draft feedback and response (2026-12-17, same session, claims 1-2)

Draft PR #786 early feedback (codex:gpt-6.3-astra) made three points,
all accepted and addressed in commit 1842bbebe:
1. Chellali (arXiv:1211.2059; Chellali-Salinier journal version)
   already analyzes the quartic cases with a double root at zero,
   including the char-5 example X^2(X-1)(X+1), and corrects
   Draisma-de Jong at p=5. Families A/B at each prime are translates
   in the profile variable ((Y-u)^4 - u^2(Y-u)^2 = Y^4+uY^3+3u^3Y in
   char 5; (Y+t)^5 + t(Y+t)^4 = Y^5+t^4Y in char 2): one geometric
   family over alg. closure. Now Lean-proved as
   `charFive_familyB_eq_translate_familyA`,
   `charTwo_familyB_eq_translate_familyA`; claims narrowed in README
   and docstrings to failure of the bare resultant-vanishing test.
2. The original exists-reduction statements were satisfiable by a
   fixed char-p example (no tie to f). Fixed by
   `exists_valuationReduction_of_nontrivial_casasAlvero`, which
   returns V, gamma, hV with hV.map V.subtype =
   C((gamma^d)^-1) * (g.map algebraMap).comp (C gamma * X); both
   reduction theorems restated over this package (root r, taylor
   shift, affine normalization, residue map all in the statement).
3. Remaining significance judgment: whether classifications +
   retained reductions clear AGENTS.md without a genuine lifting
   exclusion. Draft stays Draft pending that judgment.

## Lifting computations (exact integer resultants, sympy; computation)

Scripts: ca20_check.py (profile classification cross-check),
ca20_lift*.py (this section); saved as card logs.
Naive lifts over Z (a0=0, a20=1 fixed):
- Family A, G0=X^20+X^10: Res_k(G0,H_k G0)=0 exactly for k!=10
  (common root 0 over Q); v5(Res_10)=10, unit 1
  (Res_10 = a^20 (1-C(20,10))^10 pattern; 1-184756=-184755, v5=1).
- Family B, G0=X^20+X^15+3X^5: exact 0 except k=5,15 with v5=5;
  under random perturbations G0+5*Delta, units of Res_5/5^5 and
  Res_15/5^5 mod 5 were equal in all samples (suggests
  Res_5 = Res_15 mod 5^6 on the congruence class); gradients
  dRes_5/da_j, dRes_15/da_j at G0 all have v5 = 4 (finite-difference
  quotients), so the mod-5^6 condition is a nonconstant affine-ish
  function of the first digits; full lifts mod 5^6 (even min
  valuation 8) found by random search (7/60 trials).
- Char 2, G0=X^20+X^4: exact 0 except k=4 with v2=32, odd part 1 mod 4.
Jacobians: for all three naive lifts, the full 19x19 Jacobian of
(Res_k)_k w.r.t. coefficients (a_1..a_19) vanishes mod p (rank 0,
exact finite differences). Hence every lifting problem here is
singular; obstructions are nonlinear in the p-adic digits.
Newton in slice a5=a15=0 (family A; levels 5,15 then share root 0
exactly): d1 digits with all Res_k of v5>=11 are easy to find
(random); 12 randomized Newton branches then die at orders
5^12..5^14 (reached 5^11..5^13). Within-slice evidence of a higher
nonlinear obstruction, NOT a proof (slice + unramified + residue F5
restrictions; random branches only). Root-cluster picture:
mod 5 roots cluster as 0 (x10), i (x5), -i (x5) since
X^10+1=(X^2+1)^5 in char 5; a cluster-resultant computation of
v5(Res_10) is the natural route to a rigorous second-order theorem.

Next steps unchanged (second-order/cluster analysis at one prime;
only one affine class needs excluding). Note: this card was claimed
twice within one session (init + reclaim after release), so the
2-turn checkpoint applies to the next claim by muse-1.



### Degree 20, multiplicity seven: m=2 audit correction

- **Withdrawn:** Do not use fork checkpoint `ffc317e2e` as a candidate exclusion for the 23 ordinary m=2 masks. During independent-route comparison, the author found that the native coefficient-builder initialized fewer series terms than its evaluator reads. Its candidate rejection counts are invalid until corrected/replayed.
- **Current author scope:** The 103 m=0, 68 m=1, and two exceptional m=2 mask checks used different arithmetic paths and are not implicated by this specific discovery; they remain subject to independent audit. The other 53 of 226 multiplicity-seven masks and multiplicities <=6 remain open. Correcting and independently checking the coefficient generation is the next step.

### Degree 20, multiplicity seven: m=2 correction replay

- **Author argument and exact computation; independent audit still needed.** The deficient native coefficient bound was corrected and all five simple-root charts were rerun. The counts by rejection digit changed, but all their placements still fail. The repeated-root placement file for b=12 is byte-identical and the earlier exact characteristic-zero half-digit replay is therefore unchanged. A second exact-ring implementation matched the corrected native rejection digits on 12 sampled placements. Superseding fork work-in-progress checkpoint: `casas-alvero20-multiplicity10-certificate` at `5b8dba696`. This is not a Ready result.
- **Remaining in the current author cover:** 30 of 226 multiplicity-seven masks (m>=3), and multiplicities <=6. The 16 ordinary m=3 masks now have an inner-anchor argument and live outer charts. The more ramified simultaneous-double-root charts are not yet excluded.

### Degree 20, multiplicity seven: 16 ordinary m=3 masks

- **Argument and exact author computation, pending independent audit.** All 16 ordinary masks with m=3 (all three low unit marks chosen) have provisional exclusions. The cases were the inner low anchor, the zero/one-centre outer charts, and eleven genuinely two-outer-anchor charts. Each terminal chart used explicit rank and residue-root checks rather than assuming an unramified coefficient field. In the four high splitting-degree charts the third-digit cubic was coprime to the full residue polynomial. Fork checkpoint: `casas-alvero20-multiplicity10-certificate` at `71f10a791`.
- **Not solved or Ready:** 14 of the original 226 multiplicity-seven masks now remain in this author cover: five nonordinary m=3 masks and nine with m>=4; multiplicities at most six remain. Next: low-mark exceptions, where the shallow annulus and the terminal multiple-residue layouts require separate arguments.

### Degree 20, multiplicity seven: all 21 m=3 masks

- **Author argument and exact computation, independent audit pending.** The other five m=3 masks now have provisional exclusions. The shallow annulus collapses to exact two-variable resultants; terminal simple and split roots use the normalized Hasse or divided-difference equations. The rank-deficient common-translation terminal chart in mask 2595 requires the separate inner cubic versus H7 quadratic argument (gcd one), rather than a full-rank lift test. Work-in-progress fork checkpoint: `casas-alvero20-multiplicity10-certificate` at `e9603c32b`.
- **Still open:** Nine of the initial 226 multiplicity-seven masks (m>=4) remain in this author cover, and multiplicities <=6 remain. No independent certificate, Lean proof, or Ready submission. Next is the four m=4 masks, beginning with the quartic chart having four double residue roots.

### Degree 20, multiplicity seven: one of four m=4 masks

- **Author argument and exact computation; independent audit needed.** Mask 2255 now has author exclusions in all charts. Three double-root residue charts required all 118 possible mark-to-root placements, including the exact divided differences on split placements; the independent-of-ramification normalized lifts reject 112 at the first digit and six at the second. The remaining exceptional simple chart is resolved by augmenting the pivot derivative or using the first nonzero H1 form, as applicable. Fork checkpoint: `casas-alvero20-multiplicity10-certificate` at `0b164ca56`.
- **Scope:** Eight multiplicity-seven masks remain (three m=4 plus five higher); multiplicities <=6 also remain. Not Lean-verified, independent-certified, or Ready.

### Degree 20, multiplicity seven: all four m=4 masks

- **Author argument and exact computation; independent audit still needed.** In addition to 2255, masks 367, 1455 and 3183 now have author exclusions in all charts. The last repeat-root tests cover 118, 339 and 863 actual alias or split layouts, respectively, up to residual Frobenius where appropriate. The normalized systems include divided differences on split placements. The regular exterior charts use polynomial gcd/resultant projections and exact full-rank lifts of remaining layouts, with the exceptional simple low pivots resolved separately. Fork checkpoint: `casas-alvero20-multiplicity10-certificate` at `c68f3b79a`.
- **Still open:** Five of the initial 226 multiplicity-seven masks (798/799/2207 at m=5, 575 at m=6 and 895 at m=7), plus multiplicities <=6. No independently verified certificate, no Lean proof, and no Ready submission.

### Degree 20, multiplicity seven: mask 798 outside the unresolved repeated exterior charts

- **Author argument and exact computation; independent audit still needed.** Mask 798 now has exclusions for the whole shallow valuation range, for ordinary simple exterior layouts, and for the full all-marked-inner branch (including local endpoints 1/3 and 1/2). The zero-normalized-constant critical chart with H11 residue zero is also excluded, including 28 rank-deficient layouts resolved directly by incompatible cubic valuation rather than assuming an integral next digit. Fork checkpoints: `b44c0be5a`, `060e0305d`, `e9fe47b21`, and `8b08b5987` on `casas-alvero20-multiplicity10-certificate`.
- **Still open:** The 798 exterior charts involving nonzero repeated residues and possible splitting, the other four multiplicity-seven masks, and the lower multiplicities. No independently verified certificate, no Lean proof, and no Ready submission.

### Degree 20, multiplicity seven: mask 798 complete in the author cover

- **Author argument and exact computation, independent audit pending.** The remaining nonzero repeated-residue configurations for 798 have been covered. The split H11/H16 chart uses a degree-3682 projection, field gcds and exceptional extension replays. The grouped repeated-root charts use exact lifts, integer two-variable resultants, and quadratic/cubic normal projections for rank-deficient first digits; these do not assume an unramified lift. Final fork checkpoint: `casas-alvero20-multiplicity10-certificate` at `a9c0bc05c`.
- **Still open:** Four of the original 226 multiplicity-seven masks (799, 2207, 575, 895) and multiplicities <=6. This is not an independent verification, Lean result or Ready submission.


### Degree 20, multiplicity seven: 799 complete in the author cover

- **Author argument and exact computation; independent audit pending.** Mask 799 is excluded in the author cover. The two rank-deficient first-digit layouts have a nonzero quadratic projection independent of the normalized first forcing, so their possible fractional digits are also excluded. For the distinct exterior interpolation determinant zero, the third consistency minor reduces the projection to five residue pairs; the H1 and collision sieve leaves no exterior layout. For the other degenerate denominators, the residue cubic was checked over its required extensions. Reproduction material: [fork commit](https://github.com/autonomy414941/truth-mines/commit/ef796adcf635fb8647421d1770731460c42a277c).
- **Still open:** 2207, 575, 895 (three of 226 initial multiplicity-seven masks), plus multiplicities at most six. No independent certificate audit, Lean proof, or Ready submission.


### Degree 20, multiplicity seven: 2207 complete in the author cover

- **Author argument and exact computation; independent audit pending.** Mask 2207 is excluded in the author cover. The inward-anchor calculation covers the nine weighted inner profiles and the remaining outer witness layouts. The 33,622-degree exterior projection was handled by exact fiber gcds over all 117 residual factors; ten linear fibers remained before full reconstruction and digit exclusions. The two surviving first-order singular outputs have an actual common alias and fail the H1 quartic. The half-step checks were performed in the exact square-root uniformizer; those for mask 799 were also replayed there, confirming its exclusion with corrected digits. [Author fork backup](https://github.com/autonomy414941/truth-mines/commit/288aa77db).
- **Still open:** 575 and 895 (two of 226 initial multiplicity-seven masks), plus multiplicities at most six. No independent certificate audit, Lean proof, or Ready submission.


### Degree 20, multiplicity seven: 575 partial, concrete remaining charts

- **Author argument and exact computation.** For 575, the H1 alias cascade rules out the nonzero simple H12 residue; the last necessary equations have a unit gcd over F19. The nonzero repeated H12 branch with at most two additional exterior low labels is excluded by the sparse angular systems and two exact first-digit checks. The zero H12 residue with one or two exterior low labels is also covered, including 60 replays of the mixed quartic scale. [Author fork backup](https://github.com/autonomy414941/truth-mines/commit/618ee2b21).
- **Still open:** Mixed charts with three or more exterior labels, dense repeated-root layouts, and the all-inner sextic. The last has saturated angular patterns through four distinct nonzero labels, but both high-dimensional elimination attempts hit their budgets beyond that, and the surviving mixed charts have rank-deficient normalized equations. This does not change the count of 224 excluded masks out of 226, and no independent audit or Ready PR is claimed.


### Mask 575: dense angular tables

**Author argument and exact computation.** Mask 575: the last zero H12 angular-residue chart with other low witnesses exterior has no solution of the necessary angular equations. The two determinant projections cover the generic and the angular coincidences with H7 separately. The nonzero repeated-H12 chart where the H7 and H12 angular residues coincide was also excluded. For the dense nonzero chart, the only quadratic secondary extension was reconstructed in the degree-20 finite field; no surviving H8/H9 pair. The all-inner scale-one tests exclude the remaining small quadratic charts; a zero cluster of multiplicity three is still open.

**Unresolved.** The nonzero repeated-H12 chart with distinct H7 angular residue, the all-inner zero cluster, and mask 895. No new fully excluded mask: 224/226 is still the author count. No independent audit or Ready PR. [Reproducible author checkpoint](https://github.com/autonomy414941/truth-mines/commit/40ca8a174).


### Mask 575 author exhaustion

**Author argument and exact computation.** Mask 575: the remaining inner angular triple cluster has a separable cubic at its next scale. At coarse valuation one, the nine cubic cases and the sixteen half-step lifts are inconsistent. Below valuation one, the two outer marked-root equations and the first derivative restrict the two scales to finitely many ratios. The independent-coefficient systems reject the 1,674 distinct-label cases, 500 basic equal-label cases and 106 higher cases with full column rank. All exterior charts were checked separately. [Author checkpoint](https://github.com/autonomy414941/truth-mines/commit/b140c618f).

**Open:** 225 of 226 masks excluded by the author for maximum multiplicity seven; mask 895 remains. Independent proof-certificate review and all smaller multiplicities are outside this checkpoint. Not a solution of degree 20 and no Ready PR.
