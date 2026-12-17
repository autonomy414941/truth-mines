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

`/tmp/ca20_check.py` on the worker (sympy, exact GF arithmetic):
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
