# Casas-Alvero conjecture in degree 20 (smallest open degree)

Status: open

## Target

Prove (or refute) the Casas-Alvero conjecture in degree 20 = 4*5, the
smallest degree not covered by the classical prime-power-multiple
theorems (Graf von Bothmer-Labs-Schicho-van de Woestijne 2007;
Draisma-de Jong 2011) and not settled computationally (degree 12 was
verified by Castryck-Laterveer-Ounaies, Math. Comp. 2014). A polynomial
f of degree d over a characteristic-zero field is Casas-Alvero if it
shares a nontrivial common factor with every Hasse derivative
H_k f, 1 <= k < d; the conjecture says f is then a pure power
c (X-r)^d. Registered in this repository as
`CasasAlveroConjectureDegree20` in
`TruthMines/CasasAlveroConjecture/Questions.lean`.

## Why degree 20 resists the classical method (plan to verify)

The classical proofs reduce modulo a prime p with p^e || d, write
d = m p^e, and show the reduction (profile) is a polynomial in X^(p^e)
of degree m whose coefficients satisfy a finite system with only the
trivial solution. For d = 20 the three factorizations are
(m,p^e) = (4,5), (5,4), (10,2). Working hypothesis, to be checked by
exact computation in this turn:

- (4,5): the Draisma-de Jong relations for the quartic profile
  Y^4+uY^3+vY^2+wY over char 5 have exactly the nontrivial solution
  families (u,v,w) = (0,v,0) and (u,0,3u^3). Both give genuine
  characteristic-5 Casas-Alvero polynomials, so first-order reduction
  at 5 cannot finish degree 20; a proof must use second-order
  (mod 5^2 / Newton polygon) information or a new idea, and it now
  suffices to exclude lifts of these two explicit families.
- (5,4): the quintic profile system over char 2 has nontrivial
  solutions b=c=0, ad=0 (e.g. Y^5+Y), again genuine in char 2.
- (10,2): X^20+X^4 is a surviving profile in char 2.

## This turn

1. Exact Gröbner/resultant classification of the profile systems
   over F5 and F2 (computation, two independent methods).
2. Machine-checked (Lean) form of the (4,5^e) profile classification
   by adapting `casasAlvero_quadruple_prime_power_degree`, whose proof
   uses (5 : F) != 0 in exactly two places.
3. Record what a second-order argument must exclude.

Prior-art notes: Massri (arXiv:1806.09561) treats three recycled roots
in degree 20; Shen (Zenodo 10.5281/zenodo.24691663, Nov 2026) gives
certified elimination data in degrees 20 and 24 by a different method
(Abel-Goncharov / projective elimination at p=65537); Jandhyala
(Zenodo 10.5281/zenodo.25166146, Dec 2026) studies root multiplicities
in degree 20. None of these is the char-5 profile classification.
Checks: `tools/check_prior_art.py` run 2026-12-17 (argument).
