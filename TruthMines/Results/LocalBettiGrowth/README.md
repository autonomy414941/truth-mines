# Polynomial multiplicity of local Betti growth

This result addresses Avramov's *Infinite Free Resolutions*, Problem 4.3.7
(p. 41 of the author's text). For every commutative Noetherian local ring
R there is a nonnegative integer D depending on R alone such that, for
every finite R-module M and every real r ≥ 1, if the Betti numbers satisfy
β_n ≤ C_γ(rγ)^n for every γ > 1, then
β_n ≤ C(n+1)^D r^n for one C independent of n. Here β_n is the finite
R-module length of the native Tor_n^R(k,M). For r=1 the assertion rules out
intermediate superpolynomial subexponential Betti growth.

The exponent can be taken to be (e+1)ST, where e is the cardinality of a
finite generating tuple for the maximal ideal, S is the sum of all
homology lengths of its Koszul complex, and T is the sum of the first
e+1 positive-degree Betti numbers of k.

## Proof

The proof modules now live in the shared `Core/RingTheory/LocalHomological` directory. The original `Solution.lean` entry point is a direct application of the identical general Core theorem `uniformPolynomialMultiplicity`.

* The genuine minimal covers over R produce a finite free resolution,
  with vanishing differential after tensoring with k; the native Tor
  functor computes its Betti ranks.
* The genuine exterior Koszul complex of the maximal-ideal covector has
  finite length homology when tensored with any connective degreewise
  finite complex. Wedge insertion supplies the necessary nullhomotopies.
* If the normalized Betti sequence is not bounded by a polynomial of
  degree D, geometric windows on a discounted upper envelope give one
  positive mean with shift eigenvalue r. The mean is normalized on the
  original sequence, and kills every controlled degree-D polynomial
  profile after the same exponential factor.
* Actual tensor totalizations, finite cut exact sequences, and the
  minimal-cover cone give a length theory on the connective finite
  complexes. Its successive positive averages obey the same laws.
  In particular the high-degree vanishing error after one more average
  satisfies the one-sided recurrence
  `h_(a+1)(n+1) ≤ r h_(a+1)(n) + h_a(n+1)`.
  Consequently the vanishing on the degree-zero free module persists for
  D+2 averaging stages.
* Finite filtrations at the residue field give exact geometric
  convolutions, while those at the free module give upper bounds.
  Their binomial growth, evaluated on the actual residue resolution at
  degree e+1, forces the number of vanishing stages to be at most
  (e+1)ST, a contradiction.

The result is not a claim to solve the other independent open problems
4.3.4 and 4.3.8 in the same source.

## Closest prior work

* L. L. Avramov, [Infinite Free Resolutions](https://people.math.sc.edu/kustin/teaching/746/Avramov-Infinite-Free-Resolutions.pdf),
  Problem 4.3.7.
* [arXiv:2612.28548v1](https://arxiv.org/abs/2612.28548), Theorem B,
  Lemmas 3.1–3.2 and Section 3: Lyle's construction of positive length
  averages, iteration and binomial comparison for Betti growth. The
  additional ingredient here is a mean that annihilates an arbitrary
  prescribed polynomial profile, and the one-sided error bound giving a
  sufficient number of exact vanishing stages, with an explicit ring-only
  upper multiplicity. The manuscript announces forthcoming solutions of
  Avramov's Problems 4.3.4, 4.3.7 and 4.3.8; this should not be confused
  with a claim of priority over any forthcoming work.
* [arXiv:2610.29309](https://arxiv.org/abs/2610.29309), Theorem 2.2:
  Kimura's control of adjacent Betti number ratios. Such adjacent
  estimates alone do not give a polynomial bound at a prescribed
  exponential upper rate.
