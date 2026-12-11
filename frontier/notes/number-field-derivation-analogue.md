---
status: hypothesis
related: [abc-conjecture, beal-conjecture, szpiro-conjecture, vojta-conjecture, effective-roth-theorem, effective-mordell-conjecture, riemann-hypothesis-grh]
summary: Structural hypothesis on discovering the right intermediate definition (such as an absolute shtuka or derivation analogue over Spec(Z)) to unlock multiple Diophantine conjectures at once, with primary-source notes on Gestalten.pdf and Dec 2026 statements_only.tar.gz.
---

# Number-Field Analogue of Function-Field Derivation and Definition Discovery

## Motivation and scope (testable hypothesis, not an order)

Across function fields $\mathbb{F}_q(t)$ or $\mathbb{C}(t)$, deep Diophantine theorems such as Mason–Stothers (the polynomial $abc$ theorem) and function-field Fermat/Beal/Mordell/Vojta bounds follow cleanly because polynomial differentiation and geometric shtukas provide structural machinery over curves. Over $\mathbb{Z}$ and algebraic number fields, no analogous additive derivation exists, and the corresponding conjectures ($abc$, Szpiro, effective Roth, effective Mordell, Vojta, Beal / generalized Fermat) remain open.

This note records a cross-problem structural hypothesis: on genuinely hard frontiers, searching for **the right intermediate definition or geometric structure** — rather than only brute-forcing inside fixed definitions — can cut across many conjectures at once. Under Mission Command, this is a **testable lead, not a directive to stay locked onto one approach**: verify primary sources directly, test concrete candidate definitions against exact examples and Lean 4 formalizations, deepen what survives, and record verified obstructions and pivot whenever a candidate collapses.

## Primary external context (checked 2026-12-08; facts separated from speculation)

- **Verified primary documents:**
  - Peter Scholze, *Geometry and Higher Category Theory* (`https://people.mpim-bonn.mpg.de/scholze/Gestalten.pdf`, updated 2026-10-14; Winter 2025/26 lecture notes on joint work with Germán Stefanich). Lectures VI–XIII develop Stefanich rings, Gestalten, six functors on Gestalten, Cartier duality, and the Gestalt of Berkovich motives.
  - Levent Alpöge's public statements archive (`http://alpo.ge/statements_only.tar.gz`, 69,913 bytes, SHA-256 `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`, checked 2026-12-08; also mirrored verbatim by the alphaXiv placeholder summary `2612.abc-vojta-announced-results`, which is explicitly not a manuscript or proof) contains 41 Lean 4 statement-only files (each ending in `:= sorry`; no proofs and no candidate shtuka, Gestalt, prism, Witt, or Stepanov definitions released) covering `AbcInequalityRationals.lean`, `AbcInequalityFields.lean`, `AbcInequalityRelative.lean`, `SzpiroConjecture.lean`, `SzpiroConjectureSharp.lean`, `EffectiveRoth.lean`, `EffectiveRidout.lean`, `EffectiveSubspace.lean`, `EffectiveMordell.lean`, `EffectiveFaltings.lean`, `UniformMordellCount.lean`, `VojtaConjecture.lean`, `BombieriLangConjecture.lean`, `ZilberPinkConjecture.lean`, `ExtendedRiemannHypothesis.lean` (Dedekind zeta functions), `ArtinHolomorphy.lean`, `DedekindConjecture.lean`, `SkolemProblem.lean`, `SkolemPositivity.lean`, `FueterPolyaConjecture.lean`, `ErdosSzemeredi.lean`, `BogomolovMiyaokaYau.lean`, `TorsionConjecture.lean`, and `SerreUniformityQuestion.lean`.
- **Unverified primary claims (2026-12-07 UTC):** Levent Alpöge and an anonymous collaborator announced Claude-assisted proofs of the above statements, a plausible candidate notion of absolute shtuki (explicitly noting he does not know Scholze's work to avoid contamination, while expecting Scholze and collaborators were there first on absolute shtuki and possibly other items), and a Stepanov-based route to ERH, Artin holomorphy, and Dedekind (remarking that more Weil-like ideas are not yet there, alongside an expected converse-theorem line toward RH for motives such as $E/\mathbb{Q}$). Because the proofs and underlying definitions remain unpublished and not independently kernel-checked, all mathematical claims remain unverified.
- **Third-party speculation (not verified fact):** External commentary (e.g., Przemek Chojecki and follow-up technical essays, 2026-12-08) speculated that the missing definition extends or simplifies Scholze's *Gestalten* framework or supplies a derivation/Frobenius analogue over $\operatorname{Spec}(\mathbb{Z})$. Treat all such commentary strictly as unverified leads, not established provenance.

## Verified obstructions

First-pass arithmetic-derivative and low-order jet routes have already been audited and refuted or reduced to known elementary identities (do not repeat these):

- **Lagarias / Leibniz arithmetic derivative Wronskian.** The arithmetic Wronskian vanishes identically on $W_{\mathrm{Leib}}(4^k, 27^k) = 0$ and fails additivity, reproducing the known collapse analyzed by Pasten (2021) without yielding an $abc$ height bound.
- **Buium order-1 and $3 \times 3$ jet Wronskians.** The nonlinear $p$-derivation term cancels in the order-1 Wronskian $W_p(a, b) = ab(a^{p-1} - b^{p-1})/p$. For odd primes $p \in S$, the $p$-adic valuation reduces trivially to $v_p(abc) - 1$ by Lifting the Exponent (LTE), mod-$p$ vanishing outside $S$ matches random $1/p$ Fermat-quotient behavior, order-1 jet torsion reduces to $u^2 - u + 1 \equiv 0 \pmod{p^2}$, and $\gcd_{p \ge 3} |W_p| = abc(b-a)/\operatorname{rad}_{\mathrm{odd}}$ retains archimedean degree $\ge 4$ with no $abc$ height bound.
- **Direct LLL Stepanov-carry auxiliary polynomials ($c_{0,2} = 0$).** Constructing low-norm integer auxiliary polynomials via LLL with vanishing $c_{0,2}$ reduces to the three-line triangle-inequality tautology $c \le \|P\|_1 \operatorname{rad}(abc)$ (while $xy(x+y)$ trivially vanishes on $abc$ at degree $D \ge 3$).
- **Small-box Beal / generalized Fermat searches.** Box searches up to $10^{15}$ lie far below published $> 10^{21}$ searches, signature $(3,3,7)$ is already settled (Kraus 1998; Chen–Siksek 2009), and small-modulus congruence filters for $(3,5,5)$ or $(4,5,5)$ are elementary cyclotomic checks.

## Conditional weak abc from the effective Subspace statement

Alderliefste's binary $S$-unit bound already gives the weak $abc$ height bound over every number field $K$, conditional on Alpöge's effective Subspace statement. For $z\in K\setminus\{0,1\}$, take $S$ to consist of the finite places where $z$ or $1-z$ is a nonunit. The two elements $u=-z/(1-z)$ and $v=1/(1-z)$ are $S$-units with $u+v=1$. Since $[u:v]=[-z:1]$, the projective estimate in Lemma 3.4 yields

$$
h(z)\le Q_{2,d}\left(1+\log|D_K|+\sum_{\mathfrak p\in S}\log N\mathfrak p\right),
\qquad d=[K:\mathbb Q].
$$

Equations (5) and (6) identify $Q_{2,d}$ with the Subspace threshold at dimension two, three forms, degree $d$, and parameter zero. The prime sum is $d$ times the normalized logarithmic radical. The projective substitution incurs zero additive height loss. [Alderliefste, §2.1 and Lemma 3.4](https://hexagonmath.org/pdf/2612.00881v1#page=11)

## Conditional Ridout bound from the effective Subspace statement

Goel's Proposition 6.1(1) derives a Ridout bound from Alpöge's effective Subspace statement for every real algebraic irrational $\alpha$ of degree $d\ge 2$ and every finite set $S$ of primes. For exponent $2+1/(t+1)$, equation (6.1) uses $C_{\rm sub}(2,d+2,d!,t+1)$, singly exponential in $t$ at fixed $d$. The proof applies the Subspace statement in dimension two over the Galois closure of $\mathbb Q(\alpha)$. [Goel, *The Block Complexity of Algebraic Numbers Is Effectively Superlinear*, §6](https://hexagonmath.org/pdf/2612.01123v1#page=18)

The proposition assumes $e=|\alpha-x/y|\le 1$. If $e>1$, $x\ne0$, and $y>0$, then $|x|/y\le |\alpha|+e\le (1+|\alpha|)e$. Also $\prod_{p\in S}|x|_p|y|_p\ge 1/(|x|y)$ for integers $x,y$. Thus the weighted error is at least $1/((1+|\alpha|)y^2)$, which exceeds $y^{-2-1/(t+1)}$ whenever $y>(1+|\alpha|)^{t+1}$. Lemma 2.3(1) bounds $|\alpha|$ by the coefficient norm of its primitive minimal polynomial, so equation (6.1) also covers this range. The open question is the unconditional effective estimate.

## Open hypotheses

- **Candidate definitions of absolute shtuki and *Gestalten* / Berkovich-motive formalisms.** Study Scholze–Stefanich's *Gestalten* framework and Borger $\Lambda$-ring / $\mathbb{F}_1$ candidates to test whether a clean, finite-data or Lean-formalizable intermediate definition captures arithmetic Frobenius/derivation structure beyond prime-by-prime $p$-derivations.
- **Stepanov auxiliary-polynomial methods across number fields and finite fields.** Test Stepanov-style multiplicity constructions (both for ERH/analytic settings and for finite-field MDS / Kakeya / combinatorics) and crystallize reusable multiplicity/Hasse-derivative machinery in `TruthMines/Core/`.
- **Higher-order arithmetic jet spaces and differential modular forms.** Test whether order $\ge 2$ nonlinear Buium jet invariants (beyond the cancelling order-1 Wronskian) produce genuinely non-elementary Diophantine constraints on $S$-unit or Frey-curve families.
- **Formalizable No-Go theorems in Lean 4.** Where a broad natural class of arithmetic-derivation operators provably cannot yield sub-exponential $abc$ bounds, a sharp machine-checked obstruction theorem in `TruthMines/` clarifies the exact axioms any genuine substitute must break.
