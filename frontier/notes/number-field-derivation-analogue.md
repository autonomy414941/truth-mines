---
status: hypothesis
related: [abc-conjecture, beal-conjecture, szpiro-conjecture, vojta-conjecture]
summary: Structural hypothesis on finding a non-degenerate derivation analogue over number fields that unlocks multiple Diophantine conjectures at once.
---

# Number-Field Analogue of Function-Field Derivation

## Motivation and scope (testable hypothesis, not an order)

Across function fields $\mathbb{F}_q(t)$ or $\mathbb{C}(t)$, deep Diophantine theorems such as Mason–Stothers (the polynomial $abc$ theorem) and function-field Fermat/Beal bounds admit short proofs because polynomial differentiation is an additive derivation satisfying the Leibniz rule and lowering degree. Over $\mathbb{Z}$ and algebraic number fields, no analogous additive derivation exists, and the corresponding conjectures ($abc$, Beal / generalized Fermat, Szpiro, Vojta) remain open.

This note records a structural research hypothesis: rather than attacking individual Diophantine signatures by isolated case work, discovering or formalizing a genuinely non-degenerate structural analogue of differentiation (or a unifying invariant playing its role in arithmetic geometry) could cut across multiple conjectures simultaneously. Under Mission Command, this is a **testable lead, not a directive to stay locked onto one approach**: investigate concrete mechanisms against primary literature and exact tests, deepen what survives, and record verified obstructions and pivot whenever a candidate collapses.

## Verified obstructions

First-pass arithmetic-derivative and low-order jet routes have already been audited and refuted or reduced to known elementary identities (do not repeat these):

- **Lagarias / Leibniz arithmetic derivative Wronskian.** The arithmetic Wronskian vanishes identically on $W_{\mathrm{Leib}}(4^k, 27^k) = 0$ and fails additivity, reproducing the known collapse analyzed by Pasten (2021) without yielding an $abc$ height bound.
- **Buium order-1 and $3 \times 3$ jet Wronskians.** The nonlinear $p$-derivation term cancels in the order-1 Wronskian $W_p(a, b) = ab(a^{p-1} - b^{p-1})/p$. For odd primes $p \in S$, the $p$-adic valuation reduces trivially to $v_p(abc) - 1$ by Lifting the Exponent (LTE), mod-$p$ vanishing outside $S$ matches random $1/p$ Fermat-quotient behavior, order-1 jet torsion reduces to $u^2 - u + 1 \equiv 0 \pmod{p^2}$, and $\gcd_{p \ge 3} |W_p| = abc(b-a)/\operatorname{rad}_{\mathrm{odd}}$ retains archimedean degree $\ge 4$ with no $abc$ height bound.
- **Direct LLL Stepanov-carry auxiliary polynomials ($c_{0,2} = 0$).** Constructing low-norm integer auxiliary polynomials via LLL with vanishing $c_{0,2}$ reduces to the three-line triangle-inequality tautology $c \le \|P\|_1 \operatorname{rad}(abc)$ (while $xy(x+y)$ trivially vanishes on $abc$ at degree $D \ge 3$).
- **Small-box Beal / generalized Fermat searches.** Box searches up to $10^{15}$ lie far below published $> 10^{21}$ searches, signature $(3,3,7)$ is already settled (Kraus 1998; Chen–Siksek 2009), and small-modulus congruence filters for $(3,5,5)$ or $(4,5,5)$ are elementary cyclotomic checks.

## Open hypotheses

- **Higher-order arithmetic jet spaces and differential modular forms.** Test whether order $\ge 2$ nonlinear Buium jet invariants (beyond the cancelling order-1 Wronskian) produce genuinely non-elementary Diophantine constraints on $S$-unit or Frey-curve families.
- **$\Lambda$-rings, Borger's $\mathbb{F}_1$-geometry, and global Frobenius-lift obstructions.** Identify concrete finite-data or Lean-formalizable obstructions separating global Frobenius lifts from naive prime-by-prime $p$-derivations.
- **Formalizable No-Go theorems in Lean 4.** Where a broad natural class of additive/multiplicative "arithmetic derivation" operators provably cannot yield sub-exponential $abc$ bounds, a sharp machine-checked obstruction theorem in `TruthMines/` clarifies the exact axioms any genuine substitute must break.
