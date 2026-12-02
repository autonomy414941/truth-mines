# Bi-twisted conjugacy sharp upper bound

This directory holds the exact finite-group computational verifier and unit test suite accompanying the Lean 4 formalization in `TruthMines/BiTwistedConjugacyUpperBound/` resolving Question 3.12 of Pieter Senden and Sam Tertooy (`arXiv:2603.01679v2`, *Math. Nachr.* 2026) on finite groups attaining the sharp bi-twisted conjugacy upper bound

$$R(\varphi, \psi) = \frac{p + q - 1}{pq} |G|.$$

The universal theorem in Lean under `TruthMines/BiTwistedConjugacyUpperBound/` holds for all finite groups of arbitrary order. This Python script provides an independent, exact computational verification across a concrete suite of 28 finite groups (4 abelian controls and 24 non-abelian groups of orders 6 to 54), checking 5,265 endomorphisms and 28,157 bi-twisted $(\varphi, \psi)$ pairs directly from Cayley multiplication tables.

## Files

- `verify_bi_twisted_conjugacy_upper_bound.py` implements exact finite-group Cayley-table validation (consecutive C-slot `object.__getattribute__` reads on `@dataclass(frozen=True, slots=True)` objects verifying closure, two-sided identity, unique left/right inverses, and associativity on freshly detached immutable copies), exact group invariants ($Z(G)$, $G'$, $G/G'$, $\exp(G/G')$, the prime pair $(p, q)$ of Proposition 3.9 / `prop:upperboundBiTwistedConjugacyNumbers`, and the exact reduced integer fraction for $\frac{p+q-1}{pq}|G|$), Side A evaluation of the algebraic classification criterion, Side B complete `End(G)` enumeration via verified generating sets with full $|G| \times |G|$ homomorphism checks, dual independent bi-twisted Reidemeister orbit counting (direct Union-Find on $y = \varphi(g) x \psi(g)^{-1}$ cross-checked against direct Burnside fixed-point counting), explicit cyclic-image witness endomorphism construction via Baer extension on $G/G'$, and slotted frozen report dataclasses backed exclusively by pure canonical nested `tuple`s (detaching nested dataclass tuples on construction) with tight mathematical invariant checks (including $|G|^{\lfloor\log_2|G|\rfloor}$ endomorphism count bounds, uniform witness fiber sizes, and branch-count consistency) and exact 24-field default CLI spec enforcement. It uses pure Python stdlib arithmetic with exact built-in `int` values, exact `tuple` API boundaries, no floating-point numbers, no `MappingProxyType`, and no `assert` statements.
- `test_verify_bi_twisted_conjugacy_upper_bound.py` runs `unittest` checks covering static AST verification (zero `assert` statements, zero float literals, zero `MappingProxyType`, `__slots__` on every dataclass), prime-order abelian boundary cases with non-integer rational bounds $(2p-1)/p$, Example 3.11 (`Q_8`) and its direct-product contrast (`Q_8 x C_2` vs `Q_8 x C_4`), the strict gap between non-central diagonal max and non-trivial pair max on `Q_16` ($7 < 8 < 12$), higher prime-power witnesses (`Dic_3` and `Q_8 x C_4`), dual-branch attainment (`S_3 x C_3`), exclusive `(q, p)`-branch attainment (`D_18 x C_3` vs non-attaining `D_18`), Union-Find/Burnside agreement, comma-colliding direct-product labels, group-axiom and non-endomorphism tampering rejection, adversarial boundary types (including empty `str` subclasses on every group constructor) and subclass rejection, nested dataclass detachment, nested report forgery (including excessive endomorphism counts, branch-count mismatches, and non-uniform witness fiber sizes), and `_validate_default_cli_report` completeness plus CLI execution.

## Verified claims

For every finite group $G$ in the suite, `verify_bi_twisted_conjugacy_upper_bound.py` independently verifies:

1. **Finite group axioms and exact invariants:** closure, identity, unique left and right inverses, associativity, $Z(G)$, $G'$, $G/G'$, $\exp(G/G')$, prime pair $(p, q)$ ($p$ is the smallest prime dividing $|G|$; $q = p$ if $p^3 \mid |G|$ or $|G| \in \{p, p^2\}$, and otherwise $q$ is the second smallest prime dividing $|G|$), and exact reduced fraction for $\frac{p+q-1}{pq}|G|$.
2. **Side A (algebraic classification criterion):** directly checks all $x \in G \setminus Z(G)$ and $(r, s) \in \{(p, q), (q, p)\}$ for an $r$-element $x$ satisfying $x^r \in Z(G)$, $[G : C_G(x)] = s$, and $\operatorname{ord}(x) \mid \exp(G/G')$.
3. **Side B (complete `End(G)` enumeration and dual orbit counting):** enumerates all $\varphi \in \operatorname{End}(G)$ and computes $R(\varphi, \psi)$ by both direct Union-Find orbit counting and direct Burnside fixed-point counting, verifying exact agreement:
   - **Exhaustive all-pairs mode (`|End(G)| <= 64`, 18 groups):** checks all $|\operatorname{End}(G)|^2$ ordered pairs $(\varphi, \psi)$, verifying $R(\varphi, \psi) \le \min(R(\varphi, \varphi), R(\psi, \psi))$, Proposition 3.9 (`prop:upperboundBiTwistedConjugacyNumbers`: $R(\varphi, \psi) > \frac{p+q-1}{pq}|G| \iff R(\varphi, \psi) = |G| \iff (\varphi = \psi \text{ and } \operatorname{im}(\varphi) \le Z(G))$), and exact abelian maximum $|G|/p$.
   - **Exhaustive diagonal mode (`|End(G)| > 64`, 10 non-abelian groups):** checks all $|\operatorname{End}(G)|$ diagonal pairs $(\varphi, \varphi)$ (which completely determines non-abelian upper-bound attainment because $R(\varphi, \psi) \le \min(R(\varphi, \varphi), R(\psi, \psi))$ and non-equal central pairs satisfy $R(\varphi, \psi) \le |G|/p < \frac{p+q-1}{pq}|G|$).
4. **Two-way equivalence and explicit cyclic-image witness:** verifies that attainment in Side B holds if and only if Side A holds, and whenever Side A holds, constructs an explicit endomorphism $\varphi_x \in \operatorname{End}(G)$ with $\operatorname{im}(\varphi_x) = \langle x \rangle$ via Baer extension on $G/G'$ and directly verifies $R(\varphi_x, \varphi_x) = \frac{p+q-1}{pq}|G|$.

### Suite covered (28 groups: 15 attaining, 13 non-attaining)

- **Abelian controls (4 groups; all exhaustive-pairs, all non-attaining with exact max $|G|/p$):** `C_4`, `C_2 x C_2`, `C_6`, `C_8`.
- **Non-abelian $p^3 \mid |G|$, attaining (6 groups):**
  - Exhaustive-pairs (2): `D_8`, `M_16`.
  - Exhaustive-diagonal (4): `D_8 x C_2`, `Heis_3` ($C_3^2 \rtimes C_3$, order 27), `M_27` ($C_9 \rtimes C_3$, order 27), `Q_8 x C_4` (order 32, higher prime-power order-4 witness rescuing `Q_8`).
- **Non-abelian $p^3 \mid |G|$, non-attaining (6 groups):**
  - Exhaustive-pairs (3): `Q_8` (Example 3.11 of `arXiv:2603.01679v2`, max $5 < 6$), `Q_16` (diagonal max $7 <$ full-pair max $8 < 12$), `SD_16` (max $10 < 12$).
  - Exhaustive-diagonal (3): `D_16`, `Q_8 x C_2`, `A_4 x C_2`.
- **Non-abelian $p^3 \nmid |G|$, attaining (9 groups):**
  - Exhaustive-pairs (8): `S_3`, `D_10`, `D_12`, `Dic_3` (order-4 witness), `D_14`, `S_3 x C_3` (attains via both `(p, q)` and `(q, p)` branches), `F_20` ($p^2 = 4 < 5 = q$), `C_7 : C_3` (odd order, $(p, q) = (3, 7)$).
  - Exhaustive-diagonal (1): `D_18 x C_3` (order 54, attains exclusively via the `(q, p) = (3, 2)` branch).
- **Non-abelian $p^3 \nmid |G|$, non-attaining (3 groups):**
  - Exhaustive-pairs (1): `A_4`.
  - Exhaustive-diagonal (2): `D_18` (direct non-attaining contrast to `D_18 x C_3`), `A_4 x C_3`.

## Running the verifier

Run the verifier and unit tests from the repository root under both normal and `-O` execution:

```bash
python3 -B experiments/bi-twisted-conjugacy-upper-bound/verify_bi_twisted_conjugacy_upper_bound.py
python3 -O -B experiments/bi-twisted-conjugacy-upper-bound/verify_bi_twisted_conjugacy_upper_bound.py
python3 -B -m unittest discover -s experiments/bi-twisted-conjugacy-upper-bound -p 'test_*.py' -v
python3 -O -B -m unittest discover -s experiments/bi-twisted-conjugacy-upper-bound -p 'test_*.py' -v
```
