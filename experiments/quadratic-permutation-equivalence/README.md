# Quadratic permutation equivalence

This directory holds the exact finite-field computational verifier and unit test suite accompanying the Lean 4 formalization in `TruthMines/QuadraticPermutationEquivalence/`, which disproves the Section 4 Conjecture of Xuan Pang, Yangcheng Li, Pingzhi Yuan, and Yuanpeng Zeng (*Determination of Some Types of Permutations over $\mathbb{F}_q^2$ with Low-Degree*, `arXiv:2508.01143`) and classifies fiberwise-linear quadratic shears $F_M$ on $K^3$.

## Scope: Lean vs Python

- The universal theorems in Lean under `TruthMines/QuadraticPermutationEquivalence/` hold for **every odd prime power $q$ and every dimension $n \ge 3$** (disproving the conjecture universally via non-square quadratic shears) and over **every field $K$** (complete classification of fiberwise-linear quadratic shears $F_M$).
- This Python suite provides an independent, exact computational verification on concrete finite fields and matrices:
  - exact construction and independent table-level axiom verification for eight finite fields ($\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_4, \mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_9, \mathbb{F}_{11}, \mathbb{F}_{13}$), covering prime fields, an odd prime-power quadratic extension ($\mathbb{F}_9 = \mathbb{F}_3[u]/(u^2 + 1)$), and an even-characteristic quadratic extension ($\mathbb{F}_4 = \mathbb{F}_2[u]/(u^2 + u + 1)$);
  - direct bijection and quotient-algebra non-tame obstruction verification of the non-square quadratic shear counterexample across `13` concrete $(\mathbb{F}_q, n)$ pairs; and
  - exhaustive matrix-by-matrix classification of all $q^4$ fiberwise-linear quadratic shears $F_M$ ($M \in M_2(\mathbb{F}_q)$) across $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_4, \mathbb{F}_5$ (`978` matrices total), confirming both the bijectivity criterion and the nilpotency / tame-equivalence dichotomy in odd and even characteristic alike.

## Files

- `verify_quadratic_permutation_equivalence.py` implements:
  - seven immutable `@dataclass(frozen=True, slots=True)` types (`FiniteField`, `QuotientAlgebra`, `FieldAxiomVerificationResult`, `NonSquareCounterexampleResult`, `ShearMatrixClassificationResult`, `ExhaustiveShearClassificationResult`, and `FullVerificationReport`) backed exclusively by exact built-in `int`, `str`, `bool`, and pure canonical nested `tuple`s (zero mapping-proxy wrappers, zero `dict` fields on dataclasses, zero `assert` statements, zero floating-point literals), with both `__setstate__` and `__init__` re-initialization blocked on all seven dataclasses, C-level safe type-name inspection immune to hostile metaclass `__name__` properties, and single-pass detached reconstruction on every validation boundary;
  - independent finite-field axiom validation and canonical arithmetic/label enforcement directly on explicit addition and multiplication tables (commutativity, associativity, distinct identities $0 \ne 1$, zero annihilation, unique additive and multiplicative inverses, distributivity, exact additive order of $1$ matching prime characteristic, exact canonical element labels, canonical residue/polynomial indexing modulo the verified monic irreducible extension modulus, and square/non-square counts, all re-verified directly inside `validate_field_axiom_result`);
  - exact verification (and full prime-and-extension-field re-verification inside all validators, using bounded exact integer exponentiation so huge forged dimensions never allocate large powers) of the universal non-square quadratic shear counterexample
    $$F(x_1, x_2, x_3, x_4, \dots, x_n) = (x_1,\; x_2 + x_1 x_3,\; x_3 + \delta x_1 x_2,\; x_4, \dots, x_n)$$
    for a verified non-square $\delta \in \mathbb{F}_q^\times$:
    1. bilateral inverse verification $G(F(x)) = x$ and $F(G(y)) = y$ over all $q^3$ points of $\mathbb{F}_q^3$ (using the nowhere-vanishing fiber determinant $1 - \delta x_1^2$),
    2. mandatory full exhaustive bijection verification over all $q^n$ points of $\mathbb{F}_q^n$ whenever $q^n \le 2401$, and
    3. explicit construction of the quotient algebra $R = \mathbb{F}_q[t]/(\delta t^2 - 1) = \mathbb{F}_q[t]/(t^2 - \delta^{-1})$ and direct verification of the distinct-input collision $F(t, t, -1, 0, \dots, 0) = F(t, 0, 0, 0, \dots, 0) = (t, 0, 0, 0, \dots, 0)$ in $R^n$, proving $F$ fails to be bijective over $R^n$ and therefore cannot be tame-equivalent to $\mathrm{id}$;
  - exhaustive verification over all $q^4$ matrices $M \in M_2(\mathbb{F}_q)$ for $q \in \{2, 3, 4, 5\}$ of the fiberwise-linear quadratic shear $F_M(x_1, x_2, x_3) = (x_1, (I_2 + x_1 M)(x_2, x_3)^T)$ (and full matrix-by-matrix re-verification of all $q^4$ matrices inside `validate_exhaustive_shear_classification_result` for $q \le 5$):
    1. direct exhaustive evaluation on all $q^3$ points of $\mathbb{F}_q^3$ proving $F_M$ permutes $\mathbb{F}_q^3 \iff \det(I_2 + t M) \ne 0$ for all $t \in \mathbb{F}_q$ (equivalently $M$ has no nonzero eigenvalue in $\mathbb{F}_q$);
    2. explicit constructive witness for every matrix proving $M^2 = 0 \iff F_M$ is tame-equivalent to $\mathrm{id}$: when $M^2 = 0$, constructs an explicit invertible $P \in GL_2(\mathbb{F}_q)$ with $P^{-1} M P \in \{0, \left(\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\right)\}$ and checks both matrix conjugation and pointwise affine conjugation $\operatorname{diag}(1, P)^{-1} \circ F_M \circ \operatorname{diag}(1, P)$ across $\mathbb{F}_q^3$; when $M^2 \ne 0$, constructs $R = \mathbb{F}_q[t]/(Q(t))$ for a monic irreducible factor $Q$ of $\det(I_2 + t M)$ (degree $1$ when non-bijective, degree $2$ when bijective) and verifies an explicit collision $(t, u, v) \ne (t, 0, 0)$ mapping to $(t, 0, 0)$ in $R^3$;
  - global `field_name` consistency enforcement across all three suites in `validate_full_verification_report` and exact full-field `_validate_default_cli_report` checking every field of every default suite entry and sample witness on the single-pass detached report before CLI formatting and exit.
- `test_verify_quadratic_permutation_equivalence.py` runs `28` `unittest` checks covering static AST auditing (zero `assert`, zero float literals, zero mapping-proxy imports/uses across verifier and tests, all 7 dataclasses frozen and slotted with zero `dict` fields), finite-field and quotient-algebra arithmetic, non-square sharpness (verifying every non-square succeeds and every nonzero square induces an explicit collision on $\mathbb{F}_q^3$), higher-dimensional bilateral inverses, exhaustive shear classification closed-form counts and all four matrix regimes (including scalar $-I_2$ and even-characteristic $\mathbb{F}_2, \mathbb{F}_4$), tampering and forgery rejection across both prime and extension fields (including bypassed `degree=None`, square $\delta=2$ in $\mathbb{F}_9$, forged $I_2$ as nilpotent in $\mathbb{F}_4$, permuted $\mathbb{F}_5$ tables, swapped canonical `element_labels` in $\mathbb{F}_3$ and $\mathbb{F}_9$, huge forged `dimension = 1 << 40`, global `field_name` conflicts across suites, forged image size, mismatched quotient modulus/generator, and skipped exhaustive checks), hostile boundary types (including `EmptyStrSub("")`, `BrokenOrderInt`, `SampleIntEnum`, `SpoofedTuple`, `CustomMapping`, hostile metaclass `__name__` properties, `__setstate__` and `__init__` re-initialization blocking on all 7 dataclasses, and subclasses of all 7 dataclasses), single-pass detached reconstruction and `EvilEqProbe` immutability checks, `_validate_default_cli_report` anti-swap enforcement, full genuine re-verification when `run_full_verification()` is monkeypatched with a prebuilt default report, and CLI execution.

## Verified suites

1. **Finite Field Axiom Suite (8 fields):**
   - Prime fields: $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_{11}, \mathbb{F}_{13}$.
   - Irreducible quadratic extensions: $\mathbb{F}_4 = \mathbb{F}_2[u]/(u^2 + u + 1)$ (4 squares, 0 non-squares) and $\mathbb{F}_9 = \mathbb{F}_3[u]/(u^2 + 1)$ (5 squares, 4 non-squares).
2. **Non-Square Quadratic Shear Counterexamples (13 cases):**
   - $(\mathbb{F}_q, n)$ for $q \in \{3, 5, 7, 9, 11, 13\}$ and $n \in \{3, 4\}$, plus $(\mathbb{F}_3, 5)$.
   - Full exhaustive evaluation on all $q^n$ points verified for all 10 cases with $q^n \le 2401$ ($\mathbb{F}_3^3, \mathbb{F}_3^4, \mathbb{F}_3^5, \mathbb{F}_5^3, \mathbb{F}_5^4, \mathbb{F}_7^3, \mathbb{F}_7^4, \mathbb{F}_9^3, \mathbb{F}_{11}^3, \mathbb{F}_{13}^3$); bilateral $\mathbb{F}_q^3$ inverse verification and quotient-algebra collision in $R = \mathbb{F}_q[t]/(\delta t^2 - 1)$ verified for all 13 cases.
3. **Exhaustive $M_2(\mathbb{F}_q)$ Fiberwise-Linear Shear Classification (978 matrices total):**

| Field | Char | Total ($q^4$) | Bijective ($q^2 + \frac{q^2(q-1)^2}{2}$) | Nilpotent / Tame ($q^2$) | Non-Tame Quadratic Permutations ($\frac{q^2(q-1)^2}{2}$) |
| :--- | ---: | ---: | ---: | ---: | ---: |
| $\mathbb{F}_2$ | 2 | 16 | 6 | 4 | 2 |
| $\mathbb{F}_3$ | 3 | 81 | 27 | 9 | 18 |
| $\mathbb{F}_4$ | 2 | 256 | 88 | 16 | 72 |
| $\mathbb{F}_5$ | 5 | 625 | 225 | 25 | 200 |
| **Total** | | **978** | **346** | **54** | **292** |

## Running the verifier

Run the unit tests and verifier from the repository root under both normal and `-O` execution:

```bash
python3 -B -m unittest discover -s experiments/quadratic-permutation-equivalence -p 'test_*.py' -v
python3 -O -B -m unittest discover -s experiments/quadratic-permutation-equivalence -p 'test_*.py' -v
python3 -B experiments/quadratic-permutation-equivalence/verify_quadratic_permutation_equivalence.py
python3 -O -B experiments/quadratic-permutation-equivalence/verify_quadratic_permutation_equivalence.py
```
