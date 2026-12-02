# Stochastic voting structural acyclicity

This directory holds the exact pure-Python computational verifier and unit test suite accompanying the Lean 4 formalization in `TruthMines/StochasticVotingAcyclicity/`, which proves Conjecture 1 (`\label{conj:strict-majority-acyclic}`) of Pavel Chebotarev and Anastasia Ivanova (*Cooperation, Competition, and Social Dynamics in Voting on Stochastic Reforms*, `arXiv:2612.00058v1`).

## Scope: Lean vs Python

- The universal theorem in Lean under `TruthMines/StochasticVotingAcyclicity/` proves acyclicity of the digraph of strictly beneficial one-agent open-group structural transitions in an $I \mid G1 \mid G2$ society under simple majority $t = \lfloor n / 2 \rfloor$ in a neutral Gaussian environment $N(0, \sigma)$ for **every population size $n \ge 1$**.
- This standalone Python suite provides an independent, exact rational and integer computational verification (zero floating-point literals, zero `math.sqrt` — all Expected Capital Gain comparisons use exact rational squaring):
  - exact digraph construction, topological-sort certification, threshold monotonicity verification, and exhaustive three-barrier checking (Lemmas A, B, and C) across **50 populations**: all $n \in \{1, \dots, 45\}$ (extending beyond the paper's $n \le 39$ computational range, including exact reproduction of the $n = 25$ anchor of **351 states and 778 directed edges**) plus larger populations $n \in \{50, 60, 61, 80, 100\}$ (`30,937` states and `72,240` directed edges total);
  - exact verification of all analytic inequalities and finite base cases underlying the proof: Wallis central-binomial rational bounds, binomial Mill's-ratio bounds, central-binomial ratio bounds, the 22 finite Regime-1 base cases for $\ell \in \{0, 1, 2, 3, 4\}$, the algebraic Regime-1 inequality across $5 \le \ell \le 100$, and the Pascal identity connecting Theorem `th:GaussRes` Eq. `e:vsN` directly to binomial pivotality probabilities; and
  - exact rational verification of Example `ex:strict-voluntary-cycles` at $n = 25, t = 18$ (explicit strictly beneficial 3-cycle and 4-cycle), threshold-reflection digraph identity at $t = 6$, and the exhaustive $t \in \{0, \dots, 24\}$ acyclicity sweep confirming cycles exist iff $t \in \{4, 5, 6, 18, 19, 20\}$.

## Files

- `verify_stochastic_voting_acyclicity.py` implements:
  - five immutable `@dataclass(frozen=True, slots=True)` types (`TransitionWitness`, `PopulationVerificationResult`, `AnalyticBoundsVerificationResult`, `NonMajorityCycleResult`, and `FullVerificationReport`) backed exclusively by exact built-in `int`, `str`, `bool`, and pure canonical nested `tuple`s (canonical reduced `(num, den)` exact-`int` pairs for exact rationals, zero mapping-proxy wrappers, zero `dict` fields on dataclasses, zero `assert` statements, zero floating-point literals, zero `math.sqrt`), with both `__setstate__` and `__init__` re-initialization blocked on all five dataclasses, C-level safe type-name inspection immune to hostile metaclass `__name__` properties, bounded input checks before allocation, and single-pass detached reconstruction on every validation boundary;
  - exact `fractions.Fraction` and exact-integer evaluators for scaled individualist and group Expected Capital Gains from Theorem `th:GaussRes` (Eqs. `e:egoN`, `e:vsN`, `e:dgr1N`, $\mu = 0$), comparing all transitions by exact rational squaring:
    - $E_G(a, b) > E_I(a - 1, b) \iff C_{\mathrm{num}}(a, b)^2 > 4 a \, E_I(a - 1, b)^2$,
    - $E_I(a - 1, b) > E_G(a, b) \iff 4 a \, E_I(a - 1, b)^2 > C_{\mathrm{num}}(a, b)^2$,
    - $E_G(a + 1, b - 1) > E_G(b, a) \iff b \, C_{\mathrm{num}}(a + 1, b - 1)^2 > (a + 1) \, C_{\mathrm{num}}(b, a)^2$;
  - full genuine mathematical re-verification inside every `validate_*` boundary (re-running exact graph construction, Kahn topological sorting with per-edge rank verification, $M(n)$ monotonicity, Lemmas A/B/C, analytic rational bounds, and non-majority cycle/threshold sweeps) with cheap exact-type, flag, and closed-form count validation BEFORE allocating any binomial/Pascal tables, plus single-pass `object.__getattribute__` default-spec pre-validation in `_validate_default_cli_report` before heavy recomputation.
- `test_verify_stochastic_voting_acyclicity.py` runs `19` `unittest` checks covering static AST auditing (zero `assert`, zero float literals, zero `sqrt`, zero mapping-proxy imports/uses across verifier and tests, all 5 dataclasses frozen and slotted with zero `dict` fields), exact binomial/Pascal identities, full state-by-state equivalence between the `Fraction` formulas and the exact-integer digraph engine, exact $n = 25$ reproduction including empty-target `small = 0` Lemma A pairs and boundary populations ($M(n) = \lfloor n / 2 \rfloor$ vs $M(n) < \lfloor n / 2 \rfloor$), analytic bounds and finite base cases, the exact tight equality of the stronger $2 b(\ell)$ Mill's-ratio bound at $(\ell, k) = (2, 2)$ ($1/4 = 1/4$), non-majority cycles at $t = 18$ and reflected $t = 6$, hostile boundary types (`None`, `bool`, `SampleIntEnum`, `BrokenOrderInt`, `EvilStr`, `EmptyStrSub("")`, `SpoofedTuple`, `CustomMapping`, `UserDict`, hostile metaclass `__name__` properties, huge forged bounds, dataclass subclasses, uninitialized and partially initialized `object.__new__` instances, blocked `__init__` and `__setstate__`), forgery rejection across every dataclass field, zero-table-allocation rejection of forged DoS metadata (`max_wallis_r = 500`, `all_bounds_verified = False`) in `validate_analytic_bounds_result`, `_validate_default_cli_report`, and `main()`, detached reconstruction and `EvilEqProbe` immutability checks, and genuine mathematical re-verification even when `run_full_verification()` is monkeypatched in `main()`.

## Verified highlights

### 1. Simple-majority DAG & three-barrier verification (50 populations)

Across all 50 populations ($n \in \{1, \dots, 45\} \cup \{50, 60, 61, 80, 100\}$): **30,937 states**, **72,240 directed edges**, **15,103 Lemma A pairs** (all $0 \le \mathrm{small} < \mathrm{large}$ with $\mathrm{small} + \mathrm{large} \le n$, including all `1,386` empty-target $\mathrm{small} = 0$ pairs; `0` violations), **14,398 Lemma B pairs** (`0` violations, `0` Zone 2 `I -> small` edges), and **14,487 Lemma C pairs** (`0` violations, `0` Zone 1 `big -> I` edges), all certified acyclic with explicit topological orderings.

| $n$ | $t = \lfloor n / 2 \rfloor$ | States | Directed edges | $M(n)$ | DAG depth | Equilibria | Lemma A / B / C pairs |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| 1 | 0 | 3 | 0 | 0 | 0 | 3 | 1 / 0 / 1 |
| 2 | 1 | 6 | 4 | 1 | 1 | 3 | 2 / 1 / 2 |
| 3 | 1 | 10 | 10 | 1 | 2 | 3 | 4 / 2 / 4 |
| 10 | 5 | 66 | 126 | 4 | 14 | 3 | 30 / 25 / 30 |
| **25** | **12** | **351** | **778** | **10** | **46** | **3** | **169 / 156 / 165** |
| 39 | 19 | 820 | 1,898 | 15 | 75 | 3 | 400 / 380 / 384 |
| 45 | 22 | 1,081 | 2,528 | 17 | 89 | 3 | 529 / 506 / 504 |
| 50 | 25 | 1,326 | 3,146 | 19 | 101 | 3 | 650 / 625 / 620 |
| 60 | 30 | 1,891 | 4,526 | 23 | 123 | 3 | 930 / 900 / 888 |
| 61 | 30 | 1,953 | 4,648 | 23 | 124 | 3 | 961 / 930 / 912 |
| 80 | 40 | 3,321 | 8,036 | 31 | 169 | 3 | 1,640 / 1,600 / 1,568 |
| 100 | 50 | 5,151 | 12,546 | 38 | 213 | 3 | 2,550 / 2,500 / 2,418 |

### 2. Analytic rational bounds & finite base cases

- **Wallis bounds**: $1 / (4r + 1) \le b(2r)^2 \le 1 / (3r + 1)$ for all $0 \le r \le 100$ (`101` cases) and $1 / (2m + 3) \le b(m)^2 \le 2 / (3m + 2)$ for all $0 \le m \le 200$ (`201` cases).
- **Binomial Mill's ratio**: $(\sum_{j=k}^{\ell} p(\ell, j)) \cdot 2 b(\ell) \le p(\ell, k)$ for all $0 \le \ell \le 100$ and $\lfloor \ell / 2 \rfloor + 1 \le k \le \ell$ (`2,550` pairs; exact tight equality $1/4 = 1/4$ at $(\ell, k) = (2, 2)$).
- **Central-binomial ratio**: $(b(\ell) / b(\ell + k + 1))^2 \le (\ell + k + 2) / \ell$ for all $1 \le \ell \le 100$, $1 \le k \le 25$ (`2,500` pairs).
- **Regime-1 finite base cases & algebraic bound**: all `22` feasible $(\ell, k, c)$ triples across $\ell \in \{0, 1, 2, 3, 4\}$ satisfy $(c + k) b(\ell)^2 \le (1 + k b(\ell))^2$; all `39,030` triples across $5 \le \ell \le 100$ satisfy the squared algebraic Regime-1 inequality.
- **Eq. `e:vsN` Pascal identity**: $2 (P(k - 1, \ell - 1) - P(k, \ell)) = p(\ell - 1, k)$ for all $1 \le \ell \le 40$, $-2 \le k \le \ell + 1$ (`980` pairs).

### 3. Non-simple-majority cycles ($n = 25, t = 18$ and reflected $t = 6$)

The digraph at $n = 25, t = 18$ has `351` states and `880` directed edges, is identical to the reflected digraph at $t = 6$, and the exhaustive sweep over $t \in \{0, \dots, 24\}$ finds cycles iff $t \in \{4, 5, 6, 18, 19, 20\}$:

- **3-cycle** (Example `ex:strict-voluntary-cycles`):
  - $(18, 7, 0) \to (18, 6, 1)$ [`G2->I`]: $\mathrm{ECG}^2$: $1/28 < 1/16$
  - $(18, 6, 1) \to (17, 7, 1)$ [`G1->G2`]: $\mathrm{ECG}^2$: $1/32 < 1/28$
  - $(17, 7, 1) \to (18, 7, 0)$ [`I->G1`]: $\mathrm{ECG}^2$: $0 < 1/72$
- **4-cycle** (involving $(19, 6, 0)$):
  - $(18, 7, 0) \to (19, 6, 0)$ [`G2->G1`]: $\mathrm{ECG}^2$: $1/28 < 1/19$
  - $(19, 6, 0) \to (18, 6, 1)$ [`G1->I`]: $\mathrm{ECG}^2$: $1/19 < 1/16$
  - $(18, 6, 1) \to (17, 7, 1)$ [`G1->G2`]: $\mathrm{ECG}^2$: $1/32 < 1/28$
  - $(17, 7, 1) \to (18, 7, 0)$ [`I->G1`]: $\mathrm{ECG}^2$: $0 < 1/72$

## Running the verifier

Run the unit tests and verifier from the repository root under both normal and `-O` execution:

```bash
python3 -B -m unittest discover -s experiments/stochastic-voting-acyclicity -p 'test_*.py' -v
python3 -O -B -m unittest discover -s experiments/stochastic-voting-acyclicity -p 'test_*.py' -v
python3 -B experiments/stochastic-voting-acyclicity/verify_stochastic_voting_acyclicity.py
python3 -O -B experiments/stochastic-voting-acyclicity/verify_stochastic_voting_acyclicity.py
```
