# Group-theoretical Gauss function

This directory holds the prior-art record and deterministic verification scripts for Problem 7.2 and Conjecture 7.1 of Alejandro Rey Sanchez, *Accumulation points and small values of the group-theoretical Gauss function* (`arXiv:2611.36760v1`).

For a finite group $G$, the group-theoretical Gauss function is

$$f(G) = \frac{1}{|G|} \sum_{H \le G} |\operatorname{Aut}(H)|.$$

## Files

- `prior-work.md` records the verbatim output of `tools/check_prior_art.py --markdown` across all eight venues.
- `verify_gauss_group.py` checks exact rational values of $f(G)$ with `fractions.Fraction`. It uses no floating-point arithmetic and no `assert` statements.
- `test_verify_gauss_group.py` runs `unittest` checks for subgroup enumeration, automorphism counts, group isomorphism tests, coprime multiplicativity, input validation, and the complete verification suite.

## Verified claims

The script `verify_gauss_group.py` runs four independent checks from explicit Cayley tables:

1. **Paper benchmarks.** Subgroup closure and backtracking $|\operatorname{Aut}(H)|$ reproduce 13 exact benchmark values from `arXiv:2611.36760v1`: all 9 rows of Table 1 ($S_3$, $\mathbb{Z}_3 \rtimes \mathbb{Z}_4$ with inversion action, $V_4$, $\mathbb{Z}_4 \times \mathbb{Z}_2$, $D_8$, $D_{12}$, $A_4$, $Q_8$, $Q_8 \times \mathbb{Z}_2$), the 2 inline inversion-action examples from Section 6 ($\mathbb{Z}_9 \rtimes \mathbb{Z}_2$, $\mathbb{Z}_9 \rtimes \mathbb{Z}_4$), and 2 modular $2$-group examples from Section 3.3 ($M_{16}$, $M_{32}$).
2. **Complete $p$-group census at orders 8, 16, 27, and 32.** Central-extension enumeration over $H^2(Q, \mathbb{F}_p)$ produces all 5 groups of order 8, all 14 groups of order 16, all 5 groups of order 27, and all 51 groups of order 32 (75 groups in total). Among these 75 groups, only cyclic groups, $\mathbb{Z}_{2^k} \times \mathbb{Z}_2$, and $M_{2^n}$ for $n \ge 4$ satisfy $f(P) < 3$, and none lies in $[3, 7/2)$. Every noncyclic group of order 27 satisfies $f(P) \ge 43/9 > 37/9 > 7/2$.
3. **Closed-form Z-group formula.** The closed-form formula for $f(\mathbb{Z}_u \rtimes \mathbb{Z}_v)$ with $\gcd(u, v) = 1$ and $[\mathbb{Z}_u, \mathbb{Z}_v] = \mathbb{Z}_u$ agrees exactly with brute-force Cayley-table evaluation across 24 split metacyclic groups up to order 140. None of the 24 groups takes a value in $(2, 3) \cup (3, 4)$.
4. **Boundary, structural, and monotonicity families.** Direct evaluation gives $f(V_4 \rtimes \mathbb{Z}_{3^k}) = 7/2$ and $f(Q_8 \rtimes \mathbb{Z}_{3^k}) = 3$ for $k = 1$ and $k = 2$, where $\mathbb{Z}_{3^k}$ acts on $V_4$ and $Q_8$ via an automorphism of order 3. It also gives $f(S_4) = 6$, $f(\operatorname{GL}_2(3)) = 29/4$, $f(A_5) = 17/2$, and $f(\operatorname{SL}_2(5)) = 7$. Finally, it verifies coprime semidirect monotonicity $f(K \rtimes P) \ge f(P)$ across 13 coprime semidirect products.

## Running the verifier

Run the prior-art check, the verifier, and the unit tests from the repository root:

```bash
python3 -B tools/check_records.py
python3 -B experiments/gauss-group-function/verify_gauss_group.py
python3 -B -m unittest discover -s experiments/gauss-group-function -p "test_*.py" -v
python3 -O -B -m unittest discover -s experiments/gauss-group-function -p "test_*.py" -v
```
