# Characteristic-2 varieties in the modular isomorphism problem

This directory holds independent exact symbolic and finite-field verification scripts and unit tests for `TruthMines/ModularIsomorphismVarieties`. That module resolves Problem 5.6 of Diego García-Lucas and Leo Margolis, *On the modular isomorphism problem for groups of nilpotency class 2 with cyclic center* (`arXiv:2306.06957`), over every field of characteristic 2 and every $r \ge 1$, and classifies the varieties $V_F(g_{r,k}, h_r)$ of Chih-Chiang Kao and Wei-Liang Sun, *Rational point counts arising in the modular isomorphism problem* (`arXiv:2611.38589`), by the parity of $k$.

For a field $F$ of characteristic 2, integer $r \ge 1$, and $0 \le k \le r$, the defining polynomials on $F^{2r}$ with coordinates $(x_1, y_1, \dots, x_r, y_r)$ are

$$g_{r,k} = \sum_{i=1}^{k} (x_i^2 + y_i^2) + \sum_{i=1}^{r} x_i y_i, \qquad h_r = \sum_{i=1}^{r} x_i y_i (x_i + y_i),$$

with $f_r = g_{r,0}$ and $g_r = g_{r,1}$.

## Files

- `verify_char_two_varieties.py` implements exact arithmetic over $\mathbb{F}_2$, $\mathbb{F}_4 = \mathbb{F}_2[\alpha]/(\alpha^2 + \alpha + 1)$, $\mathbb{F}_8 = \mathbb{F}_2[\beta]/(\beta^3 + \beta + 1)$, the polynomial rings $\mathbb{F}_2[t]$, $\mathbb{F}_4[t]$, $\mathbb{F}_2[t][s]$, and $\mathbb{F}_4[t][s]$, and the rational function fields $\mathbb{F}_2(t)$ and $\mathbb{F}_4(t)$. It uses no floating-point arithmetic and no `assert` statements, and it raises `ValueError` on verification failures and invalid arguments.
- `test_verify_char_two_varieties.py` runs 16 `unittest` tests covering finite-field axioms, polynomial Euclidean division and monic GCD, rational-function canonicalization, exact point counts, RREF and exhaustive subspace searches, transcendental identities, tampering detection, and adversarial input validation.
- `prior-work.md` records the verbatim output of `tools/check_prior_art.py` across all eight venues for `2306.06957`, `2611.38589`, `Garcia-Lucas`, `Margolis`, and `modular isomorphism`.

## Verified claims

The script `verify_char_two_varieties.py` runs four independent verification suites:

1. **Exhaustive $\mathbb{F}_2$ zero counts.** For $r \in \{1, 2, 3, 4\}$ and every $0 \le k \le r$ (14 pairs total), direct enumeration of all $2^{2r}$ points of $\mathbb{F}_2^{2r}$ confirms that $h_r$ vanishes identically on $\mathbb{F}_2^{2r}$ and that $|V_{\mathbb{F}_2}(g_{r,k}, h_r)| = |V_{\mathbb{F}_2}(g_{r,k})|$ equals $2^{2r-1} + 2^{r-1}$ for even $k$ (3, 10, 36, 136) and $2^{2r-1} - 2^{r-1}$ for odd $k$ (1, 6, 28, 120).
2. **Kao and Sun Theorem A point counts over $\mathbb{F}_2$, $\mathbb{F}_4$, and $\mathbb{F}_8$.** Both exhaustive enumeration and independent pair-sum fiber stratification match the Theorem A formula
   $$|V_{\mathbb{F}_q}(g_{r,k}, h_r)| = q^{r-2} \left( q^r + (-1)^{nk} \left( q - 1 + \frac{\mathcal{I}_q(3)}{q} + 2^r (-1)^k \mathcal{I}_q(2) + \frac{4^r \binom{q}{3}}{q} \right) \right)$$
   for $q = 2^n$ across 28 exhaustive cases (all with $q^{2r} \le 4096$): $(\mathbb{F}_2, r \in \{1, 2, 3, 4\})$, $(\mathbb{F}_4, r \in \{1, 2, 3\})$ giving even-to-odd pairs $(7, 1)$, $(64, 16)$, $(736, 352)$, and $(\mathbb{F}_8, r \in \{1, 2\})$ giving $(15, 1)$ and $(316, 36)$. Pair-sum stratification further matches Theorem A across 9 larger cases: $(\mathbb{F}_4, r = 4)$ giving $(9856, 6784)$ and $(\mathbb{F}_8, r = 3)$ giving $(9696, 2080)$.
3. **Exhaustive $r$-dimensional subspace obstruction over $\mathbb{F}_4$.** For $r \in \{1, 2, 3\}$, direct evaluation confirms that $L_{\text{hyp}} = \{x_i = 0\}$ is an $r$-dimensional $\mathbb{F}_4$-subspace inside $V_{\mathbb{F}_4}(f_r, h_r)$, while the quadratic subspace $L_{\text{quad}} = \{(\alpha y_1, y_1, 0, y_2, \dots, 0, y_r)\}$ lies in $V_{\mathbb{F}_4}(g_r)$ and fails $h_r = 0$. Assumption-free backtracking over reduced row echelon bases proves that $V_{\mathbb{F}_4}(g_r, h_r)$ contains 0 subspaces of dimension $r$ for $r \in \{1, 2, 3\}$, whereas $V_{\mathbb{F}_4}(f_r, h_r)$ contains 2 ($r = 1$), 6 ($r = 2$), and 30 ($r = 3$) such subspaces, matching $\prod_{j=0}^{r-1} (2^j + 1)$. Every enumerated $\mathbb{F}_4$-subspace of $V_{\mathbb{F}_4}(f_r, h_r)$ is Lagrangian for $\omega$, closed under componentwise Frobenius squaring, and has its unique reduced row echelon basis in $\mathbb{F}_2$, matching the $\mathbb{F}_2$-subspaces of $V_{\mathbb{F}_2}(f_r)$ one to one. The verifier also confirms 6 $\mathbb{F}_2$-defined 2-dimensional subspaces inside $V_{\mathbb{F}_4}(g_{2,2}, h_2)$.
4. **Transcendental-field symbolic identities and Frobenius descent.** Over the polynomial rings $\mathbb{F}_2[t]$ and $\mathbb{F}_4[t]$ and the rational function fields $\mathbb{F}_2(t)$ and $\mathbb{F}_4(t)$, where algebraic-extension point counting does not apply, the verifier checks:
   - the polarization identity $g_{r,k}(u + v) = g_{r,k}(u) + g_{r,k}(v) + \omega(u, v)$ across $r \in \{1, 2, 3, 4\}$ and $0 \le k \le r$ (28 checks);
   - the cubic expansion $h_r(u + s v) = h_r(u) + s\,\omega(u^{[2]}, v) + s^2\,\omega(v^{[2]}, u) + s^3\,h_r(v)$ symbolically in $\mathbb{F}_2[t][s]$ and $\mathbb{F}_4[t][s]$ (8 checks) and at explicit polynomial scalars including $s \in \{t, \alpha + t, 1 + t^2\}$ (24 checks);
   - the characteristic-2 linear involution $\phi_k$ on generic transcendental vectors across $r \in \{2, 3, 4\}$ and $0 \le k \le r - 2$ (12 checks), verifying $\phi_k(\phi_k(v)) = v$, $g_{r,k}(\phi_k(v)) = g_{r,k+2}(v)$, $h_r(\phi_k(v)) = h_r(v)$, and $\omega(\phi_k(u), \phi_k(v)) = \omega(u, v)$, plus direct genuine-fraction checks in $\mathbb{F}_4(t)$;
   - Frobenius descent for $r \in \{1, 2, 3\}$ over both $\mathbb{F}_2(t)$ and $\mathbb{F}_4(t)$ (6 checks), where an $\mathbb{F}_2$-defined isotropic subspace inside $V_F(f_r, h_r)$ is scrambled by an invertible matrix in $\operatorname{GL}_r(F)$ with non-constant rational-function entries and its exact reduced row echelon basis over $F$ collapses back to entries in $\mathbb{F}_2$.

## Running the verifier

Run the verification script and the unit test suite from the repository root:

```bash
python3 -B experiments/modular-isomorphism-varieties/verify_char_two_varieties.py
python3 -B -m unittest discover -s experiments/modular-isomorphism-varieties -p "test_*.py" -v
python3 -O -B -m unittest discover -s experiments/modular-isomorphism-varieties -p "test_*.py" -v
python3 -B tools/check_records.py
```
