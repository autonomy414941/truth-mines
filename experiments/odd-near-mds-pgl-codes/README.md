# Odd-q PGL(2, q) near-MDS codes

This directory holds the exact Python verification script and unit tests for Problem 1(2) of Jae-Hyun Baek and Jon-Lark Kim (`arXiv:2611.39596`), accompanying `TruthMines/OddNearMdsPglCodes`.

## Files

- `verify_odd_nmds_pgl.py` verifies the base-$p$ combinatorial classification across all odd prime powers $7 \le q \le 1000$, exact $\mathbb{F}_9$ linear algebra and $\mathrm{PGL}(2, 9)$ invariance, and complete projective weight-shell enumeration of $C_9$ and $C_9^\perp$. It uses exact integer arithmetic only, with no floating-point values and no `assert` statements.
- `test_verify_odd_nmds_pgl.py` runs `unittest` checks for $\mathbb{F}_9$ arithmetic, Lucas base-$p$ equivalence, brute-force combinatorial cross-checks, $\mathrm{PGL}(2, 9)$ invariance, Frobenius symmetry, MacWilliams duality, tampering detection, and strict input validation.

## Verified claims

The script `verify_odd_nmds_pgl.py` checks three claims independently:

1. **Exhaustive base-$p$ combinatorial classification for $7 \le q \le 1000$.** Across all 182 odd prime powers $q = p^h$ in $[7, 1000]$ and all even degrees $0 \le d \le q - 2$, the unique 6-subset $S \subseteq \{0, \dots, q - 2\}$ that contains $0$ and $d$, is downward-closed under $\preceq_p$, has $d$ maximal under $\preceq_p$, and is closed under $c_d(a) = (d - a) \bmod (q - 1)$ is $(q, d, S) = (9, 4, \{0, 1, 2, 3, 4, 6\})$. The script also checks the named obstructions at $q = 7$ ($2 \preceq_7 4$ and $4 \preceq_7 5$ break maximality), $(q = 9, d = 2)$ ($2 \preceq_3 5$ breaks maximality), $(q = 25, d = 6)$ ($\{0, 1, 2, 3, 5, 6\}$ misses $c_6(2) = 4$), and $(q = 27, d = 4)$ ($z_{\mathrm{high}} = 15$ has downset $\{0, 3, 6, 9, 12, 15\}$, whose union with $D(4) = \{0, 1, 3, 4\}$ has size 8).
2. **Exact $\mathbb{F}_9$ linear algebra, $\mathrm{PGL}(2, 9)$ invariance, and Frobenius symmetry.** Over $\mathbb{F}_9 = \mathbb{F}_3[i]/(i^2 + 1)$ evaluated on $\mathbb{P}^1(\mathbb{F}_9) = \mathbb{F}_9 \cup \{\infty\}$, exact RREF confirms $\dim C_9 = 6$ for $C_9 = \operatorname{ev}(\operatorname{span}\{m_0, m_1, m_2, m_3, m_4, m_6\})$, $\dim C_9^\perp = 4$ for $C_9^\perp = \operatorname{ev}(\operatorname{span}\{m_0, m_1, m_3, m_4\})$, and exact orthogonality across all 24 basis pairs. Under the $\det^2$-twisted left action of $\mathrm{GL}(2, 9)$, all 8 scalar matrices $\lambda I$ act trivially and all 18 generators ($\operatorname{diag}(\alpha, 1)$ for $\alpha \in \mathbb{F}_9^\times$, $u_\lambda$ for $\lambda \in \mathbb{F}_9$, and $w$) preserve both $C_9$ and $C_9^\perp$. The induced group $\mathrm{PGL}(2, 9)$ has order 720 and partitions the 210 four-subsets of $\mathbb{P}^1(\mathbb{F}_9)$ into 30 Baer sublines (represented by $\{0, 1, 2, \infty\}$) and 180 non-Baer four-subsets (represented by $\{0, 1, i, \infty\}$). Entrywise Frobenius $x \mapsto x^3$ induces $m_a \mapsto m_{3a \bmod 8}$ and fixes both exponent sets and both codes.
3. **Complete weight-shell enumeration and 4-design refutation.** Exhaustive enumeration of all 66,430 projective nonzero codewords of $C_9$ and all 820 projective nonzero codewords of $C_9^\perp$ verifies exact MacWilliams duality and confirms near-MDS parameters $[10, 6, 4]$ and $[10, 4, 6]$. The exact support-shell sizes are:
   - $C_9$: $\{4: 30, 5: 72, 6: 210, 7: 120, 8: 45, 9: 10, 10: 1\}$ (projective codeword counts $\{4: 30, 5: 72, 6: 1290, 7: 4440, 8: 14670, 9: 25450, 10: 20478\}$). Every shell with $6 \le w \le 10$ is complete.
   - $C_9^\perp$: $\{6: 30, 8: 45, 9: 10, 10: 1\}$ (projective codeword counts $\{6: 30, 8: 270, 9: 250, 10: 270\}$). Weight 7 is empty, and every shell with $8 \le w \le 10$ is complete.

   On the three non-complete nonempty shells, exact 4-subset incidence counts on Baer $\{0, 1, 2, \infty\}$ versus non-Baer $\{0, 1, i, \infty\}$ differ in every case:
   - $C_9$, $w = 4$: 1 versus 0. This shell is a $3$-$(10, 4, 1)$ design.
   - $C_9$, $w = 5$: 0 versus 2. This shell is a $3$-$(10, 5, 6)$ design. An explicit witness in $C_9$ whose support contains $\{0, 1, i, \infty\}$ is $m_0 + (1 + i) m_1 + (1 + 2i) m_2 + (1 + 2i) m_3 + 2 m_4 + (1 + i) m_6$, which evaluates on $(0, 1, 2, i, 1+i, 2+i, 2i, 1+2i, 2+2i, \infty)$ to $(1, 1, 0, 2, 0, 0, 0, 2, 0, 2)$ with support $\{0, 1, i, 1 + 2i, \infty\}$.
   - $C_9^\perp$, $w = 6$: 3 versus 2. This shell is a $3$-$(10, 6, 5)$ design and consists of the exact complements of the 30 Baer sublines.

   No weight shell of $C_9$ or $C_9^\perp$ holds a nontrivial 4-design.

## Running the verifier

Run the verifier and unit tests from the repository root:

```bash
python3 -B experiments/odd-near-mds-pgl-codes/verify_odd_nmds_pgl.py
python3 -B -m unittest discover -s experiments/odd-near-mds-pgl-codes -p "test_*.py" -v
python3 -O -B -m unittest discover -s experiments/odd-near-mds-pgl-codes -p "test_*.py" -v
```
