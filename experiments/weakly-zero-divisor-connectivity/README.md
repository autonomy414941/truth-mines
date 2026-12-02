# Weakly zero-divisor graph connectivity

This directory holds the exact finite-ring computational verifier and unit test suite accompanying the Lean 4 formalization in `TruthMines/WeaklyZeroDivisorConnectivity/` resolving Problems 5.1 and 5.2 of Mohd Shariq and Jitender Kumar (`arXiv:2609.02103`) on the weakly zero-divisor graph $W\Gamma(R)$ of a commutative ring $R$ with unity.

The universal theorem in Lean under `TruthMines/WeaklyZeroDivisorConnectivity/` covers every commutative ring $R$ with unity satisfying $Z(R)^* \ne \emptyset$ (including infinite, non-Artinian rings and rings with infinitely many minimal primes; integral domains such as $\mathbb{Z}$ and the zero ring are excluded because their weakly zero-divisor graph $W\Gamma(R)$ is the empty graph, whose $\kappa$ and $\delta$ are not specified in `arXiv:2609.02103`). For the empty-graph boundary case $Z(R)^* = \emptyset$ (finite fields, tested in the integral-domain unit tests), this Python verifier adopts the convention $\kappa = \delta = 0$.

This Python script independently verifies the complete-multipartite structure, minimal vertex cut-set classification, prime-ideal field-localization correspondence $C = H_{P_x}$, and exact vertex connectivity $\kappa(W\Gamma(R)) = \delta(W\Gamma(R))$ across a concrete suite of 20 core finite commutative rings plus 13 finite-truncation sanity checks of infinite-ring families.

## Files

- `verify_weakly_zero_divisor_connectivity.py` implements exact finite-ring Cayley-table validation (consecutive C-slot `object.__getattribute__` reads on `@dataclass(frozen=True, slots=True)` objects verifying all commutative-ring-with-unity axioms on fresh immutable copies), exact characteristic and square-zero element counts, direct construction of $W\Gamma(R)$ on $Z(R)^*$, complete-multipartite equivalence-class extraction, full $\operatorname{Spec}(R)$ prime-ideal enumeration and field-localization verification (cross-checking exact graph adjacency and the full vertex partition including singleton parts), exhaustive brute-force minimal cut-set enumeration for $|Z(R)^*| \le 12$, direct BFS separation and inclusion-minimality verification for every canonical cut-set $Z(R)^* \setminus C$, and slotted frozen report dataclasses backed exclusively by pure canonical nested `tuple`s (no `MappingProxyType` or mutable dict anywhere in memory) with full mathematical invariant checks (including Cauchy's prime-radical characteristic law and Artinian prime bounds). It uses pure Python stdlib arithmetic with exact built-in `int` values, exact `tuple` API boundaries, no floating-point numbers, and no `assert` statements.
- `test_verify_weakly_zero_divisor_connectivity.py` runs `unittest` checks covering integral-domain and $K_1$ boundary cases, canonical rings of every structural type (including $\mathbb{Z}/15\mathbb{Z}$ with two inclusion-minimal cut sets of different sizes, $\mathbb{F}_2 \times \mathbb{F}_5 \cong K_{1,4}$, Boolean $\mathbb{F}_2^3$, mixed Artinian $\mathbb{F}_3 \times \mathbb{F}_2[x]/(x^2)$ where $H_P \subsetneq P \setminus \{0\}$, $\mathbb{F}_3^3$, and $\mathbb{Z}/36\mathbb{Z}$), comma-colliding direct-product element labels, static AST verification of zero `assert` statements, zero float literals, and zero `MappingProxyType` references, tampering detection (non-complete-multipartite graphs $P_4$ and $C_5$, non-minimal cuts, forged $K_3$ adjacency on $\mathbb{Z}/6\mathbb{Z}$, dropped/duplicated/non-vertex singleton parts, spoofed `list`/`tuple` subclasses, mismatched ring/graph inputs), single-snapshot slotted TOCTOU resistance and `== Evil()` immutability probes, ring-axiom validation, adversarial type/container rejection, frozen report invariant enforcement (impossible prime-order / Cauchy-radical characteristic / `square_zero_count` / prime-count / local-field combinations, nested `object.__new__` forgery), and full 16-field default CLI canonical signature enforcement (matching exact `non_singleton_primes` records and `square_zero_count` to reject forged ideals like `(0, 1, 2)` in $\mathbb{Z}/6\mathbb{Z}$ and renamed imposters such as $\mathbb{F}_2[x]/(x^3)$ disguised as $\mathbb{Z}/8\mathbb{Z}$ or $\mathbb{F}_2[x,y]/(x^2,xy,y^2)$).

## Verified claims

For every commutative ring $R$ in both suites, `verify_weakly_zero_divisor_connectivity.py` independently verifies five exact structural claims directly from the ring's addition and multiplication tables:

1. **Complete multipartiteness:** non-adjacency plus equality ($x = y$ or $x \not\sim y$) on $Z(R)^*$ is an equivalence relation, partitioning $Z(R)^*$ into independent sets $C_1, \dots, C_k$ with all inter-part edges present.
2. **Non-edgelessness:** whenever $|Z(R)^*| \ge 2$, the partition has $k \ge 2$ parts (so $\delta(W\Gamma(R)) \ge 1$).
3. **Prime-ideal field-localization correspondence:** for every non-singleton part $C$ ($|C| \ge 2$) and every $x \in C$, $S_x = \operatorname{ann}(x)^*$ is multiplicatively closed, $P_x = \{a \in R : \exists r \in S_x,\, a r = 0\}$ is independent of $x \in C$, $P_x$ is a minimal prime ideal whose localization $R_{P_x}$ is a field ($\forall a \in P_x,\, \exists u \in R \setminus P_x,\, a u = 0$), and $C = H_{P_x} := \{y \in Z(R)^* : \operatorname{ann}(y)^* \cap P_x = \emptyset\}$. Conversely, across all prime ideals $P \in \operatorname{Spec}(R)$, $\{P \in \operatorname{Spec}(R) : R_P \text{ is a field and } |H_P| \ge 2\}$ matches $\{P_C : |C| \ge 2\}$ bijectively.
4. **Minimal vertex cut-set classification:** the inclusion-minimal vertex cut-sets of $W\Gamma(R)$ are exactly $\{Z(R)^* \setminus C : |C| \ge 2\}$, verified by exhaustive brute-force enumeration over all subsets of $Z(R)^*$ whenever $|Z(R)^*| \le 12$ and by direct BFS separation and inclusion-minimality checks on every canonical cut-set across all rings.
5. **Exact vertex connectivity:** $\kappa(W\Gamma(R)) = \delta(W\Gamma(R)) = |Z(R)^*| - \max_i |C_i|$ (with $\kappa(K_n) = n - 1 = \delta(K_n)$ when all parts are singletons, and the convention $\kappa = \delta = 0$ on empty $Z(R)^*$ for integral domains in boundary unit tests).

### Suites covered

- **Core finite commutative rings (20 rings; 15 brute-force cut-verified, 8 complete graphs, 12 non-complete graphs, 19 non-singleton prime correspondences):**
  - Modular rings (13): $\mathbb{Z}/m\mathbb{Z}$ for $m \in \{4, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36\}$.
  - Field products (3): $\mathbb{F}_2 \times \mathbb{F}_5$ ($K_{1,4}$), $\mathbb{F}_2 \times \mathbb{F}_3^2$, and $\mathbb{F}_3^3$ (3 minimal primes).
  - Boolean ring (1): $\mathbb{F}_2^3$ ($K_6$).
  - Non-reduced local rings (2): $\mathbb{F}_2[x,y]/(x^2,xy,y^2)$ and $\mathbb{F}_2[x,y]/(x^2,y^2)$.
  - Mixed Artinian ring (1): $\mathbb{F}_3 \times \mathbb{F}_2[x]/(x^2)$.
- **Infinite-ring family finite truncations (13 rings; 10 brute-force cut-verified, 8 complete graphs, 5 non-complete graphs, 6 non-singleton prime correspondences):**
  - Truncations of $\mathbb{Z} \times \mathbb{F}_2$ (5): $\mathbb{Z}/m\mathbb{Z} \times \mathbb{F}_2$ for $m \in \{3, 4, 5, 6, 9\}$.
  - Truncations of $\prod_{i \in \mathbb{N}} \mathbb{F}_2$ (3): $\mathbb{F}_2^k$ for $k \in \{2, 4, 5\}$.
  - Truncations of $\mathbb{F}_2[[x]]$ (4): $\mathbb{F}_2[x]/(x^d)$ for $d \in \{2, 3, 4, 5\}$.
  - Truncation of the infinite non-Artinian embedded-prime ring $\mathbb{F}_2[x,y]/(x^2, xy)$ (1): $\mathbb{F}_2[x,y]/(x^2,xy,y^3)$ (category `truncation_embedded_prime`). Because every finite commutative ring is Artinian of Krull dimension $0$, the unique prime ideal $(x,y)$ of $\mathbb{F}_2[x,y]/(x^2,xy,y^3)$ is minimal rather than embedded; the infinite embedded-prime case itself is covered by the universal Lean formalization.

## Running the verifier

Run the verifier and unit tests from the repository root under both normal and `-O` execution:

```bash
python3 -B experiments/weakly-zero-divisor-connectivity/verify_weakly_zero_divisor_connectivity.py
python3 -O -B experiments/weakly-zero-divisor-connectivity/verify_weakly_zero_divisor_connectivity.py
python3 -B -m unittest discover -s experiments/weakly-zero-divisor-connectivity -p 'test_*.py' -v
python3 -O -B -m unittest discover -s experiments/weakly-zero-divisor-connectivity -p 'test_*.py' -v
```
