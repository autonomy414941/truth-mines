# Hadamard Maximal Determinant Problem (`n ≡ 3 mod 4`)

Pure-kernel Lean 4 formalization establishing new certified lower bounds on the Hadamard maximal
determinant $D(n) = \max_{M \in \{\pm 1\}^{n \times n}} |\det M|$ at non-prime-power odd orders
$n = 135, 139, 143$ ($n \equiv 3 \pmod 4$), together with an Ehlich-admissible ($\pm 2$-PAF)
length-$61$ bordered bicirculant at $n = 123$, spectral Wiener–Khinchin determinant factorization,
and Diophantine/parity obstructions.

## Context & Prior Art

* **Ehlich's upper bound (1964)**: For $n \equiv 3 \pmod 4$, $n \ge 63$,
  $$E(n)^2 = \frac{4 \cdot 11^6}{7^7} \cdot n (n - 1)^6 (n - 3)^{n - 7}.$$
* **Catalog & recent record cutoffs**: Orrick's `maxdet` catalog (`indiana.edu/~maxdet`) tabulates
  explicit records up to $n \le 119$. Butbaia, Tan, and Vipulanandan (`arXiv:2608.22518v3`, Oct 2026)
  improved odd orders $n = 51$ and $103 \le n \le 119$.
* **Infinite algebraic families (`arXiv:2104.06756`, `zenodo.24985499`, `zenodo.24686788`)**:
  - Browne, Egan, Hegarty, and Ó Catháin (`arXiv:2104.06756`, Proposition 28) cover $n = 4q + 3$ when
    $q$ is a prime power; for $n \in \{123, 135, 139, 143\}$, $q \in \{30, 33, 34, 35\}$ has no
    prime powers.
  - Proposition 30 (`4q^2 + 4q + 3` or `2q^2 + 2q + 3`) and Jung (`doi:10.5281/zenodo.24985499`,
    Dec 2026) hit $n = 115$ ($2 \cdot 7^2 + 2 \cdot 7 + 3$), $n = 123$ ($4 \cdot 5^2 + 4 \cdot 5 + 3$),
    $n = 147$ ($2 \cdot 8^2 + 2 \cdot 8 + 3$), and $n = 171$ ($4 \cdot 6^2 + 4 \cdot 6 + 3$),
    skipping $n = 135, 139, 143$. At $n = 123$, Anottra (`doi:10.5281/zenodo.23453414`, Oct 2026)
    also constructed an explicit length-$61$ circulant-block matrix reaching $0.694270 \cdot E(123)$;
    accordingly, only $n = 135, 139, 143$ are registered as settled world-record `@[open_question]`s,
    while our $n = 123$ (`0.691433 · E(123)`) Ehlich-admissible $\pm 2$-PAF witness is retained as
    certified supporting infrastructure.
  - Prior to this package, the strongest published general lower bounds covering $n \in \{135, 139, 143\}$
    were Brent–Osborn–Smith (2016) perturbed-Hadamard bounds ($\le 0.264 \cdot E(n)$, three-row
    augmentation envelope $(4/\sqrt{27})(n-3)^{n/2} \approx 0.248 \cdot E(n)$) and $(n+1)$-Hadamard
    minors $(n+1)^{(n-1)/2} \approx 0.202\text{--}0.207 \cdot E(n)$.

## Certified Results

| Order $n$ | Half-order $m$ | Exact $|\det X(a,b)| / E(n)$ | Kernel-certified $D_{\text{cert}} / E(n)$ | Prior best $/ E(n)$ | Module |
| ---: | ---: | ---: | ---: | ---: | :--- |
| $123$ (supporting $\pm 2$-PAF) | $61$ | $0.69143261$ | $> 0.691432$ | $0.694270$ (`zenodo.23453414`) | `WitnessOrderOneHundredTwentyThree.lean` |
| **$135$ (new record)** | $67$ | **$0.52632781$** | **$> 0.526327$** | $\le 0.264$ (BOS 2016) | `WitnessOrderOneHundredThirtyFive.lean` |
| **$139$ (new record)** | $69$ | **$0.55607801$** | **$> 0.556077$** | $\le 0.264$ (BOS 2016) | `WitnessOrderOneHundredThirtyNine.lean` |
| **$143$ (new record)** | $71$ | **$0.51780268$** | **$> 0.517802$** | $\le 0.264$ (BOS 2016) | `WitnessOrderOneHundredFortyThree.lean` |

## Module Map

* `Defs.lean`: `IsSignMatrix`, `HadamardMaxDetLowerBound`, `circulant`, `borderedBicirculant`,
  `paf`, `pafSum`, `EhlichAdmissible`, and `seqSum`.
* `PafObstructions.lean`: Wiener sum identity `sum_paf_eq_sq_seqSum`, reflection symmetry `paf_neg`,
  Diophantine obstruction `(seqSum a)^2 + (seqSum b)^2 = 4 * N + 2`, and order-parity obstruction
  `odd_length_of_ehlichAdmissible` ruling out $n \equiv 1 \pmod 4$.
* `FourierDiagonalization.lean`: Sum-difference unimodular Gram reduction, unitary complex DFT
  diagonalization of bordered bicirculants, real Wiener–Khinchin cosine-product formula
  `abs_det_borderedBicirculant_odd`, and `hadamardMaxDetLowerBound_of_wienerLowerBounds`.
* `CosineInterval.lean`: Balanced binary-tree fixed-point $2^{31}$-scale trigonometric interval
  evaluator (`checkBicirculantLowerBound`, `hadamardMaxDetLowerBound_of_check`,
  `ehlichAdmissible_of_check`, `ehlichRatio_of_check`, `beatsPriorGeneralBounds_of_check`).
* `WitnessOrderOneHundredTwentyThree.lean`, `WitnessOrderOneHundredThirtyFive.lean`,
  `WitnessOrderOneHundredThirtyNine.lean`, `WitnessOrderOneHundredFortyThree.lean`: Explicit
  `{±1}` circulant generators and pure-kernel `rfl` proofs at default `maxHeartbeats` and
  `maxRecDepth`.
* `Questions.lean`: `@[open_question, search_keys ...]` frontier registration.
