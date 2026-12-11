# Hadamard Maximal Determinant Problem (`n ≡ 3 mod 4`)

Pure-kernel Lean 4 formalization establishing new certified lower-bound records on the Hadamard
maximal determinant $D(n) = \max_{M \in \{\pm 1\}^{n \times n}} |\det M|$ at odd orders
$n = 135$ and $n = 139$ ($n \equiv 3 \pmod 4$), together with supporting bordered-bicirculant
constructions at $n = 123$ (Ehlich-admissible $\pm 2$-PAF length $61$) and $n = 143$ (length $71$),
spectral Wiener–Khinchin determinant factorization, and Diophantine/parity obstructions.

## Context & Prior Art

* **Ehlich's upper bound (1964)**: For $n \equiv 3 \pmod 4$, $n \ge 63$,
  $$E(n)^2 = \frac{4 \cdot 11^6}{7^7} \cdot n (n - 1)^6 (n - 3)^{n - 7}.$$
* **Catalog & recent record cutoffs**: Orrick's `maxdet` catalog (`indiana.edu/~maxdet`) tabulates
  explicit records up to $n \le 119$. Butbaia, Tan, and Vipulanandan (`arXiv:2608.22518v3`, Oct 2026)
  improved odd orders $n = 51$ and $103 \le n \le 119$.
* **Skew-Hadamard & supplementary difference set families (`arXiv:1408.6116`, `arXiv:2104.06756`, `zenodo.24985499`, `zenodo.23453414`)**:
  - Browne, Egan, Hegarty, and Ó Catháin (`arXiv:2104.06756`, Proposition 28 and the remark
    immediately following it) construct matrices of order $n = 4q + 3$ from any skew-Hadamard matrix
    of order $q + 1$. At $n = 143$ ($q = 35$), Goethals and Seidel (1970) constructed a skew-Hadamard
    matrix of order $36$, giving $|\det| = 4 \cdot 140^{54} \cdot 156^{17} \approx 0.687840 \cdot E(143)$;
    accordingly, $n = 143$ (`> 0.517802 · E(143)`) is retained only as supporting bordered-bicirculant
    infrastructure rather than a record claim. By contrast, for $n = 135$ ($q + 1 = 34 \not\equiv 0 \pmod 4$)
    and $n = 139$ ($q + 1 = 35$ odd), no Hadamard or skew-Hadamard matrix of order $q + 1$ exists.
  - At $n = 139$ ($m = 69$), Đoković and Kotsireas (`arXiv:1408.6116`) give $(69, 31, 27, 24)$
    supplementary difference sets; ordering the two circulants and choosing signs to take $r = -15$ in
    Browne et al. (`arXiv:2104.06756`, Proposition 30, $M_2$) yields $2344 \cdot 136^{68} \approx
    0.477008 \cdot E(139)$, which our certified order-$139$ construction (`> 0.556077 · E(139)`)
    strictly improves (`strictlyBeatsDjokovicKotsireasBound_oneHundredThirtyNine`).
  - At $n = 123$, Anottra (`doi:10.5281/zenodo.23453414`, Oct 2026) reaches $0.694270 \cdot E(123)$, so
    our $n = 123$ (`> 0.691432 · E(123)`) Ehlich-admissible $\pm 2$-PAF witness is likewise retained as
    supporting infrastructure.
  - At $n = 135$ ($m = 67$), where neither Proposition 28 nor known Proposition 30 SDS parameters apply,
    the strongest prior published lower bounds were Brent–Osborn–Smith (2016) perturbed-Hadamard bounds
    ($\le 0.264 \cdot E(135)$, three-row augmentation envelope $(4/\sqrt{27}) \cdot 132^{135/2} \approx
    0.248 \cdot E(135)$) and $136$-Hadamard minors ($136^{67} \approx 0.207 \cdot E(135)$). (Taking
    $a = b = \chi_{67}$ with $\chi_{67}(0) = +1$ satisfies `EhlichAdmissible` with constant
    $\mathrm{PAF}_a(s) + \mathrm{PAF}_b(s) = -2$ for all $s \ne 0$, certified in
    `ehlichAdmissible_paleySixtySeven`, corresponding to the $136$-Hadamard minor regime.)

## Certified Results

| Order $n$ | Half-order $m$ | Exact $|\det X(a,b)| / E(n)$ | Kernel-certified $D_{\text{cert}} / E(n)$ | Prior best $/ E(n)$ | Module |
| ---: | ---: | ---: | ---: | ---: | :--- |
| $123$ (supporting $\pm 2$-PAF) | $61$ | $0.69143261$ | $> 0.691432$ | $0.694270$ (`zenodo.23453414`) | `WitnessOrderOneHundredTwentyThree.lean` |
| **$135$ (new record)** | $67$ | **$0.52632781$** | **$> 0.526327$** | $\le 0.264$ (BOS 2016) | `WitnessOrderOneHundredThirtyFive.lean` |
| **$139$ (new record)** | $69$ | **$0.55607801$** | **$> 0.556077$** | $0.477008$ (`1408.6116` + `2104.06756` Prop. 30 $M_2$) | `WitnessOrderOneHundredThirtyNine.lean` |
| $143$ (supporting bicirculant) | $71$ | $0.51780268$ | $> 0.517802$ | $0.687840$ (Goethals–Seidel 1970 + `2104.06756` Prop. 28) | `WitnessOrderOneHundredFortyThree.lean` |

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
