# Ten New Lower Bounds on Mutually Orthogonal Latin Squares for Orders $n < 500$

For larger orders, [Sixteen mutually orthogonal Latin squares at twenty-one orders](SignedBounds.md)
gives a signed relative difference construction that improves the Handbook
lower bound from 15 to 16 at twenty-one orders between 945 and 9585.
[Paired labels](PairedLabels.md) give the same improvement at two further
orders, 7377 and 8337, where the primes in $16q+1$ are $1$ modulo $4$.

## Problem Statement and Prior-Work Context

Let $N(n) = \operatorname{maxMOLS}(n)$ ([OEIS A001438](https://oeis.org/A001438),
[Erdős Problem #724](https://www.erdosproblems.com/724)) denote the maximum cardinality of a
pairwise orthogonal family of Latin squares of order $n$. While $N(q) = q - 1$ for every prime
power $q \ge 2$ and MacNeish's product theorem gives $N(n) \ge \min_i (q_i - 1)$ over the prime-power
factorization $n = \prod_i q_i$, determining sharp constructive lower bounds on $N(n)$ for small and
medium composite orders $n < 500$ is one of the central benchmark problems in combinatorial design
theory.

### Transparent Prior-Work Baseline

1. **December 2024 Benchmark Table (`n < 500`)**: A. Miller, R. J. R. Abel, I. Valkov, and D. Fraser,
   *"Implementing the MOLS Table for $n$ Up to 500"*, *Symmetry* **16**(12) (2024), 1678
   (`https://doi.org/10.3390/sym16121678`), compiled and verified the comprehensive standing lower
   bounds on $N(n)$ across all orders $2 \le n < 500$.
2. **November 2026 Improvements at 33 Orders**: C. D. Rosin, *"Improved Lower Bounds for Mutually
   Orthogonal Latin Squares (MOLS) at 33 Orders"*, `arXiv:2611.16299v1` (November 12, 2026;
   `https://github.com/Constructive-Codes/MOLS`), strictly improved 33 orders in $n \le 1000$ (28 of
   them in $n < 500$, including $N(54) \ge 9$, $N(78) \ge 7$, and $N(106) \ge 7$ via difference
   matrices, affine arrays, and quadratic-character relative difference matrices). D. I. Goldstick
   (`https://github.com/innov8ion/mols-lower-bounds`, `https://doi.org/10.5281/zenodo.24637743`,
   Palomar `PALOMAR-2026-11-29-000033`) formalized Rosin's 33 bounds in Lean 4 using the
   `google-deepmind/formal-conjectures` Erdős Problem `#724` definitions (`LatinSquare`,
   `IsOrthogonal`, `maxMOLS`).
3. **Separation of Claims**: None of the ten orders improved in `TruthMines/MolsSmallOrderBounds/`
   overlap with Rosin's 33 improved orders, SageMath's `combinat.designs.latin_squares` database, or
   any existing Palomar/arXiv/GitHub record. Where our proof of $N(478) \ge 7$ uses $N(54) \ge 9$ as
   an ingredient, we verify Rosin's $12 \times 11$ Order-54 binary-coarse ternary affine array from
   scratch inside Lean's kernel (`oa54`, `nine_le_maxMOLS_54`) and explicitly credit Rosin (2026) for
   $N(54) \ge 9$.

## Summary of Ten New Machine-Checked Lower Bounds ($n < 500$)

| Order $n$ | Decomposition | 2024 Table | Rosin (Nov 2026) | New Certified Bound | Construction & Lean Theorem |
| --- | --- | --- | --- | --- | --- |
| `134` | $7 \cdot 19 + 1$ | `6` | `6` | **`7`** | $\mathbb{Z}_7 \times \mathbb{F}_{19}$ quadratic-character RDM + $\mathbb{F}_8$ hole fill (`seven_le_maxMOLS_134`) |
| `190` | $7 \cdot 27 + 1$ | `6` | `6` | **`7`** | $\mathbb{Z}_7 \times \mathbb{F}_{27}$ quadratic-character RDM + $\mathbb{F}_8$ hole fill (`seven_le_maxMOLS_190`) |
| `204` | $7 \cdot 29 + 1$ | `6` | `6` | **`7`** | $\mathbb{Z}_7 \times \mathbb{F}_{29}$ quadratic-character RDM + $\mathbb{F}_8$ hole fill (`seven_le_maxMOLS_204`) |
| `218` | $7 \cdot 31 + 1$ | `6` | `6` | **`7`** | $\mathbb{Z}_7 \times \mathbb{F}_{31}$ quadratic-character RDM + $\mathbb{F}_8$ hole fill (`seven_le_maxMOLS_218`) |
| `249` | $8 \cdot 31 + 1$ | `7` | `7` | **`8`** | $\mathbb{F}_2^3 \times \mathbb{F}_{31}$ Bose–Bush RDM + $\mathbb{F}_9$ hole fill (`eight_le_maxMOLS_249`) |
| `260` | $7 \cdot 37 + 1$ | `6` | `6` | **`7`** | $\mathbb{Z}_7 \times \mathbb{F}_{37}$ quadratic-character RDM + $\mathbb{F}_8$ hole fill (`seven_le_maxMOLS_260`) |
| `330` | $7 \cdot 47 + 1$ | `6` | `6` | **`7`** | $\mathbb{Z}_7 \times \mathbb{F}_{47}$ quadratic-character RDM + $\mathbb{F}_8$ hole fill (`seven_le_maxMOLS_330`) |
| `345` | $8 \cdot 43 + 1$ | `7` | `7` | **`8`** | $\mathbb{F}_2^3 \times \mathbb{F}_{43}$ Bose–Bush RDM + $\mathbb{F}_9$ hole fill (`eight_le_maxMOLS_345`) |
| `478` | $53 \cdot 9 + 1$ | `6` | `6` | **`7`** | Wilson 1-spike truncated TD from $\mathrm{OA}(81,9,10)$, $\mathrm{OA}(2809,53,9)$, and $\mathrm{OA}(2916,54,9)$ (`seven_le_maxMOLS_478`) |
| `498` | $7 \cdot 71 + 1$ | `6` | `6` | **`7`** | $\mathbb{Z}_7 \times \mathbb{F}_{71}$ quadratic-character RDM + $\mathbb{F}_8$ hole fill (`seven_le_maxMOLS_498`) |

## Structural Obstruction: The Row-Quotient Width Barrier

Alongside the constructive bounds, `RelativeDifferenceDevelopment.lean` proves a sharp structural
obstruction (`RelativeDifferenceMatrix.width_le_quotient_card` and
`SingleInfinityRDM.width_le_quotient_card_succ`, registered as `RdmRowQuotientWidthBarrier`):

- For any nonempty pure index-1 $(G, K)$-relative difference matrix of width $w = k + 2$, projecting
  any row modulo $K$ injects $\operatorname{Fin} w$ into $G / K$, forcing
  $$w \le |G / K| \qquad \text{and} \qquad k \le |G / K| - 2.$$
- For any nonempty single-infinity $(G, K)$-relative difference matrix (at most one $\infty$ entry
  per row), projecting any row to $\operatorname{Option}(G / K)$ is injective, forcing
  $$w \le |G / K| + 1 \qquad \text{and} \qquad k \le |G / K| - 1.$$

In particular, whenever $n = h q + 1$ is attacked via a $K$-hole RDM over an abelian group $G$ of
order $h q$ with $|K| = h$ and $|G / K| = q$, even single-infinity $(G, K)$-RDMs cannot exceed
$q - 1$ MOLS—explaining why $(h, q) = (8, 7)$ at $n = 57$ is capped at $k \le 6$ (below the standing
bound $N(57) \ge 7$) and why $(h, q) \in \{(16, 9), (16, 11), (16, 13)\}$ at
$n \in \{145, 177, 209\}$ cannot surpass the standing records $8, 10, 12$ despite $\mathbb{F}_{17}$
supporting up to $16$ MOLS on the holes.

## Module Architecture

- `Defs.lean`: Core definitions (`LatinSquare`, `IsOrthogonal`, `maxMOLS`, `maxMOLS_le_pred`,
  `OrthogonalArray`, `OrthogonalArray.toLatinSquare`, `OrthogonalArray.le_maxMOLS`), aligned with
  the `formal-conjectures` Erdős Problem `#724` specification.
- `RelativeDifferenceDevelopment.lean`: Pure and single-infinity RDM Row-Quotient Width Barriers,
  projective linear-slope OA builder (`linearSlopeOA`, `fieldProjectiveOA`), general direct-product
  RDM + punctured hole-filling theorem (`rdmPuncturedHoleOA`), and quadratic-character seed theorems
  (`le_maxMOLS_of_quadSeed`, `le_maxMOLS_of_primeQuadSeed`, `le_maxMOLS_of_checkedScaleQuadSeed`).
- `SevenHoleCertificates.lean`: Pure-kernel (`decide +kernel`) certificates for
  `n = 134, 190, 204, 218, 260, 330, 498` (`7 ≤ maxMOLS n`) sharing `holeGF8`.
- `EightHoleCertificates.lean`: Pure-kernel (`decide +kernel`) certificates for
  `n = 249, 345` (`8 ≤ maxMOLS n`) sharing `holeGF9`.
- `WilsonOneSpikeTruncation.lean`: General Wilson one-spike truncated transversal design theorem
  (`wilsonOneSpikeOA`), `oa53` over `ZMod 53`, self-contained `6 × 6` $\mathbb{F}_3$ dual/left-inverse
  verification of `oa54` (`nine_le_maxMOLS_54`), and `seven_le_maxMOLS_478`.
- `Questions.lean`: `@[open_question, search_keys ...]` frontier registry for all ten settled world
  records, the `RdmRowQuotientWidthBarrier` theorem, and three open small-order MOLS questions
  (`TripleOfMolsOrderTenQuestion`, `FiveMolsOrderFourteenQuestion`,
  `EightMolsOrderFiftySevenQuestion`).
