# No-three-in-line sets on odd grids

Dudeney's problem asks for the maximum number $D(n)$ of points on an
$n \times n$ integer grid with no three collinear. With a symmetry requirement
we write $D_{\mathrm{sym}}(n)$ for the maximum in that class and call
$2n-D_{\mathrm{sym}}(n)$ the minimal defect.

[Flammenkamp's minimal-defect table](https://wwwhomes.uni-bielefeld.de/~achim/no3in/table_min_defect)
(May 3, 2026) distinguishes two classes with both horizontal and vertical
midline reflections. Strict `ort2` (`+`) excludes diagonal reflection.
The `full` class (`*`) requires it and thus all eight symmetries of the square.
The table's odd entries for these classes stop at orders 25 and 39 respectively.

[Flammenkamp's solution table](https://wwwhomes.uni-bielefeld.de/~achim/no3in/table.html)
tracks configurations of exactly $2n$ points. The symmetry-restricted results
below leave the unrestricted order 75 question and Guy–Kelly Conjecture II open.

## Strict double reflection

The Lean certificates attain the bound $2n-2$ at every odd order from 27
through 41. The upper bound applies even if diagonal symmetry is allowed.
At orders 37, 39 and 41 the extra symmetry costs exactly four points.

| Order | Strict maximum | Full maximum | Lean theorem for the strict maximum |
| ---: | ---: | ---: | --- |
| 27 | 52 | 48 | `strictDoubleOrtho_order27_exact` |
| 29 | 56 | 52 | `strictDoubleOrtho_order29_exact` |
| 31 | 60 | 56 | `strictDoubleOrtho_order31_exact` |
| 33 | 64 | 64 | `strictDoubleOrtho_order33_exact` |
| 35 | 68 | 64 | `strictDoubleOrtho_order35_exact` |
| 37 | 72 | 68 | `strictReflectionMaximum_37` |
| 39 | 76 | 72 | `strictReflectionMaximum_39` |
| 41 | 80 | 76 | `strictReflectionMaximum_41` |

The full maxima through order 39 already appear in the minimal-defect table.
The order 41 value follows from the enumeration below.

At order 37 the witness consists of 18 orbits of four points each, all off
the axes. At 39 and 41 the witnesses include two points on each central axis.
In [ReflectionExtrema.lean](ReflectionExtrema.lean), each list maps a distance
from the central column to a distance from the central row. The Lean kernel
checks bounds, cardinality, all triple determinants, both reflections and
failure of diagonal symmetry on the expanded lists.

## Full symmetry

[FullSymmetryRadii.lean](FullSymmetryRadii.lean) proves that a fully symmetric
set of size greater than one on an odd grid has defect $2+4d$, where $d$ counts
the omitted positive coordinate distances from the center. In particular,
sizes above $2n-10$ can be tested by allowing at most one omitted distance.

The independent enumeration
determines the full maxima at all odd orders from 41 through 65 and lists
every maximizer at the odd orders 35 through 59. Only order 47 in this range
attains defect two. The theorem `fullySymmetricMaximum_47` proves
its 92-point maximum directly in Lean. Enumeration gives uniqueness at 47,
defect six at the other orders through 59, and defect ten at 61, 63 and 65.

## General bounds in Lean

On every odd $(2m + 1) \times (2m + 1)$ grid (`Fin (2 * m + 1) × Fin (2 * m + 1)`):

- **Pigeonhole bound (`card_le_two_mul_of_isNoThreeInLine`)**: every no-three-in-line configuration on `Fin n × Fin n` satisfies $|S| \le 2n$.
- **Half-turn (`rot2` / `rct4`) center exclusion and parity obstruction (`center_not_mem_of_halfTurnInvariant`, `not_odd_card_gt_one_of_halfTurnInvariant`)**: no half-turn-invariant no-three-in-line configuration with $|S| > 1$ can contain the grid center $(m, m)$, so every such configuration has strictly even cardinality ($2 \mid |S|$). In particular, no `rot2` or `rct4` search can ever produce a $(2n - 1)$-point configuration (such as $149$ points at $n = 75$ or $153$ points at $n = 77$).
- **Quarter-turn (`rot4`) minimal-defect bound (`card_le_four_mul_of_quarterTurnInvariant`)**: for all $m \ge 1$, every quarter-turn-invariant no-three-in-line configuration satisfies $|S| \le 4m = 2(2m + 1) - 2$ (minimal defect $\ge 2$).
- **Single orthogonal reflection (`ort1`) minimal-defect bound (`card_le_four_mul_add_one_of_horizReflectInvariant`)**: for all $m \ge 0$, every horizontally reflection-invariant no-three-in-line configuration satisfies $|S| \le 4m + 1 = 2(2m + 1) - 1$ (minimal defect $\ge 1$, ruling out $2n$-point `ort1` configurations at every odd order).
- **Doubly orthogonal reflection (`ort2` / `full`) minimal-defect bound (`card_le_four_mul_of_doubleOrthoInvariant`)**: for all $m \ge 1$, every doubly-orthogonally reflection-invariant no-three-in-line configuration satisfies $|S| \le 4m = 2(2m + 1) - 2$ (minimal defect $\ge 2$).

## Other modules

- `Defs.lean`: `AreCollinear`, `IsNoThreeInLine`, `rowSlice`, and `card_le_two_mul_of_isNoThreeInLine`.
- `OddOrderSymmetryObstructions.lean`: odd-order symmetry maps (`horizReflect`, `vertReflect`, `diagSwap`, `halfTurn`, `quarterTurn`) and universal cardinality/defect upper bounds across `rot2`, `rot4`, `ort1`, `ort2`, and `full`.
- `WitnessEngine.lean`: pure-kernel shoelace and symmetry-class certificate checker `checkStrictDoubleOrthoCert` and master soundness theorem `strictDoubleOrtho_of_cert`.
- `Witness27.lean`, `Witness29.lean`, `Witness31.lean`, `Witness33.lean`, `Witness35.lean`: explicit strict-`ort2` witnesses and exact minimal-defect theorems for $n = 27, 29, 31, 33, 35$.
- [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) record the 18 proved obstruction and extremum claims (including order 37 existence); the remaining open questions (exact `2n` and defect-1 configurations at order 75, strict `ort2` defect-2 existence at order 43, and Guy–Kelly Conjecture II) remain open and are omitted from `Statement.lean`.
