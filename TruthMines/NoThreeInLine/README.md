# Dudeney's No-Three-In-Line Problem: Odd-Order Symmetry Obstructions and Exact `ort2` Minimal-Defect Records (`n = 27, 29, 31, 33, 35`)

This package (`TruthMines.NoThreeInLine`) develops pure-kernel Lean 4 theorems and constructive certificates for **Dudeney's No-Three-In-Line Problem** (Dudeney 1906, 1917; Guy & Kelly 1968; Flammenkamp 1992, 2026): determining the maximum number of points $D(n)$ (and $D_{\mathrm{sym}}(n)$ within dihedral symmetry classes of the square $D_4$) that can be selected from an $n \times n$ Cartesian grid with no three collinear.

## External Literature Context

- **Unrestricted $2n$ frontier**: Exact $2n$-point configurations are known for all $2 \le n \le 74$ as well as $n = 76$ and $n = 78$ (Flammenkamp, Prellberg, Riley, Heule, updated October 28, 2026), leaving $n = 75$ ($148 \le D(75) \le 150$) and $n = 77$ ($152 \le D(77) \le 154$) as the smallest unresolved orders.
- **Minimal defect for fixed symmetry classes**: In his May 3, 2026 minimal-defect table (`table_min_defect`, recording $2n - D_{\mathrm{sym}}(n)$ across the eight symmetry classes `iden`, `rot2`, `dia1`, `ort1`, `rot4`, `dia2`, `ort2`, `full`), Achim Flammenkamp determined the exact minimal defect of the strict doubly-orthogonal reflection symmetry class `ort2` (`+`: invariant under both horizontal and vertical mid-perpendicular reflections, but not under main-diagonal reflection / full $D_4$) on odd grids only up to **$n = 25$** (defect $2$, i.e., $48$ points), leaving **all odd orders $n \ge 27$ blank (unresolved)**. Meanwhile, full $D_4$ symmetry (`full` / `*`) drops to defect $6$ ($2n - 6$ points) at $n = 27, 29, 31, 35, 37, 39$ (achieving defect $2$ only at $n = 33$).

## Summary of Formalized Results

### 1. Universal Odd-Order Dihedral Symmetry Obstructions (`Defs.lean`, `OddOrderSymmetryObstructions.lean`)

On every odd $(2m + 1) \times (2m + 1)$ grid (`Fin (2 * m + 1) × Fin (2 * m + 1)`):

- **Pigeonhole bound (`card_le_two_mul_of_isNoThreeInLine`)**: every no-three-in-line configuration on `Fin n × Fin n` satisfies $|S| \le 2n$.
- **Half-turn (`rot2` / `rct4`) center exclusion and parity obstruction (`center_not_mem_of_halfTurnInvariant`, `not_odd_card_gt_one_of_halfTurnInvariant`)**: no half-turn-invariant no-three-in-line configuration with $|S| > 1$ can contain the grid center $(m, m)$, so every such configuration has strictly even cardinality ($2 \mid |S|$). In particular, no `rot2` or `rct4` search can ever produce a $(2n - 1)$-point configuration (such as $149$ points at $n = 75$ or $153$ points at $n = 77$).
- **Quarter-turn (`rot4`) minimal-defect bound (`card_le_four_mul_of_quarterTurnInvariant`)**: for all $m \ge 1$, every quarter-turn-invariant no-three-in-line configuration satisfies $|S| \le 4m = 2(2m + 1) - 2$ (minimal defect $\ge 2$).
- **Single orthogonal reflection (`ort1`) minimal-defect bound (`card_le_four_mul_add_one_of_horizReflectInvariant`)**: for all $m \ge 0$, every horizontally reflection-invariant no-three-in-line configuration satisfies $|S| \le 4m + 1 = 2(2m + 1) - 1$ (minimal defect $\ge 1$, ruling out $2n$-point `ort1` configurations at every odd order).
- **Doubly orthogonal reflection (`ort2` / `full`) minimal-defect bound (`card_le_four_mul_of_doubleOrthoInvariant`)**: for all $m \ge 1$, every doubly-orthogonally reflection-invariant no-three-in-line configuration satisfies $|S| \le 4m = 2(2m + 1) - 2$ (minimal defect $\ge 2$).

### 2. Five New Exact Strict `ort2` (`+`) Minimal-Defect Resolutions (`WitnessEngine.lean`, `WitnessTwentySeven.lean`–`WitnessThirtyFive.lean`, `Questions.lean`)

Using a reflection-free primitive-`Nat` pure-kernel certificate checker (`checkStrictDoubleOrthoCert` and `strictDoubleOrtho_of_cert`, verified by kernel `rfl` without `native_decide`) paired with `card_le_four_mul_of_doubleOrthoInvariant`, we settle five consecutive previously open odd entries beyond $n = 25$ in Flammenkamp's `ort2` minimal-defect table:

| Grid size $n$ | `full` ($D_4$) max (`2026-05-03`) | Prior strict `ort2` (`+`) status | New exact strict `ort2` (`+`) max | Exact `ort2` minimal defect | Witness structure | Theorem |
| :--- | :---: | :---: | :---: | :---: | :--- | :--- |
| $n = 27$ ($m = 13$) | $48$ (defect $6$) | Open (blank) | **$52$** | **$2$** | $12$ quadrant $4$-orbits $+ 4$ central-axis points | `strictDoubleOrtho_orderTwentySeven_exact` |
| $n = 29$ ($m = 14$) | $52$ (defect $6$) | Open (blank) | **$56$** | **$2$** | $13$ quadrant $4$-orbits $+ 4$ central-axis points | `strictDoubleOrtho_orderTwentyNine_exact` |
| $n = 31$ ($m = 15$) | $56$ (defect $6$) | Open (blank) | **$60$** | **$2$** | $15$ off-axis quadrant $4$-orbits | `strictDoubleOrtho_orderThirtyOne_exact` |
| $n = 33$ ($m = 16$) | $64$ (defect $2$) | Open (blank for strict `+`) | **$64$** | **$2$** | $15$ quadrant $4$-orbits $+ 4$ central-axis points (`full = false`) | `strictDoubleOrtho_orderThirtyThree_exact` |
| $n = 35$ ($m = 17$) | $64$ (defect $6$) | Open (blank) | **$68$** | **$2$** | $16$ quadrant $4$-orbits $+ 4$ central-axis points | `strictDoubleOrtho_orderThirtyFive_exact` |

In the exhibited $52$-point witness at $n = 27$ (`witnessCoordsTwentySeven`), the universal upper bound $4m = 52$ is attained by combining $12$ off-axis quadrant $4$-orbits with two points on each central symmetry axis: $(11, 13), (15, 13)$ on $y = 13$ and $(13, 6), (13, 20)$ on $x = 13$.

## Module Layout

- `Defs.lean`: `AreCollinear`, `IsNoThreeInLine`, `rowSlice`, and `card_le_two_mul_of_isNoThreeInLine`.
- `OddOrderSymmetryObstructions.lean`: odd-order symmetry maps (`horizReflect`, `vertReflect`, `diagSwap`, `halfTurn`, `quarterTurn`) and universal cardinality/defect upper bounds across `rot2`, `rot4`, `ort1`, `ort2`, and `full`.
- `WitnessEngine.lean`: pure-kernel shoelace and symmetry-class certificate checker `checkStrictDoubleOrthoCert` and master soundness theorem `strictDoubleOrtho_of_cert`.
- `WitnessTwentySeven.lean`, `WitnessTwentyNine.lean`, `WitnessThirtyOne.lean`, `WitnessThirtyThree.lean`, `WitnessThirtyFive.lean`: explicit strict-`ort2` witnesses and exact minimal-defect theorems for $n = 27, 29, 31, 33, 35$.
- `Questions.lean`: `@[open_question]` declarations for the five settled `ort2` minimal-defect theorems and open frontier questions ($n = 75$ defect-$0$ and defect-$1$, $n = 37$ strict-`ort2` defect-$2$, and Guy–Kelly Conjecture II).
