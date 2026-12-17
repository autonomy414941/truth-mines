# Classical Collatz Obstructions: Matrix Interpretations, Predecessor Density, and Stopping-Time Lower Bounds

Status: parked

*Note: This card is separate from `collatz-non-descent`. It summarizes three classical Collatz attack lines evaluated and parked in December 2026 to avoid duplicated effort.*

## 1. YAH Matrix-Interpretation SAT (`5 or 7 mod 8`) `[computation]` + `[argument]`

- `[computation]` Swept `618` SAT configurations across standard, upper-triangular, and tiling matrix-interpretation encodings; `0` termination proofs were found.
- `[computation]` Adding tiling degraded the already-solved `{1, 5} (mod 8)` benchmark from `< 1 s` to `205 s` UNSAT.
- `[argument]` **Structural barrier:** Residue systems proved terminating by YAH matrix interpretations are purely contracting, whereas open residue sets mix expanding and contracting branches (and admit rational cycles such as $9/5 \to 8/5 \to 9/5$).

## 2. Krasikov–Lagarias Predecessor Density `[prior-art]` + `[computation]`

- `[prior-art]` While the published peer-reviewed record remains $x^{0.84}$ (Krasikov–Lagarias 2003), unrefereed 2026 computational extensions already reach `0.90`–`0.9251` (Mazur `proofatlas.ai`, Palmqvist $k = 22 \implies 0.9251$, and `msharpe248/collatz`).
- `[computation]` Adaptive deepening reduced leaf count by only $\sim 1.5\times$ ($\sim 0.3$–$0.4$ tree levels). Surpassing `0.9251` requires $> 6 \times 10^9$ leaves, putting improvement out of reach of algorithmic tree tweaks alone.

## 3. Stopping-Time Lower Bound `[prior-art]`

- `[prior-art]` The classical Applegate–Lagarias `6.14316` target has already been superseded externally by `6.9521` and `8.0064` (Amano / `dfings/collatz-stopping-time`).
