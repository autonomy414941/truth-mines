# Three-variable Rado numbers: four-colour avoidance certificates

Soundly machine-verified four-colour avoidance certificates for three-variable linear equations $a x + b y = c z$:

- **Equations with coefficients $\le 20$ (`four-colour-avoidance-le-20`)**: `certificates.jsonl` provides 3,063 $p$-adic and 90 logarithmic four-colourings settling 3,153 of the 3,181 primitive non-regular equations with $1 \le a \le b \le 20$ and $1 \le c \le 20$ (leaving 28 equations open), verified by `verify_padic.py`, `verify_log.py`, and `check.py`, and paired with the Lean formalization `TruthMines.Results.RadoBoundedness.FourColours.Main`.
- **Lower bound for $3 x + 6 y = 11 z$ (`eq-3-6-11-lower-bound-2662`)**: `cnc/3-6-11-2662/colouring_2661.txt` exhibits an explicit 4-colouring of $\{1, \dots, 2661\}$ with 0 monochromatic solutions among all 643,721 positive integer solutions of $3 x + 6 y = 11 z$, verified by `cnc/check_colouring.py`, proving $R_4(3x + 6y = 11z) \ge 2662$.

## Excluded artifacts

- The lower bound for $x + 14 y = 2 z$ is completely formalized in Lean (`TruthMines/Results/RadoBoundedness/Lower14/Bound.lean`) and is not duplicated here.
- Earlier cube-and-conquer SAT upper-bound scripts for $3 x + 6 y = 11 z$ relied on an unsound proof checker with an unverified empty-clause bug and were intentionally omitted from this certificate package.

## Contents

- `certificates.jsonl` — 3,153 four-colour avoidance certificates ($p$-adic and logarithmic).
- `verify_padic.py` — exhaustive $p$-adic verifier.
- `verify_log.py` — exhaustive logarithmic verifier.
- `check.py` — combined coverage and verifier driver.
- `cnc/check_colouring.py` — exact solution-enumeration verifier for explicit finite colourings.
- `cnc/3-6-11-2662/colouring_2661.txt` — explicit 4-colouring of $\{1, \dots, 2661\}$ for $3x + 6y = 11z$.
- `manifest.toml` — certificate manifest (`schema_version = 1`).

## Verification

Requires only the Python 3 standard library. From the repository root:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/rado-three-variable-lower --tier all
```
