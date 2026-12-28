# Seven-cycle Shannon capacity 700-coordinate packings

Explicit independent-set packings in $C_7^{\boxtimes 700}$ built over the same physical building blocks (`physical-grammar.json.gz`) and three-rule grammar (`letter`, `product`, `mixed`), certifying strict 30-decimal-place lower bounds on the Shannon capacity $\Theta(C_7)$:

- **Rectangle repacking (`rectangle-repacking-700`)**: `terminal-grammar.json.gz` (97,772 rectangles), verified by `verify_rectangle_code.py`, certifying $\Theta(C_7) > 3.258840763059353409471577589461$.
- **Cross-decomposition packing (`cross-decomposition-700`)**: `cross-decomposition-grammar.json.gz` (101,326 merged suffix-DAG rectangles / 177,370 atomic 12-tuples), verified by `verify_cross_decomposition_code.py` and linked to the Lean reduction `TruthMines.Results.ShannonCapacitySevenCycle.MainTheorem`, certifying $\Theta(C_7) > 3.258840783182449645800016987965$.

## Contents

- `verify_rectangle_code.py` — exact bitmask and arbitrary-precision verifier for `terminal-grammar.json.gz`.
- `verify_cross_decomposition_code.py` — exact bitmask, associative unification (`U55`/`U80`), and 700th-root verifier for `cross-decomposition-grammar.json.gz`.
- `physical-grammar.json.gz` — shared physical building blocks (unchanged from Mustafa Ahmed's revision `312ee77f931dfef8236a60d63e6828c9f71e71d8`).
- `terminal-grammar.json.gz` — 97,772-rectangle packing grammar.
- `cross-decomposition-grammar.json.gz` — associative cross-decomposition suffix-DAG packing grammar.
- `source-notices.zip` — retained upstream license and attribution notices (adapted selections under CC BY 4.0; credit for the underlying codes belongs to Polak–Schrijver, Itty–Rosin–Carstensen–Reichman, Gao, Buys–Polak–Zuiddam, Tandon, Inan, k4its1t, LVfa, and Ahmed).
- `manifest.toml` — certificate manifest (`schema_version = 1`).

## Verification

Requires only the Python 3 standard library. From the repository root:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/seven-cycle-rectangle-repacking --tier all
```
