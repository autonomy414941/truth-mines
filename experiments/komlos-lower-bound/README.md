# Komlós constant lower bound: exploratory searches

Exploratory numerics for the shared-notes card `komlos-constant-lower-bound`. No claim on `main` depends on these scripts. All searches are local (restarted SLSQP or smoothed gradient) and are not exhaustive.

| script | purpose |
| --- | --- |
| `opt.py`, `twosided.py` | maximize disc(A) = min_x ‖Ax‖_∞ over n×n matrices with unit columns (smoothed gradient / assignment + SLSQP) |
| `onesided.py`, `socp.py` | one-sided gadgets: maximize min_z max_c G_c·z with unit columns |
| `offset.py` | gadgets with inheritance offsets: is min_z max_c (α_c v + G_c·z) > v possible at v = 1 + √2? |
| `part.py`, `treedp.py` | subcube partitions and decision trees under the uniform-measure dual bound |
| `potential.py`, `advsearch.py`, `adv2.py` | dual potential min_q Φ(q) + c‖q‖ on random and adversarial covers (one-sided and two-sided) |

Run with `python3 <script> <args>` (numpy, scipy).
