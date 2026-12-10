# P vs NP Barriers Independent Verifier (`experiments/p-vs-np-barriers`)

Standalone Python 3 (stdlib-only) exact arithmetic verifier for `TruthMines/PvsNPBarriers`:

- Exhaustively checks $\operatorname{perm}(M) \equiv \det(M) \pmod 2$ across all $1 \times 1$, $2 \times 2$, and $3 \times 3$ matrices over $\mathbb{F}_2$ ($530$ matrices) with an odd-characteristic separation control over $\mathbb{F}_3$.
- Exhaustively checks canonical multilinear interpolation and Boolean-ideal coset invariance ($X_0^7 - X_0$) across all $2^{2^3} = 256$ three-input Boolean functions.
- Verifies that the $m$-factor product $\prod_{i=1}^m (1 + x_i + y_i) \bmod 2$ produces the exact $2^m \times 2^m$ identity matrix for $m \in \{1, 2, 3, 4\}$.
- Verifies exact rational (`fractions.Fraction`) slack matrices and fooling-set certificates ($r = 4$ on $[0, 1]^2$) together with negative controls for `is_fooling_set`.

## Commands

```bash
python3 -B experiments/p-vs-np-barriers/verify_p_vs_np_barriers.py --json
python3 -B -m unittest discover -s experiments/p-vs-np-barriers -v
python3 -O -B -m unittest discover -s experiments/p-vs-np-barriers -v
```
