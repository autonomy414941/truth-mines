# Flat co-Eulerian graphs over F_2

This directory holds the prior-art check and deterministic verification scripts for `TruthMines/FlatCoEulerianGraphs`, which studies Conjecture 4.7 of Shahn Majid, *Quantum Riemannian geometries on graphs over $\mathbb{F}_2$* (`arXiv:2611.39915v1`).

## Files

- `prior-work.md` records the verbatim output of `tools/check_prior_art.py --markdown` across all eight venues.
- `verify_flat_coeulerian.py` checks Majid's Lemma 4.2 flatness criterion, the odd-square bipartite component theorem, the block parity theorem, the local-block $\mathbb{F}_2$-rank bound, and the finite obstructions that rule out connected odd-order flat co-Eulerian graphs of order $n < 29$.
- `test_verify_flat_coeulerian.py` runs unit tests covering all positive even-order examples, negative odd-order co-Eulerian controls, and obstruction checks.

## Running the verifier

Run the verifier and unit tests from the repository root:

```bash
python3 -B experiments/flat-coeulerian-graphs/verify_flat_coeulerian.py
python3 -B -m unittest discover -s experiments/flat-coeulerian-graphs -p 'test_*.py'
python3 -O -B -m unittest discover -s experiments/flat-coeulerian-graphs -p 'test_*.py'
```
