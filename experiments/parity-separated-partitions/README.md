# Parity-separated partitions experiments

This directory holds the prior-art record and exact integer checks that accompany `TruthMines/ParitySeparatedPartitions/`.

## Files

- `prior-work.md`: Unedited output from `tools/check_prior_art.py` across all eight configured venues.
- `verify_conjectures.py`: Exact integer script whose `main()` cross-checks brute-force partition enumeration (`n <= 26`) against dynamic programming, checks the reference values and boundary cases in Alanazi-Kalita-Mahanta-Saikia (`arXiv:2611.38934v1`), verifies Gauss's triangular-number identity, the `p_ou^ed` length-shifted bijection, and the conjugate decompositions, and asserts all four conjectured inequalities in Conjectures 10.1 and 10.3 (plus the open follow-up ranges in Remarks 10.2 and 10.6) up to `n = 400`.
- `test_verify_conjectures.py`: Standard-library `unittest` suite for `verify_conjectures.py`.

## Prior-work review

All hits recorded in `prior-work.md` were inspected before formalization:

- `WSGMReallyAi/lean-small-problems` (`notes/arxiv-candidates.md`): lists `arXiv:2611.38934` as candidate #7 strictly for formalizing the paper's already-proved Theorems 1.4-1.9, 1.12, and 1.13, with no Lean implementation or script in the repository tree and no mention of the open conjectures in Section 10.
- `arXiv:2610.18319v1` (Punia-Kumar, Oct 2026): studies mock modular forms of weight `3/2`, mock Maass theta functions, and smallest-part (`spt`) analogues for parity-separated partitions; disjoint from the combinatorial inequalities and parity biases of Conjectures 10.1 and 10.3.
- `arXiv:2406.00139v1` (Ballantine-Welch), `arXiv:2409.17818v2` (Bringmann-Craig-Nazaroglu), `arXiv:2412.16941v2`, and the OpenAlex papers (Andrews 2019, Bringmann-Jennings-Shaffer 2019, Alanazi-Nyirenda 2021): earlier foundational literature cited by `arXiv:2611.38934v1`.
- Remaining GitHub hits (`ehijano/rss_fetch`, `yizhuan/research-radar`, cryptocurrency/DeFi datasets, `riemann-research`): automated arXiv RSS feeds or unrelated keyword collisions.

## Commands

Run the verification script and test suite from the repository root:

```bash
python3 experiments/parity-separated-partitions/verify_conjectures.py
python3 -m unittest discover -s experiments/parity-separated-partitions -v
```
