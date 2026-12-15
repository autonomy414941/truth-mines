# Non-realizability of 10-vertex triangulations of the non-orientable surface of genus 7

## Theorem

No triangulation of the non-orientable surface $N_7$ of genus $7$ (Euler characteristic $-5$) with $10$ vertices has a polyhedral realization (simplex-wise linear immersion) in $\mathbb{R}^3$. Hence every polyhedral realization of $N_7$ has at least $11$ vertices.

Ten is the minimum number of vertices of any triangulation of $N_7$ (Heawood's bound), and every 10-vertex triangulation with $\chi = -5$ has $3(10+5) = 45 = \binom{10}{2}$ edges, so all are neighborly. This resolves Leopold's open question on the fourteen neighborly 10-vertex triangulations of $N_7$.

## Proof reduction

1. **Complete enumeration of 10-vertex triangulations.** Any 10-vertex closed-surface triangulation with $\chi = -5$ has edge graph $K_{10}$, so every vertex link is a 9-cycle. Fixing the link of vertex $0$ to $(1, 2, \dots, 9)$ without loss of generality, exhaustive backtracking in `verify.py` lists every valid closed surface containing the star of $0$, deduplicates under dihedral relabelings of $(1, \dots, 9)$ and canonical flag labeling, and produces exactly $14$ isomorphism classes, all connected and non-orientable. They agree exactly with Lutz's list (`sources/manifolds_lex_d2_n10_o0_g7.txt`, verified as an independent cross-check only).
2. **Reduction to a finite chirotope CNF.** Local injectivity of a simplex-wise linear map $\varphi_\psi : |\Delta| \to \mathbb{R}^3$ is equivalent to injectivity on every vertex star and is an open condition in $\psi$. Hence any realization perturbs to one in general position, and after a possible reflection so that $\chi(0,1,2,3) = +$, its 4-vertex orientation signs $\chi$ satisfy all clauses of `immersion_cnf`: orientation normalization, 3-term Grassmann–Plücker sign relations on 6-tuples, acyclicity on 5-tuples, and non-crossing Radon partitions for disjoint triangle pairs in each vertex star.
3. **Machine-checked refutations.** `certificates/ten-vertex-refutations.lrat.xz` stores an RUP-only LRAT proof of unsatisfiability for `immersion_cnf` of each of the $14$ canonical representatives.

## Verification

Standard-library Python 3 only:

```sh
python3 -E -B -O verify.py
```

Or via the unified runner from the repository root:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/n7-polyhedral-realizations --tier all
```

## Files

- `verify.py` — self-contained enumerator, CNF builder, and RUP-only LRAT checker.
- `certificates/ten-vertex-refutations.lrat.xz` — LRAT refutations for all 14 canonical 10-vertex triangulations of $N_7$.
- `sources/manifolds_lex_d2_n10_o0_g7.txt` — Lutz's catalog of 10-vertex $N_7$ triangulations (agreement cross-check).
- `manifest.toml` — certificate manifest (`schema_version = 1`).
