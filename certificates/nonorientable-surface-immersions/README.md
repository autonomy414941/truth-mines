# Polyhedral realizations of the non-orientable surface of genus 4

## Theorem

No triangulation of the non-orientable surface $N_4$ of genus $4$ (Euler characteristic $-2$) with $9$ vertices has a polyhedral realization (simplex-wise linear immersion) in $\mathbb{R}^3$, and $N_4$ has a polyhedral realization with $10$ vertices. Hence the minimal number of vertices of a polyhedral realization of $N_4$ is $10$.

This resolves the main open small-genus case noted by Brehm and Leopold (Section 7, Table 1: "?(37)"), where 8 vertices admit no triangulation of $N_4$ by $3(n+2) \le \binom{n}{2}$.

## Proof reduction

1. **Complete enumeration of 9-vertex triangulations.** Any 9-vertex triangulation with $\chi = -2$ has $3(9+2) = 33$ edges, so exactly $3$ of the $36$ vertex pairs are missing. Up to isomorphism there are five 3-edge graphs. Exhaustive backtracking in `verify.py` enumerates every closed-surface triangulation on each graph and deduplicates by graph automorphisms, yielding exactly $37$ isomorphism classes, all connected and non-orientable. They agree exactly with Lutz's list (`sources/manifolds_lex_d2_n9_o0_g4.txt`, verified as a cross-check only).
2. **Reduction to a finite chirotope CNF.** A simplex-wise linear map $\varphi_\psi : |\Delta| \to \mathbb{R}^3$ is locally injective iff it is injective on every vertex star $\operatorname{st}(v)$. Being locally injective is an open condition in $\psi$, so if a realization exists, one exists in general position (no four vertices coplanar). After a possible reflection so that $\chi(0,1,2,3) = +$, the sign vector $\chi$ of 4-vertex orientation determinants satisfies:
   - the orientation unit clause $\chi(0,1,2,3) = +$,
   - all 3-term Grassmann–Plücker sign relations on 6-tuples,
   - acyclicity (no all-positive or all-negative circuit on any 5-tuple),
   - non-crossing Radon partitions: for every vertex $v$ and disjoint triangles $vab, vcd \in \operatorname{st}(v)$, neither segment $\psi(a)\psi(b)$ meets $\psi(v)\psi(c)\psi(d)$ nor $\psi(c)\psi(d)$ meets $\psi(v)\psi(a)\psi(b)$.
3. **Machine-checked refutations and explicit 10-vertex witness.** `certificates/nine-vertex-refutations.lrat.xz` stores an RUP-only LRAT proof of unsatisfiability for `immersion_cnf` of each of the $37$ canonical representatives. `certificates/ten-vertex-immersion.json` gives a 10-vertex triangulation of $N_4$ and integer vertex coordinates in $\mathbb{R}^3$ checked in exact integer arithmetic (Bareiss 4×4 determinants and star non-crossing).

## Verification

Standard-library Python 3 only:

```sh
python3 -E -B -O verify.py
```

Or via the unified runner from the repository root:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/nonorientable-surface-immersions --tier all
```

## Files

- `verify.py` — self-contained enumerator, CNF builder, RUP-only LRAT checker, and exact integer immersion checker.
- `certificates/nine-vertex-refutations.lrat.xz` — LRAT refutations for all 37 canonical 9-vertex triangulations of $N_4$.
- `certificates/ten-vertex-immersion.json` — explicit 10-vertex triangulation of $N_4$ with integer realization coordinates.
- `sources/manifolds_lex_d2_n9_o0_g4.txt` — Lutz's catalog of 9-vertex $N_4$ triangulations (agreement cross-check).
- `manifest.toml` — certificate manifest (`schema_version = 1`).
