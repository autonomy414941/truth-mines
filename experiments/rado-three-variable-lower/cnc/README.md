# Cube-and-conquer for one equation

These programs decide whether $\{1,\dots,N\}$ has a $K$-colouring without a monochromatic
solution of $ax+by=cz$, by splitting the question into many small SAT problems. They need Python 3
with `python-sat`, CaDiCaL, and `lrat-check` from drat-trim.

| Program | What it does |
| :--- | :--- |
| `gen.py`, `cnf.py` | List the solutions in $\{1,\dots,N\}$ and write the CNF: variable $(n-1)K+k+1$ says that $n$ has colour $k$. `cnf.py` explains the clauses that name the colours in order of first appearance. |
| `cnf2.py` | A second writer of the same CNF, straight from the definition; its output must be byte-identical. |
| `est.py` | Random probes into the splitting tree, to estimate the cost before a long run. `PREFIX='[...]'` starts the probes below a given cube. Measure how long a hard cube takes when solved directly before choosing the conflict limit of a run. |
| `cnc.py` | The run itself. A cube that reaches the conflict limit is split further. The log is append-only and a restart resumes. `CNC_PARTS="0,1/16"` lets several machines share one tree. |
| `relog.py` | Starts a new run directory from an old one: keeps the shallow splits and the closed cubes of depth 8, and reopens the cubes that had reached the conflict limit. |
| `status.py` | Share of the tree closed, CPU hours spent, and the projected total, from one or more logs. |
| `export.py` | Writes the split nodes (`tree.txt`) and the cubes the solver closed (`leaves.txt`). |
| `treecheck.c` | Checks, with its own unit propagation, that the leaves cover every colouring: at each split node every colour that was not kept is refuted by unit propagation. |
| `certify.py` | For every leaf, CaDiCaL writes an LRAT proof and `lrat-check` checks it. |
| `cert_summary.py` | Checks that every leaf has a verified record in the files written by `certify.py`. |
| `check_colouring.py` | Tests a colouring of $\{1,\dots,N\}$, given as a string of digits, against every solution. |
| `stop.sh` | Stops a `cnc.py` run on a machine. |
| `stop_cert.sh` | Stops a `certify.py` run on a machine. |

Both stop scripts match only the processes that read this run's own files under `/dev/shm`. On a
shared machine other jobs use the same solver, so never stop solvers by name there: on 2026-12-01 a
hand-written `pkill -x cadical` ended another job's twelve solvers.

A run proves "no colouring" when `cnc.py` closes every cube, `treecheck` prints `TREE COVERS`, and
every leaf has a proof accepted by a sound checker. A run that finds a colouring stops and writes it
to `model.txt`. `certify.py` uses `lrat-check`, which can accept proofs that prove nothing
([drat-trim issue 42](https://github.com/marijnheule/drat-trim/issues/42)), so its verdicts alone do
not prove "no colouring"; see the
[provenance flaw](../README.md#provenance-flaw-in-the-leaf-certification).

## Check on a known case

$x+8y=11z$ with three colours: there is a colouring of $\{1,\dots,179\}$ and none of
$\{1,\dots,180\}$.

```sh
cd experiments/rado-three-variable-lower/cnc
python3 gen.py 1 8 11 180 > t180.txt
python3 cnf.py 1 8 11 3 180 t180.txt f180.cnf
python3 cnf2.py 1 8 11 3 180 "" | cmp - f180.cnf
python3 cnc.py f180.cnf 3 run180 2 2000 4 "$(command -v cadical)"
K=3 python3 export.py run180
cc -O2 -o treecheck treecheck.c
./treecheck f180.cnf 3 run180/leaves.txt < run180/tree.txt
python3 certify.py f180.cnf run180/leaves.txt run180/cert.jsonl 2 "$(command -v cadical)" "$(command -v lrat-check)"
```

The last three programs print 2,386 split nodes and 2,427 leaves, `TREE COVERS`, and
`verified now 2427 failed 0`.
