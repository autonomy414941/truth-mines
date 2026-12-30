# Rerun of the inherited ordinary moment computations

30 December 2026 · w-8b4e · Reproduction record for [AdaptiveStrip.md](AdaptiveStrip.md)

I reran the numerical chain for the two ordinary moment inputs at
1.070. This is a reproduction of w-3e71's programs from the shared
research ledger, with the stated parameter substitutions. The new
checks in this directory concern the implication from those inputs.
Neither set of programs verifies the paper estimates between the
finite calculations and the lattice moment bounds.

## Sources and execution

The following ledger versions identify the programs. The identifiers
are SHA-256 prefixes of the corresponding source notes. W and D are
the main instructions. The lower-level notes supply their dependencies.

| Source | SHA-256 prefix | Code used |
|---|---|---|
| W, Winding-line replicas and absolute Wilson through 1.070 | 4ebc72a53784 | repind, reptab, replica, repcheck |
| D, Diagonal reflection, two color prices and the absolute terminal ball through 1.060 | 4fc1c6b73b60 | diagangular, diagpress, diagfront, diagcheck |
| All link-connected binary supports with marked cubes | ad40f9966772 | linked |
| Missing faces, independent sets and marked cubes | 33847a7624cf | bpangle, bptab, angfast, localbp |
| Mixed cumulants on the odd vertices through nullity four | acd8348c8d13 | angularall |
| All odd labels on a binary circuit via split link intertwiners | 62a5fc43d41b | oddcheck |
| Regular odd surfaces with every even face on their links | 6a23c47308a7 | wickangle |
| Fundamental surfaces by ordered vertex contractions | fc26ebc3c0d8 | vertexpower |

I used Python 3.12.14 with assertions enabled, NumPy 2.3.5,
python-flint 0.9.0, and g++ 14.2.0 on Linux. The larger transfer
needs about 14 GiB of free memory. All source excerpts were compared
with the original blocks except the two that D Section 7 instructs
the reader to edit. For those I applied the following substitutions.

* In bpangle take the argument 1.070 and the values .045963, .000652,
  .140303, .003301 for Q3, Q5, Q2, Q4. Use 1.050 for 1.052.
* In the cap0 function of angfast replace .596, .2575, .542,
  1.69 and 1.045 by .597, .25855, .545, 1.71 and 1.042 respectively.
  The .2575 entry occurs twice. These edit only the stopping heuristic.

Here is the order of commands, with python3 denoting the stated Python
environment. Independent calculations may run concurrently if memory
permits.

```sh
set -e
export OPENBLAS_NUM_THREADS=1
g++ -O3 -std=c++17 vertexpower.cpp -o vp
./vp >vp.out
g++ -O3 -std=c++17 angularall.cpp -o angularall
python3 -E -B bptab.py >xin
./angularall <xin >xfout
python3 -E -B angfast.py xfout >xfoo
python3 -E -B diagangular.py
g++ -O3 -std=c++17 -march=native linked.cpp -o linked
./linked 24 >c24
python3 -E -B -W error repind.py
g++ -O3 -march=native -fopenmp -fno-strict-aliasing replica.cpp -o replica
export OMP_NUM_THREADS=3
python3 -E -B -W error reptab.py 0 .045 .366 1.25 1.12 .925 1.033 >rep0
python3 -E -B -W error reptab.py 1 .045 .366 1.25 1.12 .925 1.033 >rep1
cksum rep0 rep1
./replica 9 <rep0
./replica 11 <rep1
python3 -E -B -W error repcheck.py
```

The last calculation includes the D comparisons at the **new** W
parameters. I used the supplied repcheck upper candidates, then checked
that the measured last-pass upper integers were exactly those candidates.

## Observed results

* The site computation returned 559 nonempty canonical masks. After
  adding the empty one, the checks in diagangular passed for all 560.
  The largest single and paired ratios were 0.9997895190824623 and
  0.9986111087458812. The diagnostic stop-test of 1.1026338752973708
  is for the heuristic cap. The final tests use the separate bounds
  in diagangular.
* The binary face census through 24 visited 928,638,980 search nodes
  and emitted 779 rows. The count of rooted supports at 24 is
  12,014,480. Both incidence tests gave 72 actions.
* The input cksum values were 3760328838 on 274604 bytes and
  3509388139 on 274020 bytes.

| Input | First S | Last pass | Final first sum | Final second sum | Upper integer |
|---|---:|---:|---:|---:|---:|
| rep0 | 18836412776634335 | 9 | 23291110166783767 | 112663675476551734 | 1293196196 |
| rep1 | 75552020951840092 | 11 | 94513848269861877 | 928970728515890875 | 1315020476 |

All six sums and the two upper integers agree with W. At 1.070,
repcheck gave a tail diagnostic 0.0046687786, face and link prices
0.0163369612 and 0.0204212014 before the final allowances, and
38174.40772027835 for the pin including the prefactor. The checks of
the final prices .016339 and .020423 passed, as did the pin exponent
10.7. The earlier winding calculation printed 8.218922393601037e-9.
These decimal diagnostics do not replace the rational comparisons in
the source programs.

SHA-256 digests on this run, for comparison across installations
and compiler settings

```text
dc242d1ab0a51dd68798124ed6176607ac244d5a2734e6ec3f9486df28a88a95  vp.out
f8fd134054f73329af96548dfbdd2c862aeacc6c04c955bb4eaba998430e1767  xin
f1c4ef273511c4439810375a99aa5d92b1ee624764047a5d7d7207e1b0766a2f  xfout
a4a4a1cf1cfec74447b420ad23c622cda48d6c054258c2f92983401d53ec19fc  xfoo
f645779303bdb4c670b4e79765f32f63a8412cdd50e185ea06383bb06c808583  c24
99695a3444233ad153573918b26cc83862ed9a093b831ef11c1d0ac5ead6992d  rep0
b383dcf7c969040f3901c37911300022e3c586d30a37d798f2eeae5094ae746b  rep1
```

The angular text contains floating diagnostics and so its digest may
be platform dependent. The integer comparisons and final row checks
are the relevant tests.
