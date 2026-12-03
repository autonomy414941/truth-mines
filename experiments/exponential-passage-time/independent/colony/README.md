# colony_verifier

`colony_verifier` computes a rigorous integer upper bound on V(seed), the
expected discounted number of first external infections of one colony in the
accelerated Exp(1) nearest-neighbour growth inside a finite box. When the
bound is below 1, the colony argument gives the time-constant lower bound
mu >= log(s)/theta. The tool certifies only the numerical claim V(seed) < 1.
The probabilistic argument that turns it into the bound on mu belongs to the
separate proof audit (see [Scope](#scope)).

The repository contains:

| File | Purpose |
| --- | --- |
| `src/colony_verifier.cpp` | C++17/OpenMP verifier (single file, no external libraries) |
| `reference/colony_reference.py` | Exact rational reference, bit-exact replica of the integer scheme, Monte Carlo simulator |
| `tests/run_selftests.py` | Microscopic self-tests that compare the binary with the reference |
| `Makefile` | Build and test targets |

## Model

* Box: columns x = -L..R and rows y = -b..b, with H = 2b+1 odd. The seed is
  (0,0), so L >= 0 and R >= 0.
* Trailing depth D >= 1. The intended values are 2, 3 and 4.
* Leading column k is the largest infected abscissa. Every state satisfies the
  fill invariant: all box cells with x <= k-D are infected. When the first
  infection reaches a new leading column k, the cells with x <= k-D are
  infected at that same instant.
* The seed state already satisfies the invariant. It is
  {(0,0)} together with all box cells with x <= -D. This follows from the state
  representation (columns <= k-D full, D mask columns), and it can only
  increase V (see [Scope](#scope)).
* The window columns k-D+1..k are stored as H-bit masks. A window column with
  x < -L lies outside the box, so it has no sites and no edges.
* Every edge between an infected and a healthy box cell fires at rate 1. This
  includes advance edges from column k to column k+1. At k = R there is no
  column R+1 in the box: the growth stops advancing and finishes the box.
* External edges: every lattice edge from a box cell u to a point v outside
  the box carries weight s^{x_v}. A corner cell has two of them. In a
  rectangle every external point has exactly one neighbour in the box, so
  external points and external edges correspond one to one.
* B(A) is the sum of the weights of the external edges whose inside endpoint
  lies in A.

### Recursion

Let r be the number of (infected, healthy) inside edges of A, advances
included. Let the children c be the corresponding enlarged sets, after the fill
when the edge is an advance. Each child is counted with multiplicity.

    V(A) = [ theta*B(A)/(1+theta) + sum_c V(c) ] / (theta + r),   V(box) = B(box)/(1+theta).

Derivation. External edges are never used inside the box. So an external
edge e = (u, v) is first crossed at T_u + w_e, where w_e ~ Exp(1) is
independent of T_u. That gives E[s^{x_v} e^{-theta(T_u+w_e)}] = s^{x_v}
E[e^{-theta T_u}]/(1+theta). Write W(A) = E[sum_u b_u e^{-theta T_u}], where
b_u is the total external weight at u. The cells of A contribute B(A) at time
0. Every other cell is infected after the first transition, which happens at
time tau ~ Exp(r) and uses each of the r edges with probability 1/r. Then

    W(A) = B(A) + E[e^{-theta tau}] * (1/r) * sum_c (W(c) - B(A))
         = (theta*B(A) + sum_c W(c)) / (theta + r).

V = W/(1+theta) gives the recursion above. When r = 0, which happens only for
the full box, V = B/(1+theta). That is the terminal all-filled identity. The
reference module also checks this recursion against a direct simulation of
first-passage growth with Exp(1) edge weights and the trailing fill.

## Integer scheme

Write theta = p/q and s = a/c in lowest terms, and let S be the fixed-point
scale (default 10^12). Level k is the set of states with leading column k. Its
values are stored in units of 2^{e_k}/S, where e_k = floor(log2 s^k) is
computed exactly with big integers. e_k is nondecreasing because s >= 1, and
e_0 = 0. The normalisation keeps the stored integers of order S at every level,
even though V grows like s^k.

All exponent arithmetic uses exact big integers: s^x = a^{x+L+1}
c^{R+1-x} / (a^{L+1} c^{R+1}). Each rounding below is one exact ceiling.

| Quantity | Definition (u_k = S / 2^{e_k}) |
| --- | --- |
| `cell_k(x,y)` | ceil( u_k * p/(p+q) * b_(x,y) ) for each window cell |
| `fill_k` | ceil( u_k * p/(p+q) * B(columns -L..k-D) ) |
| `terminal` | ceil( u_R * q/(p+q) * B(box) ), the terminal identity |
| `E_k(A)` | fill_k + sum of cell_k over infected window cells |
| `T_k[A]` | ceil( q * (E_k(A) + sum_c child_c) / (p + q*r) ) |

A child at the same level contributes T_k[c]. An advance child at level k+1
contributes T_{k+1}[c] * 2^{e_{k+1} - e_k}, an exact left shift.

**Lemma.** For every state A at level k, T_k[A] >= u_k * V(A). In particular
T_0[seed] >= S * V(seed).

*Proof.* Induction along the evaluation order, in which every child is
finished before its parent.

1. Terminal state: `terminal` >= u_R * B(box)/(1+theta) = u_R * V(box), because
   q/(p+q) = 1/(1+theta).
2. Exit term: B(A) is B(columns <= k-D) plus the weights of the infected
   window cells. Each ceiling is at least the exact value, so
   E_k(A) >= u_k * p B(A)/(p+q) = u_k * theta B(A)/(1+theta).
3. Same-level child: T_k[c] >= u_k V(c) by induction.
4. Advance child: T_{k+1}[c] * 2^{e_{k+1}-e_k} >= u_{k+1} V(c) * 2^{e_{k+1}-e_k}
   = u_k V(c).
5. The map (E, children) -> q(E + sum)/(p+qr) is increasing, and ceil(x) >= x.
   Hence T_k[A] >= q(u_k theta B/(1+theta) + sum_c u_k V(c))/(p+qr)
   = u_k V(A), using q/(p+qr) = 1/(theta+r).

The argument does not use that e_k equals floor(log2 s^k). Any nondecreasing
integer sequence would do. The exact value only makes runs reproducible.

### Overflow guards

Every quantity is an unsigned integer. A guard that trips aborts with exit
code 3. No value is ever wrapped or saturated.

* Static checks before the DP: q*(rmax+2) < 2^64 and p + q*rmax < 2^64 with
  rmax = 5*H*D >= r. Each cell and fill weight is < 2^63. fill_k plus all cell
  weights of a level is < 2^64. terminal < 2^64. With every child below 2^64,
  the numerator q*(E + sum) < q*(rmax+1)*2^64 < 2^128 fits `unsigned __int128`,
  and the denominator p + q*r fits `uint64_t`.
* Runtime checks: each new T_k[A] must be < 2^64, and each shifted slice value
  must not lose bits. A failure reports the level and asks for a smaller
  `--scale`.
* The big-integer ceiling division refuses quotients of 2^124 or more.

### Rounding slack

Each state adds at most about 1 + (H*D+1) q/(p+q r) units, and these
propagate with the discounted occupation weights. The total slack is roughly
the number of cells crossed times a few units of 1/S. With S = 10^12 it stays
far below 10^-6 in the self-tests, and the runner asserts the 10^-6 bound for
every S >= 10^9. The printed decimal `V_upper_ceil12` is rounded up again.

## State encoding and evaluation order

* Bit j*H + i of the mask A is window cell (k-D+1+j, i-b). Column j = D-1 is
  the leading column and must be non-empty.
* Inside edges come from four shifted copies of A: from below, from above,
  from the west and from the east. They are masked to healthy cells of
  existing columns. If column k-D exists, it is full, so every healthy cell in
  window column 0 also has one infected west neighbour. Each edge is counted
  with multiplicity.
* Advance: from A at level k (k < R), the edge from (k, y) leads to level k+1
  with mask (A >> H) | bit((D-1)H + y+b). Only those level-(k+1) values are
  needed. After a level finishes, they are copied into a slice of
  H * 2^{(D-1)H} words, already shifted to level-k units. The full table is
  then reused for level k.
* Order: levels run from R down to 0. Within a level, A = (hi << t) | lo.
  Blocks are grouped by popcount(hi) from high to low, and the blocks of a
  group run in parallel. Inside a block, lo decreases. Hence A | bit is always
  finished before A, and no two threads ever write or read the same unfinished
  entry. The result does not depend on the thread count or on `--lo-bits`. The
  printed `checksum` is an order-independent digest of all computed states, so
  two runs can be compared.
* Every mask of every level is evaluated (full row coverage), reachable or
  not. Masks with bits in columns outside the box are skipped. They are never
  children of valid states, and the slice entries that would correspond to
  them are never read: a level-(k-1) state has no bits in those columns, and
  the columns line up.

## Resources

Peak memory is about 8 * 2^{HD} bytes for the table, plus 8 * H * 2^{(D-1)H}
bytes for the slice. The tool prints the estimate and refuses to start above
`--max-mem-gib` (default 64).

| H | D | masks per level | table | slice |
| --- | --- | --- | --- | --- |
| 7 | 3 | 2^21 | 16 MiB | 0.9 MiB |
| 9 | 3 | 2^27 | 1 GiB | 18 MiB |
| 13 | 2 | 2^26 | 512 MiB | 0.8 MiB |
| 7 | 4 | 2^28 | 2 GiB | 112 MiB |
| 11 | 3 | 2^33 | 64 GiB | 352 MiB |
| 9 | 4 | 2^36 | 512 GiB | not practical |

Work per level is proportional to 2^{HD} times the frontier size, which is at
most H*D + H. Total work is that times R+1, and L only affects the exact
weights. Run time has not been measured. Expect roughly seconds per level for
H = 9, D = 3 on 16 cores. The per-level timing on stderr gives the real figure
after the first levels.

## Build and run

    make                         # or: g++ -O3 -std=c++17 -fopenmp -o colony_verifier src/colony_verifier.cpp
    make test                    # microscopic self-tests (a few seconds to a minute)
    ./colony_verifier --L 30 --R 60 --H 9 --D 3 --theta 2 --s 3/2 --scale 1e12 --threads 16

| Option | Meaning |
| --- | --- |
| `--L`, `--R`, `--H`, `--D` | box and trailing depth (H odd, at most 21; H*D at most 40) |
| `--theta`, `--s` | exact rationals: `p/q`, integer, or decimal such as `1.15` (theta > 0, s >= 1) |
| `--scale` | fixed-point scale S: digits, `1eN` or `10^N`, default `1e12` |
| `--threads` | OpenMP threads |
| `--lo-bits` | bits per sequential block (default chosen from H*D) |
| `--max-mem-gib` | memory refusal threshold |
| `--dump-weights FILE` | write the per-level integer weights as JSON |
| `--quiet` | no per-level progress on stderr |

The program prints one JSON line on stdout with these fields: the parameters,
`V_upper_scaled` (the integer W), `V_upper_ceil12` (W/S rounded up to 12
decimals), `verified`, `log_s_over_theta` (floating point, for information),
`checksum`, `max_level_value` and `seconds`.

| Exit code | Meaning |
| --- | --- |
| 0 | W < S, so V(seed) < 1 is verified |
| 1 | W >= S, not verified |
| 2 | usage error or memory refusal |
| 3 | a guard tripped; the run is inconclusive |

The verdict is decided by integer comparison only. `log_s_over_theta` is
informational. The rigorous conclusion is mu >= log(a/c) * q/p for the exact
rationals that were printed.

### Controls for production runs

* Negative control: choose log(s)/theta > 1, for example `--theta 1 --s 3`, on
  the production box. Then mu <= 1 < log(s)/theta, because the straight path
  has expected passage time 1 per step. So V(seed) >= 1 is forced, and the
  tool must exit 1. Exit 0 here would expose a defect.
* Determinism: repeat one configuration with a different `--threads` or
  `--lo-bits`. `V_upper_scaled` and `checksum` must be identical.
* s = 1 is accepted as a control, but its conclusion is trivial and it may
  pass or fail.

## Self-tests

`python3 tests/run_selftests.py --bin ./colony_verifier [--skip-mc]` runs
microscopic boxes (at most 12 cells). For each case it checks that:

1. the C++ integer equals the Python replica of the scheme, which works on
   explicit cell sets and is bit-exact;
2. the integer is at least S times the exact `Fraction` value of V(seed);
3. the slack is below 10^-6 for S >= 10^9;
4. the printed decimal is a ceiling;
5. the verdict and exit code are consistent;
6. the dumped per-level weights equal exact `Fraction` ceilings.

The cases cover H = 1, 3, 5 and 7; D = 1 to 4; the window sticking out on the
left; the seed fill; R = 0; rational and decimal theta and s; a coarse scale;
a positive control (exact V < 1, must verify); and a negative control with
s = 3, theta = 1 (exact V >= 9/4, must not verify). The runner also checks
determinism across thread counts and block sizes, exit codes 2 and 3, and a
Monte Carlo of first-passage growth against the exact recursion (5 standard
errors, fixed seed).

The runtime overflow guard of the DP is not exercised by these cases. Only the
weight guard is.

## Scope

The tool certifies V(seed) < 1 for the stated model. The separate proof audit
should cover:

* the colony argument itself: strong Markov property at first exits,
  translation of the box to each exit point, all offspring counted even when
  reached earlier by others, and no independence of siblings needed;
* domination: the accelerated growth infects every cell no later than the
  true growth restricted to the box, under the natural coupling of edge
  weights. Filling, including the fill at the seed, can only advance infection
  times, so V can only grow;
* the convention that the seed state includes the fill of the columns x <= -D;
* that each external point of a rectangle has exactly one neighbour in the
  box.
