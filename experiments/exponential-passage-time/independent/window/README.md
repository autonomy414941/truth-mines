# Capped three-column epoch certificate

`markov_cert` computes rigorous integer bounds on the long-run mean epoch
duration of a finite Markov chain: a growth front restricted to three columns
and `W` rows, with run caps on each column. It sweeps every transient state of
the chain once per iteration. This is an independent clean-room
implementation written from the model statement below.

## Model

- Window: three columns F, M, R at x, x-1, x-2. Each column is a set of
  infected rows in `0..W-1`. `W` is odd and the centre row is `c = (W-1)/2`,
  the row of the latest exit.
- Run caps: F has at most `A` runs of consecutive rows, M at most `B`, and R at
  most `C`. F and M contain `c`. R may be empty.
- Infection: a healthy cell is infected at rate equal to its number of occupied
  nearest neighbours inside the window (up and down in its column, left and
  right to adjacent window columns). An F cell has no east neighbour and an R
  cell has no west neighbour. An infection that would break its column's cap
  is suppressed.
- Exit: each occupied F row `y` exits east at rate 1. The window re-centres at
  `y`. The new F is `{c}`, the new M is the old F, and the new R is the old M.
  Each is shifted by `c - y`, rows outside the window are dropped, and the old
  R is discarded. M and R are then trimmed to `B` and `C` runs. The run holding
  `c` is kept first, if there is one. The other runs follow by decreasing
  length, and equal lengths keep the lowest start row first.
- Epoch states: `(M, R)` with F = `{c}`, over all M containing `c` with at most
  `B` runs and all R with at most `C` runs, including states unreachable from
  `({c}, {})`. No reflection identification.

## Certificate

With `S = 1,000,000`, a transient state `(F, M, R)` has value

    V = round( (S + sum over infection edges of V(successor)
                  + sum over exit rows y of h(next epoch state)) / q )

`q` is the number of edges. A healthy cell with `k` occupied neighbours gives
`k` edges, and each F row gives one exit edge. `round` is ceiling
(`--round up`, the default) or floor (`--round down`). Infections add a cell,
so the recursion is acyclic. The sweep runs over layers of total occupied cells
from the top down, and keeps only two layers in memory.

`U(M, R) = V({c}, M, R)`. Iteration 1 uses `h = 0`. Each iteration reports
`min` and `max` of `U - h` over all epoch states and then sets
`h = U - min U`.

- `--round up`: `max_residual / S` is an upper bound on the long-run mean epoch
  duration, for that iteration alone.
- `--round down`: `min_residual / S` is a lower bound.
- A claim "mean epoch duration <= c / S" is certified when an upward run gives
  `max_residual <= c`. It is refuted when a downward run gives
  `min_residual > c`.

The argument: ceiling and floor are monotone and every weight is nonnegative,
so induction over the layers gives `V_down <= S * E[time to exit] + E[h(next)]
<= V_up`. Then `E[tau + h(X')/S | X] <= (h(X) + max_residual) / S` at every
epoch state, and telescoping over n epochs with bounded `h` gives
`E[T_n] <= n * max_residual / S + h(X_0) / S`. The lower bound is symmetric.

## Build and run

    make                 # OpenMP build of markov_cert and cert_tests
    make OPENMP=0        # single-threaded build
    make test            # light test suite (W <= 7)

    ./markov_cert W A B C ITERATIONS [--round up|down] [--threads N]
                  [--mem-limit-gib G] [--progress]

`--mem-limit-gib` (default 24) stops the run before allocation if
`planned_bytes` exceeds the limit. `--progress` prints one line per layer to
stderr.

Output, one `key=value` line per item:

    params W=.. A=.. B=.. C=.. S=1000000 rounding=up iterations=.. threads=..
    columns front_masks=.. middle_masks=.. rear_masks=..
    rows transient=.. epoch=.. layers=.. largest_layer=.. planned_bytes=..
    iter=k swept_rows=.. epoch_rows=.. min_residual=.. max_residual=.. min_U=.. max_U=..
           argmin=M:..,R:.. argmax=M:..,R:.. upper_bound=x.xxxxxx seconds=..
    best upper_bound=x.xxxxxx residual=.. iter=k

Masks print with row 0 first. `upper_bound` (or `lower_bound` with
`--round down`) is the residual divided by `S`, printed exactly. `best` is the
best of these over all iterations.

Values are stored as 32-bit integers (at most 4294.967295 time units). Row
numerators are summed in 64 bits, where they cannot overflow (static check).
A stored value that would exceed 32 bits aborts the sweep with an error.

## Sizes of the target runs

These figures are counted by hand, not measured. The program prints the exact
numbers in its `rows` line.

| W  | A,B,C | transient rows | epoch rows | layer buffers (upper bound) |
|----|-------|---------------:|-----------:|-----------------------------|
| 11 | 3,3,1 |     37,486,768 |     50,116 | < 0.1 GB                    |
| 11 | 3,3,2 |    314,441,248 |    420,376 | < 0.5 GB                    |
| 13 | 3,3,1 |    389,653,488 |    189,336 | < 0.5 GB                    |
| 13 | 3,3,2 |  4,629,252,852 |  2,249,394 | < 5.2 GB                    |

The buffer bound uses the fact that a layer holds at most the largest share of
R masks with a single popcount, times all rows, times two buffers of 4 bytes.

## Tests (`cert_tests.cpp`)

- Column primitives: hand cases for run count, re-centring and trimming, and
  exhaustive agreement with an independent reference on `W = 9`.
- `W = 1`: every residual is exactly `S` in both rounding modes, so the bound
  is exactly 1. Negative control: the floor certificate refutes the claim
  0.999999.
- Hand-computed first sweep at `W = 3`, `M = R = {0,1,2}`: exact value 8/15,
  ceiling 533334, floor 533332.
- Solver against reference: the reference recurses on a 3 x W grid with
  memoisation. U agrees exactly for 3 iterations, both roundings, and
  `W <= 7` with several caps. The transient row count agrees with brute-force
  enumeration.
- Interval against the exact long-run mean at `W = 3`: `g` is an exact
  fraction, `1 /` (long-run exit rate) of the continuous-time chain on all
  legal grids. Its stationary law comes from exact integer elimination, with
  no epoch decomposition and no certificate recursion. The test checks that the
  law sums to exactly 1, has no negative weight, and satisfies every balance
  equation. Every iteration's floor bound must be at most `g` and every
  ceiling bound at least `g`, compared exactly. Negative control: the largest claim at
  most 1% below `g` is refuted and never certified. Positive control: the
  smallest claim at least 1% above `g` is certified.
- Overflow guard, input validation, epoch index round trip, and identical
  results for 1 and 4 OpenMP threads.

## Proof notes for the manuscript audit

1. The bounds concern the capped window chain only. Transferring them to an
   unrestricted growth process needs a pathwise coupling with shared edge
   clocks. Every truncation here only removes infected cells: rows outside the
   window, column x-3, suppressed infections, and trimming. So the window front
   lags the true front. The manuscript should state this coupling.
2. The drift bound controls `E[T_n] / n`. Speed statements also need a law of
   large numbers. The chain is unichain and aperiodic: from any epoch state,
   two immediate exits from the centre row reach `({c}, {c})`, which has a
   self-loop. So `T_n / n` converges almost surely to the stationary mean,
   which lies inside every certified interval. This was checked by reasoning,
   not by the program.
3. The maximum and minimum run over all epoch states, including unreachable
   ones. This keeps both bounds valid but can loosen them. `argmax` and
   `argmin` show where the extremes occur.
4. The wait before the first epoch, until the two central seeds are infected,
   adds a finite constant to `T_n`. It does not change the long-run mean, and
   the program does not compute it. A non-asymptotic statement of the form
   `E[T_n] <= n g + const` must include that wait and `h(X_0) / S`.
5. Interpretations taken where the statement was terse: nearest neighbours are
   the four lattice neighbours, a zero-rate cell contributes no edge, "lowest
   row" means the lowest start row, and the trim of the new R has a centre run
   only when the old M contained the exit row.
6. `W = 13` with caps 3,3,2 has about 4.6 billion transient rows per iteration,
   not hundreds of millions.
