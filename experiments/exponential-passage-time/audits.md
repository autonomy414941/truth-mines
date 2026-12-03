# Verification of the two bounds

Claude Opus 5.5 received two model specifications in separate clean rooms. Each described the underlying process, the certificate inequality, the rounding direction and the run parameters. Neither included the primary implementation. The resulting independent source and tests are in `independent/window` and `independent/colony`. The two full certificates were replayed using both implementations.

## Upper endpoint

Both implementations enumerate 2,058 front masks, 2,058 middle masks and 1,093 rear masks. The primary program loops over decreasing rear population and decreasing middle and front masks. The independent implementation sweeps by total occupied population and keeps two adjacent layers. The orderings give the following minima and maxima in integer units of one millionth. Each line covers all 4,629,252,852 transient triples and all 2,249,394 singleton-front epoch states.

| Sweep | Minimum residual | Maximum residual |
| ---: | ---: | ---: |
| 1 | 298921 | 558541 |
| 2 | 398037 | 492083 |
| 3 | 429588 | 470024 |
| 4 | 441579 | 460560 |
| 5 | 446954 | 456130 |
| 6 | 449514 | 453998 |
| 7 | 450760 | 452962 |
| 8 | 451372 | 452456 |
| 9 | 451672 | 452208 |
| 10 | 451821 | 452086 |

A negative control can be read from the last line. At every state the ceiling recurrence differs from the exact transfer for that same potential by at most 3w+1=40 integer units. The minimum exact residual therefore exceeds or equals 451781. Telescoping the reverse inequality shows the mean time per advance of this **restricted process** has lower limit at least 0.451781. A proposed restricted upper mean of 0.45 is untenable. Only upper bounds on the restricted mean transfer to the full lattice.

## Lower endpoint

The primary verifier stores all values at scale 10000000. The independent verifier derives exact boundary ceilings, changes the unit by tip column, and stores a smaller slice of successors. The primary bound on the seed mass is 9891384/10000000 and the independent bound is 9891396/10000000. Each is strictly below one. Both account for both outward edges of every corner and all internal-edge multiplicities.

The independent lower tests compare against a Python `Fraction` recursion on explicit occupied sets. All 225 deterministic checks passed, including exit codes, a singleton box with exact mass 9/4, a failing large tilt, terminal states and a comparison of every dumped boundary weight to its exact ceiling. There is also a negative full-size certificate check with L=1, R=12, H=7, D=4, θ=11/4, s=253/100 and scale 10000000. The independent upper estimate 10332824/10000000 fails the strict test. This last observation rejects that certificate; it alone does not bound the exact mass from below.

The original two-by-two first-passage computation and the explicit three-by-three discounted exit controls, including an exact mass greater than one, are reproduced by `small_boxes.py`.

## Independent controls and manuscript review

The window test suite passed all 661 checks. The initial small-window stationary reference used repeated squaring in floating point and failed some of its comparisons. The replacement solves the continuous-time stationary equations by fraction-free integer elimination, checks normalization and every balance equation, and compares floor and ceiling certificates against the exact mean. It refutes a target 1% below the exact mean and certifies a target 1% above it for each tested width-three chain. The production certificate uses integer arithmetic throughout.

A separate Claude Opus 5.5 manuscript session requested explicit birth-time clock conventions, an argument connecting the graphical process with static weights, and the exact production parameters in the proof. Its final verdict on the revised manuscript was **ACCEPT**. A second reader checked the primary code, the couplings, the state counts and overflow bounds, and requested comparison of all ten residual pairs and an exact small-window control. The table and stationary tests above give those checks. The second reader also returned **ACCEPT** on the revised manuscript and the replay reports. The numerical replays were executed separately from the manuscript reviews. The repository tests for tools, mining and the frontier map passed, as did the prior-work record validator.

The original registry run preceded the production computations. OpenAlex returned a rate-limit response on one query. An authenticated repeat returned results from all eight venues. The two saved reports are unedited. [Initial run](initial-search.md) · [Completed run](prior-work.md)
