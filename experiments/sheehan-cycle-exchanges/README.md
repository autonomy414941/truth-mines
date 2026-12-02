# Short Hamiltonian exchanges at order 22

Sheehan's conjecture says that a simple 4-regular graph with a Hamiltonian cycle
has a second Hamiltonian cycle. Goedgebeur, Meersman, and Zamfirescu verified the
conjecture through order 21 and through order 26 for girth at least five
([Observation 3.9](https://arxiv.org/pdf/1812.05650#page=15)). The experiment
tests a SAT approach to order 22.

## Results

There is a 22-vertex 4-regular graph with a triangle and a specified
Hamiltonian cycle whose nearest alternate uses six chords. Enumeration of
Hamiltonian walks and a separate enumeration of the `2^22` chord subsets
give the same counts by the number of chords.

[Short cycles and Hamiltonian exchanges](SHORT-CYCLES.md) proves a limit
of the bounded-exchange approach. For every $m\ge9$ it gives a simple
4-regular graph on $2m$ vertices with exactly one triangle and minimum
exchange size $\lceil(m-1)/4\rceil$ from a specified Hamiltonian cycle.

| Chords | 0 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Cycles | 1 | 54 | 233 | 679 | 1110 | 850 | 380 | 336 | 531 | 433 | 245 | 128 | 21 |

The graph has the original 22-cycle and these chords. Vertices 2, 3, and 4
form a triangle.

```text
(0,3)   (0,4)   (1,8)   (1,10)  (2,4)   (2,6)   (3,6)   (5,8)
(5,10)  (7,12)  (7,14)  (9,12)  (9,16)  (11,14) (11,16) (13,17)
(13,20) (15,18) (15,20) (17,19) (18,21) (19,21)
```

The table below records a capped search on the same 22-cycle. Each
configuration runs at most 100 rounds per seed, with a 12-second solver-loop
limit. The six-chord preload was tried separately at seed 0, with a 30-second
solver-loop limit.

| Largest preloaded exchange | Dynamic exclusions | Preloaded clauses | Rounds completed by seed | Observed witness sizes |
| ---: | :--- | ---: | :--- | :--- |
| 4 | One per witness | 85,877 | 100, 100, 100, 100, 100 | 5 and 8 |
| 4 | Rotations and reflections | 85,877 | 100, 100, 100, 100, 100 | 5 and 8 |
| 5 | Rotations and reflections | 1,424,951 | 7, 10, 27, 90, 100 | 6 |
| 6 | Rotations and reflections | 19,214,250 | 0 | |

At preload four, each run with rotations and reflections added 4,378 to
4,400 clauses across 100 rounds. Both modes encountered 99 witnesses of size
five and one of size eight in every run. At preload six, the solver loop
reached its time limit before finding its first model. The checker validated
all 19,235,986 clauses in that run. The order-22 case remains open in this
experiment.

### Triangle and quadrilateral cases

Observation 3.9 reduces the remaining order-22 search to graphs containing
a triangle or quadrilateral. Enumerate all such cycles in the complete
graph and record the chords required by each one. If a required chord set
contains an alternate Hamiltonian cycle's chord set, the case is already
settled. If a quadrilateral's required set also forces a triangle, the
triangle cases cover it. The dihedral group of the specified Hamiltonian
cycle gives 40 triangle cases, all remaining, and 580 quadrilateral cases,
of which 317 remain.
`python3 -B anchor_cases.py 22` prints the required chord IDs for each case.
These cases can overlap. A formula for a single case includes a positive unit
clause for each of its required chords. Pass the intended IDs with `--require`
and the cycle length with `--anchor`. The checker verifies that this pair
appears in the case list, then checks the required units in the formula.

All 187 quadrilateral cases whose required cycle consists of four chords
have checked UNSAT certificates. In 183 cases the preload used exchanges
of up to five chords. The other four used `--compatible-six`, which adds
six-chord exchanges compatible with the required chords. A vertex incident
to two required chords already has its full chord degree, so an exchange
using another chord at that vertex cannot occur in the case.
The [certificate table](certificates/quadrilaterals.csv) records their chord
IDs, preload bounds, clause and witness counts, and the SHA-256 hashes of the
formulas and original checked DRAT proofs. The saved alternate cycles
reproduce each formula. Replay generates the DRAT files from scratch. A fresh
proof need not have the same hash as the original.

It follows that a simple 4-regular graph on 22 vertices with a Hamiltonian
cycle `C` has a second Hamiltonian cycle if it contains a quadrilateral `Q`
with all four edges outside `C` and `C ∪ Q` is triangle-free. In the covering
list, 40 triangle cases and 130 quadrilateral cases with fewer than four
chords remain.

A [matching outside a consecutive interval](CHORD-FACTORS.md) also gives a
second Hamiltonian cycle. Together with the four-chord certificates, this
limits the complementary cycle lengths of any triangle-free order-22
counterexample to eight partitions.

With exchanges of up to five chords preloaded and 35 seconds in the solver
loop, the triangle cases `209`, `208 209` and `204 206 209` and the
quadrilateral cases `208` and `203 208` all reached the time limit. With six
chords preloaded and 60 seconds, `204 206 209` reached the limit before the
first model. Order 22 remains open.

## Encoding

Label the vertices so that the given Hamiltonian cycle is
`0, 1, ..., n - 1, 0`. There is one Boolean variable for each edge outside the
cycle, called a chord. Requiring two selected chords at each vertex gives all
simple 4-regular graphs that contain the cycle.

An alternate Hamiltonian cycle with chord set `S` gives a clause forbidding
all chords of `S` from appearing together. An exchange of size `k` selects
`k` chords and discards `k` of the original cycle edges. Cutting those edges
leaves `k` paths, including singleton vertices. The preload tries all cut sets,
then all cyclic arrangements and orientations of the paths. It retains
inclusion-minimal chord sets and preloads their clauses.

After each satisfying assignment, the search looks for a second Hamiltonian
cycle. It tries exchanges of size at most `PRELOAD + 1` first. In `single`
mode it adds the corresponding clause. In `orbit` mode it adds the distinct
clauses obtained by rotations and reflections of the original cycle. Every
clause from either mode has an alternate Hamiltonian cycle as a witness. An
unsatisfiability proof for the checked clause set rules out a counterexample
with the specified chords. To settle order 22 by this split, all 357 cases
need to be ruled out.

The Python checker validates the degree clauses and the logged cycles and
their images. For each preloaded clause it uses the chord degrees to solve
`r[v-1] + r[v] = d[v]` around the cycle, where `r[v]` is 1 if edge
`(v,v+1)` is removed. It then checks that the remaining cycle edges and the
chords form a connected 2-regular graph. This checks the soundness of the
preload without using path arrangements. For small orders, the checker also
enumerates every Hamiltonian cycle directly and compares the full list of
minimal exclusions.

## Reproduce

Build CaDiCaL 3.1.0 and set `cadical_dir` to its source directory. The search
requires a C++20 compiler. The checker uses Python 3.10 or later.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic \
    -I "$cadical_dir/src" exchange_search.cpp \
    "$cadical_dir/build/libcadical.a" -o exchange_search
mkdir -p runs
./exchange_search 8 0 100 4 0 orbit runs/small | tee runs/small.log
python3 -B verify_exchanges.py runs/small 8 0 orbit --brute
./exchange_search 10 6 0 4 0 single runs/preload
python3 -B verify_exchanges.py runs/preload 10 6 single --brute
```

The order-eight run finds an unsatisfiable formula. Check that formula with
CaDiCaL and a separate DRAT checker. CaDiCaL returns exit status 20 for UNSAT.

```sh
"$cadical_dir/build/cadical" --quiet --no-binary runs/small.cnf runs/small.drat
drat-trim runs/small.cnf runs/small.drat
```

To replay the certificate for the first triangle case at order eight, use
chord `20` from `python3 -B anchor_cases.py 8`:

```sh
./exchange_search 8 0 100 4 0 orbit runs/small-triangle 20
python3 -B verify_exchanges.py runs/small-triangle 8 0 orbit --brute --anchor 3 --require 20
"$cadical_dir/build/cadical" --quiet --no-binary runs/small-triangle.cnf runs/small-triangle.drat
drat-trim runs/small-triangle.cnf runs/small-triangle.drat
```

For example, the first order-22 triangle case requires chord `209`. To try
that case with all exchanges of up to five chords preloaded, run:

```sh
./exchange_search 22 5 1000000 35 0 orbit runs/triangle-consecutive 209
python3 -B verify_exchanges.py runs/triangle-consecutive 22 5 orbit --anchor 3 --require 209
```

Rebuild the certified quadrilateral formula from its saved witnesses. The
zero-round run writes only the degree, required-chord and preload clauses.
The example checks 1,452,499 clauses, including the exclusions from 133
saved witnesses. The resulting CNF has SHA-256
`6ed3c8bf9ec1c53909130e566904de75394c72e0237f430eb81f0cbca9581a74`.

```sh
./exchange_search 22 5 0 1 0 orbit runs/quad-preload 183 185 203 208
cp certificates/quadrilateral-183-185-203-208.witnesses runs/quad.witnesses
python3 -B append_witnesses.py runs/quad-preload.cnf runs/quad.witnesses 22 orbit > runs/quad.cnf
python3 -B verify_exchanges.py runs/quad 22 5 orbit --anchor 4 --require 183 185 203 208
"$cadical_dir/build/cadical" --quiet --no-binary runs/quad.cnf runs/quad.drat
drat-trim runs/quad.cnf runs/quad.drat
```

The replay script checks the table against the enumerated anchors. It rebuilds
each selected formula, compares its SHA-256 to the table, checks the clauses,
and generates and verifies a fresh DRAT proof. The full replay requires one
certificate for every four-chord case. To replay a single certificate, provide
its four chord IDs. Replay uses a temporary directory for each formula and
proof. Set `TMPDIR` to a filesystem with room for those files when the system
temporary directory is memory-backed.

```sh
python3 -B replay_quadrilaterals.py ./exchange_search --cadical "$cadical_dir/build/cadical"
python3 -B replay_quadrilaterals.py ./exchange_search --cadical "$cadical_dir/build/cadical" \
    --require 33 35 203 208
```

For the order-22 compare-and-profile runs, use the following commands.
`SECONDS` limits the solver loop. Preloading and writing the resulting DIMACS
file take additional time. A round is one candidate and one cycle witness.

```sh
for seed in 0 1 2 3 4; do
    for recipe in 4:single 4:orbit 5:orbit; do
        bound=${recipe%:*}
        mode=${recipe#*:}
        run="runs/$bound-$mode-$seed"
        /usr/bin/time -f 'wall=%e cpu=%U rss=%M' -o "$run.time" \
            ./exchange_search 22 "$bound" 100 12 "$seed" "$mode" "$run" > "$run.log"
    done
done
./exchange_search 22 5 1 45 0 orbit runs/profile-five > runs/profile-five.log
python3 -B verify_exchanges.py runs/profile-five 22 5 orbit --profile
./exchange_search 22 6 12 30 0 orbit runs/preload-six > runs/preload-six.log
python3 -B verify_exchanges.py runs/preload-six 22 6 orbit
```

## Prior work

The overlapping search of [Blair, math-proofs #149](https://github.com/derekblair/math-proofs/pull/149)
studies when short exchanges can suffice and gives specialized constructions
and certificates. [Blair, math-proofs #120](https://github.com/derekblair/math-proofs/pull/120)
computes exact exchange profiles for shift graphs. The
[prior-work search](prior-work.md) records the external searches for this
experiment.
