# Five exact sizes of mixed binary/ternary codes

Let $N(B,t,d)$ be the largest size of a code with $B$ binary and $t$
ternary coordinates and minimum Hamming distance at least $d$. The codes
may be nonlinear. We determine five entries in Brouwer's tables for
[distance seven](https://aeb.win.tue.nl/codes/23codes.html#d7),
[distance eight](https://aeb.win.tue.nl/codes/23codes.html#d8) and
[distance nine](https://aeb.win.tue.nl/codes/23codes.html#d9).

| $(B,t,d)$ | Brouwer | Exact size | Split of every bit at optimum, when proved |
| --- | ---: | ---: | --- |
| $(3,8,7)$ | 16–18 | **16** | 8 and 8 |
| $(5,8,8)$ | 18–24 | **18** | 9 and 9 |
| $(6,7,8)$ | 14–16 | **14** | |
| $(4,10,9)$ | 18–20 | **18** | 9 and 9 |
| $(5,9,9)$ | 14–16 | **14** | |

The [earlier distance-nine argument](../mixed-code-distance-nine)
already excludes 20 at $(4,10,9)$. Here we also exclude 19. The
constructions attaining all five lower bounds are included for verification.
The improvements are to the upper bounds.

Shortening on one bit gives $N(B+1,t,d)\le 2N(B,t,d)$. Applied to the
first three results, it improves five further entries. The old bounds
130 and 44 appear in [Litjens, Table 1](https://arxiv.org/pdf/1606.06930#page=11).

| $(B,t,d)$ | Previous upper bound | Upper bound here |
| --- | ---: | ---: |
| $(4,8,7)$ | 36 | 32 |
| $(5,8,7)$ | 72 | 64 |
| $(6,8,7)$ | 130 | 128 |
| $(6,8,8)$ | 44 | 36 |
| $(7,7,8)$ | 32 | 28 |

## Reduction in Lean

[BinarySections.lean](../../TruthMines/MixedHammingCodes/BinarySections.lean)
proves the reduction. [SectionOptima.lean](../../TruthMines/MixedHammingCodes/SectionOptima.lean)
checks the explicit codes by kernel reduction and proves the optima,
balance statements and shortening bounds assuming the seven finite
`NoExtension` statements below.

Fix any bit. Delete it after separating the words according to its value.
Write $b=B-1$. Each section still has minimum distance $d$, and words
in opposite sections have distance at least $d-1$. We can retain arbitrary
subsets from either section. A column on $n$ rows with symbol counts $c_i$
contributes $n^2-\sum_i c_i^2$ to the ordered pair distance sum. By
Cauchy–Schwarz this is at most $\lfloor(q-1)n^2/q\rfloor$ for alphabet
size $q$. Thus a necessary condition on $n$ rows in one section is

$$
d\binom n2 \le b\lfloor n^2/4\rfloor + t\lfloor n^2/3\rfloor .
$$

Testing the first excluded size gives the initial cap $u$ below. For
example, at $(5,8,8)$ a section of 13 rows needs a sum of at least
624 over unordered pairs, while the columns contribute at most 616.

`NoExtension b t d n r` forbids sections of sizes $n,r$ with the two
internal distances at least $d$ and cross distances at least $d-1$.
It includes the necessary bound on the ternary contribution of the
$n$-row section proved above. If each section has size at most $u$
and the whole code has at least $u+r$ words, the opposite section has
at least $r$ words. The exclusion therefore lowers the cap to $n-1$.

| $(B,t,d)$ | Assumed total at least | Initial $u$ | Forbidden $(n,r)$ in order | Final cap |
| --- | ---: | ---: | --- | ---: |
| $(3,8,7)$ | 16 | 9 | $(9,7)$ | 8 |
| $(5,8,8)$ | 18 | 12 | $(11,6)$ then $(10,7)$ | 9 |
| $(6,7,8)$ | 15 | 9 | $(9,0)$ then $(8,7)$ | 7 |
| $(4,10,9)$ | 18 | 10 | $(10,8)$ | 9 |
| $(5,9,9)$ | 15 | 8 | $(8,7)$ | 7 |

Twice the final cap bounds the total. Equality forces both sections to
attain the cap whenever the assumed threshold is met.

## Finite certificates

[sections.py](sections.py) verifies the seven hypotheses outside Lean
using exact integer operations. Even a single ten-row ternary block with
ten columns has $3^{100}$ labelled possibilities. The checker generates
the reduced search space independently of the supplied representatives.
The files give both a cover of that space and witnesses for the exact
largest opposite sections. The case $r=0$ requires an empty space.

| $(b,t,d,n,r)$ | Binary projections | Normalized bases | Orbits | Largest opposite section |
| --- | ---: | ---: | ---: | ---: |
| [$(2,8,7,9,7)$](nine-rows-distance-seven.txt) | 13 | 1,188 | 12 | 6 |
| [$(4,8,8,11,6)$](eleven-rows-distance-eight.txt) | 598 | 240 | 6 | 5 |
| [$(4,8,8,10,7)$](ten-rows-distance-eight.txt) | 1,373 | 11,135 | 608 | 6 |
| $(5,7,8,9,0)$ | 533 | 0 | 0 | — |
| [$(5,7,8,8,7)$](eight-rows-distance-eight.txt) | 707 | 31,636 | 2,829 | 6 |
| [$(3,10,9,10,8)$](ten-rows-distance-nine.txt) | 10 | 66,240 | 637 | 7 |
| [$(4,9,9,8,7)$](eight-rows-distance-nine.txt) | 73 | 57,441 | 3,539 | 6 |

Each line contains the $n$ words of one representative, a vertical bar,
and a largest opposite section. Each `x,y` is a pair of decimal integers.
Read $x$ in binary with $b$ digits and $y$ in base three with $t$ digits,
including leading zeros.

### Exhausting the first section

1. **Binary projections.** Start with $n$ empty rows. To append a bit,
   split the multiplicity of each distinct prefix between 0 and 1 in
   every possible way. A bit of weight $w$ contributes $w(n-w)$. Charge
   its deficit from $\lfloor n^2/4\rfloor$ against the slack in the
   displayed inequality. A negative remainder cannot be recovered.
   At each width keep one multiset per orbit under coordinate permutations
   and bit flips. Each such symmetry extends to all longer prefixes by
   fixing future coordinates. At full width discard pairs whose binary
   distance plus $t$ falls short of $d$.
2. **Ternary arrays.** Fix a row order for each remaining multiset. In
   each ternary column rename symbols by order of first appearance and
   sort the columns lexicographically. These isometries act on both
   sections. The first ternary row is zero. For each new row, disallow 2
   in columns still all zero, and keep each run of equal column prefixes
   sorted by the next digit. All other digits are available.
3. **Distance constraints.** Against a previous row at binary distance
   $h$, a new row with $a$ ternary agreements has excess
   $e=t-d+h-a$ over the required distance. Every $e$ is nonnegative,
   and their sum over unordered pairs is at most the remaining slack.
   `shells` partitions ternary words by exact agreement count up to the
   largest needed count. It splits by leading digit and adds one for a
   match. `bases` intersects these sets with the permitted next rows,
   keeping a separate bit mask for each accumulated excess. Each pair
   is charged once, when its later row is added.
4. **Orbit cover.** For each certificate representative apply the
   binary isometries preserving the multiset, allowing every permutation
   of occurrences of identical binary rows. Normalize and sort the
   ternary columns again after the induced row permutation. Each image
   has the same extension problem. Check that the resulting orbits are
   disjoint and exhaust the regenerated normalized bases.

### Checking the opposite section

For each representative enumerate the full $2^b3^t$ word space by
binary label and ternary bit mask. A candidate at binary distance $h$
from a base row can have at most $t-d+1+h$ ternary agreements with it.
Intersect these constraints over all base rows. Join candidates if their
distance is at least $d$. The verifier packs two bits per trit, so that
an XOR followed by an OR with its one-bit shift and a mask counts
differing trits once each.

Check the supplied opposite section directly by ordinary Hamming
distances. To exclude a clique one vertex larger, branch on the largest
vertex and recurse on its earlier neighbours. Every nonempty clique
has such a vertex. Stop a branch when there are too few remaining
vertices. Each certified maximum is strictly less than $r$.

## Reproduction

Run from the repository root with Lean and standard-library Python.

```sh
lake build TruthMines.MixedHammingCodes.SectionOptima
python3 -E -B tools/verify_lean.py --compiled \
  TruthMines/MixedHammingCodes/BinarySections.lean \
  TruthMines/MixedHammingCodes/SectionOptima.lean
for script in experiments/mixed-code-sections/verify_*.py; do
  python3 -E -B -O "$script" || exit 1
done
python3 -E -B -O experiments/mixed-code-sections/test_sections.py
```
