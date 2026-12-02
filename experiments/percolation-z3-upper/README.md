# Finite-block upper bounds for cubic-lattice site percolation

Let \(\theta(p)\) denote the probability that the origin of the nearest-neighbour
simple cubic lattice belongs to an infinite cluster under independent site
percolation with parameter \(p\). Starting from [Ashton's upper bound of
0.4427][ashton], the \(3\times3\times3\) block computation below proves
\(p_c^{\rm site}<0.43650\). It uses Ashton's growth coupling with a
four-face requirement, stricter entry tests at corners and along edges,
and a five-site minimum in the final comparisons. The finite comparison
uses integer arithmetic. A larger-block pilot at
\(p=0.4200\) also has positive margins in a sampled model.

## Finite comparison

Tile the lattice by translates of a rectangular box. In each block, choose the
largest open component with at least the specified number of sites and distinct
faces, using internal nearest-neighbour edges. Break ties by total face contacts,
counting a site separately for each face containing it, and then by the least
site in lexicographic order. Choose the empty set if no component qualifies.
A block can reach an unassigned neighbour if the chosen components have a
pair of neighbouring sites across their facing sides. An optional restriction
applies when the parent's entire exit trace is a singleton at a corner.
In that case the receiving component must also reach a specified number of
the three faces opposite that corner. An additional option applies to
footprints on a cube edge for which there are exactly two faces opposite
every site in the footprint. The receiving component must then reach at
least one of those two faces. These restrictions depend on the entry
footprint and the receiving configuration.

Here is the [growth-process argument][coupling] used by the verifier. Condition
on the root block being all open. Starting there, select a reached block that
has unassigned coarse neighbours. Test every one of those neighbours once and
mark it reached if it connects to the selected block. All sites of any reached
component are in the origin's open cluster.

Instead of revealing the configuration of a newly reached block, retain its
entry face and the footprint \(U\) of its parent's component across that face.
Reveal the new block's configuration when it is selected for expansion. Before
that reveal, its conditional law is its original product law conditioned on
accepting \(U\), including the extra restriction when enabled. The only
previous test involving that block was its successful entry. Each
unassigned neighbour still has its original product law. Given the selected
block's configuration, the success bits for those neighbours are independent.
For an exit trace \(T\), the corresponding success probability is the
probability that an independent block accepts \(T\).
The exit bits are averaged over the selected block's conditional law.

At the root, require each of the six success probabilities to be at least
\(q\). For every nonempty \(U\) on each entry face, require the five-exit
law to give every increasing event probability at least that of five independent
Bernoulli \(q\) bits. Domination carries over to any subset of the exits.
By Strassen's theorem, at each expansion the tested bits can be coupled above
fresh independent Bernoulli \(q\) bits given the exploration so far. The
coupling can sample the comparison bits using only the history and newly tested
success bits, so it provides no further information about unrevealed
configurations. The comparison bits form an independent site process on the
coarse lattice. One way to see this is to fill unassigned vertices with
independent spare coins. Replacing a batch at each step preserves the product
law and yields the comparison field in the limit.

If the exploration stops, every neighbour of a reached block has been tested.
The comparison cluster of the origin then lies inside the reached set. If the
exploration continues forever, the original open cluster meets infinitely many
blocks. Thus the checks give
\[
\theta(p) \ge p^{|B|}\theta(q).
\]

## Integer verifier

The verifier enumerates every open-site configuration. It sums the
probabilities rounded down to integer units of \(2^{-60}\), grouped by the
chosen component. The missing total mass \(E\) is an upper bound on the
missing mass in any event. Subset sums over face traces give a lower bound on
the probability of hitting any footprint. Round each hit rate further down
to an integer multiple of \(2^{-30}\).

For each selected component, start with integer mass \(2^{30}\). At each of
the five exits, split every current mass \(W\) into success mass
\(\lfloor Wr\rfloor\) and failure mass \(W-\lfloor Wr\rfloor\),
using the rounded rate \(r\). At each step this law has conditional success
probability at most the true rate for the given component. Coupling the splits
using uniform random variables therefore gives a lower law on increasing
events. The outcome weights sum exactly to \(2^{30}\).

For a known footprint, sum these weights against the lower masses of the
configurations that accept it. Divide by the upper bound on the entry
probability, namely its lower mass plus \(E\). Round each quotient down to
units of \(2^{-52}\) and compare the sums on increasing events against
the product-law outcome weights rounded up in the same units. Individual
outcomes need only be probabilities under the auxiliary split law. The
domination statement concerns sums over increasing events. The \(2^{60}\) and
\(2^{30}\) scales give a product sum at most \(2^{90}\), so the 22-bit shift
for division fits in unsigned 128-bit arithmetic.

`verify.py` provides the configuration weights and comparison weights using
Python fractions. Use it to supply the parameters of an exact check. The C++
program's raw input in exact mode is the table of pre-rounded weights.

## Reproduction

Run from this directory with Python 3 and a C++20 compiler supporting
`unsigned __int128`. The exact enumeration needs just over 1 GiB of memory.

```sh
g++ -O3 -std=c++20 -Wall -Wextra -Werror block_coupling.cpp -o block_coupling
python3 -B verify.py ./block_coupling 0.44270 0.44280
python3 -B verify.py ./block_coupling 0.44265 0.44271
python3 -B verify.py ./block_coupling 0.44250 0.44265 --minimum-faces 4
python3 -B verify.py ./block_coupling 0.44150 0.44251 --minimum-faces 4 --corner-far-faces 2
python3 -B verify.py ./block_coupling 0.44050 0.44151 --minimum-faces 4 --corner-far-faces 2
python3 -B verify.py ./block_coupling 0.44000 0.44051 --minimum-faces 4 --corner-far-faces 2
python3 -B verify.py ./block_coupling 0.43850 0.44001 --minimum-sites 5 --minimum-faces 4 --corner-far-faces 2 --edge-footprints
python3 -B verify.py ./block_coupling 0.43750 0.43851 --minimum-sites 5 --minimum-faces 4 --corner-far-faces 2 --edge-footprints
python3 -B verify.py ./block_coupling 0.43650 0.43751 --minimum-sites 5 --minimum-faces 4 --corner-far-faces 2 --edge-footprints
```

The first comparison reproduces Ashton's final link. The second starts from
\(\theta(0.44271)>0\) by Ashton's result. The third requires four touched
faces and starts from the result of the second. For the fourth, monotonicity
gives \(\theta(0.44251)>0\) from the third. The fourth link and those after it require two far faces when entering
through a singleton corner. The final three links also restrict footprints on
edges and permit five-site components. In each link, the comparison parameter
is at least the source parameter certified in the preceding link.

Each run compares all 3,066 entrance laws against all 7,579 nontrivial
increasing events on the five exits. The root rates at every link exceed
\(q\). The final link has a certified minimum margin greater than 0.0002089. Every probability
in the finite comparison is continuous in \(p\), including the
conditional probabilities because each entry probability is positive.
Therefore the final comparison also holds at some \(p<0.43650\), proving
the strict upper bound.

The first negative control fails at a corner entrance when the corner
restriction is disabled. The second uses the final block rules at lower
parameters and also fails the comparison. Both exit with status 1.

```sh
python3 -B verify.py ./block_coupling 0.44050 0.44151 --minimum-faces 4
python3 -B verify.py ./block_coupling 0.43600 0.43651 --minimum-sites 5 --minimum-faces 4 --corner-far-faces 2 --edge-footprints
```

## Larger blocks

In a \(4\times4\times4\) block, require at least 12 sites and four
faces. With source parameter \(p=0.4200\) and comparison parameter
\(q=0.4428\), a 4,000,000-state empirical distribution gives a smallest
margin of about 0.00466 over the same increasing events and all 393,210
entrance laws. That calculation checks domination for the empirical block
law. A deterministic enclosure for the true law remains open, and direct
enumeration would have \(2^{64}\) configurations.

```sh
./block_coupling 4 4 4 .4200 .4428 4000000 12 fixed 1 1 4 all -1
```

## Prior work

For site percolation, [Ashton's exact calculation][ashton] gives 0.4427 and
his [numerical fixed-point grid][grid] already probes slightly lower values
for this same rule. For bond percolation, [Gomes–Pereira–Sanchis][gps] obtain
\(2\sin(\pi/18)\) by projection to a triangular lattice. All comparisons
in this experiment concern site percolation.

[ashton]: https://doi.org/10.5281/zenodo.23489793
[coupling]: https://github.com/Kaust-a-laut/kaust-a-laut.github.io/blob/0eb70ec1e74190a086232a571b9dba8ca815f06e/results/z3-site-upper-bound-0.4427/object/PROOF.md
[grid]: https://kaust-a-laut.github.io/results/z3-site-upper-bound-0.4427/how-we-built-it/outputs/fgrid_s6.txt
[gps]: https://arxiv.org/abs/2106.10388v2
