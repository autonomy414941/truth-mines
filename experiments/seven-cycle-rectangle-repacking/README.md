# A 700-coordinate rectangle packing for the Shannon capacity of the seven-cycle

An explicit independent set of size $M$ in $C_7^{\boxtimes 700}$ gives

$$
\Theta(C_7)\ \ge M^{1/700}\ >\ 3.258840763059353409471577589461.
$$

The strongest public certificate we found by 7 December 2026 is Mustafa Ahmed's 700-coordinate construction. Replaying both codes gives a gain of approximately $1.39483337\times 10^{-8}$ in the 700th root. The change is in how the smaller codes are packed into rectangles. The two codes share the same physical building blocks. [Ahmed's certificate and paper](https://doi.org/10.5281/zenodo.24837393)

## Reusable core & next barrier

The new packing has 97,772 rectangles over four consecutive copies of the block lengths $(40,80,55)$. Its 3,639-byte compressed certificate specifies the choices on each block and the combinations allowed across blocks. The verifier derives every separation it uses from the seven-letter alphabet. One can therefore substitute another packing and compare its cardinality by replaying the same computation. One limitation of the search is that it treats distinct decompositions of a block as potentially confusable even when their *words* might certify separation. Resolving selected comparisons across decompositions could allow further exchanges. The exact capacity remains open. Lovász's upper bound is $7\cos(\pi/7)/(1+\cos(\pi/7))$. [Lovász, Corollary 5](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf#page=5)

## Construction

Identify the vertices of $C_7$ with the residues modulo seven. Two words are *confusable* if every coordinate difference lies in $\{0,1,-1\}$ modulo seven. This relation includes equality. A code is a set in which distinct words are never confusable.

A rectangle is a Cartesian product of codes on disjoint consecutive blocks. To improve a rectangle, fix all its sides except the side on block $j$. Find the other rectangles for which the fixed sides do not certify separation. Their $j$-sides exclude some block states. Among the remaining states, search for a pairwise separated collection with maximum total cardinality, and use its union as the new side. The weight of such an exchange is the change in side cardinality times the product of the fixed side cardinalities. Simultaneous exchanges must also separate from one another.

We started with Ahmed's grammar. Its terminal layout uses a 175-coordinate block alongside three triples of widths $(40,80,55)$. We allowed sides to vary by rectangle, merged rectangles with identical complementary sides, and opened the 175-coordinate block into a fourth triple. Repeating the exchanges on all twelve blocks produced the certificate below. Its final block alphabets have respectively 23, 34 and 25 sides. For example, its 55-coordinate side with zero-based label 15 takes the union of states 8 and 12 from source shape 17. These separated states contain 3624238224816722901993386987 and 7755469448017859660441600698 words. Their union was absent from the original 55-coordinate alphabet in shape 30. The search proposes a packing. The proof uses just its final contents. [Ahmed's physical grammar](https://github.com/mustafa-sec/shannon-capacity-c7/blob/312ee77f931dfef8236a60d63e6828c9f71e71d8/data/physical-grammar.json.gz)

## Proof and certificate format

A *shape* is a list of states with the same word length. A state is a row of terms whose word sets are to be united. Shape and state indices start at zero. Load the shapes from `physical-grammar.json.gz` and append the shapes from `terminal-grammar.json.gz` in file order. Only earlier shapes can be referenced. The three kinds of terms are as follows.

| Shape kind | Meaning of one term | When two terms may be confusable |
| --- | --- | --- |
| Letter | One residue $a$ | The difference is $0$ or $\pm1$ modulo seven. |
| Product | A pair of states drawn from the two named children, concatenated in order | The left states may be confusable **and** the right states may be confusable. |
| Mixed | A state named by its source shape and row, on the same coordinates | Their source shapes differ, or the common source marks the two states as possibly confusable. |

For each shape the verifier computes a relation on its states and their cardinalities. Inductively, a false entry in the relation guarantees that every word from one state is separated from every word from the other. At the letter level this follows from the cycle. For products, separation on either child supplies a distinguishing coordinate in the concatenation. For mixed terms, a false entry always comes from two states in the same, previously checked shape.

Within each row the verifier checks that every two distinct term occurrences have a false entry. Each term is itself a code by induction. Thus the row is a code, and its size is the sum of the term sizes because equality is confusable. A product term has size equal to the product of its two child sizes since the split lengths are fixed. Between rows the verifier marks a possible collision if *any* pair of terms is marked. If it marks none, every cross-row word pair is separated. This proves the induction, including when a state is empty. Bit masks implement these finite set operations.

The three new mixed shapes encode block sides. A suffix of the twelve-block packing is stored once when several prefixes allow the same suffix choices. Each subsequent product prepends a side to a shorter suffix. The final root is state zero of shape 51, of total width 700. Evaluating its state size gives the integer $M$ below (concatenate the lines).

```text
139379216077627913771535457035191690987983438937327761402945321782938391977165710213513450
568854101421187047559245898480616400529317321363409527692932054936857013198184778149871298
380557206779144323917311368789992763844175683634902185383351580937052124079190909904249868
778317574876807779422282747333257873355985719396751280275868876870359269973031127777188929
```

Concatenating $k$ copies gives at least $M^k$ words in $700k$ coordinates. This proves the capacity inequality. With $q=3258840763059353409471577589461$, the verifier checks the two **strict** integer inequalities $q^{700}<10^{21000}M<(q+1)^{700}$. It also reconstructs Ahmed's root and checks the corresponding enclosure there.

## Replay and comparison

From this directory run

```sh
python3 -E -B -O verify_rectangle_code.py
```

The verifier uses the Python standard library and the two local gzip files. It recomputes the sizes and collision relations, counts the rectangles by giving each block side weight one, and prints the two full cardinalities. It cross-checks the complete two-coordinate collision table against direct enumeration. Negative controls include a wraparound collision, a repeated letter, a colliding concatenation, a mixed-source collision, a width mismatch, an invalid index and an inflated decimal endpoint.

| Public comparison | Lower endpoint for $\Theta(C_7)$ |
| --- | ---: |
| Tandon, 500 coordinates | 3.25883262 |
| LaVerdi, 700 coordinates | 3.258840745092082977342885526311 |
| Ahmed, 700 coordinates | 3.258840749111019675776102925275 |
| This packing, 700 coordinates | **3.258840763059353409471577589461** |

The comparison uses the public certificates available at the time of the search. Ahmed's deposited integer exceeds the December 6 entry in the optimization-problems table. Both uncached venue searches are included in this directory. [Tandon's paper](https://arxiv.org/abs/2608.30273) · [LaVerdi's table entry and certificate link](https://github.com/teorth/optimizationproblems/pull/573) · [Ahmed's exact integer](https://github.com/mustafa-sec/shannon-capacity-c7/blob/312ee77f931dfef8236a60d63e6828c9f71e71d8/results/certificate.json)

## Data credits

`physical-grammar.json.gz` is the unchanged file from Ahmed's revision `312ee77f931dfef8236a60d63e6828c9f71e71d8`. Its SHA-256 is `e90e7e3640c53567f1750b5e9e5a5f87df614c417751d5775358fbaccae32b7c`. The new terminal file changes the block alphabets and the outer packing. Its SHA-256 is `3153a67f22a9565253bcda39ae1b6f3d2251e0c91a0ff6c911bf43d470d171b4`. Credit for the underlying codes and grammar belongs to their authors, including Polak–Schrijver, Itty–Rosin–Carstensen–Reichman, Gao, Buys–Polak–Zuiddam, Tandon, Inan, k4its1t, LVfa and Ahmed. The adapted selections are available under CC BY 4.0, with the upstream terms retained for the corresponding materials. The archive preserves Ahmed's license, attribution and change notice, and the upstream license and attribution texts. [Original notices and licenses](source-notices.zip) · [Upstream provenance](https://github.com/mustafa-sec/shannon-capacity-c7/blob/312ee77f931dfef8236a60d63e6828c9f71e71d8/NOTICE.md)
