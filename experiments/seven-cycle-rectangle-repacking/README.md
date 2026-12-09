# A 700-coordinate cross-decomposition packing for the Shannon capacity of the seven-cycle

An explicit independent set of size $M$ in $C_7^{\boxtimes 700}$ gives

$$
\Theta(C_7)\ \ge M^{1/700}\ >\ 3.258840783182449645800016987965.
$$

This extends the earlier 97,772-rectangle packing in this directory ($M_{\mathrm{rect}}^{1/700} > 3.258840763059353409471577589461$) and Mustafa Ahmed's 700-coordinate construction ($M_{\mathrm{Ahmed}}^{1/700} > 3.258840749111019675776102925275$) while keeping the exact same physical building blocks (`physical-grammar.json.gz`) and three-rule grammar semantics (`letter`, `product`, `mixed`). Replaying all three certificates from the seven-letter alphabet gives a gain of $+2.0123096236\times 10^{-8}$ over the December 7 rectangle packing ($+3.4071430\times 10^{-8}$ over Ahmed's certificate) in the 700th root. [Ahmed's certificate and paper](https://doi.org/10.5281/zenodo.24837393)

## Reusable core, resolved barrier & next barrier

The December 7 search noted that `mixed` block alphabets treat distinct binary-tree decompositions of the same block width as mutually confusable even when their underlying word sets are separated. Here we resolve that barrier inside the unmodified `product` grammar by associative re-parenthesization over the 5-coordinate base shape (`shape 4`):

1. **Width-55 associative unification (`U55`)**: re-parenthesizing `shape 21` from $35 + (5 + 5)$ (`[10, 5]`) to $(35 + 5) + 5$ (`[40, 5]`) places all $12$ non-empty states of `shape 17` and all $8$ non-empty states of `shape 22` into a single `product` shape of width $55$, certifying $4$ previously hidden cross-source separations.
2. **Width-80 associative unification (`U80`)**: re-parenthesizing the reachable width-20 states of `shape 7` from $(10 + 5) + 5$ (`[6, 4]`) to $10 + (5 + 5)$ (`[5, 5']`) unifies `shapes 13/23` (width $30$), `shapes 14/24` (width $45$), and all $13 + 10 = 23$ non-empty states of `shapes 15/25` (width $80$) into one `product` shape, certifying $16$ previously hidden cross-source separations.
3. **Shattered 2D fiber optimization and quarter-transposed macro LNS**: shattering multi-atom block sides into atomic 12-tuples over $(40, 80, 55)^4$, solving exact 320-bit integer maximum-weight independent set across all $\binom{12}{2} = 66$ two-coordinate fibers ($11{,}027$ strict fiber improvements), and applying $350 \times 350$ half-mirroring and $175$-quarter transposition large-neighborhood search yields $177{,}370$ pairwise-separated atomic 12-block tuples compressed into a 23-shape minimal suffix-DAG (`101,326` merged suffix-DAG rectangles).

Further gains within $C_7^{\boxtimes 700}$ now require enriching the inner 5- to 40-coordinate physical building blocks themselves or moving to higher-multiplicity strong powers. Lovász's upper bound remains $\vartheta(C_7) = 7\cos(\pi/7)/(1+\cos(\pi/7)) \approx 3.317667$. [Lovász, Corollary 5](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf#page=5)

## Construction, proof and certificate format

Identify the vertices of $C_7$ with residues modulo seven; two words are *confusable* if every coordinate difference lies in $\{0, 1, -1\} \pmod 7$ (including equality), and a *code* is a set of pairwise non-confusable words.

A *shape* is a list of states of common word length (`dim`). Each state is a row of terms whose word sets are united after verifying pairwise non-confusability. Appending either `terminal-grammar.json.gz` (the December 7 packing) or `cross-decomposition-grammar.json.gz` (the cross-decomposition packing) to `physical-grammar.json.gz` uses only the three primitive rules below:

| Shape kind | Meaning of one term | When two terms may be confusable |
| --- | --- | --- |
| Letter | One residue $a \in \{0,\dots,6\}$ | The difference is $0$ or $\pm 1$ modulo seven. |
| Product | Concatenation of states from two earlier child shapes | The left states may be confusable **and** the right states may be confusable. |
| Mixed | A state named by `(source_shape, state)` of the same width | Their source shapes differ, or the common source marks the two states as possibly confusable. |

In `cross-decomposition-grammar.json.gz`, the root is state `0` of global shape `59` (width $700$). Evaluating its exact cardinality gives the 361-digit integer $M$ below (concatenate the lines):

```text
139379818538240381535002424963242983350576303384884272971372349870934618864508630414151293
637345798599539497235102840149391287930566265575798313190365638092494542125593624567803890
684074764933533302315082620223324001765115242754969561764346098898725765744187184726237629
593253720350014723693565848371215527409431619231151118898765460495191670242062470811606081
```

With $q = 3258840783182449645800016987965$, the verifier checks the two **strict** integer inequalities $q^{700} < 10^{21000} M < (q + 1)^{700}$.

## Replay and comparison

From this directory run

```sh
python3 -E -B -O verify_rectangle_code.py
python3 -E -B -O verify_cross_decomposition_code.py
```

Both verifiers use only the Python standard library and local gzip certificates, check SHA-256 digests, verify state sizes and separation relations from the seven-letter alphabet, and run negative controls.

| Public comparison | Lower endpoint for $\Theta(C_7)$ |
| --- | ---: |
| Tandon, 500 coordinates | 3.25883262 |
| LaVerdi, 700 coordinates | 3.258840745092082977342885526311 |
| Sparks X002, 700 coordinates | 3.258840746644975107662540776574 |
| Ahmed, 700 coordinates | 3.258840749111019675776102925275 |
| Rectangle repacking (`terminal-grammar.json.gz`), 700 coordinates | 3.258840763059353409471577589461 |
| **Cross-decomposition packing (`cross-decomposition-grammar.json.gz`), 700 coordinates** | **3.258840783182449645800016987965** |

[Tandon's paper](https://arxiv.org/abs/2608.30273) · [LaVerdi's table entry and certificate link](https://github.com/teorth/optimizationproblems/pull/573) · [Ahmed's exact integer](https://github.com/mustafa-sec/shannon-capacity-c7/blob/312ee77f931dfef8236a60d63e6828c9f71e71d8/results/certificate.json)

## Data credits

`physical-grammar.json.gz` is the unchanged file from Ahmed's revision `312ee77f931dfef8236a60d63e6828c9f71e71d8` (SHA-256 `e90e7e3640c53567f1750b5e9e5a5f87df614c417751d5775358fbaccae32b7c`). `terminal-grammar.json.gz` is retained unchanged (SHA-256 `3153a67f22a9565253bcda39ae1b6f3d2251e0c91a0ff6c911bf43d470d171b4`), and `cross-decomposition-grammar.json.gz` (SHA-256 `21d7ab8fa40d8bcf5667ae13ac00f30be09cd781669b818d7d6a0b5bb61f4db4`) encodes the associative width-55/width-80 unifications and minimal 12-block suffix-DAG packing. Credit for the underlying codes and grammar belongs to their authors, including Polak–Schrijver, Itty–Rosin–Carstensen–Reichman, Gao, Buys–Polak–Zuiddam, Tandon, Inan, k4its1t, LVfa, Sparks, LaVerdi and Ahmed. The adapted selections are available under CC BY 4.0, with upstream terms retained in [source-notices.zip](source-notices.zip) · [Upstream provenance](https://github.com/mustafa-sec/shannon-capacity-c7/blob/312ee77f931dfef8236a60d63e6828c9f71e71d8/NOTICE.md).
