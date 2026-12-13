# A 700-coordinate cross-decomposition packing for the Shannon capacity of the seven-cycle

An explicit independent set of size $M$ in $C_7^{\boxtimes 700}$ gives

$$
\Theta(C_7)\ \ge M^{1/700}\ >\ 3.258840783182449645800016987965.
$$

This extends the earlier 97,772-rectangle packing in this directory ($M_{\mathrm{rect}}^{1/700} > 3.258840763059353409471577589461$) and Mustafa Ahmed's 700-coordinate construction ($M_{\mathrm{Ahmed}}^{1/700} > 3.258840749111019675776102925275$) while keeping the exact same physical building blocks (`physical-grammar.json.gz`) and three-rule grammar semantics (`letter`, `product`, `mixed`). Replaying all three certificates from the seven-letter alphabet gives a gain of $+2.0123096236\times 10^{-8}$ over the December 7 rectangle packing ($+3.4071430\times 10^{-8}$ over Ahmed's certificate) in the 700th root. [Ahmed's certificate and paper](https://doi.org/10.5281/zenodo.24837393)

## Reusable core, resolved barrier & next barrier

The December 7 search noted that `mixed` block alphabets treat distinct binary-tree decompositions of the same block width as mutually confusable even when their underlying word sets are separated. Here we resolve that barrier inside the unmodified `product` grammar by associative re-parenthesization over the 5-coordinate base shape (`shape 4`):

1. **Width-55 associative unification (`U55`)**: re-parenthesizing `shape 21` from $35 + (5 + 5)$ (`children = [10, 5]`) to $(35 + 5) + 5$ (`shape 38` with `children = [37, 4]`, where `shape 37` forms $35 + 5$ via `[10, 4]`) places all $12$ non-empty states of `shape 17` and all $8$ non-empty states of `shape 22` into a single `product` shape of width $55$ (`shape 39`, `children = [38, 5]`), certifying $4$ previously hidden cross-source separations.
2. **Width-80 associative unification (`U80`)**: re-parenthesizing the reachable width-20 states of `shape 7` from $(10 + 5) + 5$ (`children = [6, 4]`) to $10 + (5 + 5)$ (`shape 41` with `children = [5, 40]`, where `shape 40` forms $5 + 5$ via `[4, 4]`) unifies `shapes 13/23` (`shape 42`, width $30$), `shapes 14/24` (`shape 43`, width $45$), and all $13 + 10 = 23$ non-empty states of `shapes 15/25` into one `product` shape of width $80$ (`shape 44`, `children = [43, 10]`), certifying $16$ previously hidden cross-source separations.
3. **Shattered 2D fiber optimization and quarter-transposed macro LNS**: shattering multi-atom block sides into atomic 12-tuples over $(40, 80, 55)^4$, solving exact 320-bit integer maximum-weight independent set across all $\binom{12}{2} = 66$ two-coordinate fibers ($11{,}027$ strict fiber improvements), and applying $350 \times 350$ half-mirroring and $175$-quarter transposition large-neighborhood search yields $177{,}370$ pairwise-separated atomic 12-block tuples compressed into a 23-shape minimal suffix-DAG (`101,326` merged suffix-DAG rectangles).

Within our two-coordinate fiber MWIS and $175$-quarter transposition LNS sweeps over $(40, 80, 55)^4$, no further $700$-coordinate gains were found from `physical-grammar.json.gz`; pushing the lower bound higher likely requires richer multi-coordinate optimization, enlarged $5$- to $40$-coordinate physical building blocks, or higher-multiplicity strong powers. Lovász's upper bound remains $\vartheta(C_7) = 7\cos(\pi/7)/(1+\cos(\pi/7)) \approx 3.317667$. [Lovász, Corollary 5](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf#page=5) · [Ahmed's physical grammar](https://github.com/mustafa-sec/shannon-capacity-c7/blob/312ee77f931dfef8236a60d63e6828c9f71e71d8/data/physical-grammar.json.gz)

## Construction, proof and certificate format

Identify the vertices of $C_7$ with residues modulo seven. Two words in $\mathbb{Z}_7^d$ are *confusable* if every coordinate difference lies in $\{0, 1, -1\} \pmod 7$; this reflexive, symmetric relation includes equality. A *code* is a subset of $\mathbb{Z}_7^d$ in which no two distinct words are confusable (an independent set in $C_7^{\boxtimes d}$).

A *shape* is a list of states of common word length (`dim`). Each state is a row of terms whose word sets are united. Shape and state indices start at zero, and only strictly earlier shapes can be referenced. Appending either `terminal-grammar.json.gz` (the December 7 packing) or `cross-decomposition-grammar.json.gz` (the cross-decomposition packing) to `physical-grammar.json.gz` uses only the three primitive rules below:

| Shape kind | Meaning of one term | When two terms may be confusable |
| --- | --- | --- |
| Letter | One residue $a \in \{0,\dots,6\}$ | The difference is $0$ or $\pm 1$ modulo seven. |
| Product | Concatenation of states from two earlier child shapes | The left states may be confusable **and** the right states may be confusable. |
| Mixed | A state named by `(source_shape, state)` of the same width | Their source shapes differ, or the common source marks the two states as possibly confusable. |

For each shape, the verifier computes a Boolean relation on its states and an exact integer size for each state. By induction on the causal shape order, every state denotes a valid code of the declared width, its computed integer equals the exact cardinality of its word set, and a false (`0`) entry in the relation between two states guarantees that every word in the first state is separated (non-confusable) from every word in the second:

1. **Term-level separation and sizes**: At a `letter` shape (`dim = 1`), singleton residues have cardinality $1$ and a false entry holds precisely when their residue difference mod $7$ lies outside $\{0, 1, 6\}$, i.e., circular distance $\ge 2$ on $C_7$. At a `product` shape with earlier children of fixed widths $d_L, d_R$, word concatenation $(u, v) \mapsto uv \in \mathbb{Z}_7^{d_L + d_R}$ is injective on $L_a \times R_b$, so the product term is a code of exact cardinality $|L_a| \cdot |R_b|$; if either child pair $(a, a')$ or $(b, b')$ has a false entry, that child supplies a coordinate of circular distance $\ge 2$, separating every word in $L_a R_b$ from every word in $L_{a'} R_{b'}$. (Because word concatenation on $\mathbb{Z}_7^*$ is associative, re-parenthesizing $(U V) W = U (V W)$ in `U55` and `U80` denotes the identical word sets while placing states from distinct decompositions into one `product` shape.) At a `mixed` shape, each term references an already verified state of the same width, and a false entry occurs only between two states from the *same* earlier shape whose relation entry is already false.
2. **Row unions and inter-row propagation**: Within each row, the verifier checks that every two distinct term occurrences have a false entry (`0` bit) in the term relation. Because each term is a code by induction and every cross-term word pair is non-confusable—and because equality is confusable on non-empty sets—the term word sets in a row are pairwise disjoint and their union is a code whose exact cardinality is the sum of the term sizes (including when one or more states are empty). Between two rows, the verifier marks a possible collision whenever *any* pair of constituent terms is marked; consequently, a false entry between two rows certifies that every cross-row word pair is separated, completing the induction. Bitmasks implement these finite set operations exactly.

In `cross-decomposition-grammar.json.gz`, the root is state `0` of global shape `59` (width $700$). By the induction above, it denotes an independent set $S \subseteq V(C_7^{\boxtimes 700})$ whose exact cardinality is the 360-digit integer $M$ below (concatenate the lines):

```text
139379818538240381535002424963242983350576303384884272971372349870934618864508630414151293
637345798599539497235102840149391287930566265575798313190365638092494542125593624567803890
684074764933533302315082620223324001765115242754969561764346098898725765744187184726237629
593253720350014723693565848371215527409431619231151118898765460495191670242062470811606081
```

For every integer $k \ge 1$, the $k$-fold Cartesian concatenation $S^k \subseteq \mathbb{Z}_7^{700k}$ contains $M^k$ words and is an independent set in $C_7^{\boxtimes 700k}$, because any two distinct $k$-tuples of words from $S$ differ in at least one $700$-coordinate block, where $S$ provides a coordinate with circular distance $\ge 2$ modulo $7$. Hence $\alpha(C_7^{\boxtimes 700k}) \ge M^k$ for all $k \ge 1$, proving $\Theta(C_7) = \sup_{n \ge 1} \alpha(C_7^{\boxtimes n})^{1/n} \ge \sup_{k \ge 1} (M^k)^{1/(700k)} = M^{1/700}$. With $q = 3258840783182449645800016987965$, the verifier checks the two **strict** integer inequalities $q^{700} < 10^{21000} M < (q + 1)^{700}$, certifying $M^{1/700} > q / 10^{30}$.

## Replay and comparison

From this directory run

```sh
python3 -E -B -O verify_rectangle_code.py
python3 -E -B -O verify_cross_decomposition_code.py
```

Both verifiers use only the Python standard library and the local gzip certificates, derive all state sizes and separation relations from the seven-letter alphabet, cross-check the complete two-coordinate collision table against direct enumeration, and run negative controls. `verify_rectangle_code.py` replays `physical-grammar.json.gz` and `terminal-grammar.json.gz`; `verify_cross_decomposition_code.py` additionally checks the SHA-256 digests of all three `.json.gz` files, expands `U55` (`(35, 5, 5, 10)`) and `U80` (`(10, 5, 5, 10, 15, 35)`) onto their common leaf-factor signatures to verify exact state-by-state tuple-set equality and the $4 + 16 = 20$ unlocked cross-decomposition separations, verifies the demand-pruned $23 \to 21$ reachable state correspondence for `U80` (`OctogesimalCross` / `OctogesimalMixed`, omitting unreferenced states `6` and `7`), counts both merged suffix-DAG rectangles (`101,326`) and shattered atomic 12-tuples (`177,370`), and checks the strict 30-decimal-place 700th-root enclosures for all three constructions.

| Public comparison | Lower endpoint for $\Theta(C_7)$ |
| --- | ---: |
| Tandon, 500 coordinates | 3.25883262 |
| LaVerdi, 700 coordinates | 3.258840745092082977342885526311 |
| Sparks X002, 700 coordinates | 3.258840746644975107662540776574 |
| Ahmed, 700 coordinates | 3.258840749111019675776102925275 |
| Rectangle repacking (`terminal-grammar.json.gz`), 700 coordinates | 3.258840763059353409471577589461 |
| **Cross-decomposition packing (`cross-decomposition-grammar.json.gz`), 700 coordinates** | **3.258840783182449645800016987965** |

[Tandon's paper](https://arxiv.org/abs/2608.30273) · [LaVerdi's table entry and certificate link](https://github.com/teorth/optimizationproblems/pull/573) · [Sparks's X002 update](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/1445683bc145445cfd1bcb7753782479565e2a9e/updates/2026-12-07) · [Ahmed's exact integer](https://github.com/mustafa-sec/shannon-capacity-c7/blob/312ee77f931dfef8236a60d63e6828c9f71e71d8/results/certificate.json)

## Data credits

`physical-grammar.json.gz` is the unchanged file from Ahmed's revision `312ee77f931dfef8236a60d63e6828c9f71e71d8` (SHA-256 `e90e7e3640c53567f1750b5e9e5a5f87df614c417751d5775358fbaccae32b7c`). `terminal-grammar.json.gz` is retained unchanged (SHA-256 `3153a67f22a9565253bcda39ae1b6f3d2251e0c91a0ff6c911bf43d470d171b4`), and `cross-decomposition-grammar.json.gz` (SHA-256 `21d7ab8fa40d8bcf5667ae13ac00f30be09cd781669b818d7d6a0b5bb61f4db4`) encodes the associative width-55/width-80 unifications and minimal 12-block suffix-DAG packing. Credit for the underlying codes and grammar belongs to their authors, including Polak–Schrijver, Itty–Rosin–Carstensen–Reichman, Gao, Buys–Polak–Zuiddam, Tandon, Inan, k4its1t, LVfa and Ahmed. The adapted selections are available under CC BY 4.0, with upstream terms retained in [source-notices.zip](source-notices.zip) · [Upstream provenance](https://github.com/mustafa-sec/shannon-capacity-c7/blob/312ee77f931dfef8236a60d63e6828c9f71e71d8/NOTICE.md).
