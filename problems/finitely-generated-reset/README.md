# Finitely generated synchronizing automata

Status: parked

## Target

Resolve or narrow the n−1 to 3n−5 gap for automata with finitely many factor-minimal reset words. See [Pribavkina and Rodaro, Theorem 4 and Section 9](https://doi.org/10.1016/j.ic.2010.11.020) and [Volkov, B7](https://arxiv.org/abs/2508.15655).

## Central gap

Does finiteness of the set of factor-minimal reset words force a reset of length at most n−1?

## Ruled out

**Computation and Lean.** A binary strongly connected example on four states has threshold four. With states 0,...,3 take a=0013 and b=1232 in image-list notation. Its only factor-minimal reset words are abaa and bbab. Verified by subset BFS, cycle exclusion in the two-subset automaton for minimal factors and independent direct enumeration up to length 12. This rules out n−1.

## Strongly connected family

A search of low-rank second letters led to a general construction. Put n=2d+2, d≥1. On 0,...,2d and a further state T, A decrements with saturation at zero and fixes T. B sends zero to d, 1,...,d and T to 2d, d+1 to T, and d+2,...,2d to d. Lean proves shortest reset length n, finite generation and strong connectivity for all d≥1. The four-state witness is d=1.

## Proof

After B the relevant pairs are {d,2d} and {T,2d}. A gap of d−1 A's between B's forces the second pair, smaller gaps force the first pair, and intermediate gaps d,...,2d−1 can collapse the second. Lean proves a word resets if and only if it contains one of A^d B A^(2d), B A^j B A^(2d) for j+1<d, and B A^(d−1) B A^j B for d≤j<2d.

All four modules passed compiled verification. Direct search up to n=7 found no binary threshold above n. We enumerated one representative of each single-letter conjugacy type for the first letter, then all second letters, omitting permutation letters and those with only one periodic point. Finiteness was checked by taking the set of pairs of images from a single letter and from the full state set, reading a common suffix until the smaller becomes a singleton while the larger does not, and testing for cycles on a path to such an event.

## Next

The proposed universal n−1 bound is refuted. The exact maximum remains open. Seek a general upper bound closer to n or an example exceeding n.

## Branch / PR

First turn. [Merged PR #633](https://github.com/tomato414941/truth-mines/pull/633) on `finitely-generated-reset`.

## Remaining Upper-Bound Gap (n vs. 3n - 5)

### Central gap

Lowering the leading linear constant below `3` reduces completely to proving `min_{a : k(a) = k_min} |u_a| <= C * Delta` for any universal constant `C >= 2`, where `k_min = min_{c in Sigma} k(c) = n - Delta`: combining `|u_a| <= n - 1` with `|u_a| <= C * Delta` in `rt(A) <= 2 k(a) + |u_a|` immediately yields slope `3 - 2 / C < 3` (and `2n - 1` when `C = 2` with `|u_a| <= 2 Delta - 1`). Single-letter zero-primality cannot prove any `C * Delta` bound because maps `c` with `|m(c)| = 2` satisfy single-letter zero-primality vacuously while attaining `|u_a| = n - 1` and `rt(A) > 2n - 2`.

### Verified progress

- **Argument (zero-prime idempotent characterization, factor-minimal 3-condition criterion, co-accessible nested-pair DAG, and `u_a` trajectory exclusion).**
  - A synchronizing DFA `A = (Q, Sigma)` is finitely generated (`Syn(A) = Sigma^* W Sigma^*` for finite `W`) iff every nonzero idempotent `e = e^2` in `T(A) / Z` is zero-prime (`rank(x e y) = 1 => rank(x e) = 1 or rank(e y) = 1`, equivalently every reachable `S subseteq im(e)` with `|S| >= 2` satisfies `Syn(S) = Syn(im(e))`).
  - A word `w = c_1 ... c_L` (`L >= 1`) is factor-minimal in `Syn(A)` iff `|Q . w| = 1`, `|Q . (c_1 ... c_{L-1})| >= 2`, and `|Q . (c_2 ... c_L)| >= 2`; hence `A` is finitely generated iff the nested reachable subset-pair graph `{(S, T) : 2 <= |S| < |T|, S subsetneq T}` has no cycle co-accessible to a collapse step `|S . c| = 1 < |T . c|`.
  - For any `a in Sigma` with `|m(a)| >= 2`, idempotent `e = a^omega`, minimal reachable `H_a subseteq m(a)` (`h = |H_a| >= 2`), and shortest word `u_a = c_1 ... c_L` with `|(m(a) . u_a) . e| = 1` (say `= {y_*}`), we have `a^{k(a)} = e . a^{k(a)}` on `Q` (so `rt(A) <= 2 k(a) + |u_a|`). Along `S_i = H_a . (c_1 ... c_i)` (`0 <= i < L`) and backward preimages `B_i = (c_{i+1} ... c_L e)^{-1}(y_*)` (`0 <= i <= L`): (i) `|S_i| = |S_i . e| = h`; (ii) `c_{j+1} ... c_L e in Syn(S_j) \ Syn(S_i)` for `0 <= i < j < L`, so `Syn(S_0), ..., Syn(S_{L-1})` are pairwise distinct and any nonzero idempotent `f = z^omega` contains at most one `S_i` in `im(f)`; (iii) whenever `S_i . z = S_i` for `z in Sigma^+`, zero-primality of `z^omega` forces `|(m(z) . c_{i+1} ... c_L) . e| = 1`; and (iv) `|S_i cap B_i| = h` for `0 <= i < L` while `c_{i+1} ... c_L e` is injective on `S_j` for all `0 <= j < i <= L`, giving `|S_j cap B_i| in {0, 1}`.
- **Argument (fiber-sum stabilization for `|H_a| = |m(a)|`, all-Shape-I `Delta = 2` bound `2n - 1`, and height-branching budget).** When `h = |m(a)|` (in particular whenever `|m(a)| = 2`), `1_{H_a . p} - 1_{H_a}` lies in the `(n - |m(a)|)`-dimensional zero-fiber-sum subspace `W_e`, proving `|u_a| <= n - |m(a)| + 1`. In the all-Shape-I `Delta = 2` case (`forall c in Sigma, k(c) = n - 2` and `|m(c)| = 2` fixed pointwise), non-sink singleton fiber gives `|u_a| <= 3` (`rt(A) <= 2n - 1`) and global sink gives `|u_b| = 1` for an entering letter `b` (`rt(A) <= 2n - 3`). For `k(a) = n - Delta`, transient layers `L_t = {x : ht_a(x) = t}` (`1 <= t <= n - Delta`) satisfy `(|m(a)| - 2) + sum_{t=1}^{n-Delta} (|L_t| - 1) = Delta - 2`, and every letter `c` with `k(c) >= n - Delta` has deficiency `n - |Q . c| <= Delta - 1`.
- **Computation (100% exhaustive `Delta = 2` Shape I/II scan up to `n = 7`, complete `S_5` scan, and `|u_a| <= 2 Delta - 1` verification up to `n = 8`).**
  - Exhaustive `100%` scan of all binary `Delta = 2` (`k(a) = k(b) = n - 2`) pairs across all four `(Shape I / Shape II)^2` combinations at `n = 5, 6, 7` (`136`, `338`, `728` FG pairs out of `480`, `2,880`, `20,160` configurations): `max(|u_a|, |u_b|) = 3` in all four combinations, with `max min(|u_a|, |u_b|) = 1` for `I x I` and `2` for `I x II`, `II x I`, and `II x II` (whereas dropping multi-letter zero-primality on the exact same `Delta = 2` pairs allows `|u_a| = n - 1 = 4, 5, 6` at `n = 5, 6, 7` and `rt(A) = 13 > 2n - 2` at `n = 7` on `II x II`, each violated by `|m(ab)| >= 3`).
  - Multi-alphabet and `Delta`-stratified SA across `n = 5..8` (`|Sigma| = 2, 3`) and exhaustive `S_5` orbit scan (`21,653` FG pairs, `37,046` single-`e_a`-zero-prime pairs): `0` failures of `|u_a| <= 2 Delta - 1` for `k(a) = k_min = n - Delta` (and `min_{k(c)=k_min} |u_c| <= 2 Delta - 2` for `Delta <= 3`), `0` failures of `rt(A) <= n`, `rt(m(a)) <= n`, and `rt(P) <= n` for reachable pairs `P`, and `0` rank defects of `1_{B_0}, ..., 1_{B_L}` on `Q`.

### Ruled out

- **Computation & Argument (substituting multi-letter words `w in Sigma^2` directly into Pribavkina-Rodaro's `2 |w| k(w) + (n - |m(w)| + 1)` template).** Exhaustive `Delta = 2` FG evaluation at `n = 5, 6, 7` shows `min_{|w| <= 2} (2 |w| k(w) + n - |m(w)| + 1) = 10, 13, 16 = 3n - 5`: in extremal `I x I` FG automata, every length-`2` word `w` has `|m(w)| = 2` and `k(w) = ceil((n - 2) / 2)`, so replacing `a in Sigma` by `w in Sigma^2` inside the single-idempotent template never lowers slope `3`.
- **Argument & Computation (single-letter zero-primality sufficiency, forward `pushMap` stabilization on `H_a` when `|H_a| < |m(a)|`, `Q \ m(a)` restriction of `B_i`, and `rt({p, q}) <= n - 1`).** Single-letter zero-primality is vacuous when `|m(c)| = 2`, forward span on `H_a` stabilizes early when `2 = |H_a| < |m(a)|` (`n = 6`), restricting `1_{B_i}` to `Q \ m(a)` has `132` rank defects at `n = 5`, reachable subsets of size `>= 3` can require `2`-letter compression (`n = 5`: `a = (0,3,4,2,4), b = (0,1,0,2,3)`), and reachable pair `rt({0, 3}) = 5 = n` at `n = 5` (`a = (3,2,4,0,3), b = (2,1,2,1,3)`, where `{1, 2}` lies on a rank-`2` cycle under `abb` without violating FG).

### Next

1. Prove `min_{a : k(a) = k_min} |u_a| <= C * Delta` (ideally `C = 2`: `|u_a| <= 2 Delta - 1`, or any constant `C >= 2` for slope `3 - 2 / C < 3`) using the fact that for `k_min = n - Delta`, every letter has deficiency `<= Delta - 1`, `a` has `>= n - 2 Delta + 2` singleton height layers, and if `u_a` exceeds `C * Delta` steps then alternating `a`-chain descent with another letter `b` forces `|m(w)| >= 3` (with nested distinct-`Syn` subsets) for a short word `w`.
2. Close the linear-algebraic proof of `rank(1_{B_0}, ..., 1_{B_L}) = L + 1` (giving `|u_a| <= n - 1` for `2 <= |H_a| < |m(a)|`) from `1_{B_{i-1}} = T_{c_i}^*(1_{B_i})` and the Gram-matrix property `|S_i cap B_i| = h >= 2`, `|S_j cap B_i| in {0, 1}` (`j < i`).

## Mixing the two periodic images (argument; not Lean)

For all finitely generated synchronizing n-state DFAs with n>=4, the reset threshold is at most 3n-7 by a written argument. If the minimum letter height is at most n-3, this is already [Pribavkina–Rodaro, Theorem 4 and Remark 1](https://doi.org/10.1016/j.ic.2010.11.020). Otherwise a one-point periodic image resets directly, or all letters have height n-2 and two-point periodic images. Use the spans of the initial pair vectors and centered final two-fiber partitions. Each span has dimension at least two, since a common periodic pair or a common two-block partition would be permuted by every letter. Escaping their orthogonality takes at most n-3 middle letters in a mixed sandwich. For a letter with three periodic points, a separate bipartite pair-completion argument gives a middle word of length at most n-2 (or the original argument gives the same bound without a rank-two reachable image inside its periodic set).

Height alone does not give a middle length O(Delta), even with two different endpoint letters: reverse long chains with a single central adjacent transposition have Delta=2 and exact shortest mixed middle length min(j-1,n-j-3). The example is synchronizing but not finitely generated, certified by the periodic image of (ab)^3. Checked for n=8 through 17 in addition to the argument. Local searches around the rank-three construction and the merged n-family did not produce a larger finite-generation witness; they were not exhaustive. No PR for these additive/diagnostic results. Reopen with a quantitative use of finite generation that shortens mixed sandwiches for Delta growing with n, or advances the lower frontier past n.

## One recurrent block accounts for any overrun (argument and finite checks)

For a finitely generated n-state DFA let the nonreset words be read in its pair graph. Finite forbidden factors give a finite-context graph; its cyclic SCCs define irreversible blocks of the original pair graph. On the invariant suffix spans of pair differences, let d_i be the dimension contributed by a recurrent block. Its quotient has exactly the nonzero-word language of that cyclic context SCC; write r_i for its shortest missing word. All block dimension contributions sum to n-1. Clearing them in topological order proves

    rt(A) <= n-1 + max(0, max_i (r_i-d_i)).

At most one recurrent block can have r_i>d_i: such a block admits every pure letter power by linear nilpotence, and two distinct cyclic context SCCs cannot share arbitrarily long words. Thus a violation of rt<=n must already have a single irreducible local quotient whose shortest missing word exceeds its dimension plus one. The quotient need not itself be a complete DFA, so this is not a proof of rt<=n.

With an absorbing state, use the graph of nonzero states instead of pairs; the dimension budget becomes the actual block sizes. Each cyclic context language has a representative live SCC. In particular, a smallest absorbing-state counterexample to rt<=n would have a strongly connected live part. This also explains why serially joining two hard sink components fails to add their thresholds: either their recurrent languages cannot coexist in an FG presentation, or the larger one already captures the recurrent language without adding the two costs. A 9-state attempted serial example has rt=10 but fails FG with an explicit pump.

The log gives proofs and checks (5,902 finite-generation DFA samples with 2,915 separate live-graph checks among them). No Lean or new PR. Reopen with a bound on the shortest missing word of the single irreducible difference-space quotient, or a counterexample satisfying finite generation in that quotient. Algebraic irreducibility and irreducibility of the word language are not being identified.


## Refining the local obstruction (argument and finite checks)

* Every recurrent nonzero-word language from the preceding quotient is also realized by **one algebraically irreducible composition factor** of no larger dimension. If every simple factor missed some allowed word, a closed walk could contain all those words and its label would kill every simple factor. A power would then be zero, contradicting the allowed periodic walk. In the aperiodic case every positive-word nonzero idempotent on this factor has rank one.
* The short-sandwich rank argument extends to h<|m(a)| using two minimum-nonconstant-rank maps in the zero-prime local monoid. If h is that minimum rank, the first middle word in an a-periodic-image sandwich has length at most n-h+1. This proves independence for the revised tests (minimum-rank terminal fibers), not for the older unmodified indicators.
* For absorbing-state binary FG DFAs with one letter the total saturating unit shift on the live chain and the other partial order-preserving, rt<=n, sharp for every n>=5. The stronger Ananichev partially monotone lower family does not enter FG: an explicit idempotent pump excludes it.

The log gives proofs and exact checks (35,392 monotone maps with fixed shift, and 4,624 sandwich checks including 239 with h<|m(a)|). No Lean or new PR; the unrestricted rt<=n remains open. Reopen with a dimension-plus-one bound for the irreducible zero-language representation (the word language is still finite type), or a certified obstruction realizing a genuine counterexample.


## The dimension-three obstruction is closed (argument)

For a finite matrix representation whose zero-word ideal is finitely generated, every factor-minimal zero word in dimension three has length at most **4**. No aperiodicity, nonnegative entries, or algebraic irreducibility is required. In any dimension d>=2, the same argument bounds the length of every factor-minimal zero word by

    1 + product_{r=2}^{d-1} binomial(d,r).

The interior of a factor-minimal zero word has rank at least two, and no internal subword can have stable rank equal to its rank: such an element is zero-prime. Equal-rank consecutive blocks in the interior yield triangular independence of exterior-power functionals. Thus the preceding local dimension-plus-one reduction can only fail in a factor of dimension at least four. The product bound is not linear or competitive with the existing general DFA bound.

For the absorbing-state unit-shift branch, exact searches with **no** monotonicity assumption on the other letter found no overrun among strongly connected, pair-acyclic live presentations with 7 or 8 live states and one or two holes. The log gives the necessary prefilters, counts, and the matrix proof. No Lean or PR. Reopen with either a better bound on rank changes in the interior (dimension four is now the first test), or a certified over-budget FG local representation and a DFA realization.


## Binary dimension-five and ternary dimension-four obstructions (argument plus exact computation)

The recurrent pair-difference quotient works over F2. Its dimension and zero-word language do not change with the field: the tail spans are the zero-sum spaces on connected components of suffix pair graphs, and a word is nonzero exactly when some source pair lands in two different next components. One can retake an irreducible local factor over F2 by the recurrent-language argument.

Exhaustive F2 checks exclude an irreducible finite-type zero language with shortest zero word >5 in dimension four over two or three letters. In dimension five over two letters, if proper factors have already been excluded, a counterexample must be irreducible on the quotient itself. Its matrices are block maps on the fine congruence classes within coarse classes; checking all seven partitions of the dimension excludes shortest zero word >6 there too. Thus any FG counterexample to rt<=n needs a recurrent quotient of dimension >=6 for two letters or >=5 for three, and an irreducible F2 factor of dimension >=5 in either case. A dimension-five factor inside a larger quotient need not be a block map. The log gives exact candidate counts, the finite idempotent test and the transfer. This is not just a census on small DFA state counts, not Lean, and not a general rt<=n proof.

An independent proof handles the case where minimum nonzero matrix rank h>=d-2 in dimension d>=3: a rank-h internal block must be stable (forbidden) or square to zero, and the remaining high-rank internal run is bounded by the exterior power. For an irreducible F2 representation with min rank one, zero-primality also forces every positive nonzero idempotent to have rank one. No PR. Reopen at binary dimension six or ternary dimension five, or with a new rank-one-factor bound covering the unresolved case.


## The local obstruction does not start in dimension five over two letters

**Argument and two exact computations; no Lean or new PR.** For every finite-type irreducible binary representation over F2 of dimension at most five, the shortest zero word (if any) has length at most its dimension plus one, without any DFA block-map hypothesis. The dimension-five check has 10,158,080 visits in each implementation, with no longer FG zero word. For arbitrary alphabets the dimension-four gate now also holds: rank-one-idempotent representations reduce to at most three letters in that dimension, using the composition-factor budget and triangularization of immortal subalphabets.

In particular any FG DFA counterexample to rt<=n needs a recurrent F2 quotient and language-realizing irreducible factor both of dimension at least six for two letters, or at least five for any alphabet. The binary factor itself, not only the full quotient, is now excluded in dimension five. A binary counterexample factor in dimension d must also have minimum nonzero rank h<=d/3, both generator ranks in [2h,d-1], and neither generator stable at its first power. No general bound rt<=n follows. Reopen with the d=6 binary cases h=1 or h=2, or with a proof handling the rank-one case beyond the alphabet reduction.



## A rank-loss alternative to paying for both long tails (argument and checks)

If an FG DFA has a letter whose periodic points are exactly two fixed points, then with Y=3n-rt one has 3Y^2+Y>=2n. Thus this branch saves Omega(sqrt(n)) from 3n, without assuming the letter has minimum height. The small basin S can be sent to one point outside S, or its fixed point can never leave S (the latter gives rt<=2n-3). In the first case a long shortest middle u forces a short basin-displacing word v to have low rank: rank(v)<=n-|u|+|v|+|S|. Apply the existing FG sandwich argument to v instead of the original letter. With letter coranks bounded by a fixed D, the same construction gives leading coefficient 3-1/(D+2), hence 8/3 for D=1. A six-state FG example disproves replacing the mixed exit by a power of a single letter.

For any two-point periodic image (including a transposition), a separate pumping argument shaves the two tail payments when the two middle images have different heights and the opposite-fiber images are shallow. In the fixed-point case, near-3n schemes must send both endpoints into the thin, high end of the long tail. The log states the exact inequality, the new rank tradeoff, and small finite checks. The transposition case has no uniform savings here: the binary extremal-height check through n=10 only supplies short explicit pumps in those finite cases. No Lean or PR. Reopen by extending the rank-loss tradeoff to a genuinely balanced periodic partition or a periodic image of three or more states.



## The remaining near-3n obstruction has a rank-two half-turn

**Argument, exact finite checks, no Lean or PR.** For any positive periodic idempotent E, let h be the smallest nonconstant image of an element of ETE. The shortest middle L can be tested between copies of one rank-h idempotent F in ETE. If h>=3, a quadratic-form argument in characteristic p dividing h gives L<=binom(n-L,2), independent of the local permutation group. This shaves Omega(sqrt(n)) from 3n for this branch. In particular no h>=3 local group has to be excluded to get a subtractive improvement. If the local difference action has t trivial composition factors, the stronger linear estimate t L<=n-1 also holds (t>=2 for intransitive or cyclic local groups when h>=3).

If h=2, define phase signatures of the dominant cycle using all rank-two terminal cuts and all its rotations. If no rotation complements the joint signature, an effective small cut exists, giving Y^3+4Y>=4n for Y=3n-rt. This applies whenever that cycle is odd, and in particular gives a subtractive Omega(n^(1/3)) improvement for all aperiodic FG DFAs. In the remaining half-turn case (including a transposition of the two roots), every word has at most n+1-L periodic points; this follows from a language-relevant simple F2 difference factor of dimension at least L. Thus an asymptotically near-3n counterexample must combine an even effective phase half-turn, local rank two, and small periodic images for *all* mixed words, not just the letters.

The log gives a sharp-order abstract obstruction to improving the h>=3 quadratic bound from the cut data alone, and a balanced path obstruction for h=2. These are not DFA counterexamples. General leading-coefficient improvement and the endpoint rt<=n remain open. Reopen by using word/transition consistency to rule out the balanced half-turn regime, not by a larger census.



## Periodic-rank witnesses on a common long tail (argument and checks)

For the transposition branch there is now a direct obstruction when one letter jumps from the lower core to the top of a long tail mostly shared with the other letter. A periodic mixed word with an even spacing between jumps gives a literal K-cycle plus a fixed point. The periodic-rank ceiling from the preceding turn therefore forces L<=n-K, with K of order min(sqrt(n/(e+1)), n/m) when the lower exceptional zone has size m and there are e relevant tail disagreements. If the lower zone is also the first possible phase defect, its independent lower bound on L can contradict this. The proof handles bounded total downward skips and does not assume all defect positions agree.

Periodic rank alone cannot shorten a *chosen* long-tail sandwich: an explicit strongly connected FG family has a transposition letter with height n-2, all words have at most two periodic points, and its same-letter shortest middle is n-1. Its actual reset threshold is n-1 because the other letter gives a short rank-two prefix. The exact extremal affine-flag form of such a long middle gives a second diagnostic in a simple F2 representation. A normalized maximal-delay family was exhausted through dimension seven (33,554,432 visits in dimension seven), with no over-budget binary zero length there, but the form does not cover all representations. All results are arguments or exact finite checks, not Lean. No PR. Reopen by treating changes of order along two simultaneously long tails, or by analytically controlling the two tail residues in the maximal-delay form.



## Entrance spread forces a saving without assuming a shared descent

**Argument and exact finite checks, not Lean.** For an FG DFA with a single descending a-tail into a transposition, suppose a letter sends the periodic pair to a point t steps below the top and a shallower point of height h. With Y=3n-rt, one has n<=3600(h+t+2)Y^6, with no order restriction on the other letter and any alphabet. Long middle delay bounds usable downward skips, and the global periodic-image ceiling bounds the multiplicities of upward displacements. These imply the sparsity needed by the periodic rotor, rather than presupposing it. The proof also handles defects lying only above the entrance jump by replacing the lower-defect target with a first-access distance. Bounded h+t gives an Omega(n^(1/6)) saving. No PR: the general case still lacks a useful entrance spread (the pair can instead go to the middle or both high), and extra branches of a are not covered. Reopen on either of those precise barriers.


## Extra branches and short-word entrances are no longer an obstruction to the spread argument

**Argument and exact finite checks, no Lean.** Let the dominant a-tail enter a transposition and have e states off its chosen chain. Suppose a word of length l sends one root to a point t below the top and the other into that cycle basin at height h. With Y=3n-rt, J=e+t+h+l+2 and R=Y+h+2l, one has n<=16384(l+1)^2 J R Y^5. Other a-cycles and a shallow endpoint on an extra branch are allowed. A short-defect affine-span lemma finds a cut witness on the lower chain even if all one-letter defects are elsewhere. The mixed periodic word then tolerates arbitrary regular descending steps of sizes 1,...,l. Bounded e+t+h+l still gives an Omega(n^(1/6)) saving. No PR: the general case does not guarantee a short word giving that spread, and dominant even cycles larger than two are not covered.


## A narrow high entrance is excluded even without a shallow endpoint

**Argument and exact finite checks, no Lean.** If a short word sends all phases of the dominant cycle into a bounded-width band near the top of its longest tail, then bounded cycle length and bounded tail extras give an Omega(n^(1/8)) saving from 3n. The pulse I+a^d, for the gap d of a complementary entrance pair, turns a reachable pair into two individual tail coordinates in the affine basis, bounding downward moves without any residue or order assumption. A simultaneous mixed return word brings every core state back after K high checkpoints; a periodic core state then has at least K periodic points rather than needing a specified fixed phase. This handles clustered high entrances, including longer even cycles. No PR: wide high spread, or only some phases entering high, remains open.


## Mixed high/shallow phases need not return at the same time

**Argument and exact finite checks, no Lean.** For a complementary pair entering near the top with either one shallow image or a small gap, an affine-width bound forces all other cycle images on the chosen chain into a shallow or a near-top band. A short sequence of spacings with chosen residues modulo the cycle then rules out trajectories staying entirely in the shallow class; any periodic core-return orbit must traverse the high tail. Return times can differ across phases. Bounded entrance length, cycle size, off-chain states and anchor parameters still give an Omega(n^(1/8)) saving from 3n. This covers mixed entrances rather than requiring all phases to enter high. No PR: there is still no guarantee of a short anchored entrance or control when images enter a different a-basin.


## Other-basin exits can be absorbed in the entrance argument

**Argument and exact finite checks, no Lean.** A short near-top anchored entrance need not keep the shallow endpoint or any other core phase in the dominant a-basin. A reachable closed exterior orbit yields a short actual reset because the final a-tail cost is then at most the number of exterior states. Otherwise use short escape words in the mixed return block. A spacing can be chosen safe for all those controls and phase offsets before the block is fixed, avoiding any joint-period hypothesis. With bounded entrance length and anchor/core parameters this still saves Omega(n^(1/8)) from 3n. No PR: the general problem still lacks a short anchored entrance when complementary images remain widely separated at intermediate heights.


## The entrance bound is local; fixed-length periodic screens are insufficient

**Argument and exact finite checks, no Lean.** A reference entrance to height H supplies a high affine block below H. An early image above H by more than the affine slack would contribute too many independent upper shifts. This localizes the previous exterior/mixed-return proof: bounded entrance and core/anchor parameters give an Omega(H^(1/8)) saving without any requirement that H be near the global top. Separately, for any cutoff D there are binary automata with both letter heights and the E-middle n-O(1), linear first access to the upper tail, and at most four periodic points for every word of length <=D. A longer explicit mixed word certifies that they are not FG; their actual thresholds are n-O(1), so this is an obstruction to short structural screens rather than a reset bound counterexample. No PR.


## Joint periodic-image budgets bypass a geometric entrance

**Argument and exact finite checks, no Lean.** Pool row seeds from paid periodic images and terminal cuts from possibly different ones. With entrance/exit costs A,B, seed rank r and cut rank q, rt<=A+B+max(0,n+1-r-q). The empty-middle case is handled separately; otherwise both ranks subtract from the middle. Different minimum local nonconstant ranks force a direct transfer reset in one orientation. The seed graph and cut span can be computed without enumerating the transition monoid, and an explicit FG family attains a linear joint saving. Near 3n-Y, tests each payable by n-2 have combined rank at most Y-3, so the union of their periodic-pair supports is small, not merely each individual image. No PR: the short heterogeneous transfers or large joint rank are not guaranteed in the general case.


## Cheap congruence quotients and periodic-support plateaus remove tail payments

**Argument and exact finite checks, no Lean.** An FG DFA remains FG after quotienting by a congruence that is an intersection of word kernels. The reset ideal is a simultaneous right residual, and the shortest kernel word lifts a quotient reset. In particular, collapse the pairs merged by every sufficiently long word: if this saves e states, the suffix needed has length at most e, giving rt<=3n-5-2e for a nonsingleton quotient. A large pure-tail kernel need not be a congruence: for a single tail into a c-cycle, congruence depth (capped at the tail height) is at most c(D+1)-1 at maximum letter corank D. Separately, a plateau in the union of cheap periodic-pair supports under one-step clones makes that support forward-closed, so the pair can be merged there without a terminal tail. No PR: an early plateau or large cheap quotient is not guaranteed in general.

## Rank-one relabeling and the two long tails (argument and exact computation)

For a synchronizing binary DFA with `b=τaτ` for a single state transposition `τ`, finite generation is equivalent to `a` and `ab` each having at most two periodic states. This whole symmetric class has reset threshold at most `n-1`, with no assumption on letter heights or the smallest rank of a local monoid. Interpolating by individual transpositions first gives a rank-two local map, and zero-primality then forces the recurrent part into dimension two. Checked by exact DFA search for n=3,...,6 and sampled at n=7,...,9, not Lean.

Away from that symmetry, simultaneous regular corank one in an irreducible binary F2 factor with every positive word of stable rank at most one is possible in dimensions three and four (maximum shortest zero word d+1), but absent in dimension five (1,249,920 eligible second matrices checked). Parked: dimension at least six and nonregular or nonconjugate tails remain. Reopen with an argument for regular corank one in arbitrary dimension or a comparable low-rank interpolation without the transposition normalizer. No PR.


## Projected letter differences: the rank-one case and its limit

**Argument and exact computation, not Lean.** When all letter differences have rank at most one on the binary difference space, a synchronizing DFA is FG iff every letter has at most two periodic points. In that case the action admits a common triangular flag, one letter has a single periodic point, and a pure power resets in at most n-1. No conjugating permutation is needed. The same rank test on just the simple factor of a rank-two periodic cut, even when the full letter difference has high rank, gives a one-letter middle. For binary FG, a periodic image with more than two points and a rank-two local cut necessarily has projected difference rank at least two.

Rank-one connectivity alone still produces rank-two local cuts, but does not imply either a letter resetting by itself or FG from the individual periodic caps. Three- and four-state witnesses separate the two failures. The general gap remains parked: reopen at projected difference rank two, or find a way to constrain it for both long tails. No PR.


## Projected difference rank two is closed in the rank-two local-cut branch

**Argument and exact computation, not Lean.** An irreducible binary F2 pair with every positive word of stable rank at most one and letter difference rank at most two has dimension at most three. The letter coranks sum to at most the difference rank, reducing to two corank-one letters. Their second exterior powers are jointly nilpotent. For a transverse pair of kernel lines the exterior flag splits into three sectors, which instead give a nonvanishing cyclic path in dimension at least four. In the other configuration the joint exterior kernels would strictly increase forever inside a proper subspace. The finite check independently excludes dimensions 4 through 9 and has sharp dimension-three examples.

Thus in binary FG, a rank-two state cut whose simple local factor has projected difference rank at most two gives a middle word of length at most three (rt <= 2h+3 at letter height h). With a global rank-two difference and at most two periodic points for every word, the DFA bound is rt <= n, using the composition-factor budget and the exact dimension-three check. The general problem is still parked: projected rank at least three or local state rank at least three is not covered. A prime-length two-hole example shows short-word periodic screens still fail even at difference rank two. No PR.

## Exact reset threshold for binary FG at difference rank at most two

**Argument and exact finite checks, not Lean.** On the F2 zero-sum space, if the two letter matrices differ by rank at most two, every finitely generated synchronizing binary DFA has rt <= n. The local minimum periodic cut has at most three states by rank interpolation. If it has three states, its middle is one letter: the local group splits into characters over F3 or F4, or its trivial action gives a rank-one exterior-square difference. A mixed word with nonzero periodic part therefore has a two-state local cut. Its simple factor has dimension at most three and uses the whole rank-difference budget; every other factor is killed in one step. The three-dimensional four-step bound now also has a written proof. If all mixed words are nilpotent, rt <= n-1 instead.

The bound n is sharp for every n>=4 in this class. Start with the four-state DFA 3200,1210 and add a common tail whose final state fills each letter's missing core image. Each step removes exactly one tail state and preserves the whole core; the rank difference stays two and finite generation is preserved. Full checks through seven states, normalizing the first letter, agree. The broad FG problem remains parked: reopen at difference rank three or with a transferable bound after projection. No PR.

## Rank three: reduced to one larger stable-cap factor

**Argument and exact finite checks, not Lean.** For binary FG with F2 letter difference rank at most three, the field-change exception (raw difference rank four) satisfies rt <= n: compress duplicate upstream output types, classify the seven bipartite incidence shapes, and check every synchronization overrun for FG. All 200,838 overruns among 7,343,645 synchronizing reduced candidates fail FG. No core-inheritance assumption is used.

At raw rank at most three, every local minimum of three or four states has unary nonzero-middle language, by the local simple-character multiplicity and rank budget. A mixed periodic word therefore supplies a two-state cut. If its simple factor has difference rank two, rt <= n already, including the possible extra rank-one factor. If its difference rank is three, it is the only active factor, all words have at most two periodic states, and that factor's dimension is at most 228 for a DFA. Exact scans clear dimensions through seven and the two-nonnilpotent part of dimension eight. Thus rt <= n through nine states and rt <= n+453 in the rank-three class. The n bound for the remaining stable-cap rank-three factors of dimensions 9 to 228 is open. Parked; no PR.

## Exact reset threshold for binary FG at difference rank at most three

**Argument and exact finite checks, not Lean.** The rank-three upper bound is now rt <= n for every size. Reduce identical-output twins, which preserves FG and costs at most one step per nontrivial quotient. In the remaining stable-cap branch a simple circuit has length at most ten and its marked targets have cyclic gaps at most six (letter-phase argument and a finite decorated-cycle check). Unmarked corridors cannot merge in a twin-free DFA. An active strongly connected component is therefore encoded by at most six marked origins, distinct terminal output types and lengths 1 through 6.

Exact corridor enumeration closes the preceding large-factor remainder: 432 large closed-component length assignments passed the preliminary phase screens and none had the required periodic cap; no large open-component assignment reached that test. A second run including small components found 124 closed synchronizing candidates (at most six states) and six open candidates (at most four states); their own reset/mortality words fit the composition-grade budgets. The raw-rank-four exception was closed in the preceding log. The rank-two lower family still gives rt=n for every n>=4, so n is sharp throughout the rank-at-most-three class. General FG remains parked at difference rank four or a new low-rank transfer. No PR.

## One periodic carrier; rank-four double-factor and high-cut branches

**Argument and exact finite checks, not Lean.** For any FG DFA and any nonzero letter-periodic idempotent E, let F be a local minimum-rank idempotent in ETE. The E-generated, E-observable quotient H has the same zero words as any simple carrier S on which F is nonzero. Consequently rt <= n-1-dim H+mu(S): overrun does not add across factors. Choosing a prime dividing the state rank of F gives a trivial-character carrier, on which every positive word has stable rank <=1 and any nonzero eigenvalue is 1. This reduction has no letter-difference rank assumption.

Two rank-two hard factors cannot accumulate their two overruns at rank four: their four ordered normal forms have distinct length-four zero sets, so the common periodic carrier forces the same type, and one length-four word kills both. The dimension-six extension check yields 16 FG candidates, all with length four; length eight occurs only outside FG. At raw difference rank <=4, a letter-local minimum of three, four, or five states also gives rt <= n, using F3, F2, or F5 character budgets. Remain parked at the single stable-cap carrier of projected difference rank three or four, or at the raw-rank-five finite exception. No PR.

## The intrinsic context rank; the six-dimensional binary carrier gate

**Argument and exact computation, not Lean.** A simple stable-rank-one carrier with nonzero eigenvalue 1 realizes an irreducible finite-type word language. Its dimension is exactly the field rank of the 0/1 matrix of admissible concatenations of sufficiently long equal-length left and right contexts. Conversely each such language gives a simple carrier with that rank, by shifting contexts one step. Thus the remaining linear-algebra question is whether the shortest forbidden length is at most this intrinsic rank plus one.

The forbidden-word rectangles alone do not imply that bound: over F2, explicit rank O(log m) matrices give all the required zero rectangles for a word of length m while every shorter split cylinder has a 1. They do not satisfy the same-word/different-cut consistency of a true language. A real rank computation cannot be substituted unchanged either: an actual length-four example has context rank three in F2 and four over Q.

The binary F2 dimension-six gate closes for stable-rank-one carriers. Among 272,932,215 normalized visits on six dimensions, 446,938 were simple and passed the exact periodic-cap test; their shortest zero lengths were at most seven, attained. Independent exterior-square and two-plane graph tests agree. No PR. The unrestricted n bound remains open; reopen by using the context-shift consistency (rather than the zero rectangles alone), at dimension seven for the general binary F2 carrier, or on the raw-rank-five finite exception. The projected rank-three census in the previous log remains stronger within that narrower condition.

## A low-rank switch and the local multiplicity budget

**Argument and exact finite checks, not Lean.** In a binary FG zero-sum representation of dimension d=n-1, let h be the minimum positive rank and l=rank(ab). If h<=l<2h, then rt<=d+l-2h+2<=n. Between consecutive ab markers a surviving image of dimension at least h cannot be killed by a nonzero link with kernel dimension <h. Thus a single gap is zero; its interior consists only of a b-run followed by an a-run. Minimal-rank factors and stable powers cannot occur there. If l=h, the bound applies to all factor-minimal reset words. This in particular proves dimension+1 for all binary stable-cap-one carriers with rank(ab)=1 (or rank(ba)=1). At rank(ab)=2, a stable-cap-one carrier has all factor-minimal zero lengths <=2d+1; a concrete example needs more than one marker gap, so the one-gap proof cannot be extended to equality l=2h.

The dimension saving from a letter's periodic quotient counts multiplicities. For a local minimum idempotent of state rank H with t copies of the trivial composition factor, t>=3 gives rt<=n-H+1 independently of the unresolved carrier conjecture; t=2 gives rt<=floor((3n-3H+2)/2), and yields rt<=n if the binary trivial carrier has a mixed product of rank <=2. Explicit affine FG examples show both anchors can have only t=1, even at arbitrarily large prime H. A field-specific side result excludes the three-dimensional binary overrun over every odd-characteristic field.

Parked; no PR. Reopen at the rank-two mixed marker's dimension-plus-one gate, or at the general t=1 carrier with both mixed products of rank at least two. The full n-bound remains open.

## A rank-two switch: endpoint costs and the maximal-delay case

**Argument and exact computation, not Lean.** For a simple binary stable-cap-one carrier of dimension d with normalized nonzero eigenvalue 1 and rank(ab)=2, the shortest zero word has length <=d+5. If P=ab is nonnilpotent, P^2 is a rank-one projector. Every P x P has rank at most one, so a zero of the projector's stable scalar test eliminates at least one of the two nilpotent endpoint coordinates; it costs at most six extra letters. If that scalar delay attains d, the apparent extra cost is spurious: the shortest scalar defect is a^i b^j with i+j=d and both P-sandwich endpoints can be dropped. The proof uses the equality case of two orthogonal nilpotent chains, and constructs a forbidden stable-rank-two word if either chain still survives. Thus the unrestricted d+1 gate at mixed rank two is now a non-maximal scalar-delay / endpoint problem. By the ambient carrier transfer this gives rt<=n+4 when an applicable carrier has such a switch, or rt<=n when four spare dimensions are present in its periodic quotient.

A complete dimension-seven binary F2 enumeration for this mixed-rank-two gate gave 233,685,440 normalized visits and 4,835,082 simple stable-cap survivors, all with shortest zero length <=8. The bound 8 is attained; an independently closed 448-element monoid verifies the witness. This does not cover arbitrary rank in dimension seven. Parked; no PR.

## Rank two: the fixed-phase case and the remaining endpoint costs

**Argument and exact computation, not Lean.** Put P=ab of rank two, with nonnil stable projector E=P^2=v u. If the stable row and column satisfy u B=u and A v=v, then the binary carrier has shortest zero length <=d+1 in every dimension. In the induced two-nilpotent-block form, the two cyclic marker spaces are orthogonal. Enlarging them by their other-letter images spends exactly the dimensions needed to delete at most two letters from each surviving endpoint. This covers non-maximal as well as maximal scalar delay in that case. A one-sided version also holds when the displaced stable row lies in the nilpotent row channel of b under the pure-power compatibility test.

For arbitrary phases, if a shortest scalar-zero word w contains ab, then P w P is already zero: splitting at that ab gives two rank-one local matrices with leading entry one, and their product has leading entry zero. This costs four extra letters instead of six, or only two if w has rank one. Thus the mixed-defect residual is confined to rank-two first defects at delay d-1 or d-2. The zero-free-ab defect branch b^s a^t is genuine: a checked seven-dimensional simple carrier has scalar delay two (only aa) and true zero length eight, so six endpoint letters cannot in general be removed by an argument based solely on the first scalar delay.

The previous exact seven-dimensional mixed-rank-two census was classified by phase and scalar delay. No carrier above length eight; at delay six, the 81 visits had shortest zero <=7. Parked; no PR. Reopen the partial/neither-fixed phases, especially near-maximal b^s a^t defects or mixed defects that retain rank two.

## An essential rank-two letter, and the last pure-tail positions

**Argument and exact computation, not Lean.** In any finite normalized stable-cap-one representation (positive words have stable rank at most one and only eigenvalue 1 off zero), a minimal mortal alphabet has a zero word of length <=d+1 if it contains a letter B with rank(B x B)<=1 for every word x. In particular a letter of rank two suffices, with any alphabet size and without simplicity. This handles the minimum-alphabet branch via an argument on the still-immortal complementary alphabet, not a larger dimension census. In the binary carrier it removes the case of a rank-two generator regardless of its phases; rank-two mixed products with both generators of rank >=3 remain.

For a nonnil mixed marker P=ab of rank two, the fixed column lies in im(A) and the fixed row in rowim(B). Therefore pure scalar defects first occur strictly before the corresponding power stabilization. A pure defect at delay d-2 now forces the long letter to have one full nilpotent tail and the other letter to have rank at most three (rank two is covered above). For a shortest mixed defect b^s a^t, when both stabilized endpoints are reached in the scalar test, two power projections already give a zero of length L+2. In particular at L=d-1 only the saturated rank-sum/height branch with a single unstabilized endpoint is left.

An exact focused dimension-eight check for the regular long letter and the rank-three second letter found 1,709,236 simple stable-cap-one pairs out of 125,991,936 normalized visits, all with shortest zero length <=9; a separately closed 602-map witness attains 9. This was a check of the rigid pure-tail branch, not a general dimension-eight census. Parked; no PR. Reopen at the saturated one-early endpoint case or the rank-three letter after a full nilpotent tail.

## Endpoint reduction for a rank-two mixed switch

**Argument and exact computation, not Lean.** For a normalized stable-cap-one binary carrier with rank(ab)=2, the general bound from this route improves from d+5 to d+4. A shortest defect at L=d-1 must contain ab: the affine dimension budget forces at least one fixed phase, which rules out a mixed b-run/a-run defect, and a pure defect cannot be that late. Only L=d-2 can still cost all six letters. That requires both phases to depart, all first scalar defects to avoid ab, and both pure exponents to be one step before stability; the height and Sylvester budgets are then saturated. Stable-to-stable incompatibility gives d+2, and a near-corner determinant forces an explicit one-sided annihilation of the remaining nil end in any prospective d+4 example.

The dimension-seven normalized census was reclassified by all marker-free scalar tests and the ranks of the first mixed defects. Among the visits with L>=4 and every marker-free scalar test nonzero, all shortest lengths were at most seven. Yet this cannot be proved merely by assuming a rank-one first scalar defect: a simple 87-map example has first defects aaabb and baabb, both rank two, and every b-run/a-run scalar test nonzero. A separate language result gives d if all factor-minimal zeros share their initial letter and share their final letter, extending the useful endpoint idea of the known principal-ideal argument without assuming a single generator.

Parked; no PR. Reopen at the saturated two-early endpoints or at rank-two first mixed defects in near-maximal delay. General d+1 and the unconditional n bound are still open.

## Gap-positive switches and the last saturated endpoint

**Argument and exact computation, not Lean.** For a simple normalized stable-cap-one binary carrier of dimension d with nonnil rank-two P=ab, the bound mu<=d+1 now holds whenever all marker-free b-runs/a-runs have scalar value one. Rowim(B) is generated by the two local rows under pure B powers, and im(A) by the two local columns under pure A powers. The cyclic quotient lengths pay for the endpoint deletions; in the saturated rank sum, ker(A) lies in im(B) and forces the last two scalar tests to agree, recovering the missing letter. This does not assume a first scalar defect has rank one. An exact check constructed a zero of length <=8 in all 2,458 gap-positive dimension-seven binary F2 visits, including all 16 saturated visits. The sampler is the existing normalized enumeration, not independent.

Without the positive-gap assumption the mixed-rank-two bound improves to d+3. In the previous d+4 residue the one-sided determinant condition, together with saturation, kills the last nil column or row one letter earlier. Parked; no PR. Reopen where some b^q a^p has scalar zero and first scalar delay is at least d-4. Higher-rank carriers and the unconditional n-bound remain open.

## Exact rank-two gap tables and the remaining unsafe shape

**Argument and exact computation, not Lean.** A binary F2 carrier with a rank-two nonnil AB is exactly represented by the 2-by-2 rank-at-most-one gap table and its two pure tails. The dimension is the rank of a finite block Hankel matrix computed directly from that table. Conversely, the two off-diagonal tests and the rank-one plateau conditions make the Hankel shift simple and stable-cap-one; this gives a way to construct and falsify candidates without a larger matrix-pair census.

If any gap scalar vanishes, writing Q,T for one less than the pure stabilization exponents gives mu<=Q+T+4. This is sharp even for Q=T=2: an independently closed 112-map, 8-dimensional carrier has mu=8 and mixed ranks 2 and 3. Thus the sum of the pure exponents plus one cannot replace the d+1 target. A counterexample to d+1 would need all defects in the last five anti-diagonals, at most two extra pure-chain dimensions in total, and at most four combined nilpotent seed-quotient dimensions when both seeds have stable parts. Parked; no PR. Reopen using this remaining tail structure, not a pure-height bound alone.

## Cyclic seed quotients and positive stabilized boundaries

**Argument and exact computation, not Lean.** In the binary F2 rank-two-mixed branch, mu<=d+1 now holds if both stabilized gap boundaries are scalar-positive and the two pure seed orbits already generate rowim(B) and im(A), so m=n=0. A putative interior defect reduces to a triangular tail of width at most three. The other marker row and column act as shift convolutions on that tail. The local rank-one determinant, support of the double convolution, and the saturated zero corner settle unbounded chains. At both short heights, 34,721 exact mask visits give 15 dimension-matching cases, all checked separately by full matrix closure.

Parked; no PR. For positive stabilized boundaries, the remaining near-threshold cases have m+n=1 or 2. A defective stabilized boundary is a separate unresolved branch; the full n-bound remains open.

## Positive stabilized boundaries are complete at mixed rank two

**Argument and exact computation, not Lean.** A simple binary F2 carrier with nonnil rank-two AB has mu<=d+1 whenever both stabilized gap boundaries are scalar-positive, including with interior defects. The previous m=n=0 proof is now complemented by the remaining positive quotient dimensions: sum two forces the forbidden saturated corner, and sum one leaves at most two cells. The local determinants or a one-letter endpoint deletion close those cases. The exact formula was checked in 4,883 dimension-matching tail visits, with selected sharp cases also closed as matrix monoids.

Parked; no PR. The rank-two remainder now requires an actually defective stabilized boundary. For a negative stable corner, only the asymmetric saturated pure-block case with both adjacent products nonzero can resist the d+1 shortcut. Higher ranks and the unconditional n-bound remain open.

## Vanishing stable seeds: absorption and the short rank-three side

**Argument and exact computation, not Lean.** If u E_B=0 then P^2 E_B=a b a b^(Q+1), so one B is absorbed by the stable power. A counterexample to d+1 must then have Q=d-2, B of rank d-1, and A of rank three (or the transpose). The binary F2 tail argument closes the case where A stabilizes in two powers, and where it stabilizes in three with E_A E_B nonzero. The remaining vanished-seed branch has E_A E_B=0, E_B E_A nonzero and A c nonzero. For a cyclic v on the short side its coefficient sequence has an order-at-most-two recurrence away from the ends. Exact dimension-eight subcase checks reused the earlier generator.

Parked; no PR. The residual three-power case and unsafe boundaries with nonzero seeds remain. The maximal scalar delay d-1 itself is no longer a barrier, since a fixed phase makes all gaps positive there.

## Vanished seeds are complete; a finite-state negative-corner check

**Argument and exact computation, not Lean.** At binary F2 mixed rank two, the preceding vanished-stable-seed residue is closed. In the asymmetric rank-three side, only the last four pure positions need be checked: 234 cyclic and 248 noncyclic local prefixes pass their rank tests, and every one gives a short endpoint, a zero triple, or a contradiction to simplicity. No dimension cutoff is needed.

For a negative stable corner with both pure seed orbits cyclic, a pair of finite-state checks closes all heights Q,T>=5. The only compatible pair of reached summaries violates the saturated kernel inclusion. Both heights <=4 were also checked exactly (863 dimension-matching visits). Parked; no PR. The remaining negative-corner cases have nonzero seed quotients or one short and one long pure height. With both seeds nonzero, partially defective stabilized boundaries also remain.

## Saturated preimages and further boundary closures

**Argument and exact finite computation, not Lean.** Two explicit rows in the preimage of the rank-two marker under a pure letter must lie in the other letter's row image at saturation. Testing them with one terminal nil column and one explicit preimage column closes the mixed short/long cyclic negative corner (133 final summaries excluded). At a negative corner both seed quotients cannot be nonzero; if one is nonzero its dimension is at most three, and the same corner branch is now closed when the corresponding pure height is at least m+4.

For a positive stable corner with defective stabilized sides, the cyclic case is closed when both heights are at least five (481 final summaries excluded by the new identities), or when both are at most four (7,760 dimension-matching checks). Parked; no PR. Reopen the negative noncyclic short side or the positive defective boundary with mixed heights or a nonzero seed quotient.

## Cyclic carriers completed, and a maximal-stripe transfer

**Argument and exact finite computation, not Lean.** The binary F2 mixed-rank-two case with both pure seed orbits cyclic now has mu<=d+1 at every pair of heights and both stable corner values. The positive mixed short/long case leaves 752 reached summaries after endpoint shortcuts, all excluded by the raw off-diagonal signals or exact row-image intersection identities. This log also corrects the previous negative mixed-height walk's initial parity: the correctly counted 18 residual summaries all fail the saturated identities, so its conclusion is unchanged.

With a positive corner and a defective side one has m+n<=tau+1. At equality, a single boundary stripe forces c' A^n=0 when Q>m, closing tau=0 even with a nonzero quotient. Parked; no PR. Remaining rank-two branches have a nonzero quotient: a negative corner on the short noncyclic side, or a positive corner beyond the maximal-stripe transfer.

## Negative stabilized corners are complete at binary mixed rank two

**Argument and two exact finite checks, not Lean.** In the saturated negative-corner residue with a noncyclic seed, the last pure B row both hits the A stable projection and annihilates two explicit A-nil preimage columns. Its rank-one link determinant then forces the other marker column, after its stable shear, to be exactly the last column of the pure A chain. This removes the uncontrolled long coefficient sequence. The remaining rank and kernel identities reduce to Q<=4; the surviving local profiles give the short pure word A^2 B^(Q+1). Together with the corrected cyclic result, the negative-corner branch now has mu<=d+1 at all heights.

Parked; no PR. At binary F2 mixed rank two the remaining case is a **positive** stable corner with a defective stabilized side and a nonzero seed quotient, beyond the maximal-stripe transfer. Higher mixed ranks and the unconditional DFA n-bound remain open.

## Defective positive stabilized boundaries: two quotient levels closed

**Argument, with exact gap-table spot checks; not Lean.** At a positive stable corner, let L=d-alpha-beta, where alpha,beta are the pure seed nil heights. The defective-boundary noncyclic case had 1<=L<=3. A zero on a stabilized stripe now gives either a projector shortcut or a vanished whole pure-column rectangle, according to whether the second entry of that row is zero or one. This closes L=3 (maximal cyclic quotient sum). At L=2 the only interior candidate is the last seed corner. Its rank-one determinants and the saturated kernel inclusions close all one- and two-stripe branches, including letters whose pure images have extra size-one nil blocks.

Parked; no PR. At binary F2 mixed rank two the remaining positive boundary case is L=1: saturated rank sum, a single nonzero cyclic quotient dimension, and eligible defects within the last two seed boundary positions. Higher mixed ranks and the unconditional DFA n-bound remain open.

## Binary F2 mixed rank two: the d+1 gate is complete

**Argument plus exact finite checks, not Lean.** The final positive stabilized-boundary branch (saturated rank sum and quotient sum one) is closed. With the noncyclic pure module regular, the saturated terminal row forces a single tail coefficient and leaves only four small local tables, each with a short word. With one extra nil dimension, the determinants force the sheared marker row into the pure-letter kernel; the only shallow case then reduces to a two-bit suffix recurrence or a direct pure product. The previously untreated four-dimensional nilpotent mixed-product corner is also checked exactly. Combining the earlier branches gives mu<=d+1 for simple normalized binary F2 carriers with either mixed product of rank at most two.

Parked; no PR. This supplies rt<=n through the existing quotient transfer when that binary F2 carrier applies, not for arbitrary finitely generated reset automata. Reopen for higher mixed ranks, carriers over other fields or the general DFA transfer; independently audit and formalize the collected rank-two proof before treating it as a mechanically verified result.

## Mixed rank three: the marker flag is sharp, and an endpoint split improves the bound

**Argument and independently replayed finite witnesses, not Lean.** For a rank-three mixed marker, all local second exterior powers share a strict flag. Three consecutive local links reduce to rank at most one, so a factor-minimal zero has at most five ab markers (at equality it starts and ends with ab). This is sharp even with the opposite mixed rank above two: a 7-dimensional binary F2 simple carrier has a five-marker factor-minimal zero of length 11, although its shortest zero has length four.

For a nonnil rank-three marker, the flag geometry shortens the padding of a first scalar defect that itself contains ab to eight letters, including when both compressed factors have rank two. Eight is sharp for padding that defect by powers of the marker; a separate 14-dimensional carrier has a unique first scalar defect with that property. With the pure-run endpoint cases this gives the unconditional carrier estimate mu<=d+9 in the rank-three mixed case. Parked; no PR. Reopen at marker-free late interior scalar defects (especially saturated pure heights) or by deleting padding through the carrier flags. The d+1 gate and general DFA bound remain open.

## Mixed rank three: late marker-free defects no longer cause the additive loss

**Argument, plus an exact sharp-delay example; not Lean.** The carrier bound improves to mu<=d+8. In fact a carrier with mu>d+7 must have first scalar defect length exactly d, and a shortest scalar defect must contain ab. The previously problematic late marker-free case is removed by the saturated kernels and by routing the cyclic, one-cell pairing through the opposite rank-two marker. If both mixed ranks are at most three then mu<=d+7: the maximal affine flag fixes one phase on each side, lowering the first scalar delay of the reverse marker to d-2. 

Parked; no PR. The next additive-loss branch is the maximal first scalar delay with reverse mixed rank at least four. Neither the d+1 carrier gate nor the general DFA n bound is settled at mixed rank three.

## Mixed rank three: maximal scalar delay no longer costs eight letters

**Argument, not Lean.** If the first scalar defect has two ab markers and the squared mixed marker has rank two, those markers must be adjacent. Otherwise the two complementary terminal differences would make the intervening word act invertibly on the squared marker's two-dimensional image. At delay d, the complete affine flags give independent letter choices on consecutive grades. At adjacent markers either changing a middle letter gives a one-marker defect of the same length, or both pure ends are already stabilized on their seeds. The remaining one-marker case is resolved by the pure nil-chain pairings. Thus maximal delay gives mu<=d+6, and the preceding reductions improve the general mixed-rank-three bound to mu<=d+7.

Parked; no PR. This removes the maximal-delay additive obstruction, not the d+1 gate. Reopen at nonmaximal scalar padding, especially a length d-1 scalar defect containing ab, or the near-terminal marker-free branch at the next tighter threshold.

## One below maximal scalar delay: one-marker and pure-prefix reductions

**Argument plus an independently checked example, not Lean.** At first scalar delay d−1, at least one mixed-projector phase is fixed. In the both-fixed case, two adjacent markers can be replaced by a one-marker defect of the same length unless a pure end already stabilizes on its seed: the two possible surplus grades cannot support both independent terminal tests. With just one fixed phase, the exact early flag lets the pure prefix grow until it stabilizes; the only possible unclosed prefix-length case would contradict the other phase being unfixed. The saturated one-marker case with both pure seed heights maximal has a direct d+6 shortcut.

Parked; no PR. The general rank-three bound remains d+7. Reopen at the one-marker case with unmatched pure stabilization or at the cost of replacing a stabilized seed end by the full pure projector. No shortest-zero counterexample is claimed.

## An unbounded gap between seed stabilization and a full pure projector

**Argument plus independent finite checks, not Lean.** The full-projector replacement cost is unbounded even in the exact remaining one-fixed-phase shape. The prefix automata for aabab a^m (m>=2) have both mixed ranks three, rank((AB)^2)=2, first scalar defect at d-1 with two adjacent markers, and initial seed stabilization after two A's while the full A projector requires m. Their shortest zero is still d. In this family a rank-one mixed prefix bypasses the pure projector altogether.

The replacement-free test for a general adjacent pair reduces to two explicit endpoint differences t,r: a one-letter kill of either suffices for d+6. Four nearby algebraic profiles defeat all four one-letter tests, but each violates stable cap on a short word. Parked; no PR. Reopen by using stable cap to control these endpoint differences, not by assuming the projector gap is bounded. The general rank-three bound remains d+7.

## Adjacent markers: a six-letter completion without a pure projector

**Argument plus an exact local replay, not Lean.** For a scalar-zero word split at an adjacent pair of rank-three markers, the two stable-seed endpoint differences cannot both survive one more mixed marker: the compression would then have a two-dimensional invertible restriction. One of the two orientations of padding by three mixed markers is therefore zero. This closes the adjacent two-marker branch at L=d-1 with mu<=d+5, including the unbounded pure-projector-gap examples. A one-letter end kill, when available, actually gives padding five rather than seven.

For a single marker, a terminal direction lying above the defect's matching prefix or suffix grade gives a short adjacent-pair substitute whenever the opposite affine cut has no unused dimension. Parked; no PR. The uniform bound remains d+7; reopen at the residual one-marker configurations or the marker-free late cases.

## One marker: a successful duplication test and two local residues

**Argument plus exact finite local replay, not Lean.** For a first scalar defect with just one ab, if the compressed product has rank two and both terminal nil pairings are nonzero, duplicating that ab produces an adjacent defect whose two endpoints are already killed by P. The total padding relative to the first defect is six. Among 480 local triples that survive the three cheapest positive power paddings with rank(P^2)=2, this duplication mechanism and its endpoint test remove 288; 128 rank-one and 64 rank-two local triples remain. The near-maximal flags give orientation conditions on the former. A finite neighborhood of one-row changes to prefix models found no candidate surviving a seven-letter arbitrary-padding check, but this is not a general proof.

Parked; no PR. The d+7 uniform bound remains. Reopen at the two local residues with the actual pure-letter kernels and affine grades, or the rank-one-square and late marker-free regimes. Local pad obstructions alone are not counterexamples to the d+1 gate.

## Asymmetric rank-two one-marker profiles are ruled out at the late delay

**Argument and exact local replay, not Lean.** For a rank-two squared marker, a rank-two local product with just one terminal bit nonzero has a forced local form. Combining it with the tight affine cuts excludes both orientations in the L=d−1 single-phase branch after the pure prefix is stabilized on its seed. When both phases are fixed, upper-triangularity of the two nil blocks disposes of the entire one-marker branch with a rank-two square, even the rank-one local product. A one-sided survival case of the remaining duplication residue also reduces to equal pure-flank lengths with a two-chain pure module and opposite letter rank at most five.

Parked; no PR. The uniform bound is still d+7. The rank-two-square one-marker additive loss can now remain only in the single-phase rank-one local product with both terminal bits one. The rank-one square and marker-free thresholds are separate; the d+1 gate is open.

## Both late one-marker survival orientations close when the square has rank two

**Argument and exact local cross-check, not Lean.** For L=d−1 and rank(P²)=2, no shorter adjacent substitute forces the early pure compressed powers to be either the stable projector or the original rank-two link. A surviving left endpoint would make the terminal row annihilate an entire cyclic pure-column space it is known to detect. A surviving right endpoint gives a row that the pure-chain triangular pairings force into ker(A), although it survives AB. Hence the whole late one-marker branch with a rank-two square has mu<=d+6. The 3x3 local replay found 16 surviving cases in each orientation, all with the required form; the contradictions use the full-dimensional flags.

Parked; no PR. The uniform d+7 bound remains. Reopen at a rank-one square and late rank-two compression, or the late marker-free thresholds. The d+1 gate remains open.

## Rank-one square: the two-fixed-phase late one-marker branch closes

**Argument and exact small-carrier checks, not Lean.** Adding the initial pure row and column to the two pure images preserves pairing rank two. The resulting dimension bound leaves at most three terminal anti-diagonals. In the last two-by-two case, a full pure nil index exceeding its seed height forces a unique terminal column by stable-cap shift tests; if neither index exceeds the seed height, invertibility of the final pairing block forces a short endpoint or a zero product of the two projectors. This closes the two-fixed-phase L=d−1, P²=E, one-marker branch at mu<=d+6. Exact checks gave maximum shortest zero lengths six and seven among the relevant normalized carriers in dimensions five and six.

Parked; no PR. With exactly one fixed phase the remaining stabilized-prefix branch requires a suffix of length at least three and both pure-projector costs to exceed their available budget; the length-three edge forces rank(B)=4 and a regular A nil chain. Uniform bound d+7 unchanged; the d+1 gate and late marker-free thresholds remain open.

## Rank-one square: the length-three single-fixed-phase boundary closes

**Argument and exact local cross-check, not Lean.** With opposite letter rank four, the length-three marker B A B has rank at most two and admits a four-letter rank-one projector. If its scalar defect is maximal, the affine flag forces A B² instead to be a rank-two marker for the original projector. The switch gives mu<=d+6, closing the stabilized-prefix suffix-length-three edge and all opposite-rank-four cases. At opposite rank five B A B is still at most rank two; a height-three nil image gives the same switch. Local tests leave eight height-two profiles for each of the two nil types, not full-carrier counterexamples.

Parked; no PR. Reopen at suffix length at least four with opposite rank at least five, first at a height-two image where the short projector costs one more letter. The late marker-free case and uniform d+7 bound are unchanged; the d+1 gate remains open.

## Opposite-rank-five index four closes by the maximal scalar flag

**Argument, not Lean.** The marker B A B has rank at most two without an opposite-rank restriction, since a larger image would force a common kernel via a finite nil restriction semigroup. At opposite rank five and projector index four, B³ either gives a short completion directly or its scalar flags are maximal. In the latter case the two kernel grades must be the only two adjacent B-advance grades. Their height-two and height-three directions force c to lie on the distinct line spanned by c+z, a contradiction. Differing short-projector columns likewise give a short defect or force c into the first column grade, where the original witness shortens.

Parked; no PR. The rank-five remainder has projector index five, equal short-projector columns, and the height-two image outside the first column grade. Higher ranks and late marker-free defects remain; uniform d+7 and the open d+1 gate are unchanged.

## The last opposite-rank-five one-marker residue closes

**Argument, not Lean.** Two rank-two compressions with the short markers B A B and B² A B force their relevant test column to agree with the true B-stable column, and the corresponding scalar delay to be maximal. In the resulting full flags there are two possible grades for the lower A-kernel vector. One would make A fix an extra quotient; the other gives a renewed first defect completed with seven letters. Thus all opposite ranks through five are short in the late rank-one-square one-marker branch. The index-four argument also excludes higher opposite rank whenever B³ has rank two.

Parked; no PR. Reopen at opposite rank at least six outside that index-four condition, or the late marker-free threshold. Uniform d+7 unchanged; the d+1 gate remains open.

## Late marker-free defects: nine-letter padding and saturated terminal profiles

**Argument and exact 3x3 replay, not Lean.** A scalar defect of length d−3 is short unless the reverse product BA has nil index four. In each of the eight hard local profiles, either Bc=0 or rA=0 permits a nine-letter completion. Thus with positive stabilized axes all nonsaturated pure-run cases are removed; the residual terminal tables require reverse rank four. A negative stabilized boundary can occur only at full pure-index saturation and a last exceptional exponent. When both seeds move it forces the dual negative boundary too, leaving reverse rank three at delay d−2, or reverse rank four and one forced interior pivot at delay d−3.

Parked; no PR. Reopen at these saturated terminal profiles or the higher opposite-rank one-marker branch. Uniform d+7 unchanged; the d+1 gate remains open.

## Marker-free delay d−2 is complete

**Argument, not Lean.** Paired terminal defects cannot yield delay d−2 in both directions: the two terminal pure powers would be invertible on a two-dimensional subspace. The remaining reverse rank-one square gives a mixed rank-one compression through the length-three words BAB and ABA. The two length-five projections from the reverse projector give padding eight, closing the marker-free delay d−2 branch. For delay d−3, the saturated reverse-index-four profiles above remain.

## Positive cyclic marker-free profiles at delay d−3 close

**Argument plus an exact five-dimensional check, not Lean.** The two hard local padding orientations cannot coexist in one exterior flag. At the extreme terminal pivots the fully cyclic pure images rule out the two orientations, respectively. If just one pure height is three, positivity would make the two letters share their stable row or column. The both-height-three edge has no candidate among the exactly enumerated normalized lifts. This closes the positive saturated case with no pure-image surplus.

Parked; no PR. Reopen at the one-dimensional surplus or the negative stabilized boundaries, or at higher opposite ranks in the late one-marker branch. Uniform d+7 unchanged; the d+1 gate remains open.

## Positive one-surplus branch: low-height ends close

**Argument, not Lean.** With the full B row image, A column height two would make u A take both zero and one on the B-terminal column. At B row height three, the terminal pivot becomes a scalar-zero product through B³ between two rank-one local factors, giving a zero word at d+6. In the remaining height range the two first pivots must use the same eta padding form; the early A-column span contains the difference B V_(beta−2)+V_(beta−1), with one further terminal coefficient forced zero.

Parked; no PR. Up to transpose, reopen at B row height at least four and A column height at least three with one extra A coordinate, or at negative stabilized boundaries. Uniform d+7 unchanged; the d+1 gate remains open.

## Negative stabilized boundaries at delay d−3 close

**Argument plus an exact five-dimensional check, not Lean.** In the paired high-height branch the central defect forces A(v_B+h_B) to equal the terminal marker column. Stable cap on the two terminal pure powers then forces both A^a(v_B+h_B)=0 and its nonzero terminal value. The asymmetric low-height and fixed-seed ends are short or contradictory by pure rank-two markers and an exact affine flag. The remaining five-dimensional paired edge has no candidate meeting the first-defect tests.

Parked; no PR. Only the positive one-surplus higher-height profiles remain in the marker-free d−3 branch. The higher opposite-rank one-marker branch is separate. Uniform d+7 unchanged; d+1 remains open.

## The last marker-free profile closes by its stable-column plane

**Argument, not Lean.** Neither hard rank-two form can have the stable column in its image: for the second orientation that would make its restriction to the image invertible. At the forced positive-surplus terminal pivot, the image of Pw is contained in a two-dimensional plane containing the stable column. This closes the last marker-free branch at the d+6 threshold. Only the late high-rank one-marker branch still prevents uniform d+6.

Parked; no PR. The remaining obstruction is the late high-rank one-marker branch, not a marker-free case. The d+1 gate remains open.

## Opposite rank six: projector index five closes

**Argument, not Lean.** In the late single-phase one-marker branch, two rank-two column tests constrain the stable-column difference to low affine grades. Nil-chain independence forces those columns to coincide for opposite rank six and index five. In the resulting maximal scalar flag, the consecutive B-advance interval cannot accommodate the three A-kernel grades and the extra killed line. This closes index five; the height-three index-six residue now has either no stable-column difference or only the pure terminal direction.

Parked; no PR. Reopen at opposite rank six and index six, or higher opposite ranks. Uniform d+7 unchanged; the d+1 gate remains open.

## Opposite rank six closes at full projector index

**Argument, not Lean.** A shifted stable column would force an impossible low grade for the terminal direction and its A-image, using the rank-two words B²P, PB² or PB³. With the true stable column restored, maximal scalar flags reduce the B-advance interval to one surviving arrangement. Its terminal pure tail has a rank-two projection killed by the three-letter marker, giving seven-letter padding. This closes all opposite ranks through six in the late one-marker case.

Parked; no PR. Reopen at opposite rank at least seven. Uniform d+7 and the d+1 gate are unchanged.

## The unshifted stable column closes at every opposite rank

**Argument, not Lean.** In the last late one-marker branch, if the short marker and the opposite pure letter have the same stable column, the pure-column scalar has maximal delay. Its consecutive B-advance interval leaves at most two exceptional image grades. They reduce to three displayed terminal-tail patterns, including a nonregular chain with a separate killed line. In each, the same rank-two test yields seven-letter padding. The conclusion does not require a regular Jordan chain.

Parked; no PR. The obstruction to uniform d+6 is now the shifted stable column Bv distinct from the pure B-stable column at opposite rank at least seven. Reopen by controlling that difference in the original scalar flags. The proven uniform rank-three bound remains d+7; the d+1 gate and the DFA problem are open.

## The final shifted-column obstruction closes

**Argument, not Lean.** In the late one-marker branch the original scalar and the scalar at Bv agree through length d−2. The exact first affine cut therefore puts B(Bv−v) in the old two-dimensional column grade. If Bv is not B's stable column, this forces the nonzero line ker(B) intersect P(ker u) into grade at most two. But every iterate of the A-killed marker direction then has its A-image in that very line. Starting outside grade one, its B-iterates must strictly advance until nilpotence, a contradiction. The proof also gives a short independent check of the stabilized-prefix step and the exclusion of first defects ending in B.

Combining the recorded arguments for the other delay/rank cases gives the uniform **d+6** bound for the binary F2 normalized simple stable-cap-one carrier with an AB product of rank three. This is the existing case split closed by written argument, not a Lean-verified theorem; the d+1 carrier gate and original DFA problem are still open. Parked; no PR. Reopen at independent integration of the d+6 proof or a route that cuts padding towards d+1.

## A five-marker shortest zero has a repeated end marker

**Argument and exact finite replay, not Lean.** For binary F2 mixed rank three, a factor-minimal zero with five AB markers starts and ends with AB. For a *shortest* zero, jointly replacing its four gap maps by permutations of retained gap slots and arbitrarily many empty slots gives a stronger condition: it begins with ABAB or ends with ABAB. The two overlapping three-marker end factors both have rank one. When (AB)^2 has rank two, there are at most two nonempty gaps, with seven possible empty/nonempty patterns. A row-based replay independently reproduced the 600 surviving local profiles of the column-based test.

The earlier length-eleven factor-minimal example survives these particular local shortcuts even though its full carrier has a four-letter zero. Thus the local profiles are not counterexamples to d+1 and the test cannot replace a full shortest-zero argument. Parked; no PR. Reopen by coupling the two rank-one end factors to the pure A/B flag lengths in the surviving profiles. The uniform d+6 bound is unchanged.

## Reverse ranks and shared pure-run budgets in the five-marker case

**Argument and exact finite replay, not Lean.** A five-marker shortest zero forces A, B and BA to have rank at least four when AB has rank three. If (AB)^2 has rank two and (BA)^2 has rank two, the only surviving five-marker shape, up to reversal and transposition, is Q X Q Y P with P=AB and Q=P². The reverse rank forces the nil row of Q to be killed by A. For X=B^s A^t and Y=B^q A^p, a single block-triangular rank test then counts both B runs in rowim(B), and both A runs in im(A): s+q<=rank(B)+3 and t+p<=rank(A)+3. It does not pay the two runs from separate copies of those spaces.

The reversal and weight-preserving end switches were checked on the 600 local profiles; the length inequalities are hand arguments. The sum of the bounds is still too weak for d+1, and profiles with higher reverse-square rank remain. Parked; no PR. Reopen by tightening the last three untested scalar grades or coupling the row and column budgets.

## Exact paired delays in the alternating five-marker branch

**Argument, not Lean.** In the alternating branch with both mixed squares of rank two, the three unchecked scalar grades on the right now close. The rank-one compression implies that an early nonzero rZv kills both columns of (AB)^2 under u+r; multiplying by PA then gives a shorter zero or a shortest zero with five markers but the wrong end. Both paired delays are exact and both have only marker-free first witnesses. A single prefix/suffix block has rank |X|+|Y|; the pure-run bounds tighten to s+q+1<=rank(B) and t+p+dim R_0<=rank(A), where R_0 is the B-orbit of r restricted to im(A) over the shared B range.

Thus a remaining d+1 overrun in this branch must have dim R_0<=10, with the same ten-unit allowance for the other rank slack. The uniform d+6 bound is unchanged. Parked; no PR. Reopen by analyzing the shared orbit in that bounded-slack regime or addressing the higher reverse-square rank.

## Five markers: permitted gap replacements and the scalar frontier

**Argument, not Lean.** In the one-ended alternating branch with both mixed squares of rank two, either there is a shortest zero with at most four markers, or the first stable scalar defect lies at least two letters past the combined gap length, and at equality it is marker-free. The first gap is automatically a witness for the right-hand scalar as well, so the right gap is no longer than the left. The right gap can be replaced by the left at equal lengths; at length at most two this gives a four-marker word. With unequal lengths the same reduction works for a right gap of local rank two and length at most two. Every nontrivial cyclic rotation of the alternating word has rank one, so literal rotation alone cannot give a zero.

Parked; no PR. This removes the indicated short-gap profiles from an essential five-marker shortest word, not the long gaps or the local-rank-one short right gap. The d+6 bound and d+1 target are unchanged.

## Active factors cost three times their local rank in an overrun

**Argument, not Lean.** For binary FG, use a nonconstant letter-periodic idempotent E and the minimum nonconstant state rank h of its local sandwich monoid. If rt>n, every simple factor active at a corresponding minimum idempotent F has dimension at least 3k, where k is its F-image dimension, and at least 3k+1 when h>=3. The key is that an internal factor of a factor-minimal zero needs rank at least twice the positive minimum. At the equality dimension, a letter of rank 2k cannot occur twice internally, by zero-primality applied to the intervening stable product.

Thus **rt<=max(n,3n−9h+10)** for h>=3. If an applicable trivial-character carrier has a binary mixed product of rank at most three, **rt<=n for h>=4**: for h>=5 use the field-independent d+10 padding, and at h=4 use the recorded F2 d+6 argument. This is a direct DFA bound in that regime, not a proof for h=2 or arbitrary mixed ranks. Parked; no PR.

## State-cell transfer and a bounded post-switch support for h=2

**Argument and exact small examples, not Lean.** Intersect the components of the E-image pair graph with the state classes that agree after every qE. If there are c components and b nonempty cells, the carrier bound transfers with state budget b−c, rather than just dim(H). The increase includes the cycle rank of the component/observation incidence graph. An exact 16-state binary FG example with local state rank two has cycle rank five, all counted by the improved budget.

For the applicable mixed-rank-three F2 carrier with hand bound d+6, a DFA overrun would require the unused state budget, off-chain prefix components, and surplus merges outside one longest suffix pair forest to sum to at most four. In the meet quotient, the graph of nonconstant AB-images of components then has rank at most seven, supported on at most fourteen vertices. Parked; no PR. Reopen by combining those bounded post-switch vertices with the long pure corridors. The full n-bound remains open.

## Weighted gap compression: two profiles still need long runs

**Argument and exact prefix replays, not Lean.** At local state rank two, the pair signatures after a rank-three AB switch have at most seven nonzero continuation types; the exact shortest-zero calculation can use sixteen subspace nodes with gap lengths as edge weights. Those weights cannot be replaced by a fixed length cutoff. For the one-forbidden-word DFA for (AB^(m+1))^3 AB, only three live signatures remain after AB and there are just two gap actions, yet each of its three shortest-zero gaps has length m.

For exactly the two profiles in that example (reset to the first of three live signatures, or shift once towards zero), full-rank Hankel differences pay for the weight. A pure shift gap gives mu<=d+1; more than one shift cell gives mu<=d; the unique mixed shift cell gives mu<=d+2 by the reverse scalar delay. The last possible overrun in this two-profile case has maximal reverse delay. Parked; no PR. The full mixed-rank-three d+6 bound is unchanged.

## Marker-anchored zero language closes the two-profile branch

**Argument and exact small replay, not Lean.** The two profiles (reset to the first live state, or shift towards zero) give the exact zero ideal generated by AB–gap–AB–gap–AB–gap–AB with three shift gaps. Pure B padding on the left and A padding on the right cannot introduce such a factor. The cross-projector scalar therefore detects the actual zero language and gives **mu<=d** in the entire two-profile branch, including the unique mixed cell where the previous argument left d+2.

More generally, in mixed rank three it suffices that the two stabilized boundary probes detect every nonzero product of at most three local links (including the empty product), with a nonzero stabilized corner. A verified 15-dimensional three-profile carrier fails at two links despite every single gap scalar being positive; its smallest zero is not an overrun. Parked; no PR. General d+6 remains unchanged. Reopen at actual boundary probe failures rather than larger two-profile tables.


## Exact gap-table realization and a sharp one-letter boundary cost

**Argument and exact matrix replays, not Lean.** The mixed gap table alone determines the carrier dimension and the exact shortest zero, including unsuccessful stabilized boundary probes. A block Gram formula gives a converse realization and a weighted rank charge on each pure-letter phase. With both pure gap axes equal to the stabilized rank-one profile, the d+1 gate follows except if the earliest scalar zero has length exactly d and every shortest witness has a local rank-two product detected on each side separately. A 17-dimensional carrier with these pure axes has an earliest scalar defect at 17 and its shortest actual zero at 18, so the one-letter boundary cost cannot in general be dropped. The full zero-language Hankel rank also need not stay within d+1 (31 on the earlier dimension-15 example).

Parked; no PR. Reopen at the exact-maximal scalar flag with two surviving local directions, or at pure axes with genuine perturbations. The general mixed-rank-three d+6 and the original DFA question are unchanged.


## Maximal scalar delay with one inner mixed gap closes

**Argument and exact finite checks, not Lean.** In the pure-axis rank-one regime, assume d is the first cross-projector scalar zero and that an actual zero requires more than d+1 letters. The exact affine flag makes all length-d scalar witnesses a product of allowed letter choices. If a witness has one inner gap, only one letter at the central B/A boundary can be flexible. The two pure nil chains then have a single nonzero corner moment, or two consecutive antidiagonal moments. The resulting gap profiles and their stable-cap-one constraints force one of the one-letter boundary completions to vanish, a contradiction.

The only remaining possible overrun here has two inner gaps of rank two, with all single-gap scalars positive. Their ordered local maps reduce to five normalized pairs after excluding the reversed and cheaper repeated alternatives (three at equal weights). A 40,000-table seeded check found no tight two-sided rank-two witness, but does not exclude those pairs in arbitrary weighted tables. Parked; no PR. Reopen by charging the extra local directions of those pairs against the at-most-three slack in the exact phase ranks. The unrestricted carrier and original DFA bounds are unchanged.


## Polynomial phase ranks exclude the witness deviation span

**Argument and exact finite checks, not Lean.** The two nil phase dimensions are exactly the maximum degrees of minors in two polynomial block arrays of the centered gap table. In particular a nonzero bivariate determinant gives simultaneous rank lower bounds in the two coordinates. For each of the five remaining pairs, the two witness deviations are simultaneously equivalent to diagonal masks. This excludes any overrun whose whole table lies in their two-dimensional span, with arbitrary locations and weights. It also excludes arbitrary further deviations if the witness cells alone lie on a supporting line of the support. More generally any remaining overrun requires a singular polynomial determinant or an unbalanced earlier transverse boundary direction.

Parked; no PR. The degree test excluded all surviving rank-two witness trials in the seeded and cancellation-targeted scans, but the degree threshold itself is not yet proved for arbitrary tables. Reopen by ruling out the required determinant cancellations or exploiting the exact rectangular minor degrees when the square determinant is weak. The unrestricted carrier and original DFA bounds are unchanged.


## Boundary support is bounded, and neutral tails are confined to strips

**Argument and exact small profile checks, not Lean.** The remaining pure-axis overrun needs both the incoming and outgoing boundary spans to be two-dimensional, and a cell active on both boundaries. Otherwise the gap determinant factors and the previous phase-degree bound excludes it. The total rectangular slack must be two or three. All boundary-active cells then lie in two downward triangles of radius at most three, hence at most twenty cells in a common rectangle of coordinate width at most six. Every other deviation is in a single fixed nil rank-one direction. An exact rectangular minor forces a neutral cell in a column without active cells to have B exponent at most two; dually for a row without active cells.

Parked; no PR. For the remaining phase-rank obstruction the support can be reduced to finite affine degree comparisons, with bounded-memory linear equations on at most two neutral strips where a coordinate is small. That reduction has not been exhausted. The unrestricted carrier bound and original DFA question are unchanged.


## The pure-axis rank-one case closes by exhaustive phase feasibility

**Argument and exact enumeration, not Lean or independent replay.** In the binary F2 simple normalized stable-cap-one carrier with rank(AB)=3, if both stabilized margins and both pure gap axes are the same rank-one profile, **mu<=d+1**. The bounded boundary-cell search tested 35,627,884 active assignments. Neutral-independent rectangular rank completion left 876 assignments; exact linear phase constraints reject every one, including all neutral completions in the unbounded one-small-coordinate strips. The log gives the finite coverage and separate replay counts.

Parked; no PR. This closes the pure-axis subclass, not the general mixed-rank-three carrier or DFA question. Reopen at genuinely varying pure axes, and independently replay the enumeration before citing as a verified external result.


## Rank-one turns separate the pure axes from the stable margins

**Argument and exact matrix replays, not Lean.** If ABA and BAB have rank at most one and both stabilized margins are a common nonzero rank-one profile, the carrier has mu<=d+1 without assuming the pure axes are constant. In a putative overrun the maximal-delay affine flag forces the pure axes to equal the stabilized ones, so the preceding theorem applies. With genuinely varying margins the same rank-one turns give the unconditional subclass bound mu<=d+4; both pure-axis scalars must stay positive in an overrun. If there is a shortest anchored cross-scalar defect, any remaining variation takes just one step on either margin.

A simple exact example with ranks(AB,BAB,ABA)=(3,1,1) and constant pure axes has a varying stabilized margin. Its first cross-scalar defect is uniquely unanchored, and direct two-sided centering creates an invertible local link. It therefore rules out identifying or subtracting the varying margins as a general reduction. Parked; no PR. Reopen at the unanchored first defect, the one-step margin case, or the zero cross-corner. The original DFA problem remains open.


## Exact four-seed delay sharply restricts the varying-margin residue

**Argument and exact example replays, not Lean.** A zero stable cross-corner now gives mu<=d+3 directly. Any possible d+4 residue has first four-seed delay d−2, an exact leading-letter product language, positive stable cross-corners in both orders, and no first diagnostic word with more than five runs. First/last digit choices also force some stable row and some stable column to be reachable from the short rank-one seeds in at most one pure step.

For a two-run minimum diagnostic the fixed switch reduces to a zero stable corner. If the switch can shift, a d+4 residue forces, up to letter exchange and reverse-transpose, the exact ranks rank(B)=q+4, rank(A)=p+1, rank(BA)=3 and pure exponents q+4,p+1 for the minimum word B^q A^p, with p>=4. Parked; no PR. This narrows the varying-margin residue but does not improve the unconditional d+4 for the whole rank-one-turn subclass.


## The exact two-run residue closes

**Argument, not Lean.** In the varying-margin rank-one-turn subclass, a d+4 overrun cannot have a two-run minimum four-seed diagnostic. In the flexible-switch saturation, the image of A is exhausted by its stable column and the single pure nil column chain. This forces a cancellation in the original gap map, giving an actual zero of length d+3.

A possible d+4 overrun now has only three-to-five-run minima and at most three flexible positions in their exact product language. For a minimum A^i B^j A^k with saturated outer runs, the minimum middle rank rank(B)=j+1 forces d+2 unless j>=4 and rank(A)=i+k+3; in that residue the minimum word is unique. Parked; no PR. Reopen at the three-run middle-rank cases or the remaining four/five-run patterns. The unconditional d+4 for this subclass and the original DFA bounds are unchanged.


## All exact three-run diagnostics are excluded

**Argument, not Lean or independent review.** A possible d+4 overrun cannot have a three-run minimum four-seed diagnostic, for any rank or stable exponent of the middle letter. After saturating the two outer runs and naming the longer one i, the nil part of A^(i+2) is supported on the two pure endpoint chains. The stable-cap-one compressions of A^(i+2+h) B^j force that entire nil part to vanish, so the same defect is completed by an actual zero of length d+3.

Parked; no PR. Only four- and five-run first diagnostics remain at the d+4 gate; the unconditional d+4 subclass bound and original DFA problem are unchanged.


## Four-run reduction with a fixed final B

**Argument, not Lean or independent review.** For a first diagnostic A^i B^j A^k B^ell with two AB positions, both A-to-B boundaries are fixed. If the final B is fixed and i>=k, the exact flag rules out a d+4 overrun, including both choices of central-switch flexibility. Large A powers put the remaining output in the pure endpoint chains; when i=k a single extra row can remain, but the middle B power sends its additional part into the closed initial B flag. Two stable-rank compressions give an actual d+3 zero. Reversal with letter exchange gives the dual exclusion.

The middle link on the rank-three AB space has rank two and its square has rank one even without these outer-length and final-digit hypotheses. Parked; no PR. Reopen at shorter outer runs, an unhandled flexible endpoint, the orientation with only one AB position, or five runs. No change to the unconditional d+4 or the original DFA bound.


## All four-run minima with two AB markers are excluded

**Argument, not Lean or independent review.** The middle link and its products force every strictly shorter gap in the middle rectangle to have rank one. This excludes a flexible boundary digit at either end by a zero of length d+3, together with the previous long-outer-run result. With both endpoints fixed and both outer runs short, every local gap has a restricted three-dimensional form. The first middle link maps the complete entrance space to one line, and the complete exit space annihilates that line. The resulting actual zero has length d.

Parked; no PR. At the d+4 gate only five runs or the four-run orientation with two BA markers and rank(BA)>=4 remain. The unconditional subclass bound and original DFA question are unchanged.


## Five-run minima reduce to the reverse four-run orientation

**Argument, not Lean or independent review.** With first digit fixed in the orientation A^i B^j A^k B^n A^ell, local three-dimensional products rule out the problematic row of the middle link and constrain the full A^i P entrance to a plane. The two links and final rank-one turn then give an actual zero of length d+2. If the first digit is flexible, changing it gives a reverse four-run minimum; no separate five-run remainder is needed.

Parked; no PR. The only remaining way to have a d+4 overrun is a reverse four-run minimum B^i A^j B^k A^ell with rank(BA)>=4. The unconditional subclass bound and original DFA question are unchanged.


## Rigid reverse four-run minima are excluded

**Argument and exact local enumeration, not Lean or independent review.** If every digit of the first reverse four-run diagnostic is fixed, any secondary stabilized margin direction is orthogonal to the principal opposite direction and can occur on at most one side. This restricts the local witness to three pairs. The determinant of the fully centered gap series factors in each case. Its separate B and A degrees force a rank sum at least one above Sylvester's upper bound, excluding the rigid case.

Parked; no PR. Reopen at flexible reverse four-run minima with rank(BA)>=4. The unconditional subclass bound and original DFA question are unchanged.


## The rank-one-turn bound improves from d+4 to d+3

**Argument and exact local enumeration, not Lean or independent review.** All flexible reverse four-run minima are excluded. With fixed endpoint letters, the exact shifted margin profiles and finite local matrix checks yield factored centered determinants with B/A degrees exceeding the rank budget. With a flexible endpoint, the forced entrance has the exit's first column in its kernel, so the two-link product has rank at most one and gives a d+3 zero.

Combining the run exclusions proves mu<=d+3 for the binary F2 simple normalized stable-cap-one carrier with rank(AB)=3 and rank(ABA),rank(BAB)<=1. This is one unit off the previous subclass bound, not a proof of d+1 in that subclass, the arbitrary mixed-rank-three bound, or the original DFA problem. Parked; no PR. Reopen at independent verification of the assembled case split, or at the d+3 and d+2 residues.


## Coarsening the cell padding transfers d+3 to more DFAs

**Argument, not Lean or independent review.** A congruence between the component/observation meet and the full observation can be used at both ends: first bring states into one block of its join with the component partition, then use the same carrier zero, then merge one class of the chosen congruence. For a prescribed suffix exponent the observation by all translates of that pure power gives the coarsest eligible congruence. Both binary anchors can be mixed when their periodic images are two-point and active on the same simple carrier.

In an explicit finitely generated binary family with carrier ranks (AB,ABA,BAB)=(3,1,1), both conventional pure paddings have zero budget savings; the coarsened transfer saves arbitrarily many letters, two or more as needed for rt<=n from the d+3 carrier bound. Separately, an applicable anchor with at least four periodic states already gives two dimensions of state-cell slack. Parked; no PR. The original general DFA question remains open.


## One-dimensional state slack is a single post-switch overlap cycle

**Argument; exact replay of the corrected padding example, not Lean or independent review.** In the common two-point-anchor case with D=d+1, the invisible line is killed by both letters and contains no state-pair vector. After a rank-three AB switch, B is injective on every state support component. If the cell-space AB image has rank four, the invisible line is exactly the unique cycle in the bipartite incidence of those components with their B-images. A connected five-cell support is therefore impossible. A connected B-image with all support components pairs makes every local link rank at most one.

**Correction to the preceding example:** the forbidden word is ABBAABBAABBAAB (length 14), with A-periodic live prefix A and live BAB image AB. The previous spelling introduced an extra live AB image. The corrected family has ranks (AB,ABA,BAB)=(3,1,1) and the stated padding gain; exact replay checked t=1,2,3,4. The transfer statement itself is unchanged. Parked; no PR.


## Shorten the exact reverse-four-run state residue on the stabilized gap rays

**Argument and exact local enumeration, not Lean or independent review.** An aligned stabilized pure flank needs only one extra letter if its gap maps have rank one. More generally, failure of both short completions of an exact reverse-four-run diagnostic produces a rank-two pair on two stabilized rays, even if its original two links have rank one. The rigid flags force the same determinant obstruction on the rays. A flexible endpoint digit also excludes a survivor directly. With one-dimensional state slack and small split post-switch support, exact geometry excludes both central-shift ray pairs; for a fixed central switch it excludes equal-column pairs, leaving only a possible shifted right secondary margin.

Parked; no PR. Larger split supports have explicit compatible local survivors; shorter-delay, two-run, and the noted right-secondary branches remain. The arbitrary DFA bound is unchanged.


## The right shifted ray closes unless its secondary direction persists

**Argument and exact local enumeration, not Lean or independent review.** In the smaller split supports, the remaining central-fixed, right-secondary reverse-four-run case also closes when the shifted right column is constant. The two possible boundary columns force two opposite rank-two ray pairs, yet the four-map stable-cap check is empty. If the secondary direction persists at the last shifted middle B exponent, the high and low exits differ and this argument no longer applies.

Parked; no PR. The original DFA and the remaining two-run, shorter-delay, and larger-support cases are unchanged.


## The exact reverse-four-run obstruction is removed at d+2

**Argument and exact local enumeration, not Lean or independent review.** The two stabilized rays, their shifted binary margins and the centered rank charge exclude every exact reverse-four-run minimum at mu>d+2, without state geometry. A persistent secondary coefficient actually makes the relevant exit collapse. In the central-flex case an exact shift relation makes the centered determinant zero, contradicting the only compatible nontrivial margin profile. The three-run case also closes unless its singleton flexible endpoint yields a two-run minimum.

**Scope correction:** the earlier state-support B-injectivity argument requires Pb=Pc (automatic for the exact fixed-last-A words it was applied to), or independent injectivity. It is not automatic for arbitrary shorter delays. Parked; no PR. The remaining two-run and shorter-delay branches, and the general DFA bound, are not established.


## Only the one-slack delay remains at d+2

**Argument and exact local enumeration, not Lean or independent review.** All exact maximum delays L=d-2 are excluded at mu>d+2 in the normalized binary rank-three, rank-one-turn subclass: the two-run branches use a last nil-power compression, and the longer branches use two marker grades and the full entrance/exit spans. The final six-run symmetric local survivor gives an explicit L+3 zero. This is an exact-delay theorem, not a new unconditional carrier upper bound.

Parked; no PR. The remaining branch is L=d-3 (L<=d-4 is already short by direct completion); reopen at control of up to one extra dimension in the short prefix and suffix flags. General mixed rank three and the original DFA bound are unchanged.


## The one-slack flags have at most one paired choice

**Argument, not Lean or independent review.** At L=d-3 independent leading digits can fail only when the two unique double grades are aligned. Then a nondegenerate two-by-two table controls two adjacent digits and all other positions remain independent. The aligned two-step switch of a two-run boundary closes, including singleton base exponents. Six runs already give a short one-sided completion at this delay.

Parked; no PR. The first unresolved transfer is the one extra pure-chain direction after a nonadvancing step. It can be invisible to all first diagnostics while contributing to a stabilized margin; the exact flag argument does not rule it out. The original DFA bound is unchanged.


## Near-delay reverse two-run pure tails

**Argument, not Lean or independent review.** Every reverse two-run diagnostic at L=d-3 with fixed endpoint letters closes even when one early pure flag contains an invisible direction. The proof tests the last nil power against an almost-full column span; an invisible terminal direction with both actions zero contradicts simplicity. This includes flexible central switches and hidden first grades. A flexible endpoint instead gives a three-run minimum.

Parked; no PR, and the unconditional carrier and original DFA bounds are unchanged.


## Reduce the one-slack delay to three through five runs

**Argument, not Lean or independent review.** The endpoint-fixed two-run minima now close in both orientations, including the flexible central switch and the invisible first grade. Flexible endpoints give a three-run minimum. The detailed log also replaces one unnecessary probe-independence step in the preceding reverse-switch argument by a direct short zero.

Parked; no PR. Reopen at the extra flag direction in a three-, four-, or five-run minimum. The unconditional carrier and original DFA bounds are unchanged.


## A late one-dimensional residue in the three-run case

**Argument, not Lean or independent review.** With a regular initial and middle flag and the right pure chain truncated, sufficiently unequal outer lengths give the short word. The balanced lengths also close if the extra late row sends the annihilator of the pure suffix flag into the initial pure span; this includes a late AB image and an invisible first exit. A surviving last-power term need not vanish: the balanced proof instead kills it between two adjacent pure powers.

Parked; no PR. The visible first-exit correction, earlier double grades, and the remaining four- and five-run cases are not settled.


## The visible first exit closes in balanced and adjacent cases

**Argument, not Lean or independent review.** With the same regular initial and middle flag, equal outer lengths, and a stable right B anchor, Sylvester equality excludes the one longer A terminal mode. Two consecutive pure powers then give the zero on one of the two sides even though the first of them need not be rank one.

Parked; no PR. At adjacent lengths a three-dimensional compression rules out the extra terminal term and recovers the same budget. Earlier flag exceptions and the four- and five-run cases remain.


## An early invisible direction can be absorbed before the middle run

**Argument, not Lean or independent review.** For an early double grade at least two positions before the first switch, its opposite-letter orbit dies after two further steps. Even at middle length two its last image belongs to the tested lower flag, so the compressed product still forces the needed short zero.

Parked; no PR. The unaligned grade just before the first switch also closes by the rank-one turn. The remaining switch and middle-run exceptions are not established; four and five runs also remain.


## Near three runs: central double grades and coefficient traces

**Argument, not Lean or independent review.** In the middle-run double-grade branch, trace and determinant on the nil compression force all coefficient tests once the last power is in the initial pure span. In the equality case with one extra B rank, the two opposite nil tests have incompatible last nonzero powers, allowing the remaining powers to be allocated within budget. The first middle grade is also excluded in the anchored case, with either one or two pure-tail vectors.

Parked; no PR. Reopen at the outer-switch double grades, unstable anchors or four/five runs. The general carrier and DFA bounds remain unchanged.


## Forward four runs close except a hidden singleton endpoint

**Argument and exact local matrix checks, not Lean or independent review.** The rank-three marker bounds the gap phases even with a double grade. For truncated flanks the two bad late matrices cannot coexist in the stable-cap semigroup. For a surviving pure tail, adding one initial B tests just the required entrance phase. The same method handles a hidden first grade if the corresponding outer run has length at least two.

Parked; no PR. Endpoint changes reduce to three or five runs. The hidden singleton, reverse four, and five runs remain, as does the general DFA bound.

## The hidden singleton forward-four endpoint also closes

**Argument and exact local matrix checks, not Lean or independent review.** Its hidden row has a forced two-step entrance into the visible B-chain. Short exits see a fixed A phase after adding one letter; long exits have a zero middle local row. Together with the preceding result this disposes of all fixed-endpoint forward four-run minima at the target length.

Parked; no PR. The reverse four, five, and disturbed outer three-run cases remain.

## Near five runs close even with a hidden singleton

**Argument and exact local matrix checks, not Lean or independent review.** The three-coordinate cap forces a common entrance plane. An initial B selects the required phase; in the hidden singleton case the earlier second rows determine the later top rows, so the same plane follows by induction. The one-letter saving is within the target budget.

Parked; no PR. Five runs now reduce to reverse four or at most three runs; the general carrier and DFA bounds are unchanged.

## Reverse four: three rigid one-slack margin regimes close

**Argument and exact local matrix checks, not Lean or independent review.** The centered rank charge reaches the new budget only at coincident phase cells or incompatible margins. This handles regular margin flags, a strict interior double with a regular opposing cut, and a hidden first singleton whose drift cancels on centering.

Parked; no PR. Reopen at disturbed pure flank cuts, simultaneous disturbed central margins, or the shifted one-slack profiles. The general carrier and DFA bounds are unchanged.

## Reverse four: the central switches and rigid hidden endpoints close

**Argument and exact local matrix checks, not Lean or independent review.** The aligned two-step and ordinary one-step central switches close with regular pure flanks. The rigid central-cut case also closes even with two disturbed margins, as does a hidden first endpoint with a long outer run.

Parked; no PR. Reopen at the later pure-flank doubles: a blocked pure tail can contribute a suffix-sum of local phases, not the regular margin. The disturbed outer three-run cases and the general carrier and DFA bounds remain open.

## Reverse four: rigid, endpoint-flexible, and a paired outer switch

**Argument and exact local checks, not Lean or independent review.** All rigid reverse-four minima close, as do flexible endpoint digits. A two-step outer switch with fixed central boundary also closes: once the early row vanishes, its phase polynomial supplies the required degree.

Parked; no PR. Reopen at a flexible internal outer boundary combined with another disturbed phase, especially an aligned outer switch plus independent central variation, or at the remaining disturbed outer three-run cases. The general carrier and DFA bounds are unchanged.

## The combined paired outer and central switch closes

**Argument and exact local checks, not Lean or independent review.** The former six-link survivor forces two short phase polynomials. Their centered determinant has a highest coefficient beyond every clipped corner contribution, so the paired outer shift still exceeds the rank budget.

Parked; no PR. Reopen at unaligned flexible internal outer switches with disturbed margins, or at the remaining disturbed outer three-run cases. The general carrier and DFA bounds are unchanged.

## Reverse four is exhausted at the one-slack delay

**Argument and exact local checks, not Lean or independent review.** The last fixed-central shift case is excluded by coefficients that lie below the clipped corner degrees, using the original and shifted witnesses. Together with the disturbed-flank and paired-switch branches this removes reverse four from the target inequality.

Parked; no PR. Reopen at the disturbed outer three-run cases. The general carrier and DFA bounds remain unproved.

## Three-run fixed endpoints close; flexible endpoints need a separate audit

**Argument and local exact checks, not Lean or independent review.** The fixed-endpoint three-run proof now incorporates the last-middle double, shorter pure tails, and short-sided completions. The audit found a separate endpoint-toggle cycle with two runs; the strict-opposite, fixed-central reverse-two case is now treated directly.

Parked; no PR. Remaining cases have flexible endpoints with another switch or a nonstrict opposite prefix, or a long variable outer run. The general carrier and DFA bounds are unchanged.

## Flexible endpoints with regular opposite phases

Hand arguments and exact local checks, not Lean or independent review. In the near-delay branch, the long flexible first digit with regular opposite phases (including a visible unaligned first double) and the moving central two-run cut with a regular first flip close. Parked, no PR and no unconditional bound change. Reopen at an aligned first pair, a nonstrict opposite prefix, or a simultaneous disturbed flexible singleton.

## Aligned first or last pair at a long flexible end

Hand proof, not Lean or independent review. In the near-delay three-run branch the first AA/BB pair (and its reflected last-pair case) now closes, for either relative flank length. The two early B-image rows force exact rank and incompatible image/kernel containment. Flexible short ends and disturbed later/opposite phases are still open. Parked; no PR or unconditional bound change.

## Fixed middle cut with two regular flexible ends

In the near-delay two-run branch, a fixed middle cut with both endpoint digits flexible and regular first two grades on either side now closes, even with later disturbed flags and nonzero pure tails. Hand proof, not Lean or independent review. Parked; no PR or unconditional bound change. Reopen at a moving cut with flexible ends, or an exceptional first/second grade.

## Two-run minima with two flexible ends close

The near-delay two-run case with both endpoints flexible now closes: a low fixed digit on each side forces a rank budget that prohibits moving the middle cut, and the exceptional-grade fixed case uses a B-invariant test span to force a common kernel. Hand proofs, not Lean or independent review. Parked; no PR or unconditional bound change. The residual two-run cut has just one flexible endpoint and an exceptional opposing action or a moving center.
