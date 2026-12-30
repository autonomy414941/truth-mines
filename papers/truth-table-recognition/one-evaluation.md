# Exact recognition using one batch evaluation and sparse corrections

Research argument, 2026-12-30. This is a conditional upper bound and a magnification implication. It is not an unconditional separation. [Notation and raw-sample counterexample](README.md)

## The general theorem

Let L=2^n. A class of tables has descriptions of W=2^{o(n)} bits and a deterministic polynomial-time point evaluator in n+W. Validity is also decidable in polynomial time. Polynomially many additional bits in n+W of common parameters are allowed, supplied explicitly to these algorithms. Equivalently one may use a common point-evaluation circuit and validity circuit of size poly(n+W), supplied as nonuniform advice. The evaluators may be defined arbitrarily on invalid codes. Denote by E∧ and E₂ the costs of a circuit taking a variable description and producing all L entries simultaneously in the two respective bases.

Assume NP ⊆ P/poly. There are nonuniform circuits deciding exact class membership on **all** input tables and returning a valid description on members, at costs

    C∧ ≤ E∧ + L + o(L),
    C₂ ≤ E₂ + O(L (1+log(2+W/n))³).

The first bound uses a free-XOR sketch. The second uses an explicit tree of position lists. In the first bound the o(L) can be taken O(L^{1−γ}) for some fixed γ>0 depending on the polynomial exponents. In both bounds only one batch evaluation is performed. The result is for search for a witness, without a requirement to return the lexicographically first. Additional polynomial-hierarchy conditions on the returned code, such as minimality of the gate count among all equivalent codes, can be imposed at the last step when witnesses still exist.

### Small search subroutines

Under the assumption, each fixed level of the polynomial hierarchy has polynomial-size circuits. Induct on levels, replacing calls to a lower predicate by one circuit per needed input length. An NP query with the collection of circuits supplied as explicit inputs has polynomial-size circuits by assumption. Hardwire that polynomial amount of advice. Complementation and polynomially many sequential adaptive queries preserve polynomial size. Searching for polynomial-length witnesses by asking whether a prefix extends therefore has polynomial-size circuits as well. All uses below have fixed depth of quantification.

### Approximate first

Let d=⌊δn⌋ for a sufficiently small fixed δ>0, a=⌊d/2⌋, q=n−a, B=2^a. Work at sufficiently large n so a≥1. Fix a list of (2W+1)2^d sampled points. There exists such a list on which every pair of valid codes agreeing on the list differs on at most L/2^d points. For a farther pair, independent uniform sampling with replacement misses all disagreements with probability at most exp(−(2W+1)). Union-bound over at most 2^{2W} pairs.

Search for one valid description h agreeing with T on these sampled entries, rejecting if there is none. This is a polynomial-size NP search in the combined input length (including the sample indices and common parameters). Its circuit cost is at most 2^{O(d)+o(n)} with an absolute coefficient of d fixed by the search problem before choosing δ. Choose δ small enough for this to be O(L^{1/2}), for example. This choice does not depend on the unknown table.

Pay once for the full table H of h. Form E=T+H over the binary field. Only when T is a member do we know that E is a difference of two valid tables of weight at most L/2^d. The rest of the construction must reject every nonmember regardless of E.

### Spread all close pairs by one succinct permutation

Write indices as (y,z) with q and a bits respectively. Choose the integer

    t = ⌈(2W+q+1)/(d−a)⌉.

It is O_δ(1+W/n), is subexponential in n and is eventually smaller than B. There is a fixed function R on a-bit strings with q-bit outputs, of circuit size polynomial in n+t, such that every allowed close-pair difference has **fewer than t** ones in each block y after the permutation

    π(y,z)=(y+R(z),z).

This permutation is its own inverse. Permuting L wires costs no gates. Its succinct description is needed later when reasoning about a residual circuit.

To construct the distribution for R, first note that on a-bit strings there is a family of O(ka+1) binary linear maps to O(log(k+1)) bits such that each subset of at most k strings is injected by some map. Take range a power of two at least 4k² and less than 8k². For k≤B it suffices to inject all k-sets. A random linear map fails on a fixed one with probability at most binom(k,2)/(4k²)<1/2. A union bound over at most 2^{ak} sets proves the assertion. For k≥B use the identity.

Use k=t. For every map and every cell of its range choose a fresh independent uniform q-bit string. Let R(z) be the XOR over maps of their table entries at z's addresses. Values at any t distinct arguments are independent uniform strings, since conditioning on all tables except one injective on the arguments leaves independent cells. Every realization can be hardwired with polynomial circuit size, including table selection.

For one support S and one destination block y, let S_z be the set of source prefixes having suffix z in S. Each of t distinct suffixes lands in the indicated block from a marked source with joint probability the product of |S_z|/2^q for those suffixes. Summing over t-sets bounds overload by

    (∑_z |S_z|/2^q)^t ≤ 2^{−(d−a)t}.

There are at most 2^{2W+q} pair-block choices. Their total failure probability is strictly less than one. Fix one successful R. The distribution and sample existence are nonuniform arguments.

### Recover the blocks exactly, with rejection on overflow

The following two implementations each return the whole support list in one block if it has at most t elements, and reject on larger weight.

*For C∧.* Compute its exact weight. Three equal-place bits x,y,z compress to their XOR and carry x+(x+y)(x+z), at one AND. Use zero as a third bit for a final pair. For m bits in a column, this uses ⌊m/2⌋ ANDs and emits that many carries, leaving one bit. Over a power-of-two block the total is B−1. Reject on weight greater than t using O(a+1) additional gates.

Using the preceding family for k=2t, take parity per cell of every map. This sketch uses free XOR. Two distinct supports of size at most t cannot collide, since one map injects their symmetric difference. Search for a sorted list of at most t distinct positions with this sketch, rejecting on failure. Checking a proposed list uses time polynomial in n+t, with no loop over B. This is a small NP search. The separate exact weight check is crucial for arbitrary inputs.

*For C₂.* Build a dyadic tree on the B residual bits. At a node covering 2^j bits store the occupied count capped at t+1, an overflow flag and the local j-bit positions of at most min(t,2^j) ones in order, padded to capacity. For a nonoverflowing merge, prefix the two child lists with their half identifiers and shift the right list by the left count. Mask unused slots. Add the counts and propagate overflow on either child overflow or total greater than t. A binary controlled shifter has at most ⌈log(2 min(t,2^j)+1)⌉ stages of parallel multiplexers. Padding, validity bits and counts fit in O((j+1)² min(t,2^j)) gates per node, also on overflowing inputs. With B/2^j nodes the sum is O(B(1+log(t+1))³), by splitting at ⌊log t⌋. This implementation does not require parity sketches.

### Recompress and decide

For a member T, the permuted residual has an ordinary binary circuit of size Q=poly(n+W), as a function of its n-bit index. Hardwire codes for T and h, compute π, and evaluate both codes there. Increase Q if necessary to allow a literal list recognizer on t a-bit positions. Every restriction obtained by fixing a prefix of y then has a circuit of size at most Q, since constants may be substituted.

At the leaves build the exact list recognizers. At each of the 2^q−1 internal nodes, given two descriptions of size at most Q, find a circuit of size at most Q equal on **every** remaining index to the multiplexer of those two circuits. Reject if this is impossible. Existence with a prefix of the new description fixed is a small existential-universal query. Per-node cost is polynomial in n+W. On members the promised circuit exists at every node, no matter which equivalent child descriptions were chosen. On arbitrary tables that have not been rejected, induction from the checked leaves shows that every returned circuit is exact.

At the root compose with π to undo the permutation and add h by a point evaluation, obtaining a small circuit for T itself. Use one more existential-universal search for a valid original code agreeing everywhere with this circuit. This last check is necessary even when all merges succeed. Acceptance now implies exact membership. Every member can pass.

Apart from the initial search, single batch evaluation and per-block input processing, the combined cost is at most 2^q poly(n+W), or L^{1−δ/2+o(1)}. The extra L XORs for forming E fit in the full-basis bound. This proves both conclusions.

## Application to multiplicative complexity

Use W=W(n,s) from the main note and s=2^{o(n)} (also allowing s=0). The point evaluator is polynomial in n+s. Direct evaluation yields

    C∧(M(n,s)) ≤ L(s²+s+1) + O(L^{1−γ})

under the assumption. The residual processing has a different lower-order cost from merely checking equality to a supplied description. The raw sample by itself gives no exact learner.

There is a stronger batch bound. For every fixed ε>0,

    NP ⊆ P/poly   ⇒   C₂(M(n,s)), C∧(M(n,s)) ≤ O_ε(L(s+1)^{1+ε}).

Consequently a lower bound ω(L(s+1)^{1+ε}) for either measure, on any such threshold family, would imply NP ⊈ P/poly. The same holds for worst-case witness search against circuits required to give a correct decision as well. The unconditional exclusion in the main note shows why small powers s=n^η for 0<η<1/2 cannot provide this premise.

### Batch proof

Use [Amanov, van den Berg and Zuiddam, Theorem 1.2 and Corollary 4.17](https://arxiv.org/abs/2610.30054), specifically the upper bound over every field for multiplying m by m and m by m^p matrices, at fixed positive integer p. For each η>0 the cost is O_{p,η}(m^{p+1+1/(4p)+η}) binary gates over the binary field. To see the usual rank-to-gate conversion explicitly, choose a sufficiently large fixed base b and a bilinear rank decomposition of this shape of rank at most b^{p+1+1/(4p)+η/2}. Recurse on the blocks, padding m to a power of b. The linear combinations at a node have cost O_b(m^{p+1}) and recurse only into the rank-many multiplications. The recurrence gives the stated exponent. The dimensions, rank bound and field are fixed independently of the input circuit.

Pad the s product gates to a power of two S<2s for s>1, with S=1 allowed. For both affine operands at every gate, initialize the values of their primary affine parts on the entire cube. Gray order costs O(L) XORs per row since successive values differ by one description bit. Maintain partial sums of contributions from previously processed products. Recursively evaluate the first half of an interval, then add its contributions to the two operand arrays of the second half using two matrix products, then recurse on the second half. At a singleton take the pointwise product. Each strictly lower triangular contribution is handled at exactly one split. The affine output can be masked directly at cost O((s+1)L).

At a split of half-width m the matrix shape is m by m by L. Since s=2^{o(n)}, eventually m^p≤L everywhere. Tiling the L columns in batches of m^p costs O_{p,η}(L m^{1+1/(4p)+η}) per split, including accumulation. There are S/(2m) splits of this width. The dyadic sum costs O_{p,η}(L S^{1+1/(4p)+η}). Choose p and η so that 1/(4p)+η<ε. The list overhead is absorbed since W/n=O((s+1)²). This proves the stronger bound.

Without the rectangular result, the single-evaluation theorem still holds as stated. Ordinary square Strassen recursion gives O(L(s+1)^{log₂(7/2)}) in both bases by exactly the same tiling proof.

## Checks and limits

[check_repair.py](check_repair.py) exhausts all 65,536 tables for two finite test classes. The finite recompression test uses all needed restricted difference functions as a dictionary, and separately the permissive model in which every merge is admitted. The first class is M(4,1). Its approximate sample leaves six positions unread and allows up to four discrepancies. In the dictionary run 1,152 instances pass, 12,288 fail the sample, 26,624 fail the leaf test, 24,960 fail a merge, and 512 fail at the root. A second four-function class exhibits four false positives when the weight check is removed. Both correct variants make zero errors. The script also checks 256 possible shears on a tiny instance, all inputs to several block decoders, and the 599-versus-1024 sample obstruction. No finite test certifies the asymptotic hypotheses.

The argument uses polynomial-size circuits for small quantified searches. In particular one cannot simply ask NP to verify the parity of an exponentially large truth table from a short code. The only parity search here evaluates a **short proposed support** against polynomially many small maps. The result neither derives a uniform construction nor rules out all-oracle barriers. Related work includes [magnification via anti-checkers](https://theoryofcomputing.org/articles/v017a011/), [sparse language magnification](https://eccc.weizmann.ac.il/report/2019/118/), [locality](https://arxiv.org/abs/1911.08297), and [general magnification](https://arxiv.org/abs/2503.24061). External priority is unverified.

[check_batch.py](check_batch.py) compares direct evaluation with the triangular recursion on 26,112 exhaustive descriptions and 960 seeded tests. It checks the product masks, visits each strict lower triangular entry once per operand and implements the rectangular tiles by ordinary binary multiplication. It does not assume a finite fast-multiplication rank.
