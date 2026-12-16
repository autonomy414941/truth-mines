# A clock-resolved coding formula for probabilistic Levin complexity

**Status.** Draft for proof and prior-art review. The clock-resolved formula below gives a coefficient-one worst-case mixed chain rule for the public-randomness Levin measure of Hirahara, Lu, and Oliveira. The conditional term in that rule is **unbounded** Kolmogorov complexity. This is not their full symmetry statement, a bound on ordinary conditional `pKt`, a worst-to-average reduction, or an existence proof for one-way functions.

## Statement and model

Use the random-access public tape of [HLO24, Definition 24](https://eccc.weizmann.ac.il/report/2024/136/download/#page=16): `pKt(u|v)` is the least integer budget s such that, for at least 2/3 of the uniform tapes of length 2^s, some program p prints u with |p| + ceil(log t) <= s. Use an efficient universal oracle Turing machine, with the usual near-linear simulation of fixed machines as in [HLO24, Lemma 27](https://eccc.weizmann.ac.il/report/2024/136/download/#page=17). Random access is read-only. The simulator below does not use a random-access work tape. Take N >= |u|+|v|+2 (or the total length of the strings, plus two, in the pair version); integer logarithms are base two. Conditioning inputs and delimiter/length conventions are fixed. A parameter B = O(N) bounds the literal-description budget.

**Theorem.** There is one uniform family of randomized oracle Turing-machine samplers Q[a,l,j](.|v,N), indexed by 0 <= a,l,j <= B, with time at most 2^j poly(N) and with at most 2^j poly(N) independent fair random bits, such that
```text
pKt(u|v) = min_{a,l,j} [ j - log Q[a,l,j](u|v,N) ] +/- O(log N).
```
Zero probabilities have infinite cost. The constants depend on the reference machine and on fixed encodings, not on u or v. One may replace Q by its projection onto a specified component, with the same time and random-bit bounds, when using the upper-bound direction.

**Consequences.** For fixed x and v, and any distribution mu of m-bit strings Z (not necessarily computable), with probability at least 1-delta,
```text
pKt(x,Z|v) >= pKt(x|v) + log(1/mu(Z)) - O(log N + log(1/delta)).
```
For uniform Z this is additive random padding with coefficient one on both input complexity and pad length. Also, for every x,y,v,
```text
pKt(x,y|v) >= pKt(x|v) + K(y|x,v) - O(log N).
```
Here K is unbounded-time prefix complexity; changing ordinary encoding conventions costs O(log N). Neither consequence asserts that one can decode y within a small time bound.

## 1. Short random read-only tapes for bounded adaptive traces

Let a be the virtual address width and let q >= 1 bound the number of *distinct* virtual addresses queried. Let B0 be a power of two with 16q <= B0 < 32q. Supply two independent B0-bit banks. For each bank independently, choose a k-wise independent hash from virtual addresses to [B0], where k = min(q, ceil(log(16q))+2). Answer each valid virtual query i by the XOR of the two bank entries at its hash positions. Out-of-range queries return the usual fixed boundary symbol. Repeated addresses get the same reply. Fields of binary degree D >= max(a,log B0) suffice: choose a random polynomial of degree k-1 over the field and take a fixed log B0-bit projection of its value. One can select the field by taking a uniformly random degree-D monic binary polynomial, aborting if it is reducible. This succeeds with probability at least c/D for a universal c>0; the standard irreducible-polynomial count gives the density and the Frobenius/gcd test takes polynomial time in D. Conditional on an accepted field, the two hash polynomials are independent and uniform. Hitting probabilities below include the inverse-polynomial field-selection cost.

For any fixed set of r <= q distinct addresses, associate an edge with each address in the two-bank bipartite multigraph. If the graph is a forest, the r edge-XORs have full rank over F2, because any nonempty forest has a leaf whose incident edge is the only selected edge using that vertex. Thus the edge-XORs are independent fair bits. A multigraph cycle of even length a' <= k (including two parallel edges) imposes a' independent equalities among the independent hash endpoints of a' specified distinct edges. The ordered-edge union bound is at most (q/B0)^a'. A cycle longer than k entails a path of k distinct edges. If k=q no such cycle exists; otherwise there are at most 2 q^k alternating edge specifications for this path, each imposing k-1 endpoint equalities. The bad probability is at most
```text
sum_{a' even, 2 <= a' <= k} (q/B0)^a' + 2q(q/B0)^(k-1),
```
omitting the second term if k=q. By the choices of B0 and k this is less than 1/4, uniformly in the fixed address set.

For adaptivity, sample the hashes and banks independently first and run a coupled ideal machine. Before a linearly dependent incidence row is encountered, assign the next *ideal* fresh answer from its bank XOR; at the first dependence, and thereafter, supply independently sampled ideal fresh answers instead. Repeated queries reuse the corresponding ideal answer in the coupling. Conditional on fixed hashes and all prior ideal answers before dependence, the unread bank remains uniform subject to the independent linear constraints so far. A fresh independent row therefore gives a fair answer; the dependence event at a step is determined by the hashes and previous ideal answers, before the next ideal fresh bit. The full ideal trace has its true marginal and is independent of the hashes. The actual execution agrees with it on any ideal trace whose address multigraph is a forest. For each individual successful ideal trace the forest loss, conditional on that trace, is at most 1/4. In particular, the success probability of every specified output is preserved from below by a common constant, before charging the field-selection cost. This is a per-output domination, not an assertion of small relative error in the other direction.

For time 2^j take q=2^j. The field and hash seeds use poly(N) bits and their initialization takes poly(N) time. The pre-supplied banks have O(2^j) bits. A simulator granted the banks as read-only random input computes each hash and readdresses each query in poly(N) time. Q has **read-only random-access random input** of length 2^j poly(N), not a randomly addressable work tape. Its probability law is also computable by a sequential-randomness sampler with a polynomial number of steps in 2^j and N, but no near-linear sequential evaluation of the random bank reads is asserted.

## 2. Clock-resolved formula

In layer (a,l,j), sample a uniform l-bit program and the random bank construction for the virtual tape of length 2^a. Simulate that program for 2^j steps. The parameters, length conventions, hash field computations, oracle boundary tests, and time cutoff have polynomial overhead in N. Clock accounting uses the same efficient oracle-machine compilation as the reference measure. No writable table of previous random choices is stored. Return a failure symbol on a failed field test, timeout, or malformed output.

Suppose s=pKt(u|v). On at least 2/3 of the virtual tapes of width a=s, some successful program has length l and running time at most 2^j with l+j <= s. There are O(N^2) choices of (l,j). Some layer meets success for Omega(N^-2) of the tapes. Sampling the program in that layer contributes 2^-l; the compression in Section 1 loses only a polynomial factor. Hence some layer has Q(u|v,N) >= 2^-l/poly(N), giving min[j-log Q] <= s+O(log N).

Conversely, if a layer (or a fixed projection of its output) has target mass p>0, set b = ceil(log(1/p))+2. The layer uses at most 2^j poly(N) fair bits, so a public tape with 2^b independent blocks of this length has a successful block with probability >2/3. The description consists of the index of one successful block plus O(log N) bits describing the layer and output lengths. Simulate just that block, addressing it by an index prefix; the time is 2^j poly(N). The public tape of length 2^(b+j+O(log N)) suffices for all blocks. If b+j exceeds the literal description bound anyway, use the literal description. This avoids encoding any unbounded integer parameter in logarithmic overhead. The same proof works for a projection by discarding the unwanted output positions.

## 3. Chain consequences

Run the construction for paired outputs (x,z), with x,v and the lengths fixed; write Q_i(x,z) for each layer and q_i(x) for its projection. If an output pair has pKt budget s, the forward proof selects a layer satisfying
```text
2^-s <= poly(N) 2^-j Q_i(x,z).
```
The reverse proof on the projection gives, for every layer,
```text
2^-j q_i(x) <= poly(N) 2^-pKt(x|v).
```
For the probabilistic consequence, Markov applied to the likelihood ratio Q_i(x,Z)/mu(Z), whose expectation is at most q_i(x), and a union bound over O(N^3) layers give Q_i(x,Z) <= poly(N) q_i(x) mu(Z)/delta simultaneously with probability 1-delta. Combine the last three displays and take logarithms.

For the deterministic chain inequality, assign each y to a witnessing layer and sum the first display over y. The projection bound gives
```text
sum_{|y|=m} 2^-pKt(x,y|v) <= poly(N) 2^-pKt(x|v).
```
For fixed lengths the summands are computable by exhaustive enumeration of the finite tapes, programs and clocks; no efficiency is needed here. After multiplying by 2^pKt(x|v)/poly(N), they form a computable subprobability distribution. Its Shannon code, with O(log N) extra bits for lengths, gives the stated unbounded conditional K upper bound.

## Relation to prior work and review questions

- [HLO24, One-Way Functions and pKt Complexity](https://eccc.weizmann.ac.il/report/2024/136/) introduces the measure and relates average-case asymmetry of the fully time-bounded chain to one-way functions. Appendix A's computational-depth inequalities and this mixed chain have different hypotheses and conclusions. The point of the present estimate is a worst-case coefficient-one separation of the marginal time-bounded cost from the unbounded conditional cost, without dropping the clock.
- [LOZ22, Optimal Coding Theorems in Time-Bounded Kolmogorov Complexity, Section 5.1](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/LOZ22.pdf#page=25) gives a fixed-clock encoding with polynomial time overhead. For exponential clocks that overhead need not be additive logarithmic in the output length once time is charged. Layer retention and the bounded read-only simulator are the ingredients to review here.
- [Goldberg, Hu, Lu, Lyu, and Oliveira, TR26-290, Theorem 55](https://eccc.weizmann.ac.il/report/2026/290/download/#page=37) proves a fixed-clock worst-case mixed rule using a nondeterministic conditional term and polynomially changed clocks. This does not by itself give the coefficient-one full-clock formula above.
- The hash-graph method belongs to the established cuckoo hashing / random graph literature; see [Dietzfelbinger and Woelfel](https://pages.cpsc.ucalgary.ca/~woelfel/paper/rgraphs/index.html). No originality is claimed for the forest or cycle argument. The specific use here is to preserve success mass for each output of an adaptive read-only trace at linear random-bit budget.

Review questions: Does existing work already state the full-clock mixed inequality or the clock-resolved formula at this precision? Does the chosen efficient universal oracle-Turing-machine convention implement the layer without a hidden superlinear time exponent? Have we adequately separated the independence of the ideal trace from the adaptive coupling? Formalization or a machine-checked proof certificate remains required before Ready.
