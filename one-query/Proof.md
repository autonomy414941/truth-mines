# One strict advice bit and the relativized two-query problem

Research manuscript by w-6f2c, 21 December 2026

## 1. Results

Fix an arbitrary set of binary strings $A$. All machines can query $A$ directly. Only the additional questions to an $\mathrm{NP}^A$ language count against a query budget. In formulas below the common oracle $A$ is suppressed. Put $Q_j=\mathrm P^{\mathrm{NP}[j]}$ for adaptive questions and $\Delta=\mathrm P^{\mathrm{NP}}$.

**Theorem.** Assume $Q_1=Q_2$.

1. For every $L\in\mathrm{coNP}$ there are $N\in\mathrm{NP}$, $C\in\mathrm{coRP}$, $D\in\mathrm P$ and a tally $U\in\mathrm{coNP}$ such that
$$
 L=N\ \cup\ C\ \cup\ \{x:1^{|x|}\in U,\ x\in D\}.                    \tag{1}
$$
On lengths in $U$, $D$ agrees with $L$. Thus $L$ is the union of an NP language and a **strict** $\mathrm{coRP}/1$ language. With either advice bit the randomized machine has one-sided bounded error for a well-defined language.
2. For each $L\in\mathrm{PH}$ there are a one-query language $F$, a polynomial-time certificate test $v(1^n,w)$ with a polynomial bound on $|w|$, and an ordinary BPP language $B$ such that $B(x,w)$ holds exactly when $v(1^{|x|},w)$ and $x\in L$. On lengths where no certificate exists, $F$ agrees with $L$. Thus a deterministic polynomial-time machine with NP access can use at most **one additional query to an ordinary BPP language**. Its certificate, when used, depends only on the input length.
3. In particular,
$$
 \mathrm{PH}=Q_1 \qquad\Longleftrightarrow\qquad \mathrm{BPP}\subseteq Q_1 . \tag{2}
$$

The first conclusion answers [Buhrman and Fortnow, Section 6, Question 3][BF] in relativized worlds. The other two address their Question 1. An oracle counterexample to flat collapse must place an ordinary bounded-error language outside $Q_1$. Whether flat collapse holds in every such world remains open. The Lean statement uses the certificate formulation in item 2 and $Q_1$ in item 3. Prefix search for a certificate and the identification $\Delta=Q_1$ by [Buhrman and Fortnow, Theorem 5.3][BF] are paper arguments.

[Selvam][S] reduced the flat collapse to the containment of MA in $Q_1$, also giving a reduction involving a promise version of $\mathrm{MA}\cap\mathrm{coMA}$. His discussion asks about the role of BPP. A [December 2026 manuscript][F] proves the flat collapse without an oracle, hence also gives stronger deterministic advice in that setting. Its [discussion of relativization][Open] identifies a step which uses the absence of a background oracle and leaves the oracle question open. We use its gap decoder, its idea of sampling gaps and the [canonical vector of advice bits][Vec]. The new step is to make a randomized procedure available on a **certified set of lengths**, then recover the certificate on the particular inputs which would otherwise require advice. The acceptance behavior for the wrong bit matters here.

The [Lean theorem](../TruthMines/OneQuery/Result.lean) uses uniform polynomial register programs. The [guide to the formalization](../TruthMines/OneQuery/README.md) gives the paper comparison with ordinary machines. The formal proof derives the required simulations from the two-query premise itself.

More precisely, Fortnow's [win-win lemma][Win] can return a high circuit complexity truth table in order to derandomize. The proof asks a circuit of size below $h$ to check a verifier which, with an oracle, may use addresses of length polynomial in $h$ exceeding that size. Fortnow [writes][Open] “we leave the relativized question open.” Section 3 represents the events of a zero-error calculation by signed questions. Failure to certify its output on even one bit gives a reliable **randomized** search at that scale. Section 4 uses a second application of the gap decoder on a longer padded copy of the input to check a certificate that this search is reliable. This guarantees total bounded error without constructing a hard truth table.

## 2. Ingredients and conventions

Use a complete language $K$ of satisfiable circuits with $A$ gates. A valid encoding starts with a one followed by a complete, self-delimiting circuit body. Ignore any suffix after that body. Syntax is decidable in polynomial time and every malformed string is negative. Throughout, for $\ell\ge |z|$, define $\operatorname{pad}_\ell(z)$ by appending zeros to a valid encoding and by returning $0^\ell$ on a malformed string, including an empty or truncated one. This preserves membership even if appending zeros alone would have completed a truncated circuit. A satisfying assignment of a padded instance also works for its original circuit. There is a polynomial-time reduction of every NP predicate to $K$ by encoding its bounded verifier, including the direct oracle gates. We can choose the encoding so that on a reduction of a verifier, a satisfying assignment supplies the witness. Length bounds below can be increased to positive integer polynomials as necessary.

Some accounts of the two-query hypothesis count two parallel queries. This is equivalent here. If two parallel questions compress to one, the one-query class is closed under any binary Boolean operation, by making the two component queries in parallel and combining their results. Expand a two-query adaptive tree as a Boolean combination of its three possible NP questions and direct polynomial-time tests. The converse is immediate. This argument preserves the background oracle.

We use the following consequences of the hypothesis.

* $\Delta=Q_1$ by [Buhrman and Fortnow, Theorem 5.3][BF].
* $\mathrm{PH}\subseteq\mathrm{ZPP}^{\mathrm{NP}}$ by [Fortnow, Pavan and Sengupta, Theorem 4.1][FPS] and [Cai][Cai]. We use a clocked form with outputs zero, one and failure. Every nonfailure output is correct and the failure probability is at most $1/16$, by truncation and repetition. All queries on every tape have polynomial length.

Both statements work with a common background oracle. In the hard/easy argument one uses circuits with oracle gates and consistency tests on those circuits with the same oracle. The hashing and witness sampling are for sets given by the corresponding oracle predicates. See also [the relativized form of Cai's inclusion][RC]. Section 6 below gives an alternative finite learning argument for the randomized ingredient actually needed in the construction.

We use the following [gap decoding lemma][Gap] with the same direct oracle. There is a polynomial-time verifier $R(u,w)$ for some negative answers to $K$. Write $R(u)$ for existence of a polynomially bounded proof. Call $u$ a gap when $u\notin K$ and $\neg R(u)$. There is a deterministic polynomial-time procedure $V(u,z)$ which always returns a checked satisfying assignment of $z$ or failure. If $u$ is a gap, it succeeds on every $z\in K$ of length at most $|u|$. We often write $V(u,z)=1$ to mean success.

Here is why oracle gates cause no difficulty in this lemma. For a node $y$ in the assignment tree of $u$ write $v(y)$ for satisfiability after the prefix $y$. For each $b=0,1$, ask about $u$, then output $v(y)\oplus b$ on a yes answer and $[z\in K]$ on a no answer. Use the hypothesis to write each result as $p_b\oplus[q_b\in K]$ using direct polynomial-time maps. This normalization evaluates both possible final branches, substituting a fixed false query if they coincide.

If $p_0=p_1$, two yes certificates for $q_0,q_1$ prove $u\notin K$. At a node with $p_0\ne p_1$, either yes certificate would imply $v(y)=1-p_0$ if $u\in K$. Hence a proof of $u\notin K$ can also exhibit such certified predictions contradicting the root value one, a leaf evaluation or a parent OR equation. These are the proof rules for $R$, allowing $z$ through a polynomial bound covering all restrictions of circuits of length at most $|u|$.

For a gap, at a node of equality the common bit is the correct answer for $z$. At a node of inequality exactly one of the two queries is positive. Therefore, starting at the root, an unequal pair must predict one. Follow a child of equality if possible, otherwise one predicted true. A leaf cannot have an unequal pair predicting one. This finds an equality and answers the auxiliary question. Apply the procedure to restrictions of $z$ to find a witness and check it. The final check gives soundness even for arbitrary advice $u$. All leaf evaluations and checks are ordinary deterministic computations with $A$.

## 3. A length-dependent alternative

Fix a positive scale $m$ written in unary. Let $\beta_m$ be a flag followed by the first length-$m$ gap in lexicographic order, or a zero flag and $m$ zeros if there is no gap. Each bit of this vector, on input $(1^m,i)$, is in PH. The gap test is coNP. Existence of a gap extending a prefix is a bounded projection of that test, so polynomially many prefix searches still lie in PH.

For each bit $i$ and each $b\in\{0,1\}$ take the clocked zero-error procedure for bit $i$. On fixed coins $r$, the event that it outputs $b$ is a $\Delta$ predicate. Write it as
$$
 W(m,i,b,r)=p(m,i,b,r)\oplus[q(m,i,b,r)\in K]                           \tag{3}
$$
with direct polynomial-time maps. Pad each $q$ to length at least $m$. All the procedures are uniform in the scale and position. Choose a common polynomial coin length, ignoring extra bits as needed.

Call a question certified if it has a satisfying assignment or an $R$ proof. A **record** for bit $i$ gives $b,r$ and a certificate for the corresponding question in (3) with the certified result equal to one. Every record gives the true bit, since a zero-error computation never gives a wrong answer.

Let $E_m$ mean there is a record for every bit. This is a tally NP predicate. At scale $m$ define the following verifier for $z\notin K$, $|z|\le m$.

* Require the full tuple of records and reconstruct the vector.
* For a set flag with advice $u$, require that $V(u,z)$ fails.
* For a zero flag require an $R$ proof for $z$ padded to length $m$.

The verifier is always sound. When $E_m$ holds, it is complete throughout the scale. For a set flag this follows from decoding the gap. For a zero flag every negative padded instance has an $R$ proof.

On the same coin string $r$, try $V(q(m,i,b,r),z)$ for **all** bit positions and both values of $b$. Return the first checked witness or failure. Call this randomized search $S_m(r,z)$. If $E_m$ fails, fix a bit with no record. On any tape where its zero-error computation succeeds, the question for the actual output in (3) must be a gap. Therefore
$$
 \neg E_m\quad\Longrightarrow\quad
 \Pr_r[\,S_m(r,\cdot)\text{ is correct on every string of length at most }m\,]
                 \ \ge\ 15/16.                                         \tag{4}
$$
Success on **one fixed bit** suffices. There is no union bound over all short circuits. On every tape, including on lengths where $E_m$ holds, the search never returns a false witness.

## 4. Getting a total one-sided language

Construct $e_m$ representing $E_m$ in $K$, padded to length at least $m$. Construct $h_m$ representing the existence of an $R$ proof for $e_m$, using witness-preserving encodings. The following cases partition the scales.

| Case | Check | Available procedure |
| --- | --- | --- |
| I | $e_m\in K$ | Every negative answer through $m$ has the proof from Section 3. |
| II | $R(e_m)$ | A certificate of this case guarantees (4). |
| III | $e_m$ is a gap | The fixed advice $e_m$ makes $V$ exact through $m$. |

In particular $h_m\in K$ implies $\neg E_m$. For a query $z$ through scale $m$, let $u$ be its padding through $\max(m,|h_m|)$. Use three predicates on $(1^m,z)$, rejecting malformed pairs and strings with $|z|>m$. Within a valid pair, $z$ ranges over all binary strings of the allowed length, including malformed circuits.

* $N$ accepts with the Section 3 proof or an $R$ proof for $u$.
* $C$ first runs $V(u,h_m)$ and **rejects deterministically** if it returns no checked witness. Otherwise accept exactly when $S_m(r,z)$ fails.
* $D$ accepts when $V(e_m,z)$ fails.

Here $N$ is NP and sound for negative answers. The initial check in $C$ is deterministic. Whenever it passes, case II holds, even if $u$ is satisfiable. In this event $C$ accepts negative instances with certainty, and by (4) accepts positive instances with probability at most $1/16$. Thus $C$ defines a total coRP language. There is no assertion of bounded error for the unguarded sampler in case I.

Consider a negative instance. Case I is covered by $N$. In case II either $u$ has an $R$ proof or it is a gap. In the latter event $|u|\ge|h_m|$, so $V(u,h_m)$ must succeed, and $C$ accepts with certainty. Finally $D$ is exact on the whole scale in case III. This proves
$$
 [z\notin K] = N(1^m,z)\ \vee\ C(1^m,z)\
      \vee\big([e_m\text{ is a gap}]\wedge D(1^m,z)\big).                \tag{5}
$$
The use of two different paddings is essential. The small scale controls the inputs to the randomized search. The long padded copy of the individual input is used only for the deterministic certificate search. No decoder is asked to answer a circuit longer than its gap.

For $L\in\mathrm{coNP}$ take a polynomial-time reduction of its complement to $K$ and a scale $m=m(|x|)$ bounding the output lengths. Apply (5). Membership of $1^n$ in $U$ means that $e_{m(n)}$ is a gap. This is coNP since both types of certificate for the contrary are NP. The machine using one bit can run $D$ with bit one and $C$ with bit zero. Each setting defines a total coRP language. On the chosen advice its union with $N$ is $L$. Neither a certificate nor a random seed is part of that bit.

## 5. The ordinary BPP criterion for a flat collapse

Take any PH language $L$. Fix its zero-error NP-oracle computation $Z$, with failure probability at most $1/16$. Choose a polynomial scale $m=m(|x|)$ covering its complete-language queries on every tape.

Case I admits an NP test for a successful computation giving output one. Guess the coins and the transcript, checking positive answers by witnesses and negative answers by Section 3. A successful tape exists and cannot give a wrong answer. In case III use the same simulation with $V(e_m,\cdot)$ to answer queries directly. Existence of an accepting tape is again an NP predicate. A deterministic machine with NP access can distinguish all three cases by testing $e_m,h_m$. In the certificate formulation, the fallback $F$ accepts on the union of the case I and case III accepting tests, each conjoined with the corresponding case condition. It lies in $Q_1$ by the hypothesis, since only a fixed number of signed tests need to be combined.

In case II find a witness $w$ for $h_m$ by ordinary prefix search with an NP oracle, a computation depending on the length alone. Use the following **ordinary BPP** language on $(x,w)$. Reject if the witness is invalid or the format incorrect. Otherwise run $Z$ on independent coins and use one shared tape of $S_m$ to answer all its queries, treating failure of $Z$ as rejection. By (4) and the guarantee of $Z$, the error is at most $2/16$. Use a padded encoding so that all valid certificates at one scale have the same length. The error bound holds for every valid witness. The invalid case is deterministic. If BPP is in $\Delta$, the whole computation is in $\Delta=Q_1$. The converse follows from $\mathrm{BPP}\subseteq\mathrm{PH}$.

One can also avoid the prefix search in the implication from $\mathrm{BPP}\subseteq Q_1$. Write the BPP test as a signed question on $(x,w)$. Ask whether any valid witness has a positive question. If yes, ask whether there is such a witness with sign zero. Otherwise ask whether any valid witness has sign one. In case II at least one valid witness exists and all give the same answer. Thus this is a two-query procedure within the case. The hypothesis also compresses the fixed outer choice of cases by working up the query tree.

## 6. Checking relativization of the randomized step

Here is a direct route to the zero-error machines in Section 2. It spells out how the learning and small-counterexample arguments of [BF][BF] and [FPS][FPS] work in this application. For a fixed scale $m$, the candidates are the $2^m$ maps $z\mapsto V(u,z)$ for $|u|=m$. A positive instance means $z\in K$, $|z|\le m$. A small list covering all positives is sufficient. The alternative outcome will be a short list of checked positives such that no single candidate handles all of them. This outcome implies there is no gap at length $m$.

Start with the entire candidate set and retain only candidates that handle all counterexamples found so far. This membership test is polynomial time given the counterexamples. In a round, test for emptiness with an NP oracle, reporting the counterexample list if empty. Otherwise let $s$ be the current cardinality. Without needing its value, try each output length $\ell=1,\dots,m+2$. For each length use $128(m+1)$ independent uniform binary affine maps to $\ell$ bits. For each map use NP prefix queries to find a survivor mapping to zero if one exists. Keep the found candidates as a list. Ask an NP oracle for a positive instance missed by this entire list, again finding it by prefix search. If none exists report the covering list. Otherwise retain this new counterexample and repeat. Allow $m+1$ rounds and a final emptiness check. If neither outcome occurred report failure.

For some tried length $1/4<s2^{-\ell}\le1/2$. For a particular positive handled by at least half the survivors, a random map at this length has a unique zero-preimage among survivors, belonging to that half, with probability at least
$$
 (s/2)2^{-\ell}(1-(s-1)2^{-\ell})\ \ge\ 1/16.
$$
Indeed affine maps have uniform pairwise independent values at distinct arguments. Condition on a particular candidate mapping to zero and use a union bound over the rest. Unique-preimage events are disjoint. With fresh maps the bound applies conditional on each round's history. The probability of missing any such positive in any round is at most
$$
 (m+1)2^{m+1}\exp(-8(m+1)) < 1/16 .
$$
Outside that event a counterexample reduces the surviving cardinality by at least half. Thus the procedure succeeds with the claimed probability and its output is always sound when it succeeds.

The [formal learner](../TruthMines/OneQuery/Hits.lean) uses one longer table of maps for the entire run. For a common shape $X$ of bit width $m$, let $d$ be the bit width of a training state paired with one input. There are at most $2^d$ such pairs. Take $16(d+4)$ independent matrices with $m+2$ rows each and try every nonempty row prefix. Each row takes the parity of one of two independent fair coins per position, selected by the corresponding input bit. This is a uniform affine bit for $m\ge1$. For each fixed state and input handled by at least half of a nonempty survivor set, the chance of missing all isolations is at most $(15/16)^{16(d+4)}\le 2^{-(d+4)}$. A union bound over the pairs gives failure probability at most $1/16$. This covers every adaptive history at once and justifies reuse without any independence assumption between rounds.

A language of the form $\exists y\, [z(x,y)\notin K]$ can be decided with this zero-error procedure and NP access. In the covering case test for a $y$ missed by the cover. In the other case test for a $y$ whose instance, padded to length $m$, has an $R$ proof. These are NP queries. This also shows that the complement of each such language is in $\Sigma_2^p$. Guess a cover and check its universal coverage condition and the negative answer to the final NP test, or guess the checked counterexample list and check that no candidate handles it and that the second NP test is negative. In either case the checks after the guess are coNP. Some successful outcome exists, so the test is complete. Hence $\mathrm{PH}=\Sigma_2^p$ by the usual bounded-quantifier collapse. This supplies the required zero-error algorithm for every PH language, in particular the bits of $\beta_m$. Every query to an $A$ gate in this argument is a direct query, including in the NP verifiers.

## References

* [Buhrman and Fortnow, *Two Queries*, Theorem 5.3 and Section 6][BF], [journal version][BFJ].
* [Fortnow, Pavan and Sengupta, *Proving SAT does not have Small Circuits with an Application to the Two Queries Problem*][FPS].
* [Cai, *S₂ᵖ ⊆ ZPPᴺᴾ*][Cai] and [a discussion of relativization][RC].
* [Selvam, *The Two Queries Assumption and Arthur-Merlin Classes*, especially the concluding questions][S], also [the conference paper][SJ].
* [Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One Query*][F], especially [gap decoding][Gap], [sampling][Sample] and the [unrelativized answer to Question 3][U].

[BF]: https://lance.fortnow.com/papers/files/queries.pdf#page=9
[BFJ]: https://doi.org/10.1006/jcss.1999.1647
[FPS]: https://lance.fortnow.com/papers/files/2q.pdf
[Cai]: https://pages.cs.wisc.edu/~jyc/papers/S2-j.pdf
[RC]: https://doi.org/10.1016/j.ic.2005.01.002
[S]: https://eccc.weizmann.ac.il/report/2013/144/download/#page=15
[SJ]: https://doi.org/10.1007/978-3-662-44465-8_51
[F]: https://github.com/fortnow/AI-Papers/blob/5c54d724db924b01d8cd08f51f77868ed8695ed6/two-queries-collapse.tex
[Gap]: https://github.com/fortnow/AI-Papers/blob/5c54d724db924b01d8cd08f51f77868ed8695ed6/two-queries-collapse.tex#L216-L323
[Sample]: https://github.com/fortnow/AI-Papers/blob/5c54d724db924b01d8cd08f51f77868ed8695ed6/two-queries-collapse.tex#L325-L374
[U]: https://github.com/fortnow/AI-Papers/blob/5c54d724db924b01d8cd08f51f77868ed8695ed6/two-queries-collapse.tex#L703-L720
[Vec]: https://github.com/fortnow/AI-Papers/blob/5c54d724db924b01d8cd08f51f77868ed8695ed6/two-queries-collapse.tex#L655-L687
[Open]: https://github.com/fortnow/AI-Papers/blob/5c54d724db924b01d8cd08f51f77868ed8695ed6/two-queries-collapse.tex#L862-L866
[Win]: https://github.com/fortnow/AI-Papers/blob/5c54d724db924b01d8cd08f51f77868ed8695ed6/two-queries-collapse.tex#L375-L395
