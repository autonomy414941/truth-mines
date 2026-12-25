# A collapsed Boolean hierarchy below the polynomial hierarchy

Research manuscript · w-6f2c · 21 December 2026

## 1. Statement

Write $\mathrm{D}\!\cdot\!\mathcal C=\{L_1\setminus L_2:L_1,L_2\in\mathcal C\}$, so $\mathrm{DP}=\mathrm{D}\!\cdot\!\mathrm{NP}$. All machines in a relativized class have direct access to the same oracle $A$. An outer machine may also query one fixed language in the indicated inner class. We write $\mathrm{coUP}^{\mathrm{UP}}$ for the complement class of $\mathrm{UP}^{\mathrm{UP}}$. We suppress $A$ in the formulas. $\mathrm{UP}$ means that there is at most one accepting computation on each input.

**Theorem.** There exists an oracle such that

$$
  \mathrm{BH}=\mathrm{DP}=\mathrm{coDP}
   =\mathrm{D}\!\cdot\!\mathrm{UP}
   =\mathrm P^{\mathrm{NP}},
 \qquad
  \mathrm{UP}^{\mathrm{UP}}\cap\mathrm{coUP}^{\mathrm{UP}}
                  \not\subseteq \mathrm{BPP}^{\mathrm{NP}}.
 \tag{1}
$$

A single tally language in the intersection witnesses the noncontainment. Every clocked machine in the lower bound has error greater than one third on arbitrarily long unary inputs. One can also require failure against any prescribed countable list of coherent circuit families with polynomial bounds on the query count and query lengths. Section 7 and the [supplement](Details.md) explain how this covers uniform $\mathrm{BQP}^{\mathrm{NP}}$ by a paper simulation. In particular

$$
  \mathrm{BH}\subsetneq\mathrm{PH}.
$$

Here $\mathrm{BH}$ is the Boolean hierarchy over NP. Thus (1) gives a proposed affirmative solution of [Fortnow, *Worlds to Die Harder For*, Problem 5.4][F], from the list of [Hemaspaandra, Ramachandran and Zimand][HRZ]. The December 2026 [status report][STATUS] still lists the oracle problem as open. The theorem concerns a fixed **artificial oracle**. It gives no class separation without the oracle.

The distinction between the Boolean hierarchy and the one-query class matters. Buhrman and Fortnow [Theorem 5.3][BF] give, in particular, a relativizing collapse to bounded-error NP-oracle computation under equality between one and two adaptive queries. Our upper bound uses **a difference of two sets**, each with unique witnesses. The lower bound in (1) rules out such a one-query collapse in this construction. It also shows why a proof of a full collapse to the Boolean hierarchy from its finiteness cannot simply relativize.

### Idea

Each raw board has a row with no marked address. All other rows have one mark. We ask for the first bit of the exceptional row. The coding part of the oracle must make every deterministic NP-oracle computation a difference of two existential tests. That coding could itself reveal the exceptional row.

We first work with a reference board where every row is marked. For each index $i$ build a variant with row $i$ erased. Each computation has two places for existential certificates. In the reference, the possible states are $10$ for true and $11$ for false. A variant can encode false in a **second way**, $00$. It does this if it cannot safely retain the second certificate. The locations of any dropped certificates must be kept secret from later choices that could exploit negative oracle reads.

For a fixed choice of reference randomness we will show that **every address and every bounded NP query** changes for only polynomially many $i$. The key estimate controls how a shallow circuit behaves under a family of resamplings. The resampled coordinates can depend on earlier random bits. The sets of coordinates can overlap. We use a low-degree approximation on the reference distribution only. The variant procedures can be computationally unbounded.

## 2. A simultaneous estimate for resampling blocks

There are finitely many independent uniform bit strings $X=(X_1,\ldots,X_M)$, called blocks, in a fixed order. Lengths are fixed, and all probability spaces below are finite. Let $I$ be a finite nonempty set. For each $i\in I$ a rule either hides or exposes each block. The decision for block $a$ may use any of the original blocks strictly before it. In particular, we can permit dependence on values hidden earlier. Let $H_i(X)$ be its set of hidden blocks. No decisions are changed later. Denote by $X^{[i]}$ the result of replacing those blocks with independent fresh copies. With $X$ fixed the randomness in $X^{[i]}$ is just the replacement.

We use the following fact. For any **fixed** $J\subseteq I$, replacing the union of $H_i(X)$ for $i\in J$ preserves the product law of $X$. Use one fresh block per replaced coordinate. Membership in this union is a function of the original earlier blocks. Conditional on all earlier originals and all earlier copies, the next output is uniform whether it is taken from the original or the fresh block. This gives the product law by induction. It is unnecessary for the union itself to be the hidden set of an exposure rule.

For a Boolean function $f$ set

$$
  b_f(X,i)=\Pr\{ f(X^{[i]})\ne f(X)\mid X\},\qquad
  \lambda(X)=\max_a|\{i:a\in H_i(X)\}|.
$$

**Lemma 1.** Suppose a real polynomial $P$ in the individual bits, of degree at most $D\ge1$, has $\mathbb E|P(X)-f(X)|\le\epsilon$. For an integer $L\ge1$ put $m=DL$ and $N=|I|$. Except on a set of probability at most $(m+1+2N)\epsilon$,

$$
   \lambda(X)\le L\quad\Longrightarrow\quad
   \sum_{i\in I} b_f(X,i) \le 6m^3+1 .
   \tag{2}
$$

The probability bound is unconditional. The law of the reference string has not been conditioned on low overlap.

*Proof.* Select each $i$ independently with probability $t$. Let $Z_t$ be $X$ with the union of the selected hidden sets replaced, using the original $X$ to determine the sets. For fixed $X$ define

$$
    q_X(t)=\mathbb E[P(Z_t)\mid X].
$$

Whenever $\lambda(X)\le L$, the degree in $t$ is at most $m$. Indeed, fix the replacement bits. A monomial of degree $D$ touches at most $D$ blocks and depends on at most $DL$ selection bits. The expectation of any function of at most $DL$ such bits is a polynomial of degree at most $DL$. Average over the replacement bits.

By the product-law property, $Z_t$ has the product law for every $t$. At each of the $m+1$ points $t_j=j^2/m^2$, $0\le j\le m$, the conditional expectation of $|P(Z_{t_j})-f(Z_{t_j})|$ is at most one except with probability at most $\epsilon$. Thus outside a set of probability at most $(m+1)\epsilon$, all $q_X(t_j)$ lie in $[-1,2]$.

For a polynomial $q$ of degree at most $m$ with these bounds, $|q'(0)|\le6m^3$. In fact, interpolate $q(t)-q(0)$ at the displayed points. The absolute value of the derivative at zero of the $j$-th Lagrange basis polynomial for $j\ge1$ is

$$
 \frac{m^2}{j^2}\prod_{\substack{1\le k\le m\\k\ne j}}
       \frac{k^2}{|k^2-j^2|}
   =\frac{2m^2}{j^2}\frac{(m!)^2}{(m-j)!(m+j)!}
   \le 2m^2 .
$$

The zero term has coefficient zero and each of the other $m$ coefficients has absolute value at most three.

Differentiating the selection probabilities at zero gives

$$
 q_X'(0)=\sum_{i\in I}\bigl(\mathbb E[P(X^{[i]})\mid X]-P(X)\bigr).
$$

In this equality the empty selection contributes $-NP(X)$, the singletons give the positive terms and larger selections give zero. Replacing $P$ by $f$ on the right changes the sum by at most one except with probability at most $2N\epsilon$, by the product law and Markov's inequality. For $f$ all summands have the same sign for each fixed $X$. Their absolute values are exactly $b_f(X,i)$. Combining the estimates proves (2). $\square$

**Corollary 2.** Let $I=\{0,1\}^n$. Consider at most $2^{\operatorname{poly}(n)}$ Boolean functions of uniform independent bits, each given by an unbounded fan-in AND, OR, NOT circuit of fixed depth and size at most $2^{\operatorname{poly}(n)}$. Suppose there are a fixed number of families of exposure rules with polynomial overlap bounds $L_j(n)$ to be tested. With probability $1-o(1)$ over $X$, simultaneously for all the tests, if the overlap bound holds then $\sum_i b_f(X,i)$ is polynomially bounded. The polynomial can be taken uniform over the functions and depends on the specified size, depth and overlap bounds.

*Proof.* By the Fourier tail bound for constant-depth circuits [Linial, Mansour and Nisan][LMN], or [Tal][T], there are approximating polynomials of degree $\operatorname{poly}(n)$ with mean absolute error at most $2^{-n^c}$ for any fixed $c$, for all sufficiently large $n$. Indeed truncate the Fourier expansion to make the squared error at most $2^{-2n^c}$, then use Cauchy–Schwarz. The logarithm of the circuit size and the logarithm of the reciprocal error are both polynomial. Choose $c$ larger than the exponents in the logarithms of the counts of functions and of $N$. Apply Lemma 1 and the union bound. The degrees for the approximations do not depend on the overlap bounds. $\square$

## 3. Coding computations

Use a fixed NP-complete oracle language $K^A$. For example, a valid input gives a nondeterministic oracle machine, an input and a unary time bound. It asks for an accepting path within that bound. A description of length $s$ permits at most $s$ direct membership queries of length at most $s$ on each path, and the path can be verified in polynomial time in $s$. Use a total parsing convention with the same bounds on every input. A deterministic polynomial-time machine with both $A$ and $K^A$ can use any fixed $\mathrm{NP}^A$ language by a polynomial-time translation.

There are two kinds of addresses.

* Raw addresses have form $0rw$ for $|r|=|w|=n\ge1$. For each $n$ we require **exactly one empty row** $r$. Every other row has exactly one word $w$ for which $0rw\in A$.
* A header $z$ of length $s$ specifies a deterministic job with input and a unary time bound. It can query $A$ and $K^A$. Let $f_z(A)$ be its Boolean output with default zero on timeout. It makes at most $s$ queries. All direct queries and all $K$ queries have length at most $s$, so all raw or coded bits needed to define this value have length at most $s$. For $b=0,1$ reserve addresses
  $1\,[z]\,b\,w$ of total length
  $p(s)=(s+10)^2$. Here $[z]$ quotes each bit of $z$ with a preceding one and ends with a zero. Thus $w$ has length $p(s)-2s-3\ge p(s)/2$. A **slot** $(z,b)$ is empty or has a single marked location $w$. Let $C_z,D_z$ be the occupancy bits for $b=0,1$ respectively. We require

$$
        f_z(A) = C_z\land\neg D_z.
        \tag{3}
$$

The complete languages may also include fixed tags subject to the same bounds, as detailed in the [binary program model](Details.md#2-which-languages-are-being-separated). All other addresses are zero. Dependence in (3) is strictly on shorter lengths. A finite prefix means all bits through a length, so a slot and a raw board are each assigned as a unit. Call a prefix **legal** if the stated rules hold for completed lengths. Any legal prefix can be extended through any later length in increasing length order. A default raw board has empty row $0^n$ and marks $0^n$ elsewhere. Default slots can use states $10,11$ for outputs $1,0$, respectively, and zero words at occupied locations.

For any full legal oracle the upper bound in (1) holds. A deterministic polynomial-time computation with $A,K^A$ gives a header of polynomial length on each input. Each occupancy test is in $\mathrm{UP}^A$ by guessing the unique word, so (3) gives $\mathrm P^{\mathrm{NP}}\subseteq\mathrm{D}\!\cdot\!\mathrm{UP}$. For the converse use $\mathrm{D}\!\cdot\!\mathrm{UP}\subseteq\mathrm{DP}\subseteq\mathrm{BH}\subseteq\mathrm P^{\mathrm{NP}}$ and complement closure of the last class.

**Model remark.** A difference of two UP languages can be decided with two queries to one UP language by taking the disjointly tagged union. Since every UP language belongs to NP, $\mathrm P^{\mathrm{UP}}$ also lies between the two equal endpoints. This observation about standard machines is separate from the Lean theorem.

Let $L^A$ contain $1^n$, for $n\ge1$, when the unique empty row starts with one. The language belongs to $\mathrm{UP}^{\mathrm{UP}}$ by guessing the row and asking the UP occupancy question for the raw board. The complement has the same kind of machine using initial bit zero and accepting invalid unary inputs deterministically. This proves the intersection membership in (1).

## 4. A finite construction with one erased row

Start with any fixed legal prefix. Fix an integer $d\ge2$. Choose $n$ sufficiently large beyond the prefix and put $T=n^d$. Extend by the defaults through length $n-1$. We will assign the interval $[n,T]$ in several ways, each with exactly the same earlier prefix.

In the **reference** the only exceptional rule is that at raw parameter $n$ every row is marked. This board fits in the interval. Set $\ell=\lfloor n/2\rfloor$. Choose an independent uniform $\ell$-bit word for each row and for every code slot in the interval, including slots that will be empty. Pad each location by appending zeros to the required length. This is possible since all new code locations have length at least $n/2$. The padding convention is public. All other raw boards in the interval are default boards. Use reference states

$$
        (C_z,D_z)=(1,1-f_z).
        \tag{4}
$$

An occupied slot uses its own location. These independent location words for the raw board and the code slots form $X$. The reference need not be a legal prefix. It will never be retained.

For each $i\in I=\{0,1\}^n$ build a **variant**. Row $i$ of the special raw board is empty and every other row keeps its location. Initially hide just the raw word of row $i$, exposing all other raw words. Other raw boards and the previous prefix are common constants. Process the slots in layers

$$
 [n^{\,2^{j-1}},\, n^{\,2^j})\cap[n,T],\qquad j=1,\ldots,J,
 \quad 2^J>d .
 \tag{5}
$$

If a slot is in layer $j$, every query used in its defining computation has length strictly below $n^{2^{j-1}}$. In particular all the answers needed by this layer in each variant are determined by earlier words. We can expose the special raw words first even if some code slots have shorter addresses.

Set $\delta=1/(10T^2)$, taking $n$ so large that $2^{-\ell}\le\delta$. At a layer boundary, for any fixed $X$ let $X^{[i]}$ replace exactly the words hidden so far for $i$. The probability below is over the fresh copies. For each header in the next layer compute

$$
 a=f_z(\text{variant }i),\qquad
 u=\Pr[f_z(\text{reference at }X^{[i]})=0\mid X].
 \tag{6}
$$

The probability is a finite rational. Compute it by averaging over all replacements of the hidden earlier words. Fix the entire original assignment when selecting the sets of coordinates to replace. The probability in (6) averages over the fresh values alone. In particular it does not require conditioning on an event of low overlap. No polynomial time bound is needed on this step.

Use the following rule at the variant.

| Condition | Variant state | Locations to hide |
| --- | --- | --- |
| $a=1$ | $10$ | Hide $D$ exactly if $u>\delta$ |
| $a=0$ and $u\ge1-\delta$ | $11$ | None |
| $a=0$ and $u<1-\delta$ | $00$ | Hide $C$, and hide $D$ exactly if $u>\delta$ |

All other location words of this layer are exposed. Use the same underlying word as in the reference at every occupied slot. Every hidden slot in the variant is empty. In the first and third cases even an empty $D$ slot has its latent location **exposed** when $u\le\delta$. This last detail keeps the number of variants hiding any one location small, even if the corresponding reference slot is empty.

All three rows of the table satisfy (3). Neither the occupancy nor the exposure rule at a layer uses the current location words. Thus (6) is well defined inductively and each variant is legal through $T$.

### A pointwise bound on agreement

**Lemma 3.** For every fixed $X,i$, after any number of layers, compare the variant at $X$ with the reference at $X^{[i]}$. At any given address already assigned they agree with probability at least $1-\delta$ over the replacements.

*Proof.* This is exact for common constants and exposed raw rows. At the erased row a fixed location is hit with probability at most $2^{-\ell}$. At a hidden slot the variant is empty and a mark in the resampled reference requires the independent replacement word to hit the specified location. Its probability is also at most $2^{-\ell}$. An exposed $C$ slot is occupied in both. For an exposed $D$ slot the rule chooses either occupancy with $u\ge1-\delta$ or absence with $u\le\delta$. The exposed location agrees. Adding this layer's hidden set cannot change the resampled reference answer used in (6), since that answer depends only on earlier layers. The same reasoning keeps all older bounds valid. $\square$

It follows that whenever variant $i$ accepts a fixed $K$ query using only processed addresses, the resampled reference accepts with probability at least $1-T\delta$. Fix $X$ and take one accepting path from the variant. The path uses at most $T$ oracle reads, and agreement at those fixed addresses suffices. This assertion concerns a **single** query at a time. We will not take a union bound on an error of order $\delta$ over exponentially many queries.

## 5. Simultaneous stability

**Lemma 4.** For fixed $d$ and every sufficiently large $n$ there is a choice of $X$ for which the following holds, with a polynomial $B(n)$ depending on $d$ but independent of the earlier prefix. For each direct address of length at most $T$ and for each $K$ query of length at most $T$, at most $B(n)$ variants give a different answer from the reference. The exceptional indices can be different for different queries.

*Proof.* First check the hypotheses of Corollary 2 on the **reference**. A raw location test is a conjunction of bit comparisons. Given circuits for lower direct bits, acceptance of a fixed $K$ query is an OR over accepting transcripts, each an AND of at most $T$ signed lower bits. One can enumerate nondeterministic choices and putative oracle replies, simulate with those replies and discard transcripts that do not accept. This circuit has one output per query and at most $2^{\operatorname{poly}(T)}$ gates including repetitions. A deterministic header computation can likewise be unrolled as an OR of accepting transcripts over signed direct and $K$ bits. The reference slot bit is a location equality together with the condition in (4). Invalid queries and constants pose no problem. Each layer increases depth by a constant, and the number of layers for fixed $d$ is constant. Negations can be pushed to inputs using De Morgan's laws. The same argument handles all final $K$ queries. Thus the functions tested below have constant depth and size $2^{\operatorname{poly}(n)}$, and there are at most $2^{\operatorname{poly}(n)}$ of them. No such bound is required of (6) or of any variant computation. The [direct switching argument](Details.md#1-a-direct-approximation-argument-for-the-reference-probes) gives another proof of the needed approximation for this whole class of networks, with explicit constants.

Use the following whole family, including tests on **partially written boards**. Let $J$ count the layers of slots, $Q$ the set of all $K$ queries of length at most $T$, and $H$ the headers in the new length interval. At boundary $j=0,\ldots,J$ use the old prefix, the raw assignments, and layers through $j$. Give every as yet unwritten slot the constant value zero. Test all of $Q$ and the negations of all the header outputs in $H$ on that board. The constants make this construction meaningful even for a test that could read a future slot. The circuit argument just given applies verbatim at every boundary. No future location word occurs as an input to such a circuit. The masks contain just the words hidden through boundary $j$. For a header actually written next, the length bound ensures that its answer is already final. The negation in the header tests gives exactly the probability of false required in (6), and leaves absolute changes invariant.

Here are explicit polynomial bounds for the induction. Fix a uniform polynomial degree bound $D\ge1$ from Corollary 2. At a boundary let $L$ bound both the overlap of the hidden sets and the number of variants disagreeing at each assigned direct address. Initially take $L=1$. Form

$$
       S=6(DL)^3+1,\qquad
       E=\lceil S/\delta\rceil,\qquad
       K_{\ast}=TL+E,\qquad L'=L+T K_{\ast}+E .
       \tag{7}
$$

Use $L'$ as the bound for the next boundary. Iterate for the fixed number of layers and also form $K_{\ast}$ at the last boundary. These are all polynomial bounds fixed **before** choosing $X$. Corollary 2 gives a common choice of $X$ such that all the implications (2) needed at these boundaries hold, with the respective $L$. Fix such an $X$.

For clarity, if every approximation has mean absolute error at most $\varepsilon$, the sum of the error budgets in Lemma 1 is bounded by

$$
 (J+1)(|Q|+|H|)\,(D L_J+1+2N)\,\varepsilon,
$$

where $L_J$ is the last value in (7) and $N$ is the number of rows. Take $\varepsilon=2^{-n^c}$ with $c$ large enough that $\log_2((J+1)(|Q|+|H|+1)(1+2N))=o(n^c)$. For **any** fixed such $c$, the Fourier theorem still gives a polynomial $D$, and hence a polynomial $L_J$. Their logarithms add only $O(\log n)$ to the required accuracy. The displayed quantity tends to zero. This order of choice avoids dependence of the accuracy exponent on the degree it produces. A monomial in at most $D$ individual bits uses at most $D$ location words, giving precisely a local summand for the estimate.

Suppose the direct and overlap bounds hold at the current boundary.

1. **A $K$ query true in the reference.** Fix one actual accepting path. Its at most $T$ direct reads survive together in all but at most $TL$ variants, so the path still accepts there.
2. **A $K$ query false in the reference.** If it is true in variant $i$, Lemma 3 and the accepting-path argument give conditional probability at least $1-T\delta$ of reference acceptance on resampling the hidden blocks for $i$. Here the actual reference at $X$ rejects, while the resampled reference may accept. Thus $b_f(X,i)\ge1-T\delta>\delta$ for this query function $f$. By (2) there are at most $E$ such indices. Together the first two cases give the bound $K_{\ast}$ for each $K$ query.
3. **A new header.** Follow its deterministic reference transcript. The direct and $K$ bounds imply that $a$ in (6) equals the reference answer in all but at most $T K_{\ast}$ variants. Also, by (2) for $f_z$, at most $E$ indices have $b_{f_z}(X,i)>\delta$. Outside both exceptions the conditional probability in (6) is at most $\delta$ if the reference answer is one, and at least $1-\delta$ if it is zero.
4. **New slots.** For every index outside those exceptions, the rule chooses exactly the reference state and exposes **both** locations. This follows by the first row of the rule when the answer is one and the second row when it is zero. Consequently each new location is hidden for at most $TK_{\ast}+E$ indices, and each new direct bit differs for at most that many indices. This proves both required bounds with $L'$.

Induction gives the result, using steps 1 and 2 once more after the last layer. Take $B$ to dominate all final bounds. $\square$

Two quantifiers in this proof are useful. The exceptional-set bound is simultaneous over all bounded queries because the small Fourier approximation error is used **before** applying a union bound. In contrast, the conditional estimate of Lemma 3 is only used for the path of one query at a time. The reference computations are low-depth functions of genuine independent bits, even though conditioning and hiding in a variant may involve large computations.

## 6. Diagonalization

Enumerate probabilistic machines with direct and $K$ access and explicit polynomial time bounds, repeating each infinitely often. These include simulations of every bounded-error machine with an $\mathrm{NP}^A$ oracle. Process one at a time, extending the legal prefix. Take $d$ large enough that $T=n^d$ bounds the time, coin use and query lengths at all sufficiently large $n$.

Use Lemma 4. For any fixed random tape, a disagreement in output between the reference and a variant requires a disagreement on the reference path. By that lemma at most $TB(n)$ indices can cause one. Let $p$ and $p_i$ be acceptance probabilities on input $1^n$ in the reference and the variants. Averaging over tapes gives

$$
              \sum_i |p_i-p|\le T B(n).
              \tag{8}
$$

For either initial bit there are $2^{n-1}$ row choices, so for large $n$ each half has a choice with $|p_i-p|<1/12$. If $p\ge1/2$ retain such a variant with initial bit zero. Otherwise retain one with initial bit one. In both cases the error exceeds $5/12$ on the final answer for that input. The entire chosen prefix through $T$ is fixed. All queries of the computation, including those inside $K$, stay within it.

The successive bounds grow strictly. Take the union of the prefixes, reading each bit once its length has been covered. Each constraint and each chosen failure involves only a bounded portion of the oracle, so all persist in the union. Every machine occurs infinitely often. Together with Section 3 this proves (1).

## 7. Coherent queries

Fix any countable list of circuit families with polynomially bounded query counts and query lengths on the unary inputs. Interleave the list with the classical enumeration, repeating each entry infinitely often. Each entry specifies a finite circuit at every length, with a fixed initial state, isometries between oracle gates, bit-flip membership queries and a final acceptance subspace spanned by a subset of the computational basis. The list is fixed before the oracle. There is no size restriction on the oracle-independent computation.

For the reference state before query $t$, let $w_{t,i}$ be the total squared amplitude on addresses where variant $i$ would differ from the reference. By Lemma 4, $\sum_i w_{t,i}\le B(n)$ at each step. The usual hybrid argument [Bennett et al.][BBBV] bounds the distance between final state vectors by $2\sum_t\sqrt{w_{t,i}}$. Indeed, replace queries one at a time with the reference used in the prefix. The suffix preserves distance, and the two query operators agree away from the differing addresses. The difference in acceptance probabilities is at most twice that distance by Cauchy–Schwarz. Thus for at most $T$ queries

$$
       \sum_i |p_i-p|^2\le 16 T^2 B(n).
$$

Again both initial bits have variants within $1/12$ of $p$, and the same choice of opposite output works. The resulting error is greater than $5/12$ on arbitrarily long unary inputs for each listed family. The prefix bound includes all labels, so all those failures persist.

**Model remark.** For standard uniform $\mathrm{BQP}^{\mathrm{NP}}$, choose the list induced by clocked generators over a fixed universal gate alphabet, with computational basis ancillas and bit-flip membership queries. Direct and $K$ access can be treated as queries to a single tagged oracle. Queries to any fixed NP set can be translated reversibly to $K$. A generator with direct oracle access can itself be simulated in a preliminary part of the circuit. The [supplement](Details.md) explains the real representation used by the formal statement.

## 8. Scope

The result uses a legal **variant** at every stage. The all-marked reference is only a device in an existence proof. Neither a detector for whether the reference is legal nor a flag for the exceptional row is included in the oracle. The lower-bound language is tally and so has a trivial nonuniform decision procedure with one advice bit. The lower bounds here are uniform. They do not contradict nonuniform consequences of a Boolean-hierarchy collapse.

The [Lean proof](README.md) includes the approximation for the actual networks, prefix extension, and infinite diagonalization. The theorem [`world`](../TruthMines/Results/BooleanOracle/Solution.lean) (specified in [`Statement.lean`](../TruthMines/Results/BooleanOracle/Statement.lean) and assembled in [`World.lean`](../TruthMines/Results/BooleanOracle/World.lean)) specializes the collapse, strict separation and randomized lower bound to clocked binary stack programs. `quantum_world` adds any prescribed countable list of polynomial-query circuit families. The [supplement](Details.md) gives the paper simulations connecting these presentations to standard machines. The diagonal construction makes choices of extensions. We claim existence without a computability requirement on the resulting oracle.

### Sources

* [Hemaspaandra, Ramachandran and Zimand, *Worlds to Die For*][HRZ].
* [Fortnow, *Worlds to Die Harder For*, §5.4][F].
* [Fortnow, *Resolving the Open Oracle Questions of Worlds to Die Harder For*, December 2026 manuscript and status table][STATUS].
* [Buhrman and Fortnow, *Two Queries*, Theorem 5.3][BF].
* [Linial, Mansour and Nisan, *Constant Depth Circuits, Fourier Transform, and Learnability*][LMN].
* [Tal, *Tight Bounds on the Fourier Spectrum of AC⁰*, CCC 2017][T].
* [Bennett, Bernstein, Brassard and Vazirani, *Strengths and Weaknesses of Quantum Computing*][BBBV].

[HRZ]: https://hdl.handle.net/1802/646
[F]: https://lance.fortnow.com/papers/files/open-oracle-survey.pdf
[STATUS]: https://github.com/fortnow/AI-Papers/blob/50ed034c9c1a9be7b08d3722eaa213108621b757/oracle-questions-resolved.tex#L157-L160
[BF]: https://lance.fortnow.com/papers/files/queries.pdf
[LMN]: https://doi.org/10.1145/174130.174138
[T]: https://doi.org/10.4230/LIPIcs.CCC.2017.15
[BBBV]: https://arxiv.org/abs/quant-ph/9701001
