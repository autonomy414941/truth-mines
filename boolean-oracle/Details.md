# Model and quantitative details

This supplement to the [proof](Proof.md) gives the direct approximation argument, identifies the binary computation problems, and explains how to specialize the circuit statement to a conventional uniform model. The [module index](README.md) links to the Lean proofs.

## 1. A direct approximation argument for the reference probes

The proof in Section 2 of the manuscript invokes a standard theorem for arbitrary shallow circuits. The probes used in Section 5 also admit the following self-contained bound. A certificate fixes a set of coordinates at their actual values such that every extension has the same answer. A positive width bound constrains certificates on yes-inputs. A two-sided width bound constrains both answers.

### Restricting one positive test

Suppose $g$ is Boolean with positive width at most $w\ge 1$. Choose one positive certificate for each yes-input, and order this finite list of terms. At a partial assignment, a term is live if no assigned variable contradicts it. A first live term with no free variable forces one. The absence of a live term forces zero.

For $R\ge 8(w+1)^4$, leave each variable free with probability $1/(2R+1)$, fixing it to either bit with probability $R/(2R+1)$ each. We claim that the probability of **failing** to have two-sided width $w$ after restriction is at most $2^{-w}$.

Take such a bad restriction with budget $w$. For the first live term let $S$ be its free coordinates. If $|S|$ exceeds the remaining budget, record those coordinates as a last packet. Otherwise some assignment of $S$ leaves a restriction bad for budget decreased by $|S|$. If all assignments were good, exposing $S$ and using the certificate for the resulting restriction would suffice. Record a bad branch and continue. Each packet is nonempty. The total number of recorded coordinates lies between $w+1$ and $2w$.

Form a more fixed restriction by setting each packet to the **satisfying values** of its term. Also write a message, one token per newly fixed coordinate, recording packet size, index of the coordinate within the term and the branch bit. Use satisfying bits for the final packet and pad the message to $2w$ with blank tokens with size zero. There are at most $2(w+1)^2$ possible tokens. The first term is still the first live term of the compressed restriction. Earlier terms had already been contradicted before recording this packet. Its original free positions are recoverable from their indices. Change them to their recorded branch bits and decode the next packet in the same way. Finally free all recorded coordinates. Thus the pair consisting of the compressed restriction and message determines the original restriction.

The unnormalized weight of a restriction with $f$ fixed coordinates is $R^f$. On compression its weight increases by at least $R^w$. For each compressed restriction there are at most $[2(w+1)^2]^{2w}$ messages. The ratio of the latter count to $R^w$ is at most $2^{-w}$. This proves the claim.

### From restrictions to Fourier mass

Write $E_d(g)$ for the sum of squared Walsh coefficients of $g$ on supports of size greater than $d$, using uniform measure and the values zero and one. Two facts give the degree bound.

1. Positive width $p$ and negative width $q$ give exact degree at most $pq$. If there is a yes-input, expose a positive certificate for it. Every negative certificate must conflict with this certificate somewhere. In each branch with a no-input this reduces the negative width by at least one, and the positive width does not increase. Induct on $q$ and multiply the branch polynomials by the corresponding assignment indicators. The constant cases are immediate.
2. Partition the bits into $B$ buckets. For a bucket $b$ fix every bit outside $b$ independently and uniformly, obtaining $g_b$. Then
   $E_{Bd}(g)\le\sum_b \mathbb E E_d(g_b)$.
   Indeed, for a fixed support inside $b$, the restricted Walsh coefficient is a signed sum of the original coefficients having this intersection with $b$. The signs are the outside Walsh characters. By orthogonality the expected square is the sum of the corresponding squares. Every support of size greater than $Bd$ meets some bucket in more than $d$ bits.

Consider a network of $a$ layers of at most $M$ positive tests each, followed by one two-sided test. All tests have width at most $w\ge1$ on their respective input wires. The initial wires can themselves be arbitrary functions of the original bits with two-sided width at most $k\ge 1$. Set

$$
 U=w^{a+1}k,\quad R=8(U+1)^4,\quad B=2R+1,\qquad
 D=B^a U^2,\qquad A_0=0,\quad A_{j+1}=B(A_j+M).
$$

The output has $E_D\le A_a 2^{-k}$. For the first layer, substituting the initial wires gives positive width $wk$. Color every input bit independently and uniformly with one of $B$ colors. For a given color the experiment of fixing all other colors has exactly the restriction law above. Except with probability at most $M2^{-wk}$, the entire first layer then has two-sided width at most $wk$. Apply induction to the remaining layers with initial width $wk$, the same $U,R,B$, and one fewer layer. In the exceptional case the tail is at most one by Parseval. The bucket inequality, now also averaged over colorings, gives the displayed recurrence. The case of zero remaining layers uses fact 1. Fourier truncation and Cauchy–Schwarz give mean absolute error at most $\sqrt{A_a2^{-k}}$.

### Applying the bound at every layer boundary

Use $w=T+1$ and $a=2J+1$. Keep two copies of the finite address index set. One stores the actual bits of the partially filled reference board. The other always stores comparisons with the underlying location words. All initial wires depend on at most $\ell$ bits. Common constants and earlier fixed addresses can be substituted for free.

The first layer of a pair appends all inner answers, each of positive width at most $T$. The second layer updates precisely those reference slots due at this boundary. It conjoins a location comparison with a function of the header answer. The latter requires at most $T$ bits of the preceding wires to certify either value. All unchanged wires are projections. For a probe at boundary $j$, use $j$ pairs of layers, append all inner answers once more, then read the requested answer or the negation of any header. This last test has two-sided width at most $T+1$. This also covers queries outside the actual transcripts and tests of future headers on boards with the unwritten slots still zero.

Let $h$ count active headers, $q$ count inner queries, $N=2^n$ and $W=2^\ell$. It suffices to take $M=2(N+2h)W+q$. Using $L_J$ obtained from (7) in the manuscript with degree $D$, put

$$
 S=1+(J+1)(q+h)(D L_J+1+2N).
$$

For the simultaneous estimate it suffices that $k\ge\ell$ and $A_a S^2\le 2^k$. Choose $k=n^c$ with $c$ larger than the degrees of fixed polynomial bounds for the logarithms of $M+1,h+1,q+1,N+1$. For fixed $J$ and polynomial $T$ the parameters $U,B,D,L_J$ are polynomial in $n$ for every such fixed $c$. The logarithm of $A_a S^2$ is then $o(k)$. In the formal proof the reciprocal of $S$ is used for the mean error. Grouping a low-degree Walsh term into words gives a function of at most $D$ words. This is the local sum required by the resampling lemma.

## 2. Which languages are being separated?

The definitions in [Statement/Defs.lean](../TruthMines/Results/BooleanOracle/Statement/Defs.lean) and [World](../TruthMines/Results/BooleanOracle/World.lean) specialize the general separation theorem to an explicit machine model. Here are the simulations and the conventions for comparing classes. All reductions in this section can be computed without access to the constructed oracle.

### Binary oracle

A key is a finite binary word. The functions `bits` and `word` identify a word of length $s$ with $s$ and its $s$ indexed bits. Define $[z]$ by preceding each bit of $z$ with a one and appending one zero terminator. Thus $[z]x$ codes the pair $(z,x)$. The length is $2|z|+1+|x|$. Both directions have linear-time tape implementations.

For a table $A$, the binary oracle is `readBit A`. The two forms of valid queries are $0rw$ with $|r|=|w|\ge1$ and $1[z]bw$ with total length $(|z|+10)^2$. Locations are little-endian words of the prescribed length. The choice of a length-$2|z|+1$ quoting convention does not affect the proof. The length checks reject malformed inputs. Every address within capacity has a word of the stated length, and all positions past capacity have value zero on a valid table. Thus access to the binary language suffices to recover the table. Conversely, no word reads a position of greater height. The only query types in a program are to this binary oracle and, when allowed, to the specified inner language.

### A clocked program

A fixed program uses a finite set of numbered binary stacks and a finite control. A line is encoded by four unary fields, giving its opcode, stack number, zero successor and one successor. The fields are paired and the lines are quoted consecutively. Every list of lines can be encoded, as `fetch_program` verifies. The parser is total, treating a missing line as rejecting. The contents of the fields matter only through their lengths. At most finitely many different lines and stack indices can occur in any fixed code. The operations are halt rejecting, halt accepting, push either bit, pop and branch on the bit, test for empty, branch on a choice bit, and branch on a membership answer to the word on a named stack. The latter has two possible oracles. In the direct-only computation both instructions use the direct oracle. Deterministic programs use zero choices. Input and transducer output use stack zero. Halts are absorbing. Acceptance is tested at the clock, and a transducer returns the word present at the clock.

Here are explicit bounds for changing machine models.

* A tape can be represented by two stacks with the head on the top of the right stack. Moving right transfers the just-written symbol to the left stack. Moving left first replaces the current symbol and then transfers a symbol from the left stack onto it. An empty read returns a blank. Use fixed-length binary codes for the finite alphabet. The finite control implements the constant-size transfers and tests. A query tape can be copied, in order, to a designated stack by reversing through a spare stack, restoring the simulated tapes. This costs at most quadratic time for a computation of $t$ steps on input length $m$, including initialization and output, measured as a function of $m+t+1$. A branching or coin operation uses one corresponding instruction, with deterministic steps for all auxiliary work.
* Conversely, a multitape machine keeps each of the finitely many stacks of a fixed program on a tape. Reading out a query costs $O(m+t+1)$ time. The clock and fixed program cause only polynomial overhead. Even with the program supplied as data, all line numbers obtained from the program and all stack numbers are bounded by its length. A universal simulator can scan the code for each instruction and keep the stacks as delimited strings. Each stack has length at most $m+t$. Thus the same simulation has polynomial overhead in the *whole bounded description*, including the unary clock. The mathematical function giving the contents of every stack in `Config` has no data at unmentioned stack numbers except the initial input at zero.
* Every ordinary polynomial clock is bounded by $(m+2)^d$ for some fixed integer $d$. Absorbing halts allow the bound to be enlarged. A program with explicit truncation can simulate its own timeout and halt. The outer diagonal covers all program strings, all such exponents, and every assignment of the oracle answers. The same simulations preserve nondeterministic accepting paths and the distribution of independent coin instructions.

### Two complete languages

A job contains a program, the input, and a unary clock. Decoding checks that input length plus clock does not exceed job length. Canonical descriptions pass this check. A failed check returns the empty zero-time job. Noncanonical descriptions and unused fields have the total interpretation of the parser. This causes no increase in the number or length of queries.

The inner language $K^A$ has the following request forms, with the guards from [Requests](../TruthMines/Results/BooleanOracle/Requests.lean).

* The empty request rejects. The base request asks whether some choice tape accepts the indicated job with direct access to $A$.
* A cell request asks whether a particular slot contains a mark. This takes one direct query after guessing the location. Padding makes the slot accessible within the request length.
* A row request on $(b,x,y)$ for $x=1^n$, $n\ge1$, and $|y|=n-1$ tests the row $by$. Other lengths $|y|$ give true on such an $x$. On any other $x$ the request returns false exactly when $b=0$ and $y$ is empty.

A failed length guard rejects. These are all NP predicates. More precisely the bounded verifier `cert` uses a string of at most the request length. On a base request it checks the accepting computation and requires unused guess positions to be zero. Every accepting path is represented, and this convention avoids multiplying a path by its unused choices. On an occupied cell or row the full binary location witnesses the answer. In the deterministic true case of a row request the unique certificate is all zero. All of these checks are polynomial time given the binary oracle. The Lean proof `cert_iff` is used only on valid tables. The simulation of the positive tests requires no validity assumption.

A header either runs a deterministic job with direct and $K^A$ access or evaluates the difference of two inner answers or the NAND of two such differences. There is again a length guard. For $s$ bits of description the job makes at most $s$ queries, each of length at most $s$, on any actual or hypothetical transcript. The Boolean forms also satisfy these bounds. The membership test for an inner query at such a transcript uses direct answers of length at most $s$. This gives the two-sided and positive certificate bounds on the formal library.

The same wrapper sending $x$ to the base description with program $z$, input $x$, and clock $(|x|+2)^d$ works for both complete languages. For the first, `K_bundle` identifies the answer with the existence of an accepting choice tape. For the second, `head_bundle` identifies it with deterministic acceptance. Any fixed auxiliary $\mathrm{NP}^A$ oracle can be used through this first wrapper, also when queries depend on earlier replies. This proves the two completeness assertions without an oracle-dependent many-one map.

### Class definitions

The seed maps include every unrelativized clocked word transducer, and the wrappers just described. The finite grammar `MapExpr` adds identity, a fixed empty request, cell requests around a subexpression, and the Boolean header forms on four subexpressions. These operations take polynomial time to perform on their input words. Each expression has fixed finite depth, so every such map has a polynomial-time implementation. Conversely every polynomial-time map has a transducer in the enumeration. The grammar makes syntactic closure explicit in Lean, without assuming closure of the classes it generates.

It follows that `NP A` and `PNP A` are the ordinary relativized classes $\mathrm{NP}^A$ and deterministic polynomial time with both oracles. The formal `UP A` uses inner reductions whose outputs have at most one accepting certificate. The certificate verifier above puts this class in ordinary $\mathrm{UP}^A$. Every ordinary $\mathrm{UP}^A$ machine has the path-preserving stack simulation and wrapper, so it is also captured. In fact `Valid.intermediate` applies to **every** class between the slot tests and the inner reductions. Thus even just the unambiguous location tests suffice on the upper-bound side.

NAND generates all Boolean operations. The finite Boolean closure of $\mathrm{NP}^A$ is the Boolean hierarchy. Allowing bounded existential projection as well gives the polynomial hierarchy. Each projection encodes its pair by a fixed three-bit prefix followed by $[x]y$, with $|y|\le (|x|+1)^d$. Both the construction and the inverse on its range are polynomial time. A finite expression of such projections and Boolean operations is in PH. In the other direction write an alternating polynomially bounded formula with a polynomial-time oracle predicate at its end. The innermost predicate parses the nested pair encodings, enforces the intended bounds, and evaluates the original predicate. At a universal quantifier, inputs outside the intended bound are made vacuously true, and at an existential one they are false. The first invalid choice determines the result on a malformed tuple. Finite exceptional lengths, including the empty word, can be handled by hardwiring membership in the innermost predicate. This realizes ordinary PH in the presentation. For the strict separation only a single projection of a negative row test is needed.

One subtlety concerns the lower bound. Time for the inner test is arbitrary polynomial time in its own query length. The *number and lengths of direct oracle reads on a path* are bounded by that length, by the unary job clock and the explicit padding. A polynomial slowdown in ordinary CPU time in the universal simulator therefore causes no change in the layer argument.

## 3. The uniform quantum model

`Stack.world` has no external parameters. The witness and its complement are treated jointly. For every randomized program and exponent the accepted fraction of choice tapes has error greater than one third on arbitrarily long unary inputs. In `Stack.quantum_world` one can prescribe any additional countable list of circuit families, with polynomial query counts and query lengths. Each family must be chosen before the final oracle. In particular the statement does not concern all advice strings chosen after that oracle is known.

A circuit on a fixed input has a finite set of classical address labels and a finite workspace. Combine unused control and data registers in the workspace. Split a complex amplitude into its real and imaginary parts by doubling that space. A membership gate permutes the zero and one answer coordinates for each accepting address and preserves the real/imaginary label. All oracle-independent gates between two reads compose to a Euclidean isometry. Operations before the first read are included in the initial vector. Acceptance is the sum of squares on a coordinate subset. These are exactly the inputs of `Trial`, which also allows aliases and labels for the two different oracles. A disabled query can be sent to a malformed word with constant zero answer. For a query to another $\mathrm{NP}^A$ language use the polynomial-time wrapping map on a fresh register and erase the register after the answer flip by reversing that computation. Thus the class in Section 7 of the manuscript is covered by taking the list of all clocked uniform circuit generators on the tally inputs. This identification of conventional quantum circuits is a simulation argument.
