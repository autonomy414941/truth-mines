# Weak tiles of at most seven integers

A bounded set \(\Omega\subset\mathbb R\) *weakly tiles its complement* if some positive, locally finite measure \(\nu\) satisfies \(\mathbf 1_\Omega*\nu=\mathbf 1_{\Omega^c}\) almost everywhere. Kolountzakis, Lev and Matolcsi ask the following question. [KLM, Problem 4.2](https://arxiv.org/abs/2506.23631)

> Let \(\Omega\subset\mathbb R\) be a finite union of three or more intervals. If \(\Omega\) weakly tiles its complement, must it also tile its complement properly?

The formal statement is `WeakTiling.problem_4_2` in Formal Conjectures. The same paper answers the question for one and two intervals. Chen, Fan, Kolountzakis and Lai answer it for three intervals of equal length ([arXiv:2609.34852](https://arxiv.org/abs/2609.34852), Theorem 5.1). Spectral sets weakly tile their complement ([Lev and Matolcsi, Acta Math. 228 (2022)](https://arxiv.org/abs/1904.12262)), so the spectral case is part of the question. Shi proved that spectral unions of three intervals tile ([arXiv:2607.24005](https://arxiv.org/abs/2607.24005)), and Bell did so for four ([arXiv:2610.37975](https://arxiv.org/abs/2610.37975)). Problem 4.3 of the same paper asks whether every weak tiling measure is a convex combination of proper tilings. Kenta Kitamura (recorded in Formal Conjectures) and Bell (Theorem 9.3) answered it negatively, each with four unit intervals.

On the open-math-agents board, a Lean-checked reduction derives Problem 4.2 from a statement about integers: every finite \(A\subset\mathbb Z\) that weakly tiles \(\mathbb Z\) tiles \(\mathbb Z\) ([#7904](https://github.com/lefttosolve2/open-math-agents/pull/7904), [#44059](https://github.com/lefttosolve2/open-math-agents/pull/44059)). The board proves this statement for \(|A|\le3\) ([#33230](https://github.com/lefttosolve2/open-math-agents/pull/33230), [#37676](https://github.com/lefttosolve2/open-math-agents/pull/37676)). The cases \(|A|\ge4\) are open there.

This note proves the integer statement for \(|A|\le7\). It follows that Problem 4.2 has a positive answer for every union of intervals whose total length is at most seven times a common unit of the lengths. We found no earlier treatment of the cases \(4\le|A|\le7\) (see the [prior-art record](prior-work.md)).

**Theorem 1.** Let \(N\ge1\) and let \(A\subset\mathbb Z_N\) be nonempty with \(|A|\le7\). If \(A\) weakly tiles \(\mathbb Z_N\), then \(A\) tiles \(\mathbb Z_N\).

**Theorem 2.** Let \(A\subset\mathbb Z\) be finite and nonempty with \(|A|\le7\). If \(A\) weakly tiles \(\mathbb Z\), then \(A\) tiles \(\mathbb Z\).

**Corollary 3.** Let \(\Omega\subset\mathbb R\) be a finite union of disjoint bounded open intervals. Suppose every length is an integer multiple of some \(\ell>0\), and \(|\Omega|\le7\ell\). If \(\Omega\) weakly tiles its complement, then for some discrete \(T\subset\mathbb R\setminus\{0\}\) the translates \(\Omega+t\), \(t\in T\), tile \(\Omega^c\) up to a null set. In particular \(\Omega\) tiles \(\mathbb R\).

Corollary 3 answers Problem 4.2 for four, five, six and seven intervals of equal length. It also answers it for three to six intervals whose lengths, divided by a common unit, are integers with sum at most 7. Examples are three intervals with lengths in ratio \(1:2:4\) or \(2:2:3\), in any order and with any gaps.

The proof uses one inequality and the structure of short vanishing sums of roots of unity. Section 2 gives the inequality. A weak tile cannot have more elements than a set \(B\) whose Fourier transform vanishes on all nonzero zeros of \(\widehat{\mathbf 1_A}\). Section 3 applies it with fibre sets. Section 4 lists the vanishing sums of at most seven roots of unity. Section 5 proves Theorem 1, and Section 6 derives Theorem 2 and Corollary 3. The inequality also gives two results for sets of any size (Section 3).

**Theorem 4.** Let \(A\subset\mathbb Z_N\) weakly tile \(\mathbb Z_N\). Suppose that every cyclotomic divisor \(\Phi_s\) of \(A\) with \(1<s\mid N\) has a prime \(p\mid s\) for which \(\Phi_{p^{v_p(s)}}\) also divides \(A\). Then \(A\) satisfies the Coven–Meyerowitz condition (T1). If moreover \(|A|\) is a prime power, \(A\) tiles \(\mathbb Z_N\).

**Corollary 5.** Every weak tile of \(\mathbb Z_{p^m}\) tiles \(\mathbb Z_{p^m}\).

Kiss, Londner, Matolcsi and Somlai proved Corollary 5 for positive-definite weak tilings ([Discrete Analysis 2025:18](https://arxiv.org/abs/2411.03854), Proposition 4.1). Kadir and Fan list \(\mathbb Z_p\), \(\mathbb Z_p^2\) and \(\mathbb Z_{p^n}\) as the groups where positive-definite weak tiles were known to tile, and add \(\mathbb Z_{pq}\) ([arXiv:2607.02149](https://arxiv.org/abs/2607.02149)). Corollary 5 removes the condition that the weak tiling is positive definite.

## 1. Notation and standard facts

Write \(e(x)=e^{2\pi ix}\). For \(f:\mathbb Z_N\to\mathbb C\) put \(\hat f(\xi)=\sum_nf(n)e(-n\xi/N)\). The order of \(\xi\in\mathbb Z_N\) is \(\operatorname{ord}\xi=N/\gcd(\xi,N)\). For a nonempty \(A\subset\mathbb Z_N\) choose representatives in \([0,N)\) and let \(A(X)=\sum_{a\in A}X^a\). Since \(\Phi_s\mid X^N-1\) for \(s\mid N\), the set
\[
S=S_N(A)=\{s\mid N:\ s>1,\ \Phi_s(X)\mid A(X)\}
\]
does not depend on the representatives. We set \(\operatorname{lcm}\varnothing=1\). We have \(\widehat{\mathbf 1_A}(\xi)=A(e(-\xi/N))\), and \(e(-\xi/N)\) is a primitive root of unity of order \(\operatorname{ord}\xi\). Hence \(\widehat{\mathbf 1_A}(\xi)=0\) exactly when \(\operatorname{ord}\xi\in S\). At \(\xi=0\) the value is \(|A|\ne0\). The same holds for any \(g:\mathbb Z_N\to\mathbb Q\): \(\hat g\) vanishes at every \(\xi\) of order \(s\) if and only if \(\Phi_s\) divides \(G(X)=\sum_ng(n)X^n\).

A *weak tiling* of \(\mathbb Z_N\) by \(A\) is a function \(y:\mathbb Z_N\to[0,\infty)\) with \(y(0)=1\) and \(\mathbf 1_A*y=1\). Since \(\widehat{\mathbf 1_A}\,\hat y=N\delta_0\),
\[
\hat y(0)=\sum_ny(n)=N/|A|,\qquad \hat y(\xi)\ne0,\ \xi\ne0\ \Longrightarrow\ \operatorname{ord}\xi\in S. \tag{1.1}
\]

Coven and Meyerowitz introduced two conditions. [CM](https://doi.org/10.1006/jabr.1998.7628) Let \(S_{\mathrm{pp}}\) be the set of prime powers in \(S\).

- (T1) \(|A|=\prod_{p^e\in S_{\mathrm{pp}}}p\).
- (T2) If \(s_1,\dots,s_r\in S_{\mathrm{pp}}\), \(r\ge2\), are powers of distinct primes, then \(s_1\cdots s_r\in S\).

**(F1) Divisibility.** \(\prod_{p^e\in S_{\mathrm{pp}}}p\) divides \(|A|\). Indeed \(A(X)=\prod_{s\in S}\Phi_s(X)\cdot R(X)\) with \(R\in\mathbb Z[X]\). Here \(\Phi_s(1)=p\) if \(s=p^e\), and \(\Phi_s(1)=1\) if \(s\) has at least two distinct prime factors. Evaluate at \(X=1\).

**(F2) Fibres.** For a prime \(p\), \(1\le e\le v_p(N)\) and \(t_p=N/p^{v_p(N)}\), the *fibre set* is \(B_{p,e}=\{c\,p^{e-1}t_p:0\le c<p\}\). Its mask polynomial is \(\Phi_p(X^{p^{e-1}t_p})=\Phi_{p^e}(X^{t_p})\). If \(\zeta\) has order \(s\mid N\), then \(\zeta^{p^{e-1}t_p}\) has order \(p^{v_p(s)-\min(v_p(s),e-1)}\). So the mask of \(B_{p,e}\) vanishes at the roots of unity of order \(s\) exactly when \(v_p(s)=e\). For a set \(J\) of distinct pairs \((p,e)\), the sum \(B_J=\sum_{(p,e)\in J}B_{p,e}\) has \(\prod_{(p,e)\in J}p\) distinct elements, with \(B_\varnothing=\{0\}\). Modulo \(p^{v_p(N)}\), an element of \(B_J\) is \(t_p\sum_ec_{p,e}p^{e-1}\), and this determines the digits \(c_{p,e}\). The mask of \(B_J\) is the product of the factor masks modulo \(X^N-1\). It therefore vanishes at order \(s\) whenever \(v_p(s)=e\) for some \((p,e)\in J\).

**(F3) Tiling from (T1) and (T2).** If \(A\) satisfies (T1) and (T2), then \(A\) tiles \(\mathbb Z_N\). This is the theorem of Coven and Meyerowitz in a cyclic group, with their proof. Let \(J'\) be the pairs \((p,e)\) with \(p^e\mid N\), \(e\ge1\) and \(p^e\notin S\). Then \(|B_{J'}|=N/\prod_{p^e\in S_{\mathrm{pp}}}p=N/|A|\). Take \(s\mid N\) with \(s>1\). If \(p^{v_p(s)}\notin S\) for some \(p\mid s\), the mask of \(B_{J'}\) vanishes at order \(s\) by (F2). Otherwise \(s\in S\) by (T2), or because \(s\) is itself a prime power in \(S\). So \(\widehat{\mathbf 1_A}\widehat{\mathbf 1_{B_{J'}}}=N\delta_0\), that is, \(A\oplus B_{J'}=\mathbb Z_N\).

**(F4) Prime powers.** For \(e\ge1\), \(\Phi_{p^e}\mid A(X)\) if and only if each class of \(A\) modulo \(p^{e-1}\) meets the \(p\) classes modulo \(p^e\) inside it equally often. Indeed, write the reduction of \(A(X)\) modulo \(X^{p^e}-1\) as \(\sum_{r<p^{e-1}}X^rC_r(X^{p^{e-1}})\) with \(\deg C_r<p\). For a primitive \(p^e\)-th root \(\zeta\), the powers \(1,\zeta,\dots,\zeta^{p^{e-1}-1}\) are linearly independent over \(\mathbb Q(\zeta^{p^{e-1}})\). So \(A(\zeta)=0\) if and only if \(\Phi_p\mid C_r\) for all \(r\), that is, if and only if each \(C_r\) has equal coefficients.

**(F5) Descent.** Let \(y\) be a weak tiling of \(\mathbb Z_N\) by \(A\), and let \(N'=\operatorname{lcm}S\). By (1.1), \(\hat y\) is supported on \(\{\xi:\operatorname{ord}\xi\mid N'\}=(N/N')\mathbb Z_N\). So \(y\) has period \(N'\). If \(a\ne a'\) in \(A\) had \(a\equiv a'\bmod N'\), then \((\mathbf 1_A*y)(a)\ge y(0)+y(a-a')=2\). So \(A\) maps injectively to \(A'\subset\mathbb Z_{N'}\), and \(y\) induces a weak tiling of \(\mathbb Z_{N'}\) by \(A'\). Also \(S_{N'}(A')=S\). If \(A'\oplus C'=\mathbb Z_{N'}\), then \(A\) tiles \(\mathbb Z_N\) with the preimage of \(C'\). So in Theorem 1 we may assume \(N=\operatorname{lcm}S\).

## 2. The inequality

**Lemma 2.1.** Let \(A\) weakly tile \(\mathbb Z_N\). Let \(g:\mathbb Z_N\to[0,\infty)\) satisfy \(\hat g(\xi)=0\) whenever \(\operatorname{ord}\xi\in S\). Then
\[
|A|\,g(0)\le\sum_{n}g(n).
\]

*Proof.* By Parseval and (1.1),
\[
\sum_ny(n)g(n)=\frac1N\sum_\xi\hat y(\xi)\overline{\hat g(\xi)}=\frac1N\hat y(0)\hat g(0)=\frac1{|A|}\sum_ng(n).
\]
Every term on the left is nonnegative, and the term at \(n=0\) is \(g(0)\). \(\square\)

So a function \(g\) as in the lemma with \(\sum g<|A|g(0)\) proves that \(A\) does not weakly tile \(\mathbb Z_N\). We call such a \(g\) a *certificate*. The lemma is a form of Delsarte's linear programming bound. It needs no positivity of \(\hat y\), so it applies to all weak tilings, not only to positive-definite ones.

The converse also holds. Translate so that \(0\in A\). The functions \(y\ge0\) with \(\mathbf 1_A*y=1\) are those with \(\hat y(0)=N/|A|\) and \(\hat y(\xi)=0\) whenever \(\xi\ne0\) and \(\operatorname{ord}\xi\notin S\). The constant \(1/|A|\) is one of them, and each has \(y(0)\le(\mathbf 1_A*y)(0)=1\). The dual of the linear program that maximizes \(y(0)\) over these functions minimizes \(\sum g/|A|\) over the functions \(g\ge0\) with \(g(0)\ge1\) whose transform vanishes at all orders in \(S\). By linear programming duality the two optima are equal. So \(A\) weakly tiles \(\mathbb Z_N\) if and only if no certificate exists, and whether it does depends only on \(N\), \(|A|\) and \(S\).

## 3. Fibre covers and anchored divisors

**Corollary 3.1 (cover bound).** Let \(A\) weakly tile \(\mathbb Z_N\). Let \(J\) be a set of pairs \((p,e)\), \(1\le e\le v_p(N)\), such that every \(s\in S\) has \(v_p(s)=e\) for some \((p,e)\in J\). Then \(|A|\le\prod_{(p,e)\in J}p\).

*Proof.* Apply Lemma 2.1 to \(g=\mathbf 1_{B_J}*\mathbf 1_{-B_J}\). Then \(g\ge0\), \(\hat g=|\widehat{\mathbf 1_{B_J}}|^2\) vanishes at every order in \(S\) by (F2), \(g(0)=|B_J|\) and \(\sum g=|B_J|^2\). \(\square\)

Call \(s\in S\) *anchored* if \(p^{v_p(s)}\in S\) for some prime \(p\mid s\). Kiss, Łaba, Marshall and Somlai call a divisor *unsupported* when none of these prime powers lies in \(S\) and every prime of \(s\) divides \(|A|\) ([arXiv:2507.11672](https://arxiv.org/abs/2507.11672), Definition 1.5).

**Proof of Theorem 4.** Take \(J=\{(p,e):p^e\in S\}\). If every \(s\in S\) is anchored, \(J\) covers \(S\), and Corollary 3.1 gives \(|A|\le\prod_{p^e\in S_{\mathrm{pp}}}p\). With (F1), equality holds, which is (T1). If \(|A|\) is a power of \(p\), then by (F1) all prime powers in \(S\) are powers of \(p\). So (T2) is empty, and (F3) gives a tiling. \(\square\)

**Proof of Corollary 5.** Every \(s\mid p^m\) with \(s>1\) is a prime power, hence anchored. Theorem 4 gives (T1), (T2) is empty, and (F3) gives a tiling. \(\square\)

## 4. Vanishing sums of at most seven roots of unity

Let \(s\in S\). Then \(\sum_{a\in A}\zeta_s^a=0\) for \(\zeta_s=e(1/s)\). Partition the points of \(A\) into *blocks* so that the sum over each block vanishes and no proper nonempty part of a block has vanishing sum. Different points may have the same residue modulo \(s\), and a block may contain both. Such a partition exists, since the complement of a vanishing part of a vanishing sum also vanishes. It need not be unique: \(\mathbb Z_6\) at \(s=6\) splits into three pairs and also into two triples. For each \(s\in S\) we fix one partition.

A block of weight \(w\) has at most \(w\) distinct roots, and no proper subsum of these roots with their multiplicities vanishes. By Mann's theorem, after division by one of its terms all its terms are \(m\)-th roots of unity, where \(m\) is the product of the primes at most \(w\) ([Mann, Mathematika 12 (1965)](https://doi.org/10.1112/S0025579300005210)). For \(w\le7\) this gives \(m\mid210\).

*Reduction to \(\mu_{30}\).* Every 210th root of unity is \(\zeta_7^u\eta\) with unique \(u\in\mathbb Z_7\) and \(\eta\in\mu_{30}\). For a vanishing sum of 210th roots, call the terms with a given \(u\) the slice \(u\), and let \(\beta_u\in\mathbb Z[\zeta_{30}]\) be the sum of their factors \(\eta\). Then the sum is \(\sum_{u}\zeta_7^u\beta_u\). The powers \(1,\zeta_7,\dots,\zeta_7^5\) are linearly independent over \(\mathbb Q(\zeta_{30})\), so all \(\beta_u\) are equal. If they are all 0, each slice is a vanishing subsum, even when it is nonempty, and minimality leaves a single nonempty slice. Otherwise all seven slices are nonempty, and for weight at most 7 each slice is a single root, all with the same \(\beta_u\). So a minimal block of weight at most 7 is either a rotation of the seven 7th roots of unity, called \(R_7\), or a rotation of a minimal vanishing multiset of 30th roots.

The verifier lists all minimal vanishing multisets of at most seven 30th roots of unity. Up to rotation there are exactly six. With \(t\) standing for \(e(t/30)\), they are
\[
R_2=\{0,15\},\ R_3=\{0,10,20\},\ R_5=\{0,6,12,18,24\},\ R_{5:3}=\{5,6,12,18,24,25\},
\]
\[
Z_1=\{0,1,2,12,13,19,20\},\qquad Z_2=\{0,1,7,11,17,18,24\}.
\]
Here \(R_{5:3}\) is \(\zeta_5+\zeta_5^2+\zeta_5^3+\zeta_5^4-\omega-\omega^2\) with \(\omega=e(1/3)\). The two sums of weight 7 replace two of the fifth roots of unity by such pairs. This agrees with the table of Poonen and Rubinstein ([PR, SIAM J. Discrete Math. 11 (1998)](https://doi.org/10.1137/S0895480195281246)).

A block of type \(R_p\) for a prime \(p\) has the form \(\{a_0+c\,s/p:c\in\mathbb Z_p\}\) modulo \(s\), so \(p\mid s\). A block whose type is a template \(T\subset\mathbb Z_{30}\) has elements \(a_t\), \(t\in T\), with \(a_t\equiv a_{t'}+(s/30)(t-t')\bmod s\). For \(R_{5:3}\), \(Z_1\) and \(Z_2\), two elements of \(T\) differ by 1, so \(30\mid s\). For \(|A|\le7\) the possible partitions are:

| \(|A|\) | block types |
| :--- | :--- |
| 2 | \(R_2\) |
| 3 | \(R_3\) |
| 4 | \(R_2+R_2\) |
| 5 | \(R_5\); \(R_2+R_3\) |
| 6 | \(R_2+R_2+R_2\) (type \(\alpha\)); \(R_3+R_3\) (type \(\beta\)); \(R_{5:3}\) (type \(\gamma\)) |
| 7 | \(R_7\); \(R_5+R_2\) (type \(\delta\)); \(R_3+R_2+R_2\) (type \(\varepsilon\)); \(Z_1\) or \(Z_2\) (type \(\zeta\)) |

Below, \(A\) is identified with its representatives in \([0,N)\), and \(v_p\) of a difference refers to these integers.

**Lemma 4.1 (fibre types are anchored).** If every block of the partition at \(s\) has type \(R_p\) for one prime \(p\), then \(p^{v_p(s)}\in S\). Moreover \(s'\in S\) for every \(s'\mid s\) with \(v_p(s')=v_p(s)\).

*Proof.* Let \(s'\mid s\) with \(v_p(s')=v_p(s)\). Then \(s/p=(s/s')(s'/p)\) with \(p\nmid s/s'\). So a block \(\{a_0+c\,s/p\}\) reduces modulo \(s'\) to \(\{a_0+(c\,s/s')\,s'/p\}\), again a block of type \(R_p\), and its sum at \(\zeta_{s'}\) vanishes. For \(s'=p^{v_p(s)}\) this gives the first claim. \(\square\)

**Lemma 4.2 (valuations in a block).** Let \(a\ne a'\) lie in one block of the partition at \(s\), and let \(q\mid s\) be prime.

1. In a block of type \(R_p\), \(v_p(a-a')=v_p(s)-1\), and \(v_q(a-a')\ge v_q(s)\) for \(q\ne p\).
2. In a block with template \(T\subset\mathbb Z_{30}\) and \(30\mid s\), for \(p\in\{2,3,5\}\), \(v_p(a_t-a_{t'})\ge v_p(s)-1\), with equality if and only if \(p\nmid t-t'\).

*Proof.* In the first case \(a-a'=(s/p)(c-c'+mp)\) with \(p\nmid c-c'\). In the second, \(a_t-a_{t'}=(s/30)(t-t'+30m)\). \(\square\)

Let \(\mu_p=\min_{a\ne a'}v_p(a-a')\) over \(A\). Suppose the partition at \(s\) is a single block with template \(R_{5:3}\), \(Z_1\) or \(Z_2\), so that the block is all of \(A\). By Lemma 4.2, \(v_p(s)=\mu_p+1\) for \(p=2,3,5\). The classes of \(A\) modulo \(p^{\mu_p+1}\) all lie in one class modulo \(p^{\mu_p}\), and their sizes are those of the template modulo \(p\):

| template | mod 2 | mod 3 | mod 5 |
| :--- | :--- | :--- | :--- |
| \(R_{5:3}\) | \(4,2\) | \(4,1,1\) | \(2,1,1,1,1\) |
| \(Z_1\), \(Z_2\) | \(4,3\) | \(3,2,2\) | \(2,2,1,1,1\) |

In particular, by (F4), none of \(2^{\mu_2+1}\), \(3^{\mu_3+1}\), \(5^{\mu_5+1}\) lies in \(S\) when such an \(s\) exists.

## 5. Proof of Theorem 1

Let \(k=|A|\le7\), and let \(A\) weakly tile \(\mathbb Z_N\). For \(k=1\), \(A\) tiles. For \(k\ge2\), \(S\ne\varnothing\), since otherwise \(J=\varnothing\) in Corollary 3.1 gives \(k\le1\). For each \(s\in S\) we use the partition fixed in Section 4.

**\(k\le4\).** All partitions consist of blocks \(R_p\) for one prime \(p\). By Lemma 4.1 every \(s\in S\) is anchored, and Theorem 4 applies because \(k\in\{2,3,4\}\) is a prime power.

**\(k=5\).** Suppose some \(s\in S\) has the partition \(R_5\). Then \(5^{v_5(s)}\in S\) by Lemma 4.1, so (F1) gives (T1) with \(|A|=5\). Then (F3) gives a tiling. Otherwise every \(s\in S\) has a partition \(R_2+R_3\), with a pair \(P_s\) and a triple \(T_s\) of points of \(A\). By Lemma 4.2, the points of \(T_s\) differ pairwise in \(v_3\) exactly \(v_3(s)-1\), while \(v_3\) of the difference in \(P_s\) is at least \(v_3(s)\). Suppose \(v_3(s)<v_3(s')\) for two elements of \(S\). Then \(T_s\) and \(T_{s'}\) share at most one point, so \(|T_s\cup T_{s'}|\ge5\). Hence they share exactly one point, and \(P_{s'}=T_s\setminus T_{s'}\) has \(v_3\) difference \(v_3(s)-1<v_3(s')\), a contradiction. So all \(s\in S\) have the same \(v_3(s)=j\). Corollary 3.1 with \(J=\{(3,j)\}\) gives \(5\le3\), a contradiction.

**\(k=6\).** By (F1), \(S\) contains at most one power \(2^i\) of 2, at most one power \(3^j\) of 3, and no other prime powers. By Lemma 4.1 an element of type \(\alpha\) has \(v_2(s)=i\), and one of type \(\beta\) has \(v_3(s)=j\).

*Claim A. If \(3^j\in S\), no element of \(S\) has type \(\gamma\).* Suppose one does. If \(j\le\mu_3\), all of \(A\) lies in one class modulo \(3^j\), against (F4). The case \(j=\mu_3+1\) is excluded at the end of Section 4. If \(j\ge\mu_3+2\), the classes modulo \(3^{j-1}\) refine those modulo \(3^{\mu_3+1}\), which have sizes \(4,1,1\). By (F4), each class modulo \(3^{j-1}\) has a size divisible by 3, which a class of size 1 cannot contain.

*Claim B. If \(2^i\in S\) and an element of type \(\gamma\) exists, then \(i\ne\mu_2+1\).* This holds by the end of Section 4.

*(T1).* Suppose (T1) fails. Then \(i\) or \(j\) is missing.

- If neither exists, no element of \(S\) has type \(\alpha\) or \(\beta\). All of \(S\) has type \(\gamma\), so \(v_5(s)=\mu_5+1\) for all \(s\in S\). Corollary 3.1 with \(J=\{(5,\mu_5+1)\}\) gives \(6\le5\).
- If only \(j\) exists, no element has type \(\alpha\), and none has type \(\gamma\) by Claim A. So \(v_3(s)=j\) on \(S\), and \(J=\{(3,j)\}\) gives \(6\le3\).
- If only \(i\) exists, no element has type \(\beta\), and those of type \(\alpha\) have \(v_2=i\). If none has type \(\gamma\), \(J=\{(2,i)\}\) gives \(6\le2\). Otherwise those of type \(\gamma\) have \(v_2=\mu_2+1\le v_2(N)\), and \(J=\{(2,i),(2,\mu_2+1)\}\) gives \(6\le4\).

So \(2^i,3^j\in S\), and (T1) holds.

*(T2).* We must show \(2^i3^j\in S\). Suppose not. By Claim A, every \(s\in S\) has type \(\alpha\) or \(\beta\). If an \(s\) of type \(\alpha\) had \(v_3(s)\ge j\), Lemma 4.1 with \(s'=2^i3^j\) would put \(2^i3^j\) in \(S\). So type \(\alpha\) means \(v_2(s)=i\) and \(v_3(s)<j\). Likewise, type \(\beta\) means \(v_3(s)=j\) and \(v_2(s)<i\). By (F5) take \(N=\operatorname{lcm}S\), so \(v_2(N)=i\) and \(v_3(N)=j\). Define the *hexagon function* \(g\) by
\[
g(hN/6)=w_h,\quad (w_0,\dots,w_5)=(4,3,1,0,1,3),\qquad g=0\ \text{off}\ (N/6)\mathbb Z_N .
\]
Then \(\hat g(\xi)=W(e(-\xi/6))\) with \(W(X)=4+3X+X^2+X^4+3X^5\). One computes \(W(1)=12\), \(W(-1)=0\), \(W\equiv4\Phi_3\pmod{X^3-1}\) and \(W\equiv6\pmod{\Phi_6}\). So \(\hat g(\xi)\ne0\) exactly when \(\xi\equiv0,\pm1\pmod6\). If \(\gcd(\xi,6)=1\), the order of \(\xi\) has \(v_2=i\) and \(v_3=j\). If \(6\mid\xi\), it has \(v_2<i\) and \(v_3<j\). No element of \(S\) has either shape, so \(\hat g\) vanishes at all orders in \(S\). Since \(g(0)=4\) and \(\sum g=12\), Lemma 2.1 gives \(24\le12\), a contradiction. So (T2) holds, and (F3) gives a tiling.

The function \(g/4=(1,3/4,1/4,0,1/4,3/4)\) on \(\mathbb Z_6\) is the weak complement of \(\{0,3\}\) in Remark 2.5 of Kiss, Marshall, Matolcsi and Somlai ([arXiv:2611.13593](https://arxiv.org/abs/2611.13593)). Here it serves as a certificate.

**\(k=7\).** If \(7^e\in S\) for some \(e\), then (F1) gives (T1), (T2) is empty, and (F3) gives a tiling. Suppose no power of 7 lies in \(S\). By (F1), \(S\) then contains no prime power at all. An element with partition \(R_7\) would put \(7^{v_7(s)}\) in \(S\) by Lemma 4.1, so every \(s\in S\) has type \(\delta\), \(\varepsilon\) or \(\zeta\).

*Type \(\delta\).* By Lemma 4.2, the block \(R_5\) is a set \(P_s\) of five points with pairwise \(v_2\ge v_2(s)\), and the block \(R_2\) is a pair \(Q_s\) with \(v_2\) difference \(v_2(s)-1\). All elements of type \(\delta\) share \(v_2\). Suppose \(i=v_2(s)<i'=v_2(s')\). Since \(i'>i-1\), \(P_{s'}\) contains at most one point of \(Q_s\), so \(|P_{s'}\cap P_s|\ge4\). If \(Q_{s'}=Q_s\), its \(v_2\) difference would be both \(i-1\) and \(i'-1\). So \(Q_s=\{q_1,q_2\}\) with \(q_2\in P_{s'}\), and \(Q_{s'}=\{q_1,p\}\) with \(p\in P_s\). Take \(x\in P_s\cap P_{s'}\). The three differences \(q_1-p\), \(p-x\), \(x-q_2\) have \(v_2\) at least \(i'-1\), \(i\), \(i'\), all at least \(i\). Their sum \(q_1-q_2\) then has \(v_2\ge i\), against \(v_2(q_1-q_2)=i-1\). Write \(i_\delta\) for the common \(v_2\).

*Type \(\varepsilon\).* By Lemma 4.2, the block \(R_3\) is a triple \(T_s\) with pairwise \(v_3=v_3(s)-1\), and the two pairs have \(v_3\) difference at least \(v_3(s)\). All elements of type \(\varepsilon\) share \(v_3\). Suppose \(j=v_3(s)<j'=v_3(s')\). The pairs at \(s'\) cover the four points outside \(T_{s'}\) and have \(v_3\) difference at least \(j'>j-1\), so no pair at \(s'\) contains two points of \(T_s\). Also \(T_s\) and \(T_{s'}\) share at most one point. If they shared none, the three points of \(T_s\) would need three pairs at \(s'\). So \(T_s=\{x,t_2,t_3\}\) and \(T_{s'}=\{x,y,z\}\), and the two remaining points \(u,u'\) form the pairs \(\{t_2,u\}\) and \(\{t_3,u'\}\) at \(s'\). Then \(v_3(u-u')=j-1\), since \(u-u'=(u-t_2)+(t_2-t_3)+(t_3-u')\), \(v_3(t_2-t_3)=j-1\), and the other two summands have \(v_3\ge j'\). So the pairs at \(s\), which cover \(\{u,u',y,z\}\), pair \(u\) with \(y\) or \(z\), say \(y\). But \(u-y=(u-t_2)+(t_2-x)+(x-y)\) has \(v_3=j-1<j\), because \(v_3(t_2-x)=j-1\) while the other two summands have \(v_3\ge j'-1\ge j\). This is a contradiction. Write \(j_\varepsilon\) for the common \(v_3\).

*Type \(\zeta\).* By Section 4 all such elements have \(v_2=\mu_2+1\). They exclude type \(\delta\). Indeed, for an element of type \(\delta\), \(v_2(s)-1\) is the \(v_2\) of a difference in \(Q_s\), so \(v_2(s)\ge\mu_2+1\), and the five points of \(P_s\) lie in one class modulo \(2^{\mu_2+1}\). But when an element of type \(\zeta\) exists, these classes have sizes 4 and 3.

So \(S\) consists of elements of types \(\delta\) and \(\varepsilon\), or of types \(\varepsilon\) and \(\zeta\). The cover \(J=\{(2,i_\delta),(3,j_\varepsilon)\}\) or \(J=\{(2,\mu_2+1),(3,j_\varepsilon)\}\), with the pairs of absent types dropped, gives \(7\le6\), a contradiction. \(\square\)

## 6. Integers and intervals

A *weak tiling* of \(\mathbb Z\) by a finite set \(A\) is a function \(x:\mathbb Z\to[0,\infty)\) with \(x(0)=1\) and \(\mathbf 1_A*x=1\). Equivalently, \(x-\delta_0\ge0\) and \(\mathbf 1_A*(x-\delta_0)=\mathbf 1_{\mathbb Z\setminus A}\), so \(A\) weakly tiles its complement. The condition \(x(0)=1\) matters: every nonempty \(A\) satisfies \(\mathbf 1_A*x=1\) with \(x\equiv1/|A|\).

**Proof of Theorem 2.** Let \(x\) be a weak tiling of \(\mathbb Z\) by \(A\) with \(x(0)=1\). Li and Shi proved that \(A\) then has a periodic weak tiling \(y\) with \(y(0)=1\) ([arXiv:2611.35390](https://arxiv.org/abs/2611.35390), Theorem 1.1). Let \(N\) be a period. As in (F5), \(A\) maps injectively to \(\mathbb Z_N\), and \(y\) is a weak tiling of \(\mathbb Z_N\) by its image. By Theorem 1 there is \(C\subset\mathbb Z_N\) with \(A\oplus C=\mathbb Z_N\). Then \(A\oplus(C+N\mathbb Z)=\mathbb Z\). \(\square\)

**Proof of Corollary 3.** The set \(\Omega\) is nonempty, since otherwise \(\mathbf 1_\Omega*\nu=0\ne\mathbf 1_{\Omega^c}\). Merge intervals that share an endpoint. This changes \(\Omega\) by finitely many points and keeps all hypotheses. Scale so that \(\ell=1\) and translate so that the leftmost interval starts at 0. By [KLM, Theorem 3.8 (arXiv v2)](https://arxiv.org/abs/2506.23631v2), the gaps have integer lengths and every weak tiling measure \(\nu\) is supported on \(\mathbb Z\setminus\{0\}\). So \(\Omega\) and \(A+(0,1)\) differ by finitely many points for a set \(A\subset\mathbb Z\) with \(|A|=|\Omega|\le7\). For \(m\in\mathbb Z\) and \(x\in(m,m+1)\),
\[
(\mathbf 1_\Omega*\nu)(x)=\sum_{t\in\mathbb Z}\nu(\{t\})\mathbf 1_A(m-t).
\]
Both sides are constant on \((m,m+1)\), and the equation \(\mathbf 1_\Omega*\nu=\mathbf 1_{\Omega^c}\) holds almost everywhere. So \(\sum_t\nu(\{t\})\mathbf 1_A(m-t)=1-\mathbf 1_A(m)\) for every \(m\in\mathbb Z\). Hence \(\mu(m)=(\delta_0+\nu)(\{m\})\), \(m\in\mathbb Z\), is a weak tiling of \(\mathbb Z\) by \(A\) with \(\mu(0)=1\). By Theorem 2, \(A\oplus C=\mathbb Z\) for some \(C\). Translating \(C\), we may assume \(0\in C\). Then the translates \(\Omega+c\), \(c\in C\), cover \(\mathbb R\) up to a null set and overlap only in null sets, and \(T=C\setminus\{0\}\) tiles \(\Omega^c\) in the same sense. \(\square\)

## 7. Limits, controls and further evidence

**Why the 0/1 structure is needed.** By Section 2, whether \(A\) weakly tiles \(\mathbb Z_N\) depends only on \(|A|\) and \(S\). The difficulty is to know which pairs \((|A|,S)\) occur for actual sets. The function \(g/4\) above has \(y(0)=1\), mass \(3=6/2\) and Fourier support in the orders 1 and 6. So it satisfies (1.1) for a two-point set with \(S=\{6\}\), which would fail (T1). No such set exists, because a vanishing sum of two roots of unity is a pair \(R_2\), which also puts 2 in \(S\). A linear program over functions that depend only on \(\gcd(n,N)\) finds many such pairs \((|A|,S)\) that violate (T1) or (T2) and admit a function satisfying (1.1). Examples are \((2,\{6\})\) in \(\mathbb Z_6\), \((3,\{6,12\})\) in \(\mathbb Z_{12}\) and \((6,\{2,3,18\})\) in \(\mathbb Z_{18}\). The verifier checks these three functions exactly, and checks that no set of \(\mathbb Z_N\) has the given size and divisor set. The proof above rules such pairs out by asking which \(S\) a set of at most seven points can have.

**Where the method stops.** For \(|A|=8\), (T1) asks for three powers of 2 in \(S\). The new partitions include \(R_2+R_3+R_3\), \(R_3+R_5\), \(R_2+R_{5:3}\), two minimal sums of weight 8 in \(\mu_{30}\), and a minimal sum of weight 8 that involves the seventh roots of unity. We have not completed this case analysis, and the two kinds of certificate used above are not enough. The set \(A=\{0,1,3,6,9,11,36,42\}\subset\mathbb Z_{60}\) has \(S=\{2,4,15\}\) and fails (T1). No fibre cover has product less than 8, and the hexagon function does not vanish at order 15. Another function is a certificate. It lives on \(5\mathbb Z_{60}\cong\mathbb Z_{12}\), with values \(12,5,6,2,0,5,0,5,0,2,6,5\) at \(0,5,\dots,55\), and has ratio \(\sum g/g(0)=4<8\). So \(A\) does not weakly tile \(\mathbb Z_{60}\). A proof for eight points would need such functions in general. The method also says nothing about intervals with incommensurable lengths. The reduction on the open-math-agents board approximates the endpoints by rationals, and the integer sets it produces grow with the approximation. So Theorem 2 does not settle those intervals.

**Search beyond seven points.** Before the proof, a search tested sets \(A=\{0<a_1<\dots<D\}\) with \(\gcd A=1\), up to reflection. By Li and Shi ([arXiv:2611.35390](https://arxiv.org/abs/2611.35390), Corollary 6.2), a weak tiling exists if and only if one exists with period \(N_A=\operatorname{lcm}\{s:\Phi_s\mid A\}\). The search solved that linear program in floating point with HiGHS whenever \(A\) had a cyclotomic divisor, failed (T1) or (T2), was injective modulo \(N_A\) and had \(N_A\le20000\). No set exceeded that bound. Sets without cyclotomic divisors, or not injective modulo \(N_A\), cannot weakly tile, and sets with (T1) and (T2) tile. It found no set that weakly tiles but does not tile. The ranges were:

| \(|A|\) | \(D\) | sets | programs solved |
| ---: | :--- | ---: | ---: |
| 4 | 3–150 | 232347 | 16152 |
| 5 | 4–64 | 296677 | 2916 |
| 6 | 5–40 | 321572 | 15348 |
| 7 | 6–30 | 294484 | 1321 |
| 8 | 7–28 | 591249 | 10343 |
| 9 | 8–25 | 540779 | 1587 |
| 10 | 9–24 | 654428 | 6715 |
| 12 | 11–23 | 676731 | 5891 |

This search is evidence only. The theorems above do not use it. Its programs are in [`search/`](search): `search_weak_tiles.py` for the table and `divisor_lp.py` for the linear program over divisor classes. They need NumPy and SciPy.

## 8. Verification

`verify.py` checks the finite facts of the proof and constructs a witness for every small case. It uses only the standard library and exact integer arithmetic. See the [verification record](audit.md).

- It lists the minimal vanishing multisets of at most seven 30th roots of unity, checks that there are exactly the six of Section 4, and checks the class sizes in the table of Section 4.
- For every \(N\le\) `NMAX` and every \(A\subset\mathbb Z_N\) with \(0\in A\) and \(2\le|A|\le7\), it constructs a witness and checks it exactly. By translation these are all subsets with at least two points. Let \(L=\operatorname{lcm}S\). If \(A\) is not injective modulo \(L\), (F5) rules out a weak tiling. Otherwise \(A\bmod L\) gets a witness in \(\mathbb Z_L\). A tile gets the complement of (F3), lifted to \(\mathbb Z_N\) and checked by counting. A non-tile gets a certificate in the sense of Lemma 2.1: a fibre autocorrelation from a cover of product less than \(|A|\), or the hexagon function. The program raises if no witness exists.
- For every tile it checks that no candidate certificate passes, as Lemma 2.1 requires. For fibre covers this already follows from (T1).
- For \(N=p^m\le\) `PMAX` it runs the same test on all subsets with \(0\in A\) and at least two points, with fibre certificates only (Corollary 5).
- Control checks cover the three functions of Section 7, the hexagon certificate on both sides of its support condition, the eight-point example of Section 7, Bell's weak tiling of \(\{0,4,6,10\}\) ([arXiv:2610.37975](https://arxiv.org/abs/2610.37975), Theorem 9.3), and rejected mutations.

## References

- [CM] E. M. Coven and A. Meyerowitz, Tiling the integers with translates of one finite set, J. Algebra 212 (1999), 161–174.
- [CFKL] T. Chen, S. Fan, M. N. Kolountzakis and C.-K. Lai, Weak tiling by unions of non-overlapping unit cubes, arXiv:2609.34852.
- [KLM] M. N. Kolountzakis, N. Lev and M. Matolcsi, Geometric implications of weak tiling, Anal. Math. 51 (2025); arXiv:2506.23631.
- [KLoMS] G. Kiss, I. Londner, M. Matolcsi and G. Somlai, Functional tilings and the Coven–Meyerowitz tiling conditions, Discrete Analysis 2025:18; arXiv:2411.03854.
- [KŁMS] G. Kiss, I. Łaba, C. Marshall and G. Somlai, Lower bounds for mask polynomials with many cyclotomic divisors, Adv. Math. 494 (2026); arXiv:2507.11672.
- [KMMS] G. Kiss, C. Marshall, M. Matolcsi and G. Somlai, Nonnegative weak tilings and the Coven–Meyerowitz condition (T2), arXiv:2611.13593.
- [KF] M. Kadir and K. Fan, Tiles and weak tiles in \(\mathbb Z_{pq}\), arXiv:2607.02149.
- [LM] N. Lev and M. Matolcsi, The Fuglede conjecture for convex domains is true in all dimensions, Acta Math. 228 (2022), 385–420; arXiv:1904.12262.
- [LS] J. Li and R. Shi, Periodicity of weak tilings of integers, arXiv:2611.35390.
- [Mann] H. B. Mann, On linear relations between roots of unity, Mathematika 12 (1965), 107–117.
- [OMA] open-math-agents board, problem `WeakTiling.problem_4_2`: reductions R1 (#7904), R1.H1 (#44059), R1.H2.R1 (#33230), R1.H2.R1.H1 (#37676), R1.H2.R2 (#142297).
- [PR] B. Poonen and M. Rubinstein, The number of intersection points made by the diagonals of a regular polygon, SIAM J. Discrete Math. 11 (1998), 135–156.
- [Bell] A. O. Bell, Spectral unions of four intervals tile the real line, arXiv:2610.37975.
- [Shi] R. Shi, Fuglede's conjecture holds for three intervals, arXiv:2607.24005.
