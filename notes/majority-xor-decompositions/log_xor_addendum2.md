# Majority vs AC⁰[6] — XOR decompositions, second addendum: prior art, shift-invariant searches, the symmetric case

Worker w-8, 2026-12-23 (sixth log of the day; continues the fourth and fifth). No `Lean`, no pull request. Notation as before: $\kappa(d,D)$ is the largest $k$ such that $\mathsf{OR}_k=a\oplus b$ with $\deg_2a\le d$ and $b$ Boolean with $\deg_3b\le D$; the conjecture is $\kappa(d,D)\le d+D$.

## 1. Where the question sits in the literature (read today)

- **It is the disjoint case of a known problem.** With $f=a$, $g=b$ the decomposition says $f\vee g=\mathsf{OR}_k$ **and** $f\wedge g=0$. Without disjointness this is the problem "if $f\vee g=\mathsf{OR}$, how small can $\max(\deg_2f,\deg_3g)$ be?", stated as Problem 1.7 in Gopalan–Lovett–Shpilka, *On the complexity of Boolean functions in different characteristics* (2009/2010) and attributed there to Gopalan. Up to a factor two in the degree it is the weak degree of $\mathsf{OR}$ modulo 6: upper bound $O(\sqrt n)$ by a symmetric construction (Barrington–Beigel–Rudich 1994), lower bound $\Omega(\log n)$ (Tardos–Barrington 1998), open in between. So an XOR decomposition is a weak representation $P=3a+4b$ with idempotent values and disjoint supports, and every lower bound for weak representations applies to it.
- **Disjointness changes the answer** (`computation`). The quadratic polynomial $\sum_{i\le10}x_i+5\sum_{i\le5}x_ix_{11-i}$ modulo 6, given in Lee (2015), weakly represents $\mathsf{OR}_{10}$; rechecked: it gives a cover with $\deg_2f=2$, $\deg_3g=4$ on 10 variables (the two supports overlap in 258 points), whereas $\kappa(2,4)=6$. Symmetric covers reach $k\approx 2^e3^j$ with degrees $2^e-1$, $3^j-1$; symmetric decompositions are confined to $k\le\min(2d+D-1,\,d+3D-1)$ (Section 4).
- **The exponential bounds of the earlier logs are of a known type.** Gopalan–Lovett–Shpilka prove $\deg_q(f)\ge n/(\lceil\log_2p\rceil\deg_p(f)\,p^{2\deg_p(f)})$ for $f$ depending on all $n$ variables (their Theorem 1.2) and an inapproximability statement (Theorem 1.4), by derivatives: a derivative lowers the degree in one characteristic and multiplies the degree in the other (their Lemma 4.2). The derivative bounds $d+2+2^d(D-2)$, $d+2^{d-1}D$, $D+2^Dd$ of logs four and five use the same mechanism, and every bound found there stops at the same logarithmic barrier. What is specific to the present notes: the exact values for $\min(d,D)\le2$, the exhaustive cases, and the linear conjecture. Pages 1–12 of that paper were read; no statement about two functions differing in one point, and none about disjoint covers, was found. The Tardos–Barrington paper itself was not accessible today and was read only through the two papers that quote it.
- Repository prior-art tool, query on functions of low degree modulo 2 and modulo 3 at small Hamming distance: no relevant hit.

## 2. Three more ways to say it (`argument`)

- **Product form.** Put $A=1-a$, $B=1-b$ (Boolean, $A(0)=B(0)=1$). Then $A+B=1+[x=0]$ and $AB=[x=0]$ over $\mathbb Z$. In a single characteristic the second identity alone gives $\deg A+\deg B\ge k$, because the point mass has degree $k$ and degrees add under multiplication. The conjecture says that this additivity survives when the two degrees are taken in characteristics 2 and 3, **provided** the first (linear) identity also holds; for covers, where only $AB=[x=0]$ holds, it fails by the symmetric construction above.
- **Fourier form.** Since 2 is invertible modulo 3, $\deg_3g\le D$ iff $\sum_xg(x)(-1)^{\mu\cdot x}\equiv0\pmod 3$ for all $|\mu|>D$. Hence: $\mathsf{OR}_k=a\oplus b$ with $a(0)=0$, $\deg_3b\le D$ iff the Walsh coefficients $W_a(\mu)=\sum_x(-1)^{a(x)+\mu\cdot x}$ are $\equiv-1\pmod 3$ for **all** $|\mu|\ge D+1$. The conjecture: no function of degree $\le d$ over $\mathbb F_2$ on $k\ge d+D+1$ variables has this property. (This is the Walsh form of the fourth log after the substitution $\mu\mapsto\mu+\mathbf 1$.)
- **Counting.** The unknowns are the binary coefficients of $a$ on the non-empty sets of size $\le d$; the conditions are one congruence modulo 3 for each set of size $\ge D+1$. At $k=d+D+1$ complementation matches sets of size $\le d$ with sets of size $\ge D+1$, so there is exactly one more ternary condition than binary unknowns: $\dim\mathrm{RM}_2(d,k)=\operatorname{codim}\mathrm{RM}_3(D,k)$, the numerical shadow of $\mathrm{RM}(d,k)^\perp=\mathrm{RM}(k-d-1,k)$ in one characteristic. The conjecture is that from this point on the system has no solution. (As a heuristic for existence below the threshold the count is unreliable: it predicts fewer than one solution at $(4,3)$, $k=7$, where there are seven classes, and about $10^{10}$ at $(3,5)$, $k=8$, where the shift-invariant class has none.)

A tested and discarded pattern (`computation`): in extremal examples the support of the top-degree part of $a$ is **not** in general the set of complements of the support of the top-degree part of $b$ (true for the unique solutions at $(1,2)$, $(2,2)$, $(3,2)$, $(4,2)$, $(1,4)$ and for 60 of the 12120 labelled solutions at $(2,4)$, $k=6$; false for the others).

## 3. Shift-invariant decompositions (`computation`)

Call a decomposition shift-invariant if the coefficient of a monomial $S\subseteq\{0,\dots,k-1\}$ in $a$ depends only on the translation class of $S$ (no wrap-around). Every decomposition invariant under the cyclic shift of the variables is of this kind, and the property is inherited by the subcube $x_{k-1}=0$, so the class can be enumerated variable by variable. "Reflective" adds invariance under $i\mapsto k-1-i$. Two programs (interpreted and compiled) agree on all counts for $(2,2),(3,3),(4,3),(3,4),(2,4),(5,3)$, including the zero counts, and the reflective counts of the compiled program agree with a filter applied to the interpreted enumeration in the same cases; the larger cases were run with the compiled program only. The examples quoted below were rechecked by a third, independent program that recomputes both degrees from the truth table.

| $(d,D)$ | class | solutions at $k=d+D-1,\ d+D,\ d+D+1$ | consequence |
|---|---|---|---|
| $(3,3)$ | shift-invariant | 59, 19, **0** | (known: $\kappa=6$) |
| $(4,3)$ | shift-invariant | 31, 3, **0** | (known: $\kappa=7$) |
| $(3,4)$ | shift-invariant | 305, 9, **0** | (known: $\kappa=7$) |
| $(4,4)$ | shift-invariant | 647339, 45177, **0** | $\kappa(4,4)\ge8$ |
| $(5,4)$ | reflective | 1184, 3, **0** | $\kappa(5,4)\ge9$ |
| $(4,5)$ | reflective | 34880, 2, **0** | $\kappa(4,5)\ge9$ |
| $(3,6)$ | reflective | 6632, 96, **0** | $\kappa(3,6)\ge9$ |
| $(5,3)$ | shift-invariant | 10, 0, 0 | class stops at 7 |
| $(3,5)$ | shift-invariant | 2635, 0, 0 | class stops at 7 |
| $(6,3)$ | reflective | 4, 0, 0 | class stops at 8 |
| $(2,6)$ | shift-invariant | 43, 14, **0** | (known: $\kappa=8$) |
| $(6,2)$ | shift-invariant | 3, 1, **0** | $\kappa(6,2)=8$ (the bound $d+2$ was proved) |

So in this class the bound $d+D$ is never exceeded, it is attained at $(4,4)$, $(5,4)$, $(4,5)$, $(3,6)$ (new lower bounds for $\kappa$), and the solutions disappear exactly one step later even where there are 45177 of them one step earlier. The reflective searches for $(5,5)$ and $(4,6)$ up to eleven variables did not finish in forty processor-minutes each and give no information; $(6,4)$ was not run.

Explicit examples (indices modulo $k$; each is invariant under the dihedral group):

- $(4,4)$, $k=8$: $a=\sum_{i\in\mathbb Z_8}\big(x_ix_{i+1}x_{i+4}+x_ix_{i+3}x_{i+4}+x_ix_{i+1}x_{i+2}x_{i+3}+x_ix_{i+2}x_{i+3}x_{i+5}\big)+x_0x_2x_4x_6+x_1x_3x_5x_7$ over $\mathbb F_2$; then $b=\mathsf{OR}_8\oplus a$ has degree 4 over $\mathbb F_3$.
- $(3,6)$, $k=9$: $a=\sum_{i\in\mathbb Z_9}\big(x_ix_{i+3}+x_ix_{i+4}+x_ix_{i+1}x_{i+4}+x_ix_{i+3}x_{i+4}+x_ix_{i+2}x_{i+5}+x_ix_{i+3}x_{i+5}\big)+x_0x_3x_6+x_1x_4x_7+x_2x_5x_8$; then $b=\mathsf{OR}_9\oplus a$ has degree 6 over $\mathbb F_3$.

Updated table (entries marked $\ge$ are lower bounds, from this class or from monotonicity; the conjecture bounds every entry by $d+D$; $\kappa(6,2)=8$ uses the proved bound $d+2$ and the example found here):

| $d\backslash D$ | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| 1 | 1 | 3 | 3 | 5 | 5 | 7 |
| 2 | 2 | 4 | 4 | 6 | 6 | 8 |
| 3 | 3 | 5 | 6 | 7 | $\ge7$ | $\ge9$ |
| 4 | 4 | 6 | 7 | $\ge8$ | $\ge9$ | |
| 5 | 5 | 7 | $\ge7$ | $\ge9$ | | |
| 6 | 6 | 8 | $\ge8$ | | | |

## 4. The symmetric case

Symmetric $a,b$ are sequences on $\{0,\dots,k\}$; let $2^e$ be the least power of 2 exceeding $d$ and $3^j$ the least power of 3 exceeding $D$.

**Period–degree lemma** (`argument`; checked by `computation` on all sequences of length $\le20$ for $p,q\in\{2,3,5,7\}$). Let $s:\{0,\dots,n\}\to\{0,1\}$ be non-constant, $p\ne q$ primes, and $\pi_p$ the least power of $p$ exceeding $\deg_ps$. Then $\deg_qs\ge n+2-\pi_p$.
*Proof.* If $\pi_p\ge n+1$ there is nothing to prove. Otherwise $s$ is the restriction of a $\pi_p$-periodic 0/1 sequence, so $s(w)=\sum_{\zeta^{\pi_p}=1}c_\zeta\zeta^w$ with coefficients integral at a prime $\mathfrak q$ above $q$, and the $\pi_p$ roots of unity stay distinct modulo $\mathfrak q$. If $\deg_qs=b$ then $\sum_{\zeta\ne1}c_\zeta(\zeta-1)^{b+1}\zeta^w\equiv0$ for $w=0,\dots,n-b-1$. If $n-b\ge\pi_p-1$ the Vandermonde matrix is invertible modulo $\mathfrak q$, all $c_\zeta$ with $\zeta\ne1$ vanish modulo $\mathfrak q$, and $s$ is constant. $\square$

Consequences (`argument`):

- $\kappa_{\rm sym}(d,D)\le\min(D+2^e-1,\ d+3^j-1)\le\min(2d+D-1,\ d+3D-1)$. (On $\{1,\dots,k\}$ the sequence $a$ has both degrees low; if it is constant there, $a$ or $b$ is $\mathsf{OR}_k$.) In particular **the conjecture holds for symmetric decompositions whenever $d+1$ is a power of 2 or $D+1$ is a power of 3**, which proves the upper bound in the columns $D=2$ and $D=8$ of the fifth log, where it is attained. The plain two-periods (Fine–Wilf) argument gives only $2^e+3^j-2$.
- *Anti-periodic variant.* If $\deg_2s=h$ is a power of 2 and $q$ is odd, then $s(w+h)=1-s(w)$, so $s-\tfrac12$ is a combination of the $h$ exponentials with $\zeta^h=-1$; the same Vandermonde argument (the constant $\tfrac12$ is not a Boolean value modulo $q$) gives $\deg_qs\ge n+1-h$. Hence the conjecture also holds for symmetric decompositions when $d$ is a power of 2; so it holds for $d\in\{1,2,3,4,7,8,15,16,\dots\}$ and every $D$, and for $D\in\{2,8,26,\dots\}$ and every $d$.
- For symmetric decompositions of majority on $n=2m+1$ variables, $a=b$ on the weights $\le m$ and $a=1-b$ above, so $a$ has both degrees low on each half. If $2^e\le m+1$ and $3^j\le m+1$ the lemma gives $2^e+D\ge m+2$ and $d+3^j\ge m+2$; in all cases $2^e+3^j\ge m+3$. Linear lower bounds, by periodicity only.
- A by-product outside this target, for a non-flagship lane: with the inequality $\deg_p\ge\min(n/2,(1-1/p)\pi_p)$ of Sun–Sun–Wang–Wu–Xia–Zheng (2020, their Lemma 7) the lemma gives, for every non-constant symmetric Boolean function on $n$ variables and primes $p<q$, $\deg_{pq}(f)\ge\min\big(n/2,\ (n+2)(q-1)/(2q-1)\big)$; for modulus 6 this is $\min(n/2,\,2(n+2)/5)$. Their Theorem 3 has $n/(2+\frac1{p-1}+\frac1{q-1})$, i.e. $2n/7$ for modulus 6; their upper bound is $n/2+o(n)$. This was not checked against later literature beyond one search, and it is not machine-checked.

**Sum inequality** (`computation`, conjecture). For every non-constant symmetric Boolean function on $n$ variables, $\deg_2+\deg_3\ge n+1$: verified for all $n\le30$ (with equality for every $n$), and $\deg_p+\deg_q\ge n+1$ for all pairs from $\{2,3,5,7\}$ and $n\le19$ (all sequences) and $n\le22$ (sequences with one degree $\le n/2$). It would give $\kappa_{\rm sym}(d,D)\le d+D$ in general and the constant $1/2$ above. The lemma and its anti-periodic variant prove it when $\deg_p=\pi_p-1$, when $\deg_q=\pi_q-1$, and when $p=2$ and $\deg_2$ is a power of 2. For the sequences of $\mathbb F_2$-degree $a\le9$, extended periodically, the largest value of $n+1-\deg_3$ over all windows up to length 71 is exactly $a$, although the number of exponentials in their Fourier support can be as large as $15$ for $a=9$; so the general case is not a matter of counting exponentials. In general the degree is $\pi_p-1$ minus the valuation, at the prime above $p$, of the Fourier coefficient at a primitive $\pi_p$-th root of unity (`argument`; checked for $p=2$ on 2820 sequences of degree $\le15$), and a proof has to combine this valuation with the recurrence modulo $q$; the lemma uses only the period.

## 5. Reading

- Three settings now show the same additive shape "degree in characteristic 2 plus degree in characteristic 3 is at least the number of variables": one characteristic (trivial), symmetric functions (proved in part, verified to 30 variables), and decompositions of $\mathsf{OR}$ (proved for $\min(d,D)\le2$, exhaustive at $(3,3),(4,3),(3,4)$, shift-invariant classes up to $(4,5)$, $(5,4)$, $(3,6)$). In the cover problem, where only the product identity holds, the shape fails.
- Nothing here passes the logarithmic barrier for general (non-symmetric) functions, and the statement remains one about exact computation by a restricted polynomial modulo 6, not about circuits.
