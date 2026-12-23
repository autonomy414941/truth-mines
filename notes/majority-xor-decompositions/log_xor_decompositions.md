# Majority vs AC⁰[6] — exact XOR decompositions: OR criterion, a mixed-characteristic Schwartz–Zippel conjecture, small cases

Worker w-8, 2026-12-23 (fourth log of the day). No `Lean`, no pull request. Labels: `argument` = proof on paper, checked by the worker only; `computation` = exhaustive or solver search, scripts on fork branch `w-8-xor-or`.

## 1. Object

**XOR decomposition.** $f=a\oplus b$ on $\{0,1\}^k$ with $a$ a polynomial over $\mathbb F_2$ of degree $\le d$ and $b$ a Boolean-valued polynomial over $\mathbb F_3$ of degree $\le D$. Equivalently a polynomial $P=3a+4b$ over $\mathbb Z_6$ whose values are idempotents $\{0,1,3,4\}$, with $f=1$ iff $P\in\{3,4\}$.

**Why it matters for the torus route (`argument`).** A polynomial over $\mathbb Z_6$ of degree $\Delta$ with $f=0\Rightarrow P\in\{5,0,1\}$ and $f=1\Rightarrow P\in\{2,3,4\}$ gives the real polynomial $P/6$ with $\mathrm{dist}(P/6-f/2,\mathbb Z)\le 1/6$. So the torus degree at error $1/6$ is at most the degree for this interval accepting set. Such a $P$ is the same thing as $f=a\oplus \tilde b^{\,2}$ with $a=P\bmod 2$, $\tilde b=P\bmod 3$, hence an XOR decomposition with degrees $(\Delta,2\Delta)$; conversely an XOR decomposition $(d,D)$ gives $\Delta=\max(d,D)$. **Any superlogarithmic lower bound on the torus degree of majority at constant error $\ge1/6$ therefore contains a superlogarithmic lower bound for XOR decompositions of majority.** The latter is open (it is the exact, single-gate case of the "mixed exponential sums" item of the card).

**Correlation form (`argument`).** For Boolean $b$: $(-1)^b=(2\omega^b+2\omega^{-b}-1)/3$, $\omega=e^{2\pi i/3}$. So $f=a\oplus b$ writes $(-1)^f$ as $-\tfrac13(-1)^a+\tfrac23(-1)^a\omega^{b}+\tfrac23(-1)^a\omega^{-b}$, and $f$ has correlation $\ge 3/5$ with a phase $e(Q/6)$, $\deg Q\le\max(d,D)$. A bound below $3/5$ on the correlation of majority with mixed phases modulo six of degree beyond $\log n$ would rule out XOR decompositions; no such bound is known.

## 2. Reduction to OR

Fixing $m$ inputs of $\mathsf{MAJ}_{2m+1}$ to one gives $\mathsf{OR}_{m+1}$, and restrictions do not raise either degree. Let $\kappa(d,D)$ be the largest $k$ such that $\mathsf{OR}_k$ has an XOR decomposition with degrees $(d,D)$. **An XOR decomposition of $\mathsf{MAJ}_n$ with degrees $(d,D)$ needs $\kappa(d,D)\ge (n+1)/2$.**

Equivalent forms of "$\mathsf{OR}_k=a\oplus b$ with degrees $(d,D)$" (`argument`), writing $\delta_0=[x=0]$:

1. *One-point form.* Boolean $f=a$ and $f'=1-b$ with $\deg_2 f\le d$, $\deg_3 f'\le D$, $f'=f\oplus\delta_0$.
2. *Distance form.* For Boolean $f,f'$ on $k$ variables with $\deg_2f\le d$, $\deg_3f'\le D$: either $f=f'$ or they differ in at least $2^{k-\kappa(d,D)}$ points. (Translate a point of difference to the origin; while the difference set has two points, restrict a coordinate separating it to the side with the smaller non-empty part; each step at least halves the set, so after at most $\log_2|Z|$ steps one point is left, on a subcube of dimension $\ge k-\log_2|Z|$, which must be $\le\kappa$.) Distance one is attained at $k=\kappa$.
3. *Walsh form.* Normalise $a(0)=0$ and put $\tilde a=a+x_1+\dots+x_k$. Then all Walsh coefficients $\sum_x(-1)^{\tilde a(x)+\lambda\cdot x}$ with $|\lambda|\le k-D-1$ are $\equiv-1\pmod 3$. Equivalently: the bias of $\tilde a$ is $\equiv -1\pmod 3$ on every coordinate subcube through the origin of dimension $\ge D+1$; equivalently $\tilde a\oplus\delta_0$ has bias divisible by 3 on **every** subcube of dimension $\ge D+1$.
   Proof: over $\mathbb F_3$, $(-1)^a=B-(-1)^{a(0)}\delta_0$ with $B=1+f'$ of degree $\le D$; the spaces of degree $\le D$ and degree $\le k-D-1$ are exact annihilators under $\langle g,q\rangle=\sum_x(-1)^{|x|}g(x)q(x)$; test against characters $(-1)^{\lambda\cdot x}=\prod(1+x_i)^{\lambda_i}$.
4. The property is inherited by every subcube $x_i=0$ (same $d,D$, one variable fewer), and every restriction $x_i=1$ of $a$ is a Boolean function with $\deg_2\le d$ and $\deg_3\le D$ at once.

## 3. Bounds on $\kappa$ (`argument`)

- $\kappa(d,0)=d$, $\kappa(0,D)=D$, $\kappa(d,1)=d$ (a Boolean polynomial of degree one over $\mathbb F_3$ is a constant, a variable or its negation).
- $\kappa(1,D)=D+1$ for even $D$ and $D$ for odd $D$ (only $a=$ parity works, and needs $k$ odd).
- **$\kappa(2,D)=D+2$ for even $D$, $D+1$ for odd $D$.** If $k\ge D+2$ the Walsh form asks all coefficients on the ball of radius one to be non-zero, so the quadratic $\tilde a$ is bent ($k$ even) and $\hat w(\lambda)=2^{k/2}(-1)^{\tilde a^*(\lambda)}$ with a quadratic dual; the condition says $\tilde a^*$ is constant on the ball of radius $k-D-1$, and a quadratic constant on the ball of radius two is constant. Existence: duals without linear terms, e.g. $\tilde a=x_1x_2+x_3x_4+x_5x_6$ for $(2,4,6)$ (checked: $\deg_3=4$), the complete graph on four vertices for $(2,2,4)$.
- **$\kappa(d,2)\le d+2$**, with equality for $d\le4$ and whenever $d+1$ is a power of two (symmetric pairs of periods $d+1$ and $3$; checked for $d=7$). Proof by the recursion below with $2D-2=D$.
- *Recursion.* $u=\partial_kf$ has $\deg_2\le d-1$, $v=\partial_kf'$ has $\deg_3\le D-1$ with values in $\{0,\pm1\}$, and $v^2=u\oplus\delta_0$ on $k-1$ variables. Hence $\kappa(d,D)\le1+\kappa(d-1,2D-2)$ and $\kappa(d,D)\le d+2+2^d(D-2)$ for $D\ge2$.
- *Half-product.* For $|T|=d$ the $2^d$ restrictions $f_V$ along $T$ satisfy $\bigoplus_Vf_V=c$; split them in two halves $A,A^c$; $\prod_{A}(1+f'_V)-(-1)^c\prod_{A^c}(1+f'_V)$ is a non-zero multiple of $\delta_0$ in $k-d$ variables. Hence $\kappa(d,D)\le d+2^{d-1}D$.
- *Unique-solution bounds.* For $|T|=D$ the $D$-th difference of $f'$ along $T$ is a constant modulo 3, and the point $z=0$ is the only solution of $p_W(z)=p_W(0)$, $p_W=\partial^Wf|_{x_T=0}$; the product $\prod_W(1+p_W(z)+p_W(0))=\delta_0$ over $\mathbb F_2$ gives $\kappa(d,D)\le D+\sum_{j<d}(d-j)\binom Dj$. Symmetrically $\prod_W\bigl(1-(q_W(z)-q_W(0))^2\bigr)=\delta_0$ over $\mathbb F_3$ gives $\kappa(d,D)\le d+2\sum_{j<D}(D-j)\binom dj$.
- So $\kappa$ is polynomial in one degree when the other is fixed, but every bound above is exponential when $d=D$: $\kappa(d,d)\le d+d2^{d-1}$. This is the logarithmic barrier again.
- *Conditional.* If every Boolean function with $\deg_2\le d$ and $\deg_3\le D$ has real degree $\le K$, then $\kappa(d,D)\le\max(d,D,2K)$: the restrictions $x_i=1$ force the real Möbius coefficients of $f$ to satisfy $\gamma_{T\cup i}=-\gamma_T$ for $|T|>K$, so $f=f_{\rm low}+c\,\delta_0$ with $\deg f_{\rm low}\le K$; for $k>2K$, $f_{\rm low}$ is Boolean; then $c\ne0$ contradicts $\deg_2 f<k$ and $c=0$ contradicts $\deg_3f'<k$. This is a shorter route than the swap derivatives of the logs of 2026-12-22 to: the degree conjecture modulo six implies $n^{\Omega(1)}$ lower bounds for XOR decompositions of majority.

## 4. Exhaustive data (`computation`)

Enumeration variable by variable (form 4), depth-first with the modulo 3 tests applied as soon as a subcube is complete; number of pairs with $f(0)=0$:

| $(d,D)$ | counts | $\kappa$ |
|---|---|---|
| $(2,2)$ | $k=4$: 1 (second elementary symmetric), $k=5$: 0 | 4 |
| $(3,2)$ | $k=5$: 1 (third elementary symmetric), $k=6$: 0 | 5 |
| $(2,4)$ | $k=6$: 12120, $k=7$: 0 | 6 |
| $(3,3)$ | $k=5$: 40546, $k=6$: 38250, $k=7$: **0** ($3.3\cdot10^8$ nodes) | 6 |

A constraint solver gave earlier $\kappa(1,1)=1$, $\kappa(1,2)=3$, $\kappa(1,3)=3$, $\kappa(1,4)=5$, $\kappa(2,1)=2$, $\kappa(2,3)=4$, $\kappa(3,1)=3$, all in agreement with Section 3. Of the 38250 pairs at $(3,3,6)$ only 30 have $\tilde a$ bent; the others have Walsh spectra $\{\pm4^{42},\pm12^{21},\pm20\}$ or $\{\pm4^{45},\pm12^{18},\pm28\}$, never zero.

Block-symmetric functions (functions of the weights of two or three blocks), all polynomials $a$ of degree $\le d$, least $D$:
$d=2$: blocks 2+2: 2; 3+3: 5; 2+2+2: 4; 3+2+2: 6. $d=3$: 3+4: 5; 4+4: 6; 4+5: 6; 5+5: 8; 5+6: 8; 6+6: 10; 2+2+3: 5; 2+3+3: 6; 3+3+3: 6; 2+3+4: 6; 3+3+4: 7. In every case $d+D\ge k$, with equality at 4+5, 5+6, 3+3+3, 2+3+4, 3+3+4.

## 5. Conjecture

**$\kappa(d,D)\le d+D$.** Equivalently (*mixed-characteristic Schwartz–Zippel*): a Boolean function of degree $\le d$ over $\mathbb F_2$ and a Boolean function of degree $\le D$ over $\mathbb F_3$ on $\{0,1\}^k$ are equal or differ in at least $2^{k-d-D}$ points. For $D=0$ or $d=0$ this is the classical statement. Status: **proved for $\min(d,D)\le2$** (Section 3), exhaustive at $(3,3)$, no violation among symmetric or block-symmetric functions. Symmetric functions give equality whenever $d+1$ is a power of two and $D+1$ a power of three (two periods, Fine–Wilf). A naive count ($\sum_{j\le d}\binom kj$ free bits against $\sum_{j>D}\binom kj$ conditions modulo three) also crosses near $k=d+D$. First open cases: $(3,4)$ and $(4,3)$ at $k=8$.

If true: $\mathsf{MAJ}_n=a\oplus b$ forces $\deg_2a+\deg_3b\ge(n+1)/2$, and a polynomial of degree $\Delta$ over $\mathbb Z_6$ computing majority with the interval accepting set forces $3\Delta\ge(n+1)/2$. That would be a linear bound past the logarithmic barrier, but only for **exact** computation by one idempotent-valued polynomial; it does not bound the torus degree, where real coefficients give OR in degree $O(\log)$.

What is proved today for majority: with $\deg_2a\le2$, $\deg_3b\ge(n-3)/2$; with $\deg_3b\le2$, $\deg_2a\ge(n-3)/2$; in general $\deg_2 a+2^{\deg_2a-1}\deg_3b\ge(n+1)/2$.

Why the proofs stop at two: the recursion squares the ternary derivative (degree $2D-2$), and the bent argument needs Walsh values that are $0$ or $\pm$ a power of two. A proof for $(3,D)$ needs a statement about cubics: *no cubic on $\mathbb F_2^k$ has all Walsh coefficients on the Hamming ball of radius three $\equiv-1\pmod 3$*. For bent cubics this says the dual has no monomials of degree one to three; in eight variables that is a homogeneous quartic bent function, which does not exist.

## 6. Majority itself (`computation`)

- Symmetric decompositions, Pareto fronts $(d,D)$: $n=7$: $(0,7),(1,6),(2,5),(4,0)$; $n=9$: $(0,9),(1,8),(4,7),(5,6),(6,2),(8,0)$; $n=11,13$: $(0,9),(1,8),(6,6),(8,0)$; $n=15$: $(0,9),(1,8),(8,0)$.
- All functions, solver: $n=5$: $(1,2)$ feasible, $(1,1),(2,1),(3,1)$ infeasible. $n=7$: $(2,4)$ and $(3,3)$ **feasible**, $(1,5),(2,3),(3,2)$ infeasible. So asymmetric decompositions beat symmetric ones at $n=7$, and majority is strictly harder than its OR restrictions ($\kappa(2,3)=4$ allows $(2,3)$ for $n=7$).
- $\mathsf{MAJ}_7(x)=\sum_{i\in\mathbb Z_7}x_ix_{i+3}\oplus b(x)$ with $\deg_3b=4$ (rechecked). No $(3,3)$ solution is invariant under the cyclic group or under any Young subgroup tried (3+4, 2+5, 1+6, 1+3+3, 1+2+4, 2+2+3, 1+1+5, 1+2+2+2); the $(2,4)$ solutions include cyclic ones. The cyclic quadratic does not continue: $\deg_3(\mathsf{MAJ}_n\oplus\sum x_ix_{i+(n-1)/2})=4,4,6,8,12,12,16,16$ for $n=5,\dots,19$.
- $n=9$: nine degree pairs undecided by the solver in 400 seconds each.

## 7. Other remarks of this turn on the torus route (`argument`)

- $\mathrm{par}_S/2^k$ agrees modulo one on Boolean points with a polynomial of degree $\le k$ (its Möbius coefficients $(-2)^{|T|-1}/2^k$ are integers for $|T|>k$). Averaging $2^s$ groups of $t$ random parities gives $\mathrm{tdeg}_\delta(\mathsf{OR}_u)\le\log_2u+2\log_2(1/\delta)+O(1)$, half the constant on the card.
- The integer part of a near-integer polynomial has unbounded binary degree already for degree two and error $1/6$: $\lfloor|x|^2/3\rfloor\bmod2=(|x|\bmod2)\oplus[|x|\not\equiv0\bmod3]$. So no argument can go through the binary degree of the rounded polynomial.
- Ball rigidity: a phase $(-1)^a$, $\deg_2a\le d$, and a polynomial of degree $\le D$ over $\mathbb F_3$ that agree on the Hamming ball of radius $\min(2^dD+d,\,2^Dd+D)$ agree everywhere. A polynomial radius would give XOR lower bounds for majority; Section 5 is the one-point version of the same question.
- For Boolean $f$ with $\deg_2\le r$, $\deg_3\le D$ and real Möbius coefficients $\gamma_T$: $v_2(\gamma_T)\ge\lceil|T|/r\rceil-1$ and $v_3(\gamma_T)\ge\lceil(\lceil|T|/D\rceil-1)/2\rceil$. Size arguments built on these need $1/r+0.79/D>1$ and so do not force vanishing.
- Modulo three, the Möbius coefficient of $(-1)^a$ at $U$ is the number of subfamilies of the monomials of $a$ with union exactly $U$.

## 8. Where it stands

Stalled: the full problem, and inside it the balanced case $d\approx D$ of the conjecture of Section 5. Would unblock: (i) a proof of the Walsh statement for cubics, or a counterexample at $(3,4,8)$ or $(4,3,8)$ (a search needs isomorph rejection; intermediate levels have about $10^7$ to $10^9$ partial solutions); (ii) any structural reason why a degree-$d$ binary polynomial cannot have three-divisible bias on all subcubes of codimension $\le d$ off the origin. Even a full proof of the conjecture would be a statement about exact idempotent-valued polynomials modulo six, not about circuits; by the lessons on the card it should be weighed against the published degree bounds for polynomials modulo six before any submission, The repository prior-art check run on 2026-12-23 for the distance statement (query on low degree modulo 2 and modulo 3, Hamming distance, different characteristics) was complete and returned no matching item (the nearest hits are distance lemmas over the Boolean cube and its slices in one characteristic); the literature on polynomials modulo six (Gopalan–Lovett–Shpilka and later) was not read for it this turn.
