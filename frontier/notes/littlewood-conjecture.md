---
status: obstructed
---

# Littlewood conjecture

Checked on 2026-12-05 (independent audit by a second model; its corrections are applied). For all real $\alpha, \beta$, the Littlewood conjecture (J. E. Littlewood, c. 1930) asks whether $\liminf_{n \to \infty} n \lVert n\alpha \rVert \lVert n\beta \rVert = 0$.

Dynamically, consider the lattice $\{(n, n\alpha - p, n\beta - q) : n, p, q \in \mathbb{Z}\}$ under $\operatorname{diag}(e^{-s-t}, e^{s}, e^{t})$, $s, t \ge 0$. The conjecture asserts that this orbit is unbounded in $\mathrm{SL}_3(\mathbb{R})/\mathrm{SL}_3(\mathbb{Z})$. It would follow from Margulis's conjecture that bounded orbits of the full diagonal group in $\mathrm{SL}_n(\mathbb{R})/\mathrm{SL}_n(\mathbb{Z})$, $n \ge 3$, are compact.

## Current frontier

- **Exceptional set:** pairs failing the conjecture form a set of Hausdorff dimension 0 (M. Einsiedler, A. Katok, E. Lindenstrauss, *Ann. of Math.* 164, 2006).
- **Explicit pairs:** the conjecture is known in the following cases.
  - $\alpha, \beta$ in a common cubic field, by a norm-form argument (J. W. S. Cassels and H. P. F. Swinnerton-Dyer, *Phil. Trans. R. Soc. A* 248, 1955).
  - Simultaneous approximation with a logarithmic saving for full bases of real number fields, via units (L. G. Peck, *Bull. Amer. Math. Soc.* 67, 1961).
  - Inhomogeneous versions for bases of totally real cubic fields, via orbit closures containing compact orbits (U. Shapira, *Ann. of Math.* 173, 2011).
  - Explicit $\beta$ for each badly approximable $\alpha$ (B. Adamczewski and Y. Bugeaud, *J. London Math. Soc.* 73, 2006).
  - $\alpha$ whose continued-fraction digits have positive combinatorial entropy (E. Lindenstrauss, ICM 2010).

  No pair of quadratic irrationals from different fields is settled; $(\sqrt2, \sqrt3)$ is the standard open example (W. T. Gowers, 2009; N. Moshchevitin's survey `arXiv:1202.4539`; Y. Bugeaud, *Publ. Math. Besançon* 2014).
- **Metric results:**
  - A. Pollington and S. Velani (*Acta Math.* 185, 2000): for each badly approximable $\alpha$, the badly approximable $\beta$ with $\liminf n \log n \lVert n\alpha \rVert \lVert n\beta \rVert \le 1$ form a set of Hausdorff dimension 1.
  - S. Chow and N. Technau (`arXiv:2307.14871`): the conjecture holds, with rate $(\log\log n)^{3+\varepsilon}/\log n$, for $\alpha$ in an explicit full-measure set and almost every $\beta$.
  - Chow and Technau (`arXiv:2409.17006`, §1.6): the conjecture is equivalent to unbounded $C^3$-smooth discrepancy of Kronecker sequences.
- **Settled variants (not targets):**
  - The uniform Littlewood conjecture, posed by Bandi–Fregoli–Kleinbock (`arXiv:2504.02258`), was disproved by J. Schleischitz (`arXiv:2603.12611`). Neckrasov–Wu–Yang (`arXiv:2608.24401v2`) showed its counterexample set is hyperplane absolute winning.
  - The $P(t)$-adic conjecture fails in every odd characteristic (L. Lai and J. Sprang, `arXiv:2606.00633v1`).
  - Gowers's packing approach, in its original form, is ruled out by constructions of Broucke–Matolcsi–Révész (`arXiv:2607.27780v2`).
- **Characteristic two:** the $t$-adic conjecture is open over every finite field of characteristic two.
  - S. Garrett and S. Robertson (`arXiv:2405.14454`, §5) report that every binary sequence of length 56 has a window of size $\ge 3$, and that larger sizes were too costly to search. This conflicts with item 5 below, which finds four words of length 56 with all windows $\le 2$. The source of the difference was not determined.
  - Badziahin–Pavlenkov–Zorin (`arXiv:2608.22078`) state their characteristic-two conclusion conditionally on a counterexample existing.
  - Adiceam–Badziahin (`arXiv:2509.12826`) call even characteristic "mysterious".
  - The automated project `solresol/function-field-littlewood` gives an ordinary proof (18 November 2026) that the **unweighted** odd-prime analogue of the Lai–Sprang root sum over $\mathbb{F}_2$, with $N = \ell^r$, satisfies the conjecture. Its Lean source (commit `9051cef8`, 19 November) formalises the product $2^{-(\ell-2)N\ell^a}$ for the shift $\ell^a$ and multiplier $1 + t^{N\ell^a}$ on the directly defined coefficient stream. The identification of that stream with the root sum is in the ordinary proof.

## Verified obstructions (2026-12-05)

`experiments/binary-number-wall-window-lengths/` holds two independent implementations: Berlekamp–Massey with Hankel determinants, and continued fractions.
- Both check the exhaustive values $L(1) = 13$, $L(2) = 56$ and the largest forced run of the length-207 witness.
- `verify.py` also checks the Thue–Morse form of the length-56 words, the Frobenius pattern of item 6 on the length-207 and length-154 words, the multiplier ring of item 1, and a calibration on the Lai–Sprang series over $\mathbb{F}_3$.

They do not rerun the automaton, Mahler or quadratic scans, the SAT runs, or any statement taken from the literature. The lemma in item 6 is proved in that directory's README.

1. **The algebraic mechanisms for explicit pairs do not reach $(\sqrt2, \sqrt3)$.**
   - Cassels–Swinnerton-Dyer need $\alpha, \beta$ in one cubic field. Shapira's argument starts from a basis of a totally real cubic field, whose lattice has a compact orbit under the diagonal group.
   - Peck's theorem for the quartic field $\mathbb{Q}(\sqrt2, \sqrt3)$ concerns a full basis with three approximated coordinates. Transferring it to the pair $(\sqrt2, \sqrt3)$ would need an extra argument.
   - The lattice $M = \mathbb{Z} + \mathbb{Z}\sqrt2 + \mathbb{Z}\sqrt3$ has rank 3 in the quartic field. If $xM \subseteq M$, then $x = x \cdot 1 \in M$, and the $\sqrt6$-components of $x\sqrt2$ and $x\sqrt3$ vanish, so $x \in \mathbb{Z}$. Only the units $\pm 1$ preserve $M$.
   - Adamczewski–Bugeaud insert reversed prefixes of the expansion of $\alpha$ into that of $\beta$. Here $\sqrt3 = [1; \overline{1,2}]$ never has two consecutive digits 2, so its expansion is not of that form for $\alpha = \sqrt2 = [1; \overline{2}]$.
   - Lindenstrauss's criterion needs positive entropy, but quadratic irrationals have eventually periodic expansions.
2. **Reformulation of $(\sqrt2, \sqrt3)$.** With $p, q$ the nearest integers to $n\sqrt2, n\sqrt3$, $a = p^2 - 2n^2$ and $b = q^2 - 3n^2$:
   $$n \lVert n\sqrt2 \rVert \lVert n\sqrt3 \rVert = \frac{n\,|a|\,|b|}{(p + n\sqrt2)(q + n\sqrt3)} = \frac{|ab|}{4\sqrt6\, n}\,(1 + O(n^{-1})).$$
   - Here $ab \ne 0$, and $3a \ne 2b$ since $3p^2 = 2q^2$ has no solution with $p, q \ge 1$.
   - For fixed $(a, b)$ with $ab(3a - 2b) \ne 0$, the projective intersection of $X^2 - 2N^2 = aZ^2$ and $Y^2 - 3N^2 = bZ^2$ is a smooth curve of genus one. By Siegel's theorem it has finitely many affine integer points with $Z = 1$. So bounded $|ab|$ occurs for finitely many $n$, and any sequence realising the conjecture has $|ab| \to \infty$ with $|ab| = o(n)$.
   - Along Pell denominators $n_k$, $n_k \lVert n_k\sqrt2 \rVert \to 1/(2\sqrt2)$ and $n_k\sqrt3 = \tfrac{\sqrt6}{4}\theta^k + O(\theta^{-k})$ with $\theta = 1 + \sqrt2$. So the conjecture along this subsequence is equivalent to $\liminf_k \lVert \tfrac{\sqrt6}{4}\theta^k \rVert = 0$, which suffices for the pair. We found no result settling this specific $\lVert \xi\theta^k \rVert$ problem, with $\theta$ a Pisot unit and $\xi \notin \mathbb{Q}(\theta)$.
   - In general, convergents of $\alpha$ alone cannot suffice: Pollington–Velani (*Acta Math.* 185, 2000, Theorem 2) give a set of badly approximable $\beta$ of positive dimension with $\lVert q_k(\alpha)\beta \rVert$ bounded below.
3. **The Lai–Sprang descent does not transfer to characteristic two in its proved form.**
   - **Their proof.** Base $b = 2$, $d = 2^{v_2(p-1)-1}$, invariant $(t^d - 1)(t^d + 1) = t^{2d} - 1 \mid Q$, and $Z = \{\zeta : \zeta^d = -1\}$ the poles of the rational term. Splitting $Q$ into even and odd parts gives two approximations. They are cross-multiplied by quotients of degree at most $q - d$ (with $\deg Q = 2q + \epsilon$), and the difference (3.6)–(3.7) is divided by the common factor $-2$. That yields $d$ moments, and the Vandermonde matrix turns them into $x^2 - \zeta y^2 = 0$ at each $\zeta \in Z$. Since $\zeta$ is a non-square in $\mathbb{F}_p$, $x = y = 0$, which restores the coprime factors $t^d - 1$ and $t^d + 1$.
   - **In characteristic two.** The division by $2$ is impossible, $t^d - 1 = t^d + 1$ so the two factors merge, and every element is a square. The norm form becomes $(x + \zeta^{1/2}y)^2$: even if its vanishing were obtained separately, it would give one linear condition where the descent needs two.
   - **Other bases (a counting statement under explicit assumptions).** Suppose a base-$b$ descent recovers the invariant $N(t^b) \mid Q$ only from $N(t)$ and simple poles at the residue set $Z$, and determines $|Z|$ unconstrained residues from at most $\deg N$ moments. Then $b \deg N \le \deg N + |Z|$ (a necessary condition for the divisibility) and $|Z| \le \deg N$, hence $b \le 2$. This is a statement about this template, not about all Mahler-type arguments.
   - **Experiments.** Base-$b$ Mahler series $\Lambda(t) = c\,\Lambda(t^b) + R(t)$, $R = \sum_{n \ge 1} \rho(n \bmod P)\, t^{-n}$, coefficients indexed from $n = 1$, exceeded small window bounds early:
     - Over $\mathbb{F}_2$, every $\rho$ for $(b, P) \in \{(3,3), (3,6), (3,9), (5,5), (5,10), (7,7)\}$ had a window of side at least 53 within 1500 terms. Ten random binary words of length 1500 had largest windows from 14 to 19.
     - Over $\mathbb{F}_4 = \mathbb{F}_2[x]/(x^2 + x + 1)$, for $b = 2$ with $P \in \{4, 6\}$ and $b = 3$ with $P = 6$, every $c \in \mathbb{F}_4^\times$ and every $\rho$ exceeded side 4 before length 150. Twenty random words over $\mathbb{F}_4$ did so between lengths 31 and 188.
4. **Automaton search: characteristic two against odd characteristic.** The search used fixed points of random $k$-uniform morphisms (letter 0 mapping to a word starting with 0), random codings and fixed xorshift seeds. The first 800 terms were tested, and survivors were re-tested to 4000 terms with the same bound, except the $\mathbb{F}_3$ base-2 survivors. "Exceeded" means a window larger than the bound appeared by that length; it does not exclude a larger finite bound.
   - Base 2 over $\mathbb{F}_3$ (4 letters) and over $\mathbb{F}_7$ (6 letters), bound 3, 20,000 automata each: 18 survivors each at length 800. Of the 18 over $\mathbb{F}_7$, 17 kept the bound to 4000.
   - Base 3 over $\mathbb{F}_3$ (bound 5): none at 800. Base 3 over $\mathbb{F}_7$ (bound 5): 489 survivors at 800, which all exceeded the bound before 4000.
   - Over $\mathbb{F}_4$ (6 letters): none at 800 in base 2 for bound 5. At bound 7, the 373 base-2 and 385 base-3 survivors at 800 all exceeded the bound before 4000.
   - Over $\mathbb{F}_2$, where 2-automatic series are exactly the algebraic ones (Christol): 200,000 automata with 16 letters, none kept bound 7 beyond 259 terms; with bound 5 (up to 16 letters) none went beyond 137 terms. For comparison, ten random binary words first had a window of side 8 at lengths 32–108.
5. **Exhaustive window lengths over $\mathbb{F}_2$.**
   - **Definition.** For a word $s$ and a shift $a$, count the longest run of consecutive Hankel determinants $H_k(a) = \det(s_{a+i+j})_{i,j<k}$ that vanish for every right extension of $s$. Let $L(\ell)$ be the supremum of the lengths of binary words whose runs are all $\le \ell$.
   - **Equivalence.** The admissible words are closed under prefixes. An infinite binary sequence is irrational with windows bounded by $\ell$ exactly when all its prefixes are admissible; a rational sequence has an unbounded run. Combined with the window criterion of Adiceam–Nesharim–Lunnon (*Duke Math. J.* 170, 2021, Theorem 2.2) and König's lemma, the $t$-adic conjecture over $\mathbb{F}_2$ holds iff $L(\ell) < \infty$ for every $\ell$.
   - **Values.** Two independent searches give $L(1) = 13$ and $L(2) = 56$, each with four words of maximal length. The four words of length 56 are images under the Thue–Morse morphism $0 \mapsto 01$, $1 \mapsto 10$. In this convention, the first length at which every word fails the bound $\ell = 2$ is 57.
   - **A lower bound for $\ell = 3$.** An explicit word of length 207 has largest run 3 (by Berlekamp–Massey and by continued fractions; direct Hankel determinants over the part of the wall it fixes also give 3). So $L(3) \ge 207$.
   - **Cost.** Knuth's estimator (20,000 random probes; high variance) puts the $\ell = 3$ search tree near $3 \times 10^{12}$ nodes. Randomized depth-first searches reached 131–153 unconstrained.
   - **SAT relaxation.** A CNF built from the cross rule, square windows and Lunnon's second frame theorem specialised to $\mathbb{F}_2$ is satisfied by the visible wall of every admissible word, so UNSAT bounds lengths from above. A model need not be a genuine wall, so words read from models are checked separately. In reported runs without proof certificates, CaDiCaL reproduced the boundaries for $\ell = 1, 2$ in seconds. For $\ell = 3$ it found a model at length 154 in about 30 minutes; the verifier confirms that the model's word is $3$-admissible.
6. **Frobenius transport over $\mathbb{F}_2$; its fixed points are rational or quadratic.**
   - **Lemma.** For $X \in \mathbb{F}_2((t^{-1}))$, $0 \ne P \in \mathbb{F}_2[t]$ and $r \in \mathbb{F}_2(t)$: $X$ is a counterexample iff $PX^2 + r$ is. Quantitatively, $c(PX^2) \ge c(X)^2/(8|P|^2)$ and $c(X^2) = c(X)^2$, where $c(Y) = \inf_{Q \ne 0} |Q||Q|_t|\langle QY \rangle|$. We did not find the statement in the literature; the closest is S. Robertson (`arXiv:2307.00955`, Theorem 1.1.1), which passes from $\Theta(t)$ to $\Theta(P(t))$ for irreducible $P$ in the $P(t)$-adic setting.
   - **Proof idea.** Split $Q = Q_0^2 + tQ_1^2$ and $P = P_0^2 + tP_1^2$. In characteristic two $QP = U^2 + tW^2$, where $(Q_0, Q_1) \mapsto (U, W)$ has determinant $P$. The fractional part of $QPX^2$ is then controlled by $\langle UX \rangle$ and $\langle WX \rangle$. For the converse, take $Q = PS^2$.
   - **Long words.** Both families of long admissible words are prefixes of such transports.
     - The four 2-admissible words of length 56 are $\Theta = (1+t)X^2 + 1/(1+t)^2$, i.e. Thue–Morse images.
     - The unconstrained SAT word of length 154 has $s_{4i} = 0$ and $s_{4i+2} = 1$, i.e. $\Theta = V^2 + t/(1+t)^4$. So does the length-207 word, found by imposing this pattern. With $10^8$ nodes per restart, constrained searches reached 199–207 in eight restarts, against 131–153 in four unconstrained restarts.
     - For the length-207 word, the 101 fixed coefficients of $\langle (t^2+1)V \rangle$ form a 3-admissible word, while $V$ has a forced run of 5.
   - **Consequence for constructions.**
     - Pure Frobenius squares the constant exactly, so iterating it degrades the bound. A single transport step can keep a finite window bound but need not: lifting the length-207 word itself through $V \mapsto V^2 + t/(1+t)^4$ gives words of length 418 with largest forced run 5.
     - Fixed points $X = PX^2 + r$ satisfy $PX^2 + X + r = 0$, so they are rational or quadratic over $\mathbb{F}_2(t)$. The Lai–Sprang template $\Lambda(t) = \Lambda(t^2) + R(t)$ is such a fixed point over $\mathbb{F}_2$. Rational series satisfy the conjecture; we found no published proof covering quadratic elements of $\mathbb{F}_2((t^{-1}))$.
     - For each of the 1302 equations $X^2 + PX + R = 0$ with $R \ne 0$ and $\deg R < \deg P \le 5$, the root with only negative exponents has a window of side at least 12 within 600 terms. Ten random binary words of length 600 had largest windows 11–16.
     - In odd characteristic $p$ the coefficients $a_n = [t^{-n}]\Lambda$ of Lai–Sprang's series satisfy $a_{2n} = a_n$ and $a_{2j+1} = \sum_{\zeta^d = -1} \zeta^j$, which is periodic in $j$. So the sequence is 2-automatic. It is not eventually periodic, since $\Lambda$ is a counterexample and hence irrational. By Cobham's theorem it is not $p$-automatic, and by Christol's theorem $\Lambda$ is transcendental over $\mathbb{F}_p(t)$. Over $\mathbb{F}_2$ the same equation forces degree at most 2.
