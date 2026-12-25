# Large-prime and quadratic-prime extensions for odd spectral sizes

For a cyclic group of order $N$, write $U(N)$ for the following assertion.
For each frequency set $T$ of odd size there is one set $D$ such that
$A\oplus D=\mathbb Z/N\mathbb Z$ for **every** $A$ having spectrum $T$.
The sum means unique representation. Spectrality means that the square
matrix of ordinary complex characters has orthogonal rows and positive size.

## Result

Let $R$ be odd, $p>R$ an odd prime, and $a,n\ge 0$. Then

$$
U(2^a p^n R) \quad\Longleftrightarrow\quad U(2^a R).
$$

The threshold on $p$ is independent of $a$. This is
[`odd_extension_iff`](Solution.lean) (`Claim.odd_extension_iff` in [`Statement.lean`](Statement.lean)).
[`Shared`, `IsSpectralPair`, `Tiles`](Statement.lean) give the definitions on finite
sets in the cyclic group. The forward transfer from small to large order
also works with any unused prime in place of two, as [`shared_adjoin`](Solution.lean)
shows.

The same proof development gives an unconditional family in the
spectral-to-tiling direction of the one-dimensional Fuglede problem.
Start with $R=r q^b$ for distinct odd primes $q,r$. Repeatedly replace
$R$ by $p^n R$ with a prime $p>R$. At every resulting order $2^a R$,
**every odd-size spectral set tiles**, its size divides $R$, and a
complement can be chosen from its spectrum alone. There is no bound on
the number of repeated primes. See [`odd_spectral_to_tile`](Solution.lean).
The proof includes its own base case.

For instance take $N=2^{16} 3^4\cdot5\cdot409^3$ and size
$3^2\cdot5\cdot409^2$. Both 3 and 409 occur to intermediate exponents
in the size. Here $409>405$ and the binary exponent can increase
arbitrarily while all the odd parameters stay fixed. These sizes occur,
for example on a subgroup with its usual quotient representatives as
frequencies. The result applies to all spectra, regardless of their form.

## Relation to the literature

The external target is the implication from spectrality to translational
tiling in all finite cyclic groups. See [Fu and Song](https://arxiv.org/abs/2607.19858)
for the connection with the line. The full problem remains open.

* [Liang, *Common tiling complements in large-prime extensions of finite
  cyclic groups*](https://doi.org/10.5281/zenodo.24092759) gives transfer
  for all sizes when the new prime exceeds the **whole** previous order.
  For odd sizes the result here allows an unbounded previous order for
  each fixed new prime.
* [Uyar, Theorems B and C and §§2–4](https://github.com/aliuyar1234/verified-math-bounds/blob/main/190-fuglede-conjecture-r1-zn/PAPER.pdf)
  gives a prescribed-size result comparing the unused binary power with
  the distinguished prime and a result with two repeated primes. We use
  the weighted digit test and the idea of retaining independent children.
  In our example the order has three repeated primes. Even the residual
  cofactor in the digit estimate of Uyar §3 contains the full binary power.
* [Cui on projection to odd order](https://doi.org/10.5281/zenodo.25177122)
  covers the base family and gives common complements for sizes supported
  on at most two primes at all orders. [Cui on size
  $pqr$](https://doi.org/10.5281/zenodo.25142880) treats three distinct
  primes with exponent one. Neither size restriction covers the example.
  We make no new claim for the base case or for complex spectrality after
  projecting a general pair to odd order.
* [Huang's mixed-size theorem](https://github.com/Moonlight-1210/fuglede-cyclic-blocks/blob/main/Manuscripts/ThreeMixed.md)
  allows arbitrary powers of an omitted prime with a saturated residual
  factor. In the example the two intermediate exponents prevent this
  saturation whichever prime is distinguished.
  [Er1c0v0's one-digit transfer](https://github.com/Er1c0v0/fuglede-cyclic-lean/blob/main/compact/Fuglede/Main.lean)
  retains a digit, requires valuation one at the transferred prime, and
  has a cofactor test. The example fails the valuation test at 3 and 409
  and the cofactor test at 5. The [square-order extension there](https://github.com/Er1c0v0/fuglede-cyclic-lean/blob/main/Fuglede/CofCommonTail.lean)
  starts with three squared primes.

## Proof of the extension

Orient the character matrix with the fixed spectrum on the rows.
Write $m=p^{n-1}$, $b=2^a R$ and $k$ for the odd size. We drop one
digit at a time. A low row class is indexed by the residue modulo $p$.
Columns over each prefix modulo $m$ split into $p$ children by their
residue modulo $pm$.

1. [Cyclotomic specialization](Reduction.lean) gives both orthogonality
   identities over an algebraic closure of the binary field, at every
   primitive root of order $pmR$. Since $k$ is odd, both lists inject
   modulo $pmR$. Each column child has at most $R$ points.
2. In each prefix choose a child in which every label modulo $R$ occurs
   in some other child as well. At most $R$ children have an exclusive
   label. If such a chosen child has a point, two columns with the same
   residual label force all low row counts to be equal in characteristic
   two, hence odd. If a low class is absent, every prefix therefore
   misses a child. The weighted Fourier test then makes each individual
   cross-class sum zero, allowing [erasure without shrinking the pair](Drop.lean).
3. Suppose all low classes occur. Fix a column prefix, remove the
   primary phase in each child and restrict the resulting row Gram
   matrices to a smallest low class. Write the restrictions as $D_t$.
   The weighted test makes all off-class entries independent of $t$.
   Consequently the contribution $Z$ to a product through other low
   classes is common. [Column orthogonality](Squares.lean) and the
   [mixed product identity](Products.lean) give

   $$D_t^2 + Z = kD_t,\qquad D_tD_s + Z = pD_tD_s\quad(t\ne s).$$

   For the second identity the stripped product of columns from
   different children has the same sum in each low class. All nontrivial
   digit twists vanish by conjugating the original character equation.
4. For a third digit $v$, the mixed identity gives $D_v(D_t-D_s)=0$,
   whence $Z(D_t-D_s)=0$. Thus every column of $D_j(D_t-D_s)$ is killed
   by $kI-D_j$. Absolute row sums are at most $(k/p)R<k$. The maximum
   entry bound forces these columns to vanish. The mixed products
   commute, so subtracting the two square identities yields $D_t=D_s$.
   See [Contraction](Contraction.lean) and [Lock](Lock.lean). In
   particular sibling counts agree, by looking at a diagonal entry.
5. The choices in step 2 now give $k/p$ columns. In characteristic two
   they are orthogonal on **each** low class. For differing prefixes,
   all low-digit twists of the column difference still give conjugate
   equations. Within one prefix, exchange a column with its repeated
   residual label in a different child to supply the nontrivial twists.
   The original equation supplies the trivial twist. [Inversion](Exchange.lean)
   and [rank](Selector.lean) force every low class to have size at least
   $k/p$, hence exactly $k/p$.
6. On the fixed smallest class we can now [erase the matched digit](Erase.lean)
   against **any** one child per prefix. Step 4 divides the complex row
   sums by $p$ and step 5 gives squareness. The smaller spectrum is
   fixed before any column choices. Choose a common complement below
   and [lift it](Section.lean) with the added digit depending only on
   the prefix. Two columns in a putative collision can always be retained
   together. When their prefixes coincide, the complement prefixes
   coincide too, so the lifted digits agree and the columns lie in the
   same child. This proves uniqueness, and counting gives coverage.

For the converse, [arbitrary lifts of a spatial set](Converse.lean) share
the same scaled spectrum. Their common complement projects to a common
complement below, since one can choose lifts realizing any alleged
collision. The [base induction](Induction.lean) uses rectangular
Fourier identities and full prime cycles over the residue field.

## Quadratic-prime extensions for prescribed odd sizes

Write $U_k(N)$ ([`SharedSize`](Quadratic.lean)) for the assertion that every
frequency set $T \subseteq \mathbb{Z}/N\mathbb{Z}$ of cardinality $|T| = k$
admits a single set $D$ with $A \oplus D = \mathbb{Z}/N\mathbb{Z}$ for every
$A$ having spectrum $T$.

Let $R$ be odd, $p > 2$ a prime coprime to $R$ with $R < p^2$, and $k_0$ an
odd integer satisfying

$$
(R + p)^2 < 4 p^2 k_0.
$$

Then for all $a, n \ge 0$,

$$
U_{p^n k_0}(2^a p^n R) \quad\Longleftrightarrow\quad U_{k_0}(2^a R).
$$

This is [`quadratic_extension_iff`](Quadratic.lean) (the reverse descent
[`SharedSize.divisor`](Quadratic.lean) holds unconditionally for any nonzero
factor $d$). Moreover, whenever an odd spectral set
$S \subseteq \mathbb{Z}/(2^a p^n R)\mathbb{Z}$ satisfies
$p^n (R + p)^2 < 4 p^2 |S|$, its cardinality is automatically divisible by the
full prime power $p^n$ ([`quadratic_pow_dvd_card`](Solution.lean)). Top-level
statements in [`Quadratic.lean`](Quadratic.lean) normalize the cyclic modulus as
`2 ^ a * (p ^ n * R)` to match [`Extension.lean`](Extension.lean), while internal
`Pair` lemmas place the extracted factor on the left as `p ^ n * (2 ^ a * R)`.

Iterating large-prime extensions of $r q^m$ ($R < p$) followed by
quadratic-prime extensions ($S < p^2$ and $(S + p)^2 < 4 p^2 k$) yields a
prescribed-size multi-prime family ([`QuadraticExtensions`](Statement.lean) and
[`quadratic_spectral_to_tile`](Solution.lean)) uniformly in $2^a$; a single
quadratic step [`quadratic_step_spectral_to_tile`](Solution.lean) applies over
any `Shared 2 (2^a * R)` base without assuming $p^n \mid |T|$ in advance.
Unlike [`odd_spectral_to_tile`](Solution.lean), these results are partial at a
given group order: they cover odd spectral sizes above the quadratic threshold
while leaving smaller odd sizes and even sizes open.

For example, take $R = 5 \cdot 3^4 = 405$ and $p = 73$, so $73 < 405 < 73^2 = 5329$
and $(405 + 73)^2 / (4 \cdot 73^2) < 11$. For every $a, n \ge 0$ and every odd
$k_0 \ge 11$, every spectrum of size $73^n k_0$ in
$\mathbb{Z}/(2^a \cdot 73^n \cdot 405)\mathbb{Z}$ admits a common tiling
complement ([`quadratic_example_73_405`](Solution.lean)); smaller odd sizes
at this order (such as $73^n \cdot 9$ or $73^j \cdot 405$ for $j < n$) are not
covered.

To see the separation from prior transfer theorems, specialize specifically to
$k_0 = 45 = 3^2 \cdot 5$ (spectral size $k = 3^2 \cdot 5 \cdot 73^n$) with
$n \ge 2$ and $a \ge 7$:
* $p = 73 < 405 = R$, so [`odd_extension_iff`](Extension.lean) ($R < p$) does
  not apply in any prime ordering;
* $2^a \ge 128 > 73$ and three primes ($2, 3, 73$) occur to exponents $\ge 2$,
  placing the order outside Liang's full-order threshold and Uyar's
  prescribed-size and two-repeated-prime theorems;
* $k = 3^2 \cdot 5 \cdot 73^n$ ($n \ge 2$) is supported on three distinct odd
  primes with **two** ($3$ and $73$) occurring to exponents $\ge 2$, placing it
  outside Cui's two-prime ($p^a q^b$) and square-free three-prime ($p q r$)
  size results as well as Er1c0v0's valuation-one transfer and $(p q r)^2$
  theorems;
* in [Huang's `ThreeMixed` theorem](https://github.com/Moonlight-1210/fuglede-cyclic-blocks/blob/main/Manuscripts/ThreeMixed.md)
  ($N = H d p^u r^a$, size $d r^e$, requiring $\gcd(H, d p^u r) = 1$ and the
  automatic criterion $d < r$), distinguishing $r = 73$ ($d = 45$) violates
  $\gcd(H, d p^u r) = 1$ because the remaining factor $405 / 45 = 9$ shares the
  prime $3$ with $d = 45$ ($\gcd(9, 45) = 9 \ne 1$), whereas distinguishing
  $r = 3$ ($d = 5 \cdot 73^n$, $H = 1$, $p^u = 2^a$) satisfies coprimality with
  $H = 1$ but violates the automatic condition $d < r$ since $5 \cdot 73^n > 3$
  (Huang's conditional test $|J| \le e$ on an individual spectrum is not proved
  automatic here, so the separation holds uniformly over all spectra of size
  $3^2 \cdot 5 \cdot 73^n$).

### Mechanism beyond $R < p$

When $p \le R < p^2$, the maximum-entry contraction estimate $(k/p) R < k$ fails.
Instead:

1. [`Projectors.lean`](Projectors.lean) constructs the $p + 1$ mutually
   orthogonal scaled idempotents $Q = p^2 W_0 W_1$ and $K_t = k W_t - p W_0 W_1$
   from the block algebra $W_t^2 + Z = k W_t$, $W_t W_s + Z = p W_t W_s$
   ($t \ne s$), realizing them over $\mathbb{Z}[X]$ so that characteristic-polynomial
   specialization preserves their ranks between $\mathbb{C}$ (at order $2^a R$)
   and $\overline{\mathbb{F}_2}$ (at odd order $R$).
2. [`BinaryOrder.lean`](BinaryOrder.lean) extracts $2$-adic valuation levels on
   the binary factor $2^a$: if $R$-labels repeat across $\mu$ sibling column
   children while low row counts vary, then $\mu \le 2^r$ with $2^r \mid r_u - r_v$;
   dually, if odd-multiplicity row $R$-labels repeat across $\nu$ low classes
   while sibling column counts vary, then $\nu \le 2^r$ with
   $2^r \mid c_{x, t_1} - c_{x, t_2}$.
3. [`ColumnExclusive.lean`](ColumnExclusive.lean) and
   [`RowExclusive.lean`](RowExclusive.lean) isolate exclusive vs. shared
   $R$-supports in characteristic two, bounding $\sum_u \operatorname{rank}(K_{u,x,t})$
   by exclusive column $R$-labels and $\sum_t \operatorname{rank}(K_{u,x,t})$
   by exclusive odd-multiplicity row $R$-labels. Optimizing $E + S \le R$ against
   $p \mu \le E$ (or $p \nu \le E$) yields $4 p k \le m (R + p)^2$ whenever low
   row counts or sibling column counts are unequal; when sibling column counts
   agree, any nonzero $K_t$ forces $p \le |S_{x,t}^{\mathrm{excl}}|$ for every
   $t$, contradicting $R < p^2$. Hence $K_t = 0$ and $W_t = W_s$ for all $t, s$.
4. For the converse direction of `quadratic_extension_iff`,
   [`Quadratic.lean`](Quadratic.lean) lifts any size-$k_0$ spectral pair in
   $\mathbb{Z}/N\mathbb{Z}$ to a size-$d k_0$ spectral pair `(expandA d A, spread d N C)`
   in $\mathbb{Z}/dN\mathbb{Z}$ for arbitrary lifts $C \equiv B \pmod N$, showing
   that a common complement above descends directly to $N$.
