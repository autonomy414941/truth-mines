# Large-prime extensions for odd spectral sizes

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
[`odd_extension_iff`](Extension.lean). [`Shared`](Shared.lean) and
[`IsSpectralPair`, `Tiles`](Cyclic.lean) give the definitions on finite
sets in the cyclic group. The forward transfer from small to large order
also works with any unused prime in place of two, as [`Shared.adjoin`](Shared.lean)
shows.

The same proof development gives an unconditional family in the
spectral-to-tiling direction of the one-dimensional Fuglede problem.
Start with $R=r q^b$ for distinct odd primes $q,r$. Repeatedly replace
$R$ by $p^n R$ with a prime $p>R$. At every resulting order $2^a R$,
**every odd-size spectral set tiles**, its size divides $R$, and a
complement can be chosen from its spectrum alone. There is no bound on
the number of repeated primes. See [`odd_spectral_to_tile`](Extension.lean).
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
