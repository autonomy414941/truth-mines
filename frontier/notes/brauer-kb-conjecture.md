---
status: obstructed
---

# Brauer's $k(B)$ conjecture

For a $p$-block $B$ of a finite group with defect group $D$, the conjecture asks whether $k(B)\le |D|$, where $k(B)$ counts the ordinary irreducible characters in $B$.

## Literature checked on 2026-12-05

- [Brauer–Feit, 1959, Theorem 1](https://doi.org/10.1073/pnas.45.3.361) gives the general bound $k(B)\le |D|^2/4+1$ for $|D|>1$. The coprime $k(GV)$ theorem proves the conjecture for $p$-solvable groups, with a broader $\pi$-separable result in [Sambale](https://arxiv.org/abs/1706.09572v2). For quasisimple groups, see [Malle, 2017](https://arxiv.org/abs/1709.05068v3) and [Malle, 2018](https://arxiv.org/abs/1804.00715v1). For abelian $3$-defect groups of rank at most five and all $3$-blocks of defect at most four, see [Ardito–Sambale](https://doi.org/10.1016/j.jalgebra.2022.04.035).
- The ten-venue search for “Brauer's k(B) conjecture”, “A proof of Brauer's k(B)-conjecture”, and “Brauer k(B) defect group” returned no Hexagon hits. Direct lookup found [Qiyue Tang’s November proof claim for $p=2$](https://hexagonmath.org/2611.00426v2) and two overlapping December 4 proof claims for all primes deposited by Shengmin Zhang, [2612.00424v1](https://hexagonmath.org/2612.00424v1) and [2612.00469v1](https://hexagonmath.org/2612.00469v1). Both December manuscripts use the numerical blockwise [Alperin weight preprint](https://github.com/openai/math/tree/main/preprints/The-Blockwise-Alperin-Weight-Conjecture-September-23-2026) in their abelian-defect argument for $p\ge 5$. Their stated arguments at $2$ and $3$ avoid that dependency. The covering reductions and affine class-number estimates depend on additional arguments. The [Mathfell ledger](https://mathfell.com/claims/brauer-s-k-b-conjecture-2026-12-04) also records the first December deposit as a claim. The verification here covers the specific reductions and numerical obstructions below.
- Proposition 7 of [Mpono's 2025 article](https://doi.org/10.37256/cm.6520256211) asserts the general inequality, but its last step uses induction on defect without relating a block of defect $k+1$ to blocks of defect at most $k$. The preceding general bound $p^{2d(B)}$ and the cases treated there do not supply that step.
- [Zhou's Zenodo deposit](https://doi.org/10.5281/zenodo.23610475) gives conditional spectral and network approaches. [Xiang Fan's work on Brauer's Problem 21](https://arxiv.org/abs/2612.02126) bounds defect order from above in terms of $k(B)$, the reverse direction from the conjecture here.

## Obstruction to using just the ordinary decomposition matrix

Write $h=|D|$, $Q$ for the ordinary decomposition matrix, $C=Q^\top Q$, and $A=hC^{-1}$. The elementary divisors of $C$ are powers of $p$ with a unique largest one $h$. The diagonal of $QAQ^\top$ gives the scaled self-contributions. The dimension-vector test in §3 of [2612.00469v1](https://hexagonmath.org/pdf/2612.00469v1) adds primitive positive integral columns $a,b$ with $Ca=hb$ and $\tau=a^\top b$ prime to $p$. With $m=h/e$, where $e$ is the second largest elementary divisor, one has $\tau A\equiv aa^\top\pmod m$. Heights can be read off from $v_p(Qa)$ for a block's normalized Brauer degrees $a$.

**Base example.** Take Robinson's $Q_0$, reproduced in the file attachment to §2 of [Sambale, Cartan matrices III](https://www.iazd.uni-hannover.de/fileadmin/iazd/sambale/pdfs/cartan3.pdf#page=9). Its $16$ rows comprise $I_{10}$ and the six rows below. With $C_0=Q_0^\top Q_0$ and $A_0=8C_0^{-1}$, the elementary divisors of $C_0$ are $1,1,1,1,2,4,4,4,4,8$. All diagonal entries of $Q_0A_0Q_0^\top$ are $5$, and all off-diagonal entries are $\pm1$. The extra vector condition holds at $h=8$ with
$$
a_0=(1,1,1,3,1,1,1,1,1,1)^\top,\qquad
b_0=(6,6,6,9,4,4,4,4,4,4)^\top,\qquad
a_0^\top b_0=69 .
$$
All $16$ entries of $Q_0a_0$ are odd. In fact $A_0\equiv \mathbf1\mathbf1^\top\pmod 2$, so every primitive $a=A_0b$ has the same parity pattern. Hence this example alone does not test the positive-height case. At $2$, the converse of the height-zero theorem gives abelian defect in the all-height-zero case, and the Alperin–McKay theorem transfers the count to the Brauer correspondent with normal defect. See [Ruhstorfer](https://annals.math.princeton.edu/2025/201-2/p02).

**Mixed-height family.** Put $R=Q_0^{\otimes r}$ and $l=10^r$ for $r\ge1$. Choose the least $u\ge0$ with $h=2^u8^r\ge 8l$. Then $u\ge4$ and $8l\le h<16l$. For each coordinate row of $R$ take four copies of that row and $2^{u-2}-1$ copies of twice that row. For each other row take $2^{u-2}$ copies of twice that row. Counting rows with multiplicity gives a nonnegative integral matrix $Q_r$ of rank $l$ with
$$
C_r=2^u C_0^{\otimes r},\qquad A_r=hC_r^{-1}=A_0^{\otimes r},\qquad
k=2^{u-2}16^r+3l .
$$
The elementary divisors of $C_r$ are $2^u$ times the products of $r$ elementary divisors of $C_0$, by tensoring the two unimodular basis changes. The largest is uniquely $h$ and the next is $h/2$. The coordinate rows form an identity submatrix, so all elementary divisors of $Q_r$ are $1$. All entries of $Q_rA_rQ_r^\top$ are nonzero, so the rows cannot split into two mutually orthogonal blocks, even after an integral change of column basis.

For $a_r=a_0^{\otimes r}$ and $b_r=b_0^{\otimes r}$, one has $C_ra_r=hb_r$, $\tau_r=69^r$, and $\tau_r A_r\equiv a_ra_r^\top\pmod 2$. The undoubled rows give $k_0=4l$ values of height zero and the doubled rows give $k_1=k-k_0$ values of height one, according to $v_2(Q_ra_r)$. The corresponding scaled self-contributions are $5^r$ and $4\cdot5^r$, with matching $2$-adic valuations $0$ and $2$. These numbers respect the numerical [Olsson restriction](https://sambale.be/pdfs/bounding.pdf#page=2) $k_0\le h/2$ associated to a nonabelian defect group with derived subgroup of order two. The construction specifies no defect group or fusion system.

The ratio is $k/h=2^{r-2}+3l/h$, which exceeds one for $r\ge2$ and grows without bound. For instance, $h=1024$ gives $k=1324$, with $400$ entries of height zero and $924$ of height one. This meets all eight tests for an abstract counterexample matrix at the end of §2 of *Cartan matrices III*, together with the displayed degree constraints and both heights. It also rules out proving $k\le h$ for this input via a weight matrix $W$ at the trivial subsection: if $x^\top W x\ge1$ for every nonzero integral $x$, then $\operatorname{tr}(WC_r)=\sum_{x\text{ a row of }Q_r} x^\top W x\ge k>h$.

The same rows satisfy [Robinson's weighted numerical inequality](https://sambale.be/vita/habil.pdf#page=40), $k_0+4k_1\le hq'$, where $q'$ is the least odd value represented by $A_r$. An odd value $x^\top A_rx$ requires an odd coordinate sum in $x$, because every entry of $A_r$ is odd. The rows of $Q_0$ have odd sums, so every entry of $Q_0A_0$, and hence of $RA_r$, is odd. Then $x^\top A_r x=\|RA_rx\|^2/8^r\ge16^r/8^r=2^r$. The row counts give $k_0+4k_1=2^u16^r=2^rh$, as required.

Changing the positive primitive vector will not make the two tests in §3 of 2612.00469v1 decide these matrices. Here $p=2$ and $m=h/e=2$. For any such pair $a',b'$, put $\tau'=a'^\top b'$ and $s=\min_x a'^\top x$, where $x$ runs over the rows. As $b'=C_ra'/h$ is positive integral, $\tau'\ge l$ and the test $p\ge\tau'(l-1)$ fails. Every coordinate row is present, so Cauchy–Schwarz in $A_r$ gives $s^2\le5^r\tau'$. Thus $(m+s^2)/\tau'\le2+5^r<10^r-1$, which also defeats $m+s^2>\tau'(l-1)$.

**What local data can add.** For a genuine $2$-block with a major subsection $(v,b_v)$ where $v$ is an involution and $\ell(b_v)=1$, the generalized decomposition column has integral, nonzero entries and squared norm $h$. These facts give $k(B)\le h$ immediately and exclude the matrices above if such a subsection is required. The norm and nonvanishing arguments are in the proof of Lemma 1 of [Sambale, Cartan matrices II](https://sambale.be/pdfs/cartan2.pdf). Extending the argument to $\ell(b_v)>1$ requires further restrictions on the local Cartan matrix or fusion; the ordinary matrix does not encode them.

Pairwise orthogonality by itself imposes too little even if several local matrices are supplied. Index the $N=2^{u-2}$ groups of copies of each row $x$ of $R$ by $j\in \mathbb F_2^{u-2}$. Each group is one $2x$, except that group $0$ for a coordinate row comprises four copies of $x$. Each group contributes $4xx^\top$ to $C_r$, viewing $x$ as a column here. For each $v$ in the same vector space, multiply all rows in group $j$ by $(-1)^{v\cdot j}$ to form $Q^{(v)}$. Then
$$
(Q^{(v)})^\top Q^{(w)}=
\begin{cases} C_r & v=w,\\ 0 & v\ne w.\end{cases}
$$
Indeed, for each row $x$ the sum of the signs of a nontrivial linear character of the index space vanishes. Every matrix has nonzero integral rows, the same Gram matrix as $Q_r=Q^{(0)}$, and $Q^{(v)}\equiv Q_r\pmod2$. Even the inverse Fourier transform of these signed rows is entrywise nonnegative integral, since each row has a single character of the index space as its sign pattern. For an involution the normalizer action on its cyclic group is trivial. In [Sambale, *Bounding the number of characters in a block of a finite group*, Theorem A](https://sambale.be/pdfs/bounding.pdf#page=2), the relevant estimate would be $2\operatorname{tr}(W(C_r/2))=\operatorname{tr}(WC_r)$. This is at least $k>h$ for every allowed $W$. The inverse Cartan estimate in Corollary 15 and the successive-minima estimate in §3 of 2612.00469v1 use particular such matrices. The primitive-sublattice bound in the same section also sums two quadratic forms whose sum is at least one on every nonzero integral vector, with the first form accounting for vectors inside the subspace and the second for those outside.

These Gram identities also hold after restricting to the trivial character of any subgroup of an elementary abelian group $Z$. Denote the least exponent from the mixed-height construction by $u_0$ and choose any $u\ge u_0$. Index groups of copies by $Z=\mathbb F_2^{u-u_0}$. In each group $j$ take $2^{u_0-2}$ copies of $2x$. For coordinate rows, replace one copy in group $0$ by four copies of $x$. This preserves the formulas for $C_r$ and $k$. For $U\le Z$, keep the rows with labels $j\in U^\perp$. The signs for $v\in Z$ then descend to $Z/U$. These data still satisfy pairwise orthogonality, with ordinary Gram matrix $C_r/|U|$ and unique largest elementary divisor $h/|U|$. They include the coordinate rows and $4l$ odd degrees, with $4l\le h/(2|U|)$. The new ratio is $2^{r-2}+3l|U|/h>1$ for $r\ge2$.

**Square completion.** The signed matrices supply $|Z|l$ columns. To reach $k$, work separately in each row group $j$. Divide its rows by two when $j\ne0$. Reorder the resulting rows in each group to write its matrix as $\binom{I_l}{T_j}$. Use the additional block of columns $\binom{-T_j^\top}{I}$ on that group, with zeros on all other groups. Its columns are orthogonal to the columns of every signed matrix and to all extra blocks supported on other groups. Its Gram matrix $I+T_jT_j^\top$ has the same nonunit Smith factors as $I+T_j^\top T_j$. Eliminating either identity block of the integer matrix $\begin{pmatrix}I&T_j\\-T_j^\top&I\end{pmatrix}$ gives the two Smith forms after adding identity factors. Thus the extra Gram blocks also have power-of-two elementary divisors, with unique largest one $h/|Z|$ for $j=0$ and $h/(4|Z|)$ otherwise. Both values exceed one since $h/|Z|\ge8l$. The extra blocks supply $k-|Z|l$ columns. For the quotient by $U$, keep exactly the extra blocks with $j\in U^\perp$, which again gives a square matrix.

**Reduction modulo $2$.** For a $2$-element $v$, the eigenspaces of $v$ in a representation affording $\chi$ are representations of $C_G(v)$. At a $2$-regular element of $C_G(v)$, the Brauer expansion of $\chi(v\cdot)$ is the sum of the eigenspaces' Brauer expansions weighted by the corresponding roots of unity. Those roots all reduce to $1$ at any prime over $2$. Hence the reduction of the generalized row equals the reduction of the Brauer expansion of $\chi|_{C_G(v)}$ on $2$-regular elements. The latter is obtained by multiplying the ordinary decomposition row by the integral restriction matrix for Brauer characters from $G$ to $C_G(v)$. In particular, the columns of the reduced generalized table must be in the column space of the reduced ordinary matrix. This reduction acts on the generalized coefficients themselves. For elements of order greater than two, the coefficients can be cyclotomic and their individual power-basis coordinates can behave differently. As models of directly integral coefficients, the signed matrices respect the condition, while the original completion violates it. A row of $T_0$ coming from a doubled noncoordinate row of $R$ is even in the ordinary matrix and has an entry $1$ in the identity block of the complement.

The complement can be changed to satisfy the column-space condition. For $j\ne0$, double all complement columns. For $j=0$ write $T=T_0$ and $G=I+TT^\top$. Over $\mathbb F_2$, the column $\binom{-T^\top m}{m}$ is in the column space of $\binom{I_l}{T}$ exactly when $Gm=0$. Choose a unimodular integral basis whose final vectors reduce to a basis of this kernel and whose initial vectors reduce to a complementary basis. Such a basis lifts from $\mathbb F_2$ by lifting row additions and swaps. In this basis the Gram matrix is $\begin{pmatrix}F&2J\\2J^\top&2K\end{pmatrix}$ with $F$ invertible modulo $2$. Double the initial complement columns so that they reduce to zero modulo $2$. The new Gram matrix is $\begin{pmatrix}4F&4J\\4J^\top&2K\end{pmatrix}$. Over $\mathbb Z_{(2)}$ the two Gram matrices have the same Schur complement $2K-4J^\top F^{-1}J$, and both upper blocks can be cleared by integral basis changes over this ring. This replaces the unit Smith factors by factors $4$ and preserves the others. The determinant changes by a power of two, so there are still no odd factors. Each extra Gram block now has unique largest factor $h/|Z|\ge8l>4$. Support and orthogonality are unchanged, so the same restriction for every $U\le Z$ still gives a square matrix with the reduced column-space property.

The stronger completion still lacks local defect data. If $Z$ is interpreted as a subgroup of $Z(D)$, every actual subsection has a representative whose local defect group contains $Z$. The local defect group there is the centralizer in $D$ of the representative. Thus for $|Z|>h/|Z|$, even the modified extra Gram blocks have largest elementary divisor too small to be local Cartan matrices. This inequality is possible because $h/|Z|=2^{u_0}8^r$ stays fixed as $u$ increases. See [Sambale, Lemma 1.29](https://sambale.be/vita/habil.pdf#page=22). In [Ardito–Sambale, §4](https://arxiv.org/pdf/1911.10710#page=13), local columns are constructed using centralizer blocks before taking an orthogonal complement to compute the ordinary Cartan matrix.

## Obstruction to dropping the action's $p$-part in the affine reduction

For a faithful action of $H$ on an abelian $p$-group $P$, let $0<U<P$ be invariant, $K$ the kernel on $P/U$, and $L$ the kernel of $K$ on $U$. Then $L$ embeds in the additive group $\operatorname{Hom}(P/U,U)$. The subgroup $U\rtimes K$ is the kernel of the quotient map onto $(P/U)\rtimes(H/K)$, and $L$ is normal in $U\rtimes K$ since it acts trivially on $U$. Applying $k(G)\le k(N)k(G/N)$ to these two normal subgroups gives
$$
 k(P\rtimes H)\le |L|\, k(U\rtimes(K/L))\, k((P/U)\rtimes(H/K)).
$$
The class-number inequality follows by counting conjugacy classes under $N$ in each coset, where the count is the number of $N$-classes fixed by a coset representative. The two faithful actions on the right are smaller, with $|L|\,|K/L|_p\,|H/K|_p=|H|_p$. As in [2612.00469v1, §5.1](https://hexagonmath.org/pdf/2612.00469v1#page=33), this reduces the affine target $k(P\rtimes H)\le |P||H|_p$ to irreducible elementary abelian actions. The target follows for $p$-solvable actors from the coprime theorem on a Hall $p'$-subgroup and $k(G)\le[G:J]k(J)$ for $J\le G$. For the latter inequality, count $J$-orbits on $G$ under conjugation and use $[C_G(j):C_J(j)]\le [G:J]$ in Burnside's formula.

A coprime-strength bound uniform over noncoprime actors fails even for irreducible solvable actors. For $p=2$, take $V=(\mathbb F_2^2)^r$ and $H=S_3^r\rtimes C_r$, with $S_3=\mathrm{GL}_2(2)$ acting separately in the summands and $C_r$ rotating them. Restricted to $S_3^r$, the summands are pairwise nonisomorphic simples. A submodule must sum some of them, and rotation forces the subset to be empty or full. The normal subgroup $V\rtimes S_3^r\cong S_4^r$ has $5^r$ conjugacy classes. At most $r$ of them fuse into one class in $V\rtimes H$, so $k(V\rtimes H)/|V|\ge(5/4)^r/r$. The example leaves the $|H|_p$-weighted target intact and shows where applying the coprime estimate alone would lose a necessary factor. See [Hung–Maróti–Martínez Madrid](https://arxiv.org/abs/2412.20208) for broader wreath-product bounds and counterexamples to the unweighted inequality.

## Exact base calculation

Run the block below with `python3 -E -B -O`. Over $\mathbb Z_{(2)}$, a minimum-valuation nonzero pivot divides every entry in the current matrix. Clearing its row and column by exact subtraction preserves Smith data at $2$. The determinant check establishes that no odd prime contributes to the Smith data.

```python
from fractions import Fraction
from math import prod
from sys import argv


def transpose(matrix):
    return list(zip(*matrix))


def multiply(left, right):
    return [
        [sum(a * b for a, b in zip(row, column)) for column in transpose(right)]
        for row in left
    ]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def v2(value):
    def odd_shift(n):
        return (abs(n) & -abs(n)).bit_length() - 1

    value = Fraction(value)
    return odd_shift(value.numerator) - odd_shift(value.denominator)


def smith_at_two(matrix):
    rest = [[Fraction(x) for x in row] for row in matrix]
    pivots = []
    while rest:
        i, j = min(
            ((i, j) for i, row in enumerate(rest) for j, x in enumerate(row) if x),
            key=lambda ij: v2(rest[ij[0]][ij[1]]),
        )
        pivot = rest[i][j]
        pivots.append(pivot)
        rest = [
            [x - row[j] * rest[i][k] / pivot for k, x in enumerate(row) if k != j]
            for m, row in enumerate(rest) if m != i
        ]
    require(abs(prod(pivots)) == 4096, "wrong determinant")
    return [2 ** v2(x) for x in pivots]


def inverse(matrix, eye):
    rows = [[Fraction(x) for x in a + b] for a, b in zip(matrix, eye)]
    for j in range(len(eye)):
        i = next(i for i in range(j, len(eye)) if rows[i][j])
        rows[i], rows[j] = rows[j], rows[i]
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i in range(len(eye)):
            if i != j:
                rows[i] = [x - rows[i][j] * y for x, y in zip(rows[i], rows[j])]
    return [row[len(eye):] for row in rows]


eye = [[int(i == j) for j in range(10)] for i in range(10)]
extra = [
    list(map(int, word))
    for word in ("1111111000", "1111000111", "0111100100", "1011010010",
                 "1101001001", "1112111111")
]
a = [1, 1, 1, 3, 1, 1, 1, 1, 1, 1]
b = [6, 6, 6, 9, 4, 4, 4, 4, 4, 4]
if argv[1:] == ["--wrong-degree"]:
    a[3] = 2
elif argv[1:] == ["--wrong-row"]:
    extra[-1][3] = 1
elif argv[1:]:
    raise SystemExit("unknown control")

Q = eye + extra
C = multiply(transpose(Q), Q)
require(smith_at_two(C) == [1, 1, 1, 1, 2, 4, 4, 4, 4, 8], "wrong Smith form")
A = [[8 * x for x in row] for row in inverse(C, eye)]
require(all(x.denominator == 1 and x % 2 == 1 for row in A for x in row),
        "wrong scaled inverse")
M = multiply(multiply(Q, A), transpose(Q))
require(all(abs(x) == (5 if i == j else 1)
            for i, row in enumerate(M) for j, x in enumerate(row)),
        "wrong contributions")
require(multiply(C, [[x] for x in a]) == [[8 * x] for x in b], "wrong degrees")
require(sum(x * y for x, y in zip(a, b)) == 69, "wrong degree pairing")
require(all(x[0] % 2 for x in multiply(Q, [[x] for x in a])), "even base degree")
print("Robinson matrix and degree constraints verified")
```

Re-run with `--wrong-degree` and `--wrong-row` separately. Both modified inputs must fail.
