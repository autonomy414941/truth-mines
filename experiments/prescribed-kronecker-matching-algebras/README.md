# Perfect matching algebras with a prescribed Kronecker argument

Let \(E\subseteq X\times Y\times Z\) be a tripartite hypergraph with
\(|X|=|Y|=|Z|=n\) and \(m=|E|\). Its homogenized matching semigroup is
\[
 S_E=\left\{(t,x)\in\mathbb Z_{\ge0}\times\mathbb Z_{\ge0}^{E}:
            \sum_{e\ni v}x_e=t\quad(v\in X\cup Y\cup Z)\right\}.
\]
Thus \(S_E\) includes every integer \(t\)-fold cover, counted with edge
multiplicities. The Kronecker stretching algebra
\(\mathcal K_{\alpha,\beta,\rho}\) is the sum over degrees \(t\) of the joint
highest-weight spaces of weight \((t\alpha,t\beta)\) in
\(S_{t\rho}(A\otimes B)\), with Cartan multiplication. Its degree-\(t\)
dimension is \(g(t\alpha,t\beta,t\rho)\).

**Theorem.** If \(\rho\) has at least
\[
                 8m(6n+3+4m)
\]
distinct positive parts and \(m\ge1\), there are partitions \(\alpha,\beta\)
of \(|\rho|\) such that
\(\mathcal K_{\alpha,\beta,\rho}\cong\mathbb C[S_E]\) as graded algebras.
The grading is \(\deg(t,x)=t\). The construction takes time polynomial in
the unary input size. If \(m=0<n\), two positive parts suffice. If
\(m=n=0\), any nonempty partition \(\rho\) works.

Nwabuisi's Theorem 8.5 proves this realization using a staircase chosen
from \(E\). The theorem above allows every prescribed partition
with sufficiently many distinct parts. In particular, \(g(\alpha,\beta,\rho)\) counts the
perfect matchings of \(E\) exactly. [Nwabuisi, §8.3 and Conjecture 9.3](https://hexagonmath.org/pdf/2611.01341v3).

## The grid for a hypergraph

Suppose \(m\ge1\) and there are no isolated vertices. Use the additive
grid of [Nwabuisi, Theorem 8.5](https://hexagonmath.org/pdf/2611.01341v3).
A cell's *color* is the sum of its row and column weights. Start with
independent formal integer parameters. For each vertex use two rows
\(R_v,R_v+\delta\). Add dummy rows \(R_d,R_d-3\delta\). For \(e=(i,j,k)\)
make four columns of weights
\[
      p_e,\qquad q_e+R_k-R_j+2\delta,\qquad q_e,\qquad s_e .
\]
In these columns select the two rows for \(i,j,k,d\), respectively.
Name their eight colors \((A,A'),(B,B'),(C,C'),(D,D')\). Then
\(A'-A=B'-B=C'-C=\delta,\ D'-D=-3\delta,\ B-C=2\delta\).
Add two private \(2\times2\) squares for this edge with colors
\[
           \begin{pmatrix}A&C'\\ A'&B\end{pmatrix},
           \qquad
           \begin{pmatrix}D&B'\\ D'&C\end{pmatrix}.
\]
Use their top entries as column weights and \(0,\delta\) or
\(0,-3\delta\) as row weights. For each private square add its own
independent shift to its rows and subtract the shift from its columns.

Each selected color occurs twice, once in the common block and once
in a private square. All other colors occur once. The block shifts
distinguish all off-diagonal blocks. Within any block a color collision
would equate a nonzero row difference to a column difference. Private
row differences are multiples of \(\delta\). The only common column
difference with its \(p_e,q_e,s_e\) coordinate canceled is
\(\pm(R_k-R_j+2\delta)\), which is neither a private nor a common row
difference. The difference between the two columns of each private square
contains a nonzero \(p_e,q_e,s_e\) coordinate. The eight displayed colors
for each edge are distinct and determine the only matches across diagonal blocks.
These arguments also give distinct row weights and distinct column
weights. Specialize the independent parameters to powers of an
integer base greater than twice the maximum absolute coefficient in
any relevant difference. The leading term keeps each nonzero
difference nonzero.

There are \(R=6n+2+4m\) rows, \(C_0=8m\) columns, and
\(s=RC_0-8m\) distinct colors \(c_1>\cdots>c_s\). Let \(d_j\) be the
multiplicity of \(c_j\). The unpadded residual margins are as follows.

| Rows and columns | Residual margin in degree one |
| --- | --- |
| Common vertex rows \(v,v'\) | \(1,\deg(v)-1\) |
| Common dummy rows \(d,d'\) | \(n,m-n\) |
| Every private row and every column | \(1\) |

The intended color margin is one for each repeated color and zero for
each singleton. Both coordinate-margin sums are \(8m\). The total
weight of the row and column margins equals the sum of the repeated
colors. For the private squares the equality of diagonal sums gives
half of this total. For the common block the contribution is
\(\sum_e(A+B+C+D)\), since the correction from the complementary
rows is \(\delta(\sum_v(\deg(v)-1)-3(m-n))=0\). The four
pairwise differences sum to zero, so this gives the other half.
The identity holds even when the margins are infeasible.

## Align the colors with the prescribed parts

Extend \(\rho\) by zeros. Write \(k_1<\cdots<k_b\) for its drop indices,
where \(\rho_{k_i}>\rho_{k_i+1}\). Assign color \(c_j\) the first position
\[
                       q_j=k_{C_0+1+\sum_{i<j}d_i}.
\]
The bound in the theorem ensures that these indices exist. The
assigned blocks of \(d_j\) parts are disjoint. If \(d_j=2\), the
two parts differ by at least one. Counting drops shows that the last
part of a block exceeds the first part of the next block, and
\(\rho_{C_0}>\rho_{q_1}\). Indeed, the drop just before \(q_{j+1}\)
is at or beyond \(q_j+d_j-1\), and \(k_{C_0}\) is at or beyond \(C_0\).

To obtain the ranks \(q_j\), add a row of weight \(M\) and some columns.
Choose \(M\) large enough that the new row's cells on the original
columns precede the original grid. Place \(q_1-C_0-1\) new-row cells
above \(c_1\), after those on the original columns. Place
\(q_{j+1}-q_j-d_j\) between \(c_j\) and \(c_{j+1}\). Add more below
\(c_s\) if needed for the enlarged grid to have dimension at least
\(\ell(\rho)\). The new column weights are the chosen new-row
cell weights minus \(M\). The new-row cell weights on these columns
come from bounded intervals independent of \(M\). Choose \(M\) at the outset
large enough that the new columns come last and their cells on
the original rows are below \(c_s\).

Scale the original weights and \(M\) by a common integer \(L\)
greater than the number of new columns. Give the new-row cell in
each new column a distinct residue in \(\{1,\ldots,L-1\}\).
Every intended interval lies between distinct integer endpoints
before scaling. For the end intervals use \((c_1,c_1+1)\) and
\((c_s-1,c_s)\). All cells in a new column have its residue and
are distinct because the row weights are distinct. Thus no new
colors repeat. The grid dimensions and weight bit lengths are
polynomial in \(n+m+|\rho|\).

## Read the highest-weight spaces on the face

Let \(A,B\) have coordinate bases indexed by the enlarged grid's
rows and columns, ordered by decreasing weight. The row and column
weights define a cocharacter on \(A\otimes B\) with one sector per
color. The maximal cocharacter face in \(S_{t\rho}(A\otimes B)\) is
the tensor product of the Schur modules of the sectors, with
their labels the corresponding consecutive slices of \(t\rho\).
This identification respects Cartan products. One can normalize the
identifications by taking products of the highest-weight vector in
degree one. [Nwabuisi, Lemma 2.1 and §§5, 8.1](https://hexagonmath.org/pdf/2611.01341v3).

Let \(K_c\) be the last part in the slice of \(\rho\) for color \(c\).
In a singleton this is the fixed exponent. For a repeated color let
\(\Delta_c\) be the difference of its two parts. After removing
\(\det^{tK_c}\), the factor is \(\operatorname{Sym}^{t\Delta_c}(\mathbb C^2)\).
Its monomials are indexed by nonnegative exponents on the two cells
summing to \(t\Delta_c\). Set the baseline in each cell to \(K_c\).
Add \(\Delta_c-1\) to the baseline at the private member of each
repeated color.

Define \(\alpha,\beta\) by adding the baseline row and column sums
to the original residual margins, with zero residual margins on
the new row and columns. The sums of parts equal \(|\rho|\).
Every baseline is between the smallest and largest part in its
sector. The sectors use consecutive slices of \(\rho\) in decreasing
color order, so the baseline is nonincreasing across sectors.
For any two original rows, each of the \(C_0\) original columns
contributes at least one to the difference of baseline sums, since
its two cells are in distinct core sectors. The new columns also
contribute nonnegatively. Thus the difference is at least \(C_0\),
which dominates the change in residual row margins. All those margins
are between zero and \(m\), since \(\deg(v)\le m\) and \(n\le m\).
For the new row and the first original row, every original column
contributes at least one by \(\rho_{C_0}>\rho_{q_1}\). The same
comparison works within the original columns, whose residual
margins are all one. Across the last original column and the new columns
the baseline is nonincreasing, and the residual margin drops from \(1\) to zero.
Thus \(\alpha,\beta\) are partitions.

The \((t\alpha,t\beta)\)-weight space is contained in the maximal
cocharacter face. Indeed, the determinant shifts and singleton factors
contribute their fixed sector weights. The original weighted residual identity
and the new surplus \(\Delta_c-1\) give precisely the maximal weight
from the repeated sectors. Every positive-root operator of
\(GL(A)\) or \(GL(B)\) strictly increases cocharacter weight, so
the target weight space is a joint highest-weight space.

All common columns have residual margin \(t\) after removing
the fixed singleton exponents and determinant shifts. A common exponent
is at most \(t\), so its private partner is at least \(t(\Delta_c-1)\). Subtract
that surplus at every private cell. The resulting nonnegative
exponents satisfy the original residual margins multiplied by \(t\)
and sum to \(t\) in each repeated color. Adding the surpluses reverses
this step.

In each private square the diagonal entries agree, and the
off-diagonal entries are their complement to \(t\). The repeated
colors force the common exponents of \(A,B\) to agree and the
common exponents of \(C,D\) to agree. The column of \(B,B'\)
forces the two values to agree at \(x_e\). The primary vertex
rows give \(\sum_{e\ni v}x_e=t\). The remaining common margins
follow from these equations and \(\sum_e x_e=nt\).
Conversely each \((t,x)\in S_E\) determines all entries by these
formulas. This bijection is additive and preserves degree.
Cartan multiplication in the sectors adds the exponents,
which proves the graded algebra isomorphism.

If there is an isolated vertex, \(S_E\) has only its degree-zero
element. The choice \(\alpha=\beta=(|\rho|)\) gives
\(\mathcal K=\mathbb C\) for every \(\rho\) with at least two
positive parts. If \(n=m=0\), take \(\alpha=(|\rho|)\) and
\(\beta=\rho\). The stretching algebra is a graded domain
with dimension one in every degree, so it is a polynomial
ring on a degree-one generator.

## Consequences

Every polynomial ring on finitely many positively graded generators occurs
with its original grading and any prescribed argument with
sufficiently many distinct parts. This verifies the first assertion of
Conjecture 9.3 for those rings. In the proof of Theorem 8.7, the
binary chains and occurrence copies construct \(E\) with \(O(L_0)\)
vertices and edges, where \(L_0\) is the total binary weight length.
The same construction identifies its degree-\(t\) covers with the
monomials of weighted degree \(t\), additively in the exponents.
The bound above therefore requires \(O(L_0^2)\) distinct parts.
[Nwabuisi, Theorem 8.7 and Conjecture 9.3](https://hexagonmath.org/pdf/2611.01341v3).

Every normal projective toric variety also occurs as
\(\operatorname{Proj}\mathcal K_{\alpha,\beta,\rho}\) for every
prescribed \(\rho\) with sufficiently many distinct parts.
Here one uses the Veronese step in the reduction from the toric
variety to the matching semigroup. The cases of general graded
reductive invariant algebras and arbitrary Kronecker stretching
algebras remain open. [Nwabuisi, Corollary 8.6 and Conjecture 9.3](https://hexagonmath.org/pdf/2611.01341v3).

## Exact replay

Run `python3 -E -B -O experiments/prescribed-kronecker-matching-algebras/verify.py`.
The script builds the padded grid and compares integer points on
the Schur face with direct enumeration of the matching semigroup
in small degrees. The proof supplies the general algebraic
identification.
