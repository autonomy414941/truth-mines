# Exact extensions of logical parity tests require large data space

Can one reduce the locality of every logical parity check by keeping a common encoded data register and giving each accepted state its own auxiliary proof? Even if one asks for **any positive rejection** on wrong product states, this fails at fixed data locality and polynomial data length.

## The test family

Fix an isometry $V$ from $n$ logical qubits to $m$ data qubits. For a binary mask $s$, let $E_s,O_s$ be the encoded spans of the computational basis strings with $s\cdot x$ even and odd, respectively. Each mask can have an entirely different positive semidefinite Hamiltonian $H_s$, auxiliary Hilbert space and check design. A term may touch at most $K$ data qubits, and arbitrarily many auxiliary qubits. Neither the number of terms nor the norm of a term is bounded. Only the sum needs to be positive semidefinite. A scalar ground energy can be subtracted first.

Require the following conditions for every nonzero mask.

1. For **every unit vector** $y\in E_s$, some auxiliary unit vector $\alpha$, chosen after seeing $s,y$, satisfies $H_s(y\otimes\alpha)=0$.
2. For **every unit vector** $x\in O_s$ and every auxiliary unit vector $\beta$, the energy of $x\otimes\beta$ is strictly positive.

These conditions include extensions that can use a different proof for each superposition. Any extension with the prescribed pure data marginal is a product with that data. A mixed auxiliary state of zero energy can be replaced by a pure state in its support by positivity. Add the harmless mask $0$ with $H_0=0$.

**Theorem.** Put $D=\sum_{i=0}^{\min(K,m)}3^i\binom mi$. Then
\[
                  2^n\le 4D^4 .
\]
If a single auxiliary state works on the entire even sector for each mask, then $2^n\le 2D^2$. In particular, $D\le (1+3m)^K$ by padding a sorted list of nonidentity Pauli letters. For fixed $K>0$, the first bound requires $m\ge(2^{(n-2)/(4K)}-1)/3$. Even with unlimited workspace, polynomial data length requires $K=\Omega(n/\log n)$. Only the logical $Z$ basis is used.

For $n=128,m=256,K=3$, the exact dimension is $74\,909\,569$. Even $4(769^3)^4<2^{128}$. Thus for **each** choice of the common encoding and perfectly complete tests there are a mask, a wrong data vector and an auxiliary witness with **zero** energy. This rules out exact qLTC extensions with the required pure data marginal and kernel contained in the right sector times workspace. It also obstructs a locality restoration step preserving all satisfying vectors in that sense.

A small explicit example uses the identity on four qubits, mask $1111$ and terms touching at most three data qubits. Take the two uniform pure superpositions over even and odd words. Their reductions agree on every proper subset because an omitted bit flip exchanges them. The same auxiliary witness gives both states the same energy. The dimension bound above handles general isometries, where these particular reduced states need not agree.

## Proof

**Compress the workspace.** Fixing $\alpha$ yields the data operator
$A=(I\otimes\langle\alpha|)H_s(I\otimes|\alpha\rangle)$.
The data Pauli expansion has weight at most $K$ and real coefficients since $A$ is Hermitian. Regard the data space as real with the real part of the inner product. All compressed operators therefore have the form $T(a)$ for a linear family $T$ on a real parameter space of dimension $D$. For each mask let $C_s$ be the set of achievable parameters. It need not be convex. It suffices to use the real spans of the encoded basis vectors. Zero input has a witness by choosing any legal parameter. Scaling a nonzero input does not change annihilation.

**Choose a single operator of small rank on the even sector.** Choose $y_s\in E_s$ maximizing the rank $r$ of the evaluation $a\mapsto T(a)y_s$. Pick an achievable $a_s$ annihilating $y_s$ and write $A_s=T(a_s)$. For every $z\in E_s$, $A_s z$ lies in the image of this evaluation. Otherwise choose $B_1,\ldots,B_r$ from the family whose values at $y_s$ form a basis of that image. For sufficiently small nonzero real $t$, the vectors $B_i(y_s+tz)$ together with $A_s z$ remain independent. The last is $t^{-1}A_s(y_s+tz)$, contradicting maximality. Thus $\operatorname{rank}(A_s|_{E_s})\le D$. This argument does not impose any regularity on witness choice.

**Extract simultaneous zeros.** Let $L=2^\ell$ be the least power of two strictly greater than $D^2$, so $L\le2D^2$. If $n\le\ell$ the theorem follows. Otherwise write $n=p+1+\ell$. Use only masks $(s,1,0^\ell)$ and group strings $(t,h_t,z)$ by their $p$-bit prefix $t$, taking all $\ell$-bit suffixes $z$ and $h_t=1+t\cdot t\bmod 2$. Their parity sign is $-P_{st}$, where
\[
   \chi(s,t)=(-1)^{s\cdot t},\qquad P_{st}=\chi(s,t)\chi(t,t).
\]
Thus $P$ has positive diagonal. Each block spans a space $U_t$ of dimension $L$. For fixed $t$, take the chosen operators for masks with $P_{st}=-1$. On $U_t$ they have rank at most $D$. Choose at most $D$ of their parameters spanning all such parameters. The combined map on $U_t$ has rank at most $D^2$, so there is a nonzero $z_t$ killed by every one of these operators.

The real matrix $M_{st}=\langle z_t,A_{(s,1,0^\ell)}z_t\rangle$ is nonnegative, has positive diagonal, and vanishes wherever $P=-1$. It has rank at most $D$ by linearity in the parameter. With an operator annihilating the whole even sector one can take $\ell=0$ throughout and use any nonzero vector in each block. The case $n=0$ is immediate.

**Balance the matrix.** For every $a>1$ there are positive row and column scalings giving $B$ with row sums one and column sums at most $a$. Here is an elementary proof that also permits extra zeros. For positive column weights $c_j$ set $w_i=\sum_j M_{ij}c_j$ and $B_{ij}=M_{ij}c_j/w_i$. The ratio $R(c)=\prod_i(w_i/c_i)$ is bounded below by $\prod_i M_{ii}>0$. Set $h=(a-1)/(2a)$ and $q=(1-h)(1+ha)>1$. Choose $c$ with $R(c)<q\inf R$. If a column $j$ has sum greater than $a$, decrease only $c_j$ by a factor $1-h$. Then
\[
 \frac{R(c')}{R(c)}
 =\frac{\prod_i(1-h B_{ij})}{1-h}
 \le \frac{1}{(1-h)(1+h\sum_i B_{ij})}<\frac1q ,
\]
a contradiction. The product bound follows by induction from $(1-x)(1+x+y)\le 1+y$ for $0\le x\le1$, $y\ge0$.

**Count dimensions.** Write $N=2^p$ and let $e_i$ be an orthonormal basis of a space containing all rows of $B$ of dimension $d\le D$. Since the row sums are one, Cauchy–Schwarz on each row and the column bound yield $\|B e_i\|^2\le a$. Walsh orthogonality gives $\|P e_i\|^2=N$. Expanding the rows,
\[
 N=\sum_{s,t} B_{st}P_{st}
   =\sum_i \langle B e_i,P e_i\rangle
   \le d\sqrt{aN}.
\]
Letting $a$ decrease to one gives $2^p\le D^2$. Now $2^n=2L\,2^p\le4D^4$. In the simultaneous case $L=1$, giving $2D^2$.

## A construction showing the scale

For $3\le K\le n$, split the $n$ input bits into $K$ nearly equal blocks. Store every nonempty parity of each block as a physical computational basis bit. Extend this injective map on basis strings linearly, so arbitrary superpositions are encoded coherently. The data length is at most $K(2^{\lceil n/K\rceil}-1)$. In each block enforce linearity by diagonal checks $y_a+y_b=y_{a+b}$ for distinct nonzero masks, with addition modulo two. They force precisely the tables of linear functions, since the values on the singleton masks determine all other entries by induction. Each target parity requires one additional diagonal check of at most one stored coordinate per block. Giving all checks positive weights produces exactly the desired kernel and a positive finite gap. This shows the exponential dependence on $n/K$ is necessary in order of magnitude at fixed $K$. The constants in the exponent remain open.

## What was verified

[Closed statements](../../TruthMines/Results/ParityExtensionBarrier/Statement.lean) and [the final proofs](../../TruthMines/Results/ParityExtensionBarrier/ExtensionProof.lean) cover the general real operator-family result, the common-operator variant, the explicit existence of a wrong zero for any legal parameter sets, the finite parameter comparison, the scaling lemma and the signed support bound. The Pauli compression and the table construction are mathematical deductions on this page. [Exact checks](extension_checks.py) enumerate small examples, the guard signs, column orthogonality, rational ranks, proper marginals and complete sets of ground strings. See also [prior work](prior.md) and [the two-basis gap bound](../JointParityBarrier/logical.md).

This does not address encodings that change with the mask, protocols that allow disturbance of the data marginal, positive completeness error, or a reduction needing just one YES state. It gives no decision procedure for general local Hamiltonians.
