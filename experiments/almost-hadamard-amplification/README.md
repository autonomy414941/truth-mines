# Flat unitary matrices detected by order-four Hadamard factors

Write $E_p(U)=\sum_{ij}|U_{ij}|^p$ for the entrywise energy on the
complex unitary group. A unitary of order $n$ is *flat* if every entry has
modulus $1/\sqrt n$. All local extrema below use the full unitary group
with its usual topology.

**Theorem.** Index rows and columns by pairs of bits and set

$$
 H(z)_{ab,cd}=\tfrac12(-1)^{ac+bd}z^{bc},\qquad |z|=1 .
$$

Then $U$ is flat if and only if $U\otimes H(z)$ is a local maximum
of $E_1$ for every $z$. For each nonflat $U$ with nonzero entries
there is a particular $z$ and a Hermitian product direction along which
the second derivative is strictly positive. If $U$ has a zero entry,
there is a one-sided first-order increase for every $z$.

More generally, fix any $0<p<\infty$, $p\ne2$. The same equivalence
holds for local maxima of $E_p$ when $p<2$, and local minima when
$p>2$. The choice of factor may depend on both $U$ and $p$.

## The four-dimensional phase choice

Use $\circ$ for entrywise multiplication. Put
$R_{ab,cd}=(-1)^{a+d}\mathbf1_{b=c}$ and $M=H^*(H\circ R)$.
Summing the inner product of two columns over $a$ forces their
$c$-indices to agree. The remaining sum over $b$ forces the
$d$-indices to agree. This proves unitarity. In the product defining
$M$, the extra sign reverses the first test and the mask fixes $b$.
Its only nonzero blocks are

$$
 M_{0d,1e}=(-1)^d z/2,\qquad M_{1e,0d}=(-1)^d/2 .
$$

Consequently $M=zM^*$ and $\|M\|_{\rm HS}^2=2$.
For any prescribed angle $\theta$, choose $z=e^{-2i\theta}$.
Then $D=e^{i\theta}M$ is Hermitian and

$$
 HD=e^{i\theta}(H\circ R).
$$

Thus the entries of $(HD)\circ\overline{\operatorname{ph}H}$ have
one phase modulo $\pi$, which can be selected freely. Here
$\operatorname{ph}w=w/|w|$ for $w\ne0$.

## A basis of Hermitian tangents with a phase for each basis vector

Write $r_{ij}=|U_{ij}|$, $S=\operatorname{ph} U$, choosing arbitrary
unit phases at any zeros. Choose a real Hilbert--Schmidt orthonormal
basis of Hermitian matrices. It is also a complex orthonormal basis of
all matrices, by the decomposition into Hermitian and skew-Hermitian
parts. In coordinates in this basis, the map
$C\mapsto (UC)\circ\bar S$, with entries vectorized, has a unitary
matrix $V$. The symmetric matrix $K=V^T V$ is unitary.
Its real and imaginary parts are commuting real symmetric matrices,
as follows by multiplying $K^*K=I$. Take a common real orthonormal
eigenbasis $v_j$, with $Kv_j=e^{2i\phi_j}v_j$. For $y=Vv_j$,
$\sum y_l^2=e^{2i\phi_j}$ and $\sum|y_l|^2=1$.
Equality in the triangle inequality gives $y=e^{i\phi_j}x$ with
$x$ real. Denote the corresponding Hermitian matrices by $C_j$.

Two completeness identities will be used:

$$
 \sum_j |(UC_j)_{ab}|^2=1,\qquad \sum_j C_j^2=nI .
$$

The first is Parseval for a row of $V$. The second sum is invariant
under real orthogonal changes of basis. In the basis of diagonal units
and the two normalized Hermitian combinations of each off-diagonal
pair, the diagonal units contribute $I$ and the pairs contribute
$(n-1)I$.

### The least size for selecting an arbitrary angle

Order four is minimal for the phase-selection identity above. For a
fixed flat factor, use its dephased unitary map $V$ as in the basis
argument. A nonzero real coordinate vector $v$ gives
$Vv\in e^{i\theta}\mathbb R^{m^2}$ precisely when
$V^TVv=e^{2i\theta}v$, by multiplying
$Vv=e^{2i\theta}\overline{Vv}$ by $V^T$. There are only finitely
many angles modulo $\pi$ for any one matrix. Permuting or rephasing
the rows and columns of $H$ preserves its angle set: for a change
$H'=LHP$ by monomial unitaries use $D'=P^*DP$; dephasing removes
the phases and merely permutes the output entries.

Each flat unitary of order at most three is equivalent to its cyclic
Fourier matrix. Dephase the first row and column to be positive. In
order two the second row is forced. In order three the two remaining
rows have phases $(1,\omega,\bar\omega)$ and its reversal in the last
two positions, since the sum of three unit complex numbers is zero
only for an equilateral triple. Thus even allowing all factors of
orders one through three realizes only finitely many angles. This
minimality applies to the ability to select an arbitrary phase. The
least auxiliary order that detects every nonflat seed is a separate
question.

## Curvature and the strict gap

First suppose all entries are nonzero. For $W\in U(N)$, Hermitian
$B$, and the curve $W\exp(itB)$, differentiation of a single
modulus and summation give

$$
 E_1''(0)=\sum_{ab}\frac{\big(\Re[(WB)_{ab}\overline{\operatorname{ph}W_{ab}}]\big)^2}{|W_{ab}|}
 -\Re\operatorname{tr}((\operatorname{ph}W)^*W B^2).
$$

Indeed the entry velocity and acceleration are $iWB$ and $-WB^2$.
For a flat auxiliary unitary $H$ of order $m$ suppose
$(HD)\circ\overline{\operatorname{ph}H}\in e^{i\theta}\mathbb R^{m\times m}$
with $D=D^*\ne0$. For $W=U\otimes H$, $B=C\otimes D$, divide
the curvature by $\sqrt m\|D\|_{\rm HS}^2$ to obtain

$$
 Q_\theta(C)=\sum_{ab}\frac{(\Re[e^{i\theta}(UC)_{ab}\bar S_{ab}])^2}{r_{ab}}
 -\Re\operatorname{tr}(S^*U C^2).
$$

The square sum in the auxiliary factor is $\|HD\|_{\rm HS}^2$, and
$(\operatorname{ph}H)^*H=\sqrt m I$.
For each basis element use its own factor at angle $-\phi_j$. The
completeness identities give the following sum of normalized curvatures:

$$
 \sum_j Q_{-\phi_j}(C_j)=\sum_{ab}\frac1{r_{ab}}-n\sum_{ab}r_{ab}
 =\sum_{ab}\frac{(\sqrt n r_{ab}-1)^2(\sqrt n r_{ab}+1)}{r_{ab}} .
$$

The last equality uses $\sum r_{ab}^2=n$. For nonflat $U$ at least
one term on the right is positive, hence some product has positive
curvature. A twice differentiable function at a local maximum cannot
have such a direction. Conversely, a flat matrix attains the global
maximum by Cauchy--Schwarz, and a tensor product of flat matrices is flat.

### Zero entries

Take any unitary $W$ with $W_{ij}=0$. There is a $k\ne j$ with
$W_{ik}\ne0$. Right multiply by a real rotation of the two columns
$j,k$, obtaining $W(t)$ with $W(0)=W$ and
$|W(t)_{ij}|=|W_{ik}|\,|\sin t|$. Each originally nonzero entry
contributes a smooth function near zero. Its average at $t,-t$
equals its initial value plus $O(t^2)$. Every originally zero entry
contributes a nonnegative summand. Thus for $0<p<2$

$$
 \tfrac12\{E_p(W(t))+E_p(W(-t))\}-E_p(W)
 \ \ge\ |W_{ik}|^p|\sin t|^p-O(t^2)>0
$$

for all sufficiently small $t\ne0$. For $p=1$ the two one-sided
slopes in the two directions exist, and their sum is at least
$2|W_{ik}|$, so a single direction gives strict first-order growth.
Apply this directly to $W=U\otimes H$.

### Other powers

At nonzero entries the second derivative of $E_p(W\exp(itB))/p$ is

$$
 \sum_{ab}|W_{ab}|^{p-2}
 \Big(|(WB)_{ab}|^2+(p-2)\big(\Im[(WB)_{ab}\overline{\operatorname{ph}W_{ab}}]\big)^2\Big)
 -\Re\operatorname{tr}\big((|W|^{p-2}\circ W)^*WB^2\big).
$$

For $p>2$ the function $|w|^p$ is twice differentiable at zero with
zero first and second derivatives. Use zero weight there. Take
$\theta=-\phi_j$ as before, so the imaginary correction vanishes.
After division by $m^{1-p/2}\|D\|_{\rm HS}^2$, and summing over the
basis, the result is $\sum r^{p-2}-n\sum r^p$. To see its sign,
let $X=r^2$ for a uniformly sampled entry. This sum equals
$-n^3\operatorname{Cov}(X,X^{(p-2)/2})$.
With an independent copy $X'$, twice the covariance is the mean of
$(X-X')(X^{(p-2)/2}-{X'}^{(p-2)/2})$. Strict monotonicity gives the
desired sign for any nonconstant $X$. The case of zeros for $p<2$
was treated above. For flat products the global extremum follows from
Jensen's inequality for $x^{p/2}$.

## Cyclic Fourier factors

Let $F_m=(\omega^{ab}/\sqrt m)$, $\omega=e^{2\pi i/m}$. For
$m\ge3$, put $Z_{b+1,b}=\omega^{kb}$ cyclically, other entries zero,
and $D=Z+Z^*$. Its two shifted diagonals are disjoint. The ratio

$$
 (F_mD)_{ab}/(F_m)_{ab}=\omega^{a+kb}+\omega^{-a-kb+k}
 \in e^{\pi i k/m}\mathbb R
$$

realizes the angle grid $\pi k/m$ modulo $\pi$. For each $j$ choose
the nearest grid angle to $-\phi_j$, within $\pi/(2m)$. The sum of
the normalized $E_1$ curvatures is bounded below by

$$
 \cos^2(\pi/(2m))\sum 1/r-n\sum r.
$$

For every nonflat unitary without zeros this is positive for **every**
sufficiently large $m$, by the strict gap. Zeros already give an
increase for every $m$. The argument concerns a fixed seed $U$
throughout. For the certified order-16 example in the next section,
$E_1<63.999414$ gives the sufficient bound $m\ge 368$:
Cauchy--Schwarz gives $\sum 1/r\ge n^4/E_1$, and
$64(1-(22/7)^2/(8\cdot368^2))>63.999414$.

## The order-16 example with factors of orders two, three and four

We use the order-16 circulant local maximum from Section 10 of
*A thermodynamic promenade through design theory*. The published
certificate fixes $t_0=0$ exactly. Its interval Newton test isolates
a unique gauged stationary chain in the box of radius $10^{-11}$ about
the other 15 listed angles. At this root it proves
$\bar s_j\gamma_j>0$ for every $j$, so $s_j=\operatorname{ph}\gamma_j$.
The source certifies a negative Hessian bound on the orthogonal
complement of the row and column gauge orbit in the **full** group
$U(16)$. We use this last fact for the two-dimensional factor.
The positive directions for the other two factors use only the
certified fixed point. We replayed the original order-16 certificate.
The auxiliary-factor statements below have short independent
interval checks. See [the source and data](https://github.com/teobanica/024/tree/f09aa47600cc194b95fb5bb40b7c4dcc3f080f0c).

Put $N=16$, $s_j=e^{i t_j}$, $w=e^{2\pi i/N}$,
$a_k=\sum_j s_j w^{jk}$, $v_k=a_k/|a_k|$,
$\gamma_j=N^{-1}\sum_k v_k w^{-jk}$. With indices modulo $N$, the
matrix is $U_{i,i+j}=\gamma_j$ with phase $s_j$. In the normalized
basis $f_k(i)=w^{ki}/\sqrt N$, the eigenvalues of $U$ and $S^*U$
are $v_k$ and $|a_k|$. Choose a Hermitian circulant $C$ with
Fourier eigenvalues

$$
 (13,-42,26,-16,-6,0,50,-21,1,-11,-29,30,-16,12,-26,35).
$$

Write $g_j=N^{-1}\bar s_j\sum_k c_k v_k w^{-jk}$. Then

$$
 Q_\theta(C)=N\sum_j (\Re[e^{i\theta}g_j])^2/|\gamma_j|
             -\sum_k c_k^2|a_k|.
$$

For $\theta=2\pi/3$, directed interval arithmetic on the published
seed box gives $12<Q_\theta(C)<13$. Both $F_3$ (choose $k=2$)
and $H(e^{2\pi i/3})$ realize this angle. Thus these specific products
of orders 48 and 64 lose local maximality. The same seed tangent has
negative curvature at angles $0$ and $\pi/2$.

More generally, for **every real flat orthogonal factor** $H$ of any
order $m$, the full Hessian at $U\otimes H$ is negative semidefinite.
To see this, choose a Hilbert--Schmidt orthonormal Hermitian basis
$D_l$ consisting of $m(m+1)/2$ real symmetric matrices and
$m(m-1)/2$ purely imaginary skew-symmetric matrices. The dephased
images $(HD_l)\circ\overline{\operatorname{ph}H}$ are real in the first
group and purely imaginary in the second. After division by $1$ or
$i$ respectively their real entry arrays are mutually orthonormal,
since the dephasing map is unitary. An arbitrary Hermitian product-space
generator expands uniquely as $\sum_l C_l\otimes D_l$ with $C_l$
Hermitian. For fixed seed indices, summing the squared real part of
the dephased velocity over the auxiliary entries kills every cross
term by this real orthogonality. In the acceleration term,
$\operatorname{tr}(D_lD_k)=\delta_{lk}$ kills the cross terms.
Hence the full second derivative is $\sqrt m$ times the sum of
$Q_0(C_l)$ for the first group and $Q_{\pi/2}(C_l)$ for the second.
This decomposition holds for any seed without zeros. For our seed,
stationarity follows from
$(\operatorname{ph}(U\otimes H))^*(U\otimes H)
=\sqrt m (S^*U)\otimes I$, which is Hermitian.

To bound the form at $\pi/2$, decompose Fourier-coordinate Hermitian matrices by
the unordered frequency difference $\{h,-h\}$, $0\le h\le8$.
The diagonal block uses $f_k f_k^*$. For $h>0$ use
$c f_k f_l^*+\bar c f_l f_k^*$, $l=k+h$, $c\in\{1,i\}$;
for $h=8$ take just $0\le k<8$. At physical entry $(i,i+j)$,
multiplication by $U$ gives

$$
 N^{-1}\big(v_k c w^{(k-l)i-lj}
       +v_l\bar c w^{(l-k)i-kj}\big).
$$

For fixed $j$, the imaginary part after dephasing by $\bar s_j$ has
row frequencies only $\pm h$. The real inner products vanish between
different blocks on summing over $i$, as does the polarized penalty
$\Re\operatorname{tr}(S^*U C^2)$. In the basis above the penalty is
diagonal with coefficient $|a_k|+|a_l|$ for each pair, or $|a_k|$
on a diagonal unit. The verifier forms the penalty minus the weighted
Gram matrix in each block, subtracts $3/2000$ times the squared
Hilbert--Schmidt norm, and certifies every Schur pivot strictly
positive over the seed box. The dimensions
$16,32,32,32,32,32,32,32,16$ sum to 256. This establishes
the bound $Q_{\pi/2}(C)<-(3/2000)\|C\|_{\rm HS}^2$ for every nonzero $C$. The published
seed has 31 gauge zero modes and 225 negative directions in $Q_0$.
It follows that the Hessian at $U\otimes H$ has precisely

$$
 31m(m+1)/2\quad\text{zero and}\quad
 225m(m+1)/2+256m(m-1)/2\quad\text{negative directions}.
$$

In particular the order-32 product with $F_2$ has 931 negative and
93 zero directions, with 30 zeros beyond the 63 row and column phase
directions. This also applies to Walsh factors in every order $2^k$;
the cyclic Fourier factors of all sufficiently large orders were shown
above to admit a positive direction. Local maximality for the order-32
product remains open here because the Hessian has extra zero directions.

## Prior work and scope

Banica and Nechita introduced the complex local-maximum problem.
Banica and Fable later certified nine nonflat local maxima in orders
16, 17 and 18. In particular, imposing local maximality on the seed
alone permits nonflat matrices. In their Section 2, a real twisted
Fano-plane example on the orthogonal group also loses local maximality
after tensoring with the binary Hadamard. Our theorem gives a bounded auxiliary
test in every seed order. The general existence of nonflat seed maxima
in infinitely many orders is outside its conclusion.
[Banica and Nechita](https://arxiv.org/abs/1702.02220) and
[Banica and Fable, Sections 2 and 10](https://hexagonmath.org/2611.01247)
([archived version](https://doi.org/10.5281/zenodo.24613335)).

Joshua Mark's Theorem 1.1 characterizes flat unitaries by local
extremality of all self-tensor powers for $p>0,\ p\ne2$. For example,
at $p=1$ with nonzero entries, put
$\rho=(\sum 1/r)/(n\sum r)$. For nonflat $U$ his trace test gives
instability of $U^{\otimes k}$ whenever $k>\log 2/\log\rho$.
Mark's Lemma 1.2 also gives the zero-entry rotation and the strict
moment comparison. Here each test uses one copy of the seed in
dimension $4n$ and selects a flat factor from a fixed family.
[Mark, Theorem 1.1 and Lemma 1.2](https://aixiv.online/html/2611.03102v1).

Karabegov computes the Fourier Berezin eigenvalues
$e^{2\pi i rs/m}$ on the characters indexed by $(r,s)$.
The angle grid used above has these eigenphases with $r=1$, halved
modulo $\pi$; our signed shift gives the required Hermitian direction
directly. [Karabegov, Section 4, Example 1](https://arxiv.org/html/0806.2357v1).

The automated search is preserved verbatim in [prior-work.md](prior-work.md).
All eight venues completed on the repeat run. We also checked arXiv-indexed
DataCite records, Hexagon, aiXiv and the public open-math-agents issue index.

## Reproduce

Run the symbolic check from this directory with the Python standard library:

```sh
python3 -IBO verify_gate.py
python3 -IBO controls.py
```

The order-16 computation uses python-flint 0.9.0 (Arb, 160-bit precision):

```sh
python3 -IBO banica.py
```

The independent check in physical coordinates uses NumPy to propose a
preconditioner and certifies its congruence by Arb. It does not use the
Fourier-difference blocks. Run it with the same python-flint installation:

```sh
OPENBLAS_NUM_THREADS=1 python3 -IBO independent/seed.py
```

The seed certificate is the external input to the example. In the
pinned source directory containing `certify.py` and `certify.json`,
run `python3 -B certify.py 16` with assertions enabled. The
classification theorem and symbolic controls use no data from the
seed certificate.

## Independent checks

A read-only Claude Opus 5.5 manuscript referee rederived the phase
selector, the strict gap, the zero-entry argument, the general powers
and the Pauli decomposition. We added direct verification of the seed
energy used for the Fourier cutoff, specified the upstream fixed-point
and Hessian hypotheses, and gave precise comparisons with Mark and
Karabegov. A fresh read-only review accepted these changes and checked
both the phase-selection minimality and the strict quadrature margin.
A separate read-only referee then accepted the orthogonal decomposition
and inertia formulas for every real flat factor.

In a separate session, a Claude Opus 5.5 verifier received the seed
parameters and target inequalities without the manuscript or the
implementation. Its [independent program](independent/seed.py) formed
the full symmetric matrix of the 256-dimensional form in physical
coordinates. Comparing direct quadratic forms against the Gram matrix,
it enclosed the selected curvature in $(12,13)$ and obtained
$-Q_{\pi/2}(C)>0.00157617\|C\|_{\rm HS}^2$ for every nonzero $C$.
The rigorous matrix test uses a positive definite congruence of the
midpoint followed by an outward-rounded perturbation bound.

The rational controls check dephased basis orthogonality at Walsh orders
2, 4 and 8. They give curvature $14/15$ with the selected phase
and $-56/5$ with a perpendicular phase. They also test flat and
zero-entry seeds and the sufficient Fourier cutoff.
