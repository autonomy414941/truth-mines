# How a failed determinant lift propagates up the cyclotomic tower

This argument gives an alternative to the higher-layer estimates in [Theorems 6](unramified.md) and [7](symmetric-powers.md). It does not require the family to be given by rational functions.

## Theorem 8

Use [Theorem 1](determinants.md) with any odd prime $p$ and any rank parameter $r\ge1$. Write $E$ for the extraspecial group there, $G_j=E\times C_{p^j}$, $O=\mathbb Z_p[\zeta_p]$, $\pi=\zeta_p-1$, $O_k=\mathbb Z_p[\xi_k]$ for $\xi_k$ primitive of order $p^k$, including $\xi_0=1$. Put $B_j=O[C_{p^j}]$ and $S_k=O\otimes_{\mathbb Z_p}O_k$.

Consider determinant tuples on all $G_j$, compatible under projection, equal to 1 on linears, and satisfying the noncommutative integral group-ring test at **every** cyclotomic character. Then either a single normalized integral unit over $\mathbb Z_p[[T]][E]$ realizes the entire family, or there is a first failing layer $N\ge1$. In the second case:

* The class at layer $j$ has exact order $p^{\max(0,j-N+1)}$.
* At layer $N$ all proper sections pass automatically. At every later layer some proper subgroup detects the class.
* Uniformly bounded orders, or even orders $o(p^j)$ on an unbounded subsequence, suffice for one integral lift.

Here is a precise obstruction group. Let $\mathcal L$ be the additive group of functions $D:\mathbb Z_p\to O$ satisfying
$$
 D(x)-D(y)\in p^{s+1}O\qquad\text{if }x-y\in p^s\mathbb Z_p,\quad s\ge0.
$$
The family modulo simultaneous determinants is identified with $\mathcal L$. The single-layer quotient at $j$ is its reduction **pointwise** modulo $p^jO$. This is generally different from quotienting by $p^j\mathcal L$. Its additive invariant factors are
$$
 O/p^jO\ \oplus\ \bigoplus_{k=1}^{j-1}
     (O/p^{j-k}O)^{\varphi(p^k)} . \tag{7}
$$
At $j=0$ the quotient is zero. The underlying finite additive invariant factors are classical. See [Mahatab–Sampath, Theorem 2.6](https://arxiv.org/abs/1401.7696) on the cyclotomic Chinese remainder map.

## Proof

Write $s_k$ temporarily for the nonlinear **specialized** coordinate at $\xi_k$, retaining the central $\zeta_p$ as a separate variable. By the determinant criterion over the coefficient ring $O_k$,
$$
 s_k\in1+p^r\pi S_k,\qquad
 y_k=\log(s_k)/(p^r\pi)\in S_k.
$$
These are logarithms of units sufficiently close to 1 in finite free rings, with convergent inverse exponentials. The $y_k$ are arbitrary independently, since rationally the cyclic algebra decomposes as the product of the cyclotomic fields. At layer $j$, the class vanishes exactly when $(y_0,\ldots,y_j)$ comes from $B_j$ by evaluation. Indeed logarithm and exponential commute with the embedding into the product and identify $1+p^r\pi B_j$ with $p^r\pi B_j$. All relative orders can thus be computed additively.

For $x\in\mathbb Z_p$ define
$$
 D_j(x)=\sum_{k=0}^j (1\otimes\operatorname{Tr}_{\mathbb Q_p(\xi_k)/\mathbb Q_p})
                 \big((1\otimes\xi_k^{-x})y_k\big).
$$
For $k\ge1$ the trace of $\xi_k^a$ equals
$$
 p^k\,{\bf1}_{p^k\mid a}-p^{k-1}\,{\bf1}_{p^{k-1}\mid a}
$$
by summing over primitive roots. Hence $D_j$ converges uniformly to $D$ with $D-D_j\in p^jO$ pointwise. The trace formula also gives the stated continuity condition. When $x\equiv y\bmod p^s$, terms through $s$ agree, the change in term $s+1$ is divisible by $p^{s+1}$, and all further terms are individually so divisible.

In the cyclic basis the inverse finite Fourier transform has coefficient $D_j(i)/p^j$ at $t^i$. Integrality at layer $j$ is therefore exactly
$$
 D(x)\in p^jO\quad\text{for every }x\in\mathbb Z_p. \tag{8}
$$
If $D=0$ the unique integral preimages are compatible by rational injectivity. Their limit belongs to $O[[T]]$. Exponentiation after multiplying by $p^r\pi$, followed by the explicit lifting construction of Theorem 1, gives a single group-ring unit over the tower. Conversely such a lift gives $D=0$. If $D\ne0$ take the largest $e\ge0$ with all values in $p^eO$. The same criterion for $p^aD$ gives first failure $N=e+1$ and the exact orders claimed above.

To see surjectivity, the trace image contains the constants and each function
$$
 p^k\,{\bf1}_{x\equiv a\bmod p^k}.
$$
Use $y_i=1\otimes\xi_i^a$ through level $k$, zero afterwards, and telescope. Any $D\in\mathcal L$ can be uniformly approximated by its values on the integer representatives modulo $p^k$ extended constantly on their residue classes. Successive differences are divisible by $p^k$ at step $k$ and so belong to the image just described. The image is closed by compactness of $\prod S_k$ and the uniform tail bound for the trace series. Finally one can specify $D(0)$ and, for each nonzero new digit at step $k$, the increment from its parent representative independently in $p^kO$. There are $\varphi(p^k)$ such increments. Modulo $p^jO$ this gives (7).

For the proper-section assertion at the first failure let $y$ be the rational cyclic preimage at $N$. Then $b=py\in B_N$ and $b(1)\in p O$. For $r>1$ the nonlinear coordinate $\exp(p^{r-1}\pi b)$ belongs to $1+p^{r-1}\pi B_N$. For $r=1$ the series still converges into $1+\pi B_N$. Indeed $b$ is in the maximal ideal by its augmentation and hence topologically nilpotent. Each $\pi^n/n!$ for $n\ge1$ lies in $\pi O$ by Legendre's formula. In the component rings the exponential agrees with the specified tuple. Theorem 1 now gives all proper section tests at layer $N$. At a later layer the order exceeds $p$, whereas the proper-subgroup kernel after normalization has exponent $p$. This proves the last assertion on detection.

For a partial family through level $j$ the same argument applies by extending the specialized coordinates arbitrarily above it. Thus order-$p$ classes together with zero form exactly the proper-section kernel inside the single-layer root-test kernel. In particular (7) independently gives its $\mathbb F_p$ dimension $(p-1)p^{j-1}$ for $j\ge1$.

## Finite checks

The [trace and growth checks](checks/propagation.py) diagonalize the inverse Fourier numerator over $\mathbb Z/p^j$ for $p=3,5,7$, using one power basis for each conductor. They check the predicted invariant factors before extension of scalars to $O$. Independently they multiply the rational Euler quotients for $(p,\alpha,\beta)=(3,4,13)$ and $(3,4,31)$ in the cyclic algebra with $\zeta_3^2=-1-\zeta_3$. For example at $j=4$ the minimum $\pi$-adic valuations of the coefficients after subtracting 1 for successive powers $1,3,9,27$ in the first example are $-3,-1,1,3$. The threshold for the normalized determinant is 3. This computation works with cleared denominators and checks that the precision exceeds each minimum.
