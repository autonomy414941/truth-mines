# Deciding simultaneous descent from the Frobenius eigenvalues

## Theorem 16

Consider an unramified product (11.1) satisfying the two tests of [Theorem 11](unramified-span.md). We give a criterion for **one integral determinant lift over the Iwasawa algebra**, and an upper bound on the first failure if there is no such lift. It uses only central Frobenius elements, and holds for any odd $p$ and extraspecial rank parameter $r\ge1$.

For a central factor $g_v=z^{a_0}$, write $e_v=p^h w_v$ with $w_v\in\mathbb Z_p^\times$, and take $a\equiv a_0/w_v\bmod p$. Ignore $a=0$. Write each polynomial, up to scalar and a power of $X$, as a product of $1-\gamma X$ in a splitting field. Retain only the eigenvalues with $v_p(\gamma-1)>0$. Form
$$
 \beta=\gamma^{1/w_v},\qquad
 n_{a,h}(\beta)=\text{sum of the signed multiplicities of this }\beta
                        \text{ in direction }a,h .
$$
Use binomial powers on principal units. Include zero multiplicity at all unlisted elements. No retained $\beta$ is a $p$-power root of unity by the nonvanishing hypothesis.

**The exact criterion** is
$$
 \boxed{\quad n_{a,h}(\zeta_p\beta)=n_{a,h}(\beta)
                 \quad\text{for all }a,h,\beta .\quad} \tag{16.1}
$$
In particular at rational principal eigenvalues alone, simultaneous descent requires literal cancellation with multiplicities after the indicated change of exponent. An integral unit contribution, or a factor away from the principal disc, imposes no such condition. All noncentral contributions have already been accounted for by the linear quotient.

Here is a version using power sums. In each direction put
$$
 S(u)=\sum_\beta n_{a,h}(\beta)\beta^u,\qquad
 b=\#\{\beta^p:n_{a,h}(\beta)\ne0\}.
$$
The sums belong to $\mathbb Z_p$ by Galois invariance. Test $S(u)=0$ at just the positive integers $u\le pb$ prime to $p$. This is equivalent to (16.1).

Suppose $S(u)\ne0$ for **any** positive unit index $u$ in a direction $a,h$. Put $s=v_p(S(u))$ and take an individual degree bound $R$ on the polynomials in this direction. Define
$$
 g=\min\{i\ge0:p^i(p-1)>R\},\quad L=g+1,\qquad
 J_p(s)=\max\{j\ge0:p^j-1-j\le s\}.
$$
Then the first failing layer is at most
$$
 \boxed{h+L+s+J_p(s)+1.} \tag{16.2}
$$
Thus a nonzero residue at a specified precision can certify failure within a finite depth, even when all the cyclotomic character tests pass forever. The formula does not require a search for a zero of an Iwasawa denominator. The term $J_p(s)$ is logarithmic in $s+2$.

**Uniformity across Tate twists.** Suppose the Euler polynomials have their usual twist $P_v(q_v^{-n}X)$, where the place norms satisfy $q_v=q_*^{e_v}$ with one generator $q_*\in1+p\mathbb Z_p$ of the cyclotomic image. This holds in the tower of [Theorem 6](unramified.md). Among the integer twists where the two tests and nonvanishing hold, either every twist has simultaneous descent, or none does. In the second case (16.2) from any one twist bounds the first failure for all of them. This also holds for local weights $n\in\mathbb Z_p$ subject to the stated tests. For a pure motive of weight $w$, nonvanishing of the local factors at finite-order characters is automatic at the integers $n\ne w/2$ by the absolute values of the Frobenius eigenvalues. This result does not assume an interpolation theorem for motivic special values.

## 1. A logarithmic Fourier identity

Normalize the logarithm by $\log p=0$. For a principal unit $\beta$ as above, and $u\in\mathbb Z_p^\times$, define
$$
 H_\beta(u)=\lim_{d\to\infty}
       \sum_{\xi^{p^d}=1}\xi^{-u}\log(1-\beta\xi).
 \tag{16.3}
$$
Exponents on roots are understood by reduction. We prove
$$
 H_\beta(u)=H_{\beta^u}(1),\qquad
 u\,H_\beta'(u)=\beta^u . \tag{16.4}
$$
Derivatives here are in the **unit index** and the functions are locally analytic. We keep the full logarithm at the trivial root.

First, any integral series unit $C(X-1)$ over the integers of a finite extension contributes zero to the limit with $\log C$ in place of the displayed logarithm. Write $C^{[p]}$ for the series obtained by raising each coefficient to its $p$th power. The series
$$
 \frac1p\log\frac{C(X-1)^p}{C^{[p]}(X^p-1)}
$$
has integral coefficients by reduction modulo $p$, also over a ramified coefficient ring. The subtracted term has zero Fourier sum at unit indices since it factors through $X^p$. An integral series has Fourier sum divisible by $p^d$ since this sum is $p^d$ times a cyclic coefficient. The evaluation in the cyclic ring converges because $X-1$ is nilpotent modulo $p$. This proves the assertion.

For convergence in (16.3) group the roots by exact order $p^j$. At high conductors use
$$
 \log(1-\beta\xi)=\log(1-\xi)+
   \log\left(1+\frac{(\beta-1)\xi}{\xi-1}\right).
$$
The first term, modulo functions of $\xi^p$, is
$$
 -\frac1p\log\frac{\xi^p-1}{(\xi-1)^p}.
$$
For $j\ge2$ this lies in $p^{-1}O_j$ by the calculation of [Theorem 14](bounded-rank.md), and its primitive trace tends to zero. The second term has a logarithm series whose term of index $i$ has valuation at least $i\,v_p(\beta-1)/2-v_p(i)$ at all sufficiently high conductors. Its tail tends uniformly to zero even after summation. For each fixed $i$ the sum of $\xi^{i-u}/(\xi-1)^i$ over primitive roots is a trace from $K_j$ of an element of $p^{-\lceil i/\varphi(p^j)\rceil}O_j$. It tends to zero by the primitive trace formula. The coefficient involving $\beta$ is kept outside this trace. This proves convergence, uniformly in $u$.

For any $v\in\mathbb Z_p^\times$, $(Y^v-1)/(Y-1)$ is an integral unit series at 1. Substituting $Y=\beta X$ is legitimate since $\beta-1$ is in the maximal ideal. Apply the unit calculation with $v=u$ and then permute the roots by $\xi\mapsto\xi^u$. This gives the first identity in (16.4).

Fix a unit index $u_0$, put $A=\beta^{u_0}$ and $t=p^L z\log\beta$. We work in $|z|_p\le1$. Since $\beta$ is in a field of degree at most $R$, $v_p(\beta-1)\ge1/R$. The binomial estimate for the $p$th power raises the valuation to at least the lesser of $p$ times the old valuation and the old valuation plus 1. Thus $v_p(\beta^{p^g}-1)>1/(p-1)$, and
$$
 v_p(\log\beta)>1/(p-1)-g,\qquad
 \beta^{u_0+p^L z}=A\exp(t)\quad (z\in\mathbb Z_p).
$$
The logarithm is nonzero since the only principal units in its kernel are $p$-power roots of unity, as follows by taking sufficiently high powers.

The Gauss valuation of $t$ is greater than $1+1/(p-1)$. It is also strictly greater than every $v_p(1-A\xi)$. Indeed if the latter exceeds $1/(p-1)$, it equals $v_p(\log A)=v_p(\log\beta)$. Hence each logarithm difference for $A\exp(t)$ and $A$ is an analytic series in $z$, by the logarithm on $1-A\xi(\exp(t)-1)/(1-A\xi)$. The derivative in $t$ of the finite Fourier sum at index 1 is
$$
 -\frac{p^d A\exp(t)}{1-(A\exp(t))^{p^d}}
       \ \longrightarrow\ \frac{A\exp(t)}{\log A+t}.
$$
The identity is the cyclic geometric sum. The limit holds in the Gauss norm since $((A\exp(t))^{p^d}-1)/p^d$ tends to $\log A+t$, whose constant term dominates all other terms. The estimates hold on a slightly larger closed disc in $z$ since they are strict with a uniform gap. We may therefore integrate term by term on the original disc, since division by the series index costs at most a logarithmic number of digits. Together with convergence of the values at $z=0$ this proves the derivative assertion of (16.4), using $\log A=u_0\log\beta$.

## 2. Cancelling the eigenvalues

In (11.6), factors of $X$ and constants have zero contribution. A nonprincipal eigenvalue gives an integral series unit after scaling by a constant, so contributes zero as well. For a principal one,
$$
 (1-\gamma X^{w_v})/(1-\beta X)
$$
is an integral unit by the binomial series. Hence the direction function of [Theorem 13](all-layers.md) satisfies
$$
 F(u)=\sum_\beta n_{a,h}(\beta) H_\beta(u),\qquad u F'(u)=S(u).
 \tag{16.5}
$$
Simultaneous descent forces $F=0$ in every direction by the integral basis of Theorem 11 and the trace criterion of Theorem 8. In particular every indicated power sum is zero.

Conversely suppose the stated finite list vanishes. For $1\le i<p$ use $u=i+pj$ with $0\le j<b$. Group by the distinct values $\alpha=\beta^p$. The matrix $(\alpha^j)$ is Vandermonde, so for each $\alpha$ we get $\sum_{\beta^p=\alpha} n_{a,h}(\beta)\beta^i=0$. Dividing by one choice of $\beta$ to the $i$th power and using Fourier inversion on $\mu_p$, we get equal multiplicities in each such fibre. This proves (16.1). But
$$
 \prod_{\beta^p=\alpha}(1-\beta X)=1-\alpha X^p.
$$
Its logarithm is a function of $X^p$, and hence contributes zero to every Fourier sum with unit index at every positive layer. This also deals with negative multiplicities. The class at the origin always vanishes by Theorem 11. Thus all the direction functions are zero and the integral lift exists. This last argument avoids the false general inference that a locally analytic function of zero derivative must be globally constant.

## 3. A finite depth bound

Fix $u$ with $S(u)\ne0$, and write $f(z)=F(u+p^Lz)=\sum_{j\ge0} a_j z^j$. By (16.5),
$$
 f'(z)=p^L\sum_\beta n_{a,h}(\beta)\beta^u
             \frac{\exp(p^Lz\log\beta)}{u+p^Lz}.
$$
The coefficients in degree $j$ on the right have valuation at least $L+j$. Indeed $v_p(p^L\log\beta)>1+1/(p-1)$ and $v_p(j!)\le j/(p-1)$. Consequently $v_p(a_j)\ge L+j-1-v_p(j)$ for $j\ge1$.

For the forward difference $\Delta f(z)=f(z+1)-f(z)$ this implies
$$
 v_p(\Delta^b f(0))\ge L+b-1,\qquad b\ge1 .
$$
In fact $\Delta^b z^j$ at zero vanishes for $j<b$ and is a multiple of $b!$ otherwise, by counting surjections. For $j\ge b$ use $v_p(j)\le\lfloor\log_p b\rfloor+(j-b)\le v_p(b!)+(j-b)$. Newton interpolation at the integers and differentiation at zero now give
$$
 p^L S(u)/u=f'(0)=
     \sum_{b\ge1}\frac{(-1)^{b-1}}{b}\Delta^b f(0). \tag{16.6}
$$
For detail, this holds for polynomials by the binomial basis. Apply it to truncations of the series for $f$. The preceding difference estimate is uniform in the truncation, so the identity passes to the limit.

Let $k$ be the largest integer with $F$ pointwise divisible by $p^k$. It is finite by (16.5). Each term of the series in (16.6) has valuation at least $\max(k,L+b-1)-v_p(b)$. Some term must have valuation at most $L+s$. Writing $j=v_p(b)$ gives
$$
 p^j-1-j\le b-1-j\le s,\qquad k\le L+s+j .
$$
The direction therefore contributes to failure by layer $h+L+s+J_p(s)+1$ by Theorems 8 and 13. Independence of the integral basis prevents cancellation with other directions.

Finally changing the weight by $n$ multiplies every retained $\beta$ in a direction by exactly $q_*^{-n p^h}$. It does not change which eigenvalues are retained, nor equality up to multiplication by $\mu_p$. Each $S(u)$ changes by one common unit factor. This proves the asserted uniformity.

## 4. Consequences for the comparison

The individual tests impose integrality at each root and on the abelian quotient. Subject to these tests, simultaneous lifting of a product of good Euler corrections is exactly a condition on the multiplicities of principal Frobenius eigenvalues in each direction. In particular if two proposed arithmetic comparisons differ by such a product and both claim integral determinant lifts, (16.1) is necessary. Conversely, if one comparison is known to have an integral lift and the product passes the two tests and (16.1), then the other comparison also lifts. The criterion does not select a period normalization or prove that either comparison lifts in the first place.

For the pair in [Theorem 6](unramified.md) at a weight covered there, each of the two principal eigenvalues is rational over $\mathbb Q_{11}$ after the change of exponent. They are unequal. Thus (16.1) already rules out simultaneous descent from the two eigenvalues alone. The exact calculation of that theorem determines the first failure more precisely than the general bound here.

## 5. Verification

The [derivative checks](checks/rigidity.py) compute (16.6) by summing at finite cyclic levels and taking forward differences. They use $p=3,5,11$ and $\delta^d=p$ with $d=1,p-1$. The two sets of eigenvalues are the conjugates of $\beta=(1+\delta)(1+p)^{-n}$ and $\beta'=\beta(1+p^a)$. We take $a=2$ and $a=p+1$, with weight shifts in the first case. The code checks the power sum against the derivative at precision between 12 and 20 digits.

For the chosen weights $v_p(1-\beta\xi)\le1$ at every root. In degree one this uses $p\nmid1-n$, and in degree $p-1$ the leading residues of $\delta$ and $\xi_1-1$ differ since their $(p-1)$st powers divided by $p$ reduce to 1 and $-1$. Each ratio thus belongs to $1+pO$ in the compositum. Taking the product over the conjugates gives a value in $1+pO_j$ at conductor $p^j$. These products satisfy the root tests by the unit representation in [Theorem 15, §2](sharp-rank.md). The tails after conductor $p^k$ vanish modulo $p^k$ by the trace formula. The cyclic recurrence is the power series identity in Theorem 14, §5 over the indicated Eisenstein ring, with the trace taken explicitly. All divisions in (16.6) are covered by extra precision. A printed upper bound from the sampled values need not be the exact first failure.

The [closed statement](Statement.lean) treats rational principal eigenvalues in one direction. The two products have arbitrary finite lengths. Their largest irreducible factor degree is one, so one uses $g=0$, by taking each linear factor separately. The inequality $p^{J+1}>s+J+2$ is equivalent to $J\ge J_p(s)$.
