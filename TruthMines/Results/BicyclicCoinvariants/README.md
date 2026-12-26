# Elementary divisors over a product of two cyclic groups

The entire Smith profile of a square presentation over a bicyclic group ring is forced by its augmentation and one condition on its residual linear part. In particular, a free augmentation can give a large torsion group **even when every cyclic quotient still gives a free module**.

## Theorem

Let $p$ be odd and $a\ge b\ge0$. Take $x=\sigma-1$ and $y=\tau-1$ for the two generators of $G=C_{p^a}\times C_{p^b}$. Consider a square presentation of size $s$ over $\mathbf Z_p[G]$ of the form

$$
D=xI-T-\sum_{i=0}^{d-1} E_i x^{i+2},\qquad T=yH+pC,
\qquad H,C,E_i\in M_s(\mathbf Z_p[[y]]).
$$

Assume $H^p-H$ is invertible, with ordinary matrix powers. Equivalently the reduction $\bar H$ modulo $(p,y)$ has no eigenvalue in $\mathbf F_p$, by factoring $z^p-z$. This says exactly that $u I-v\bar H$ is invertible for all nonzero $(u,v)\in \mathbf F_p^2$. There is no semisimplicity or commutation assumption. Such matrices exist in every size $s\ge 2$, for example multiplication by an element of $\mathbf F_{p^s}$ outside $\mathbf F_p$, lifted to the integers.

For $a,b>0$ this covers every minimal square presentation with nonsingular residual linear part in every rational direction. Lift the entries to polynomials in $x$ with coefficients in $\mathbf Z_p[[y]]$. Both cyclic relations are in $(p,x,y)^2$. The coefficient of $x$ is a unit matrix over the series ring, so multiplying on the left by its inverse gives this form. When $b=0$ the displayed normalized presentation still makes sense by setting $y=0$.

Write $X_{a,b}=\operatorname{coker}D$ and $X_{0,0}$ for its augmentation. If

$$
X_{0,0}\simeq\mathbf Z_p^u\oplus\bigoplus_{i=1}^{s-u}\mathbf Z/p^{c_i},
\qquad c_i\ge1,
$$

then as $\mathbf Z_p$-modules

$$
X_{a,b}\simeq \mathbf Z_p^u
\oplus\bigoplus_{i=1}^{s-u}\mathbf Z/p^{c_i+a+b}
\oplus \bigoplus_{k=1}^{b}
(\mathbf Z/p^{a+b-2k+1})^{s\varphi(p^k)}.
$$

The new block has $s(p^b-1)$ elementary divisors. For example at $s=u=2$, $p=5$, $a=b=2$ the torsion is $(\mathbf Z/5)^{40}\oplus(\mathbf Z/125)^8$. For any nontrivial cyclic quotient the same normalization is possible in its one variable by the pencil condition. The $b=0$ case applies with any admissible auxiliary $H$.

### Exact formal statement

**Claim.bicyclic** in [Statement.lean](Statement.lean), proved in [Solution.lean](Solution.lean), gives positivity and the following equality for every $n\ge0$, writing $N(a,b,n)=\#(X_{a,b}/p^n)$ and using truncated subtraction.

$$
N(a,b,n)=N(0,0,n-a-b)\,
p^{s(\min(n,a+b)+\sum_{k=1}^b(p^k-p^{k-1})\min(n,a+b-2k+1))}.
$$

These orders determine the asserted abstract module by the structure theorem. The successive log differences count the exponents at least $n$, counting a free slot as infinite. Lean works directly with the orders. The shorter cyclic group ring is represented by power series modulo $(1+y)^{p^b}-1$ and $p^n$. The longer cyclic generator acts on columns by $f(g)\mapsto f(g+1)$, the regular representation in the inverse indexing convention. The quotient is by the image of the actual matrix operator. No choice of a Smith basis, decomposition over characters, or arithmetic input is included as a hypothesis.

## Proof outline

* [Columns](Columns.lean), [Iteration](Iteration.lean), [Linearize](Linearize.lean) and [Cyclic](Cyclic.lean) reduce the problem to a graph. At finite precision iterate $F\mapsto T+\sum E_i F^{i+2}$ starting at zero. Successive differences gain an order in $(p,y)$. Both variables $x,y$ are nilpotent in the truncated ring. The resulting right root $F=UT$, with $U\equiv I\bmod (p,y)$, preserves the residual pencil and the base orders. For a solution $Df=0$, descending from $x^m f=0$ gives $xf=Ff$, using the invertibility of $I-\sum E_i F^{i+1}$. Evaluation at zero identifies solutions of this linear recurrence with the kernel of $(1+F)^{p^a}-1$ on the shorter module. Finite endomorphisms have equal kernel and cokernel orders.
* [Frobenius](Frobenius.lean) and [Tangent](Tangent.lean) handle the interaction of the two directions. Write $\omega_j(z)=(1+z)^{p^j}-1$, $A_j=\omega_j(y)$, and $\omega_j(F)=A_j H_j+pD_j$, with $H_0=UH$ and $H_{j+1}=H_j^p$. An ordered binomial expansion yields
  $D_{j+1}=A_j L_j+pD_jK_j$ with $K_j\equiv I$ and $L_j\equiv H_j-H_j^p$ modulo $(p,y)$. Both are invertible at every step.
* [Descent](Descent.lean) exchanges relations. With parentheses denoting sums of images, $(A_{j+1},D_{j+1})=(D_{j+1},p^2D_j)$ and $(D_{j+1},D_j)=(A_j,D_j)$. For the first identity substitute $-pD_jK_jL_j^{-1}$ for the scalar $A_j$ in $\omega_1(A_j)$ modulo the image of $D_{j+1}$. The factor $p^2$ is exact up to a unit on the right.
* [Weierstrass](Weierstrass.lean) and [Index](Index.lean) show that the first relations $A_j,D_{j+1}$ have $p$-saturated image and mod $p$ cokernel of size $p^{sp^j}$. This gives an exact scaling formula for a second relation multiplied by $p^r$. [Graph](Graph.lean) solves the resulting recurrence, first on the diagonal and then for unequal sides.

## Relation to Selmer growth

The closest calculation is B. Shaibat, [*Selmer groups at one auxiliary prime and growth in cyclic fields*](https://hexagonmath.org/pdf/2612.03059v1#page=7), Lemma 4 and Theorem 1. That cyclic law shifts existing positive finite exponents by the height and preserves the free rank. Applying it separately to every cyclic quotient misses the entire new block above. Passing between integral group rings and a product of character components loses precisely the kind of integral information needed here. The multivariable growth estimates of [Cuoco–Monsky](https://doi.org/10.1007/BF01450674) concern asymptotics, while the present calculation determines every truncation at every rectangle under a pencil hypothesis.

Here is the specific application **using external arithmetic inputs**. Shaibat's December 2026 preprint flags that its arguments await independent review. The Lean theorem is independent of that paper.

Assume the hypotheses on $E/\mathbf Q,p$ on [p. 2](https://hexagonmath.org/pdf/2612.03059v1#page=2) of that preprint, and let $s=\dim_{\mathbf F_p}\mathrm{Sel}_p(E/\mathbf Q)\ge2$. Fix $a\ge b\ge1$. Take distinct primes $q_1,q_2$ satisfying its (1) for $n=a,b$ respectively. Let $L$ be the compositum of the respective degree $p^a,p^b$ fields of prime conductor. Its Proposition 2 gives the square presentation for the dual $p$-primary Selmer group, compatible with all subfields. Its tangent description identifies restriction to each direction of the residual character plane with a symmetric pairing on the same base Selmer space.

Such planes with every nonzero tangent nonsingular occur for a positive proportion of ordered pairs of admissible primes in boxes, assuming its Theorem 3. Indeed on $\mathbf F_{p^s}$ use the two forms $\operatorname{Tr}(cxy)$ for two linearly independent parameters $c$. Every nonzero combination is nonsingular. Prescribe the two projective classes separately, which suffices by linearity in the direction. The same condition holds on the character subspace for every quotient. Thus the formula applies simultaneously with the invariant factors of each subfield's Galois group. In particular the Selmer corank stays fixed. The finite block describes the dual of the nondivisible part of the $p$-primary Tate–Shafarevich group, by Kummer. Restriction and corestriction on the divisible part show that the Mordell–Weil rank stays fixed as well. This application does not require a finiteness assumption on that group of torsors.
