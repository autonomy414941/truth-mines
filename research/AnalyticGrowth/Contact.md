# What the equations impose at a maximizing covector

Use the setting of [WavePackets](../WavePackets/README.md), including
analytic neighborhoods of the spatial boundary, here **without**
nontrapping. In the analytic gauge of
[Gauge](../WavePackets/Gauge.md), use the analytic background
connection $\bar\nabla$ and write $q^{ij}=g^{ij}$ for the spatial
block of the inverse spacetime metric. A spatial covector always
has zero time component in the corresponding stationary frame.
Set $P(x,p)=q^{ij}p_i p_j/2$ and $G=H_P$, the Hamilton vector field
with base velocity $q p$.

For the profile use
$$
                 w=(u,\bar\nabla u,v),
$$
where $u$ consists of the metric variables and $v$ of the curvature
in Gauge. In particular $\mathcal F$ in [Profile](Profile.md) is
the geometric nonanalytic set, since all locally analytic
neighborhoods remain analytic in this gauge. These are sections
of fixed analytic bundles. Use a fixed orthogonal sum metric on
their value slots. The system has the following form with two
diagonal principal blocks $Q=H$ and $Q=q$ respectively:
$$
      Q^{ij}\bar\nabla_i\bar\nabla_j w_I
             = B_I(x,w)\bar\nabla w + C_I(x,w).                     \tag{1}
$$
The positive $H$ acts on the first two arrays and $q$ on $v$.
All $B_I,C_I$ are polynomials in the entries of $w$ with analytic
coefficient tensors, and $H,q$ are polynomials in $u$ with analytic
coefficients. In particular $\bar\nabla Q$ is also a polynomial in
$w$. This follows by differentiating (2) in Gauge once and using (3)
there, replacing partial by background derivatives. For instance
$\partial^2 u$ on the right is now a first derivative of one array
up to lower terms. All connection and coefficient derivatives of
fixed analytic tensors have uniform factorial bounds on the compact
domain.

**Contact rule.** Let $C$ be from Profile and $h$ be a smooth positive
quadratic form on spatial covectors. If the maximum of $\sqrt h$
on $C$ is unique up to sign at $(x_0,\pm p_0)$, then
$$
                 q_{x_0}(p_0,p_0)=0,\qquad G h(x_0,p_0)=0 .         \tag{2}
$$
This proof keeps the first coefficient commutator in the fixed
analytic background connection. The spacetime Levi-Civita formulation
in [StationaryJets](../StationaryJets/README.md) instead has derivatives
of the measuring norm in that metric connection.

## 1. Bounds at the record orders

Set $A=A_n(h)$ and choose an order $k\le n$ realizing this maximum
along the sequence of Profile. Write $m_i=M_i A^{(i-4)_+}$ with
the $M_i$ there. Then $k,A\to\infty$,
$U_k=m_k$ and $U_i\le C m_i$ for $i\le k$.
For $i+3\le k$ one has
$$
      \|D_i w\|_{\infty,h}
        \le C (i+1)^3 M_i A^{(i-1)_+}.                            \tag{3}
$$
Indeed differentiating the tensor norm as a scalar costs at most
$C(|D_{i+1}w|+(i+1)|D_i w|)$ in the same metrics. Use successively
the scalar Sobolev estimates with exponents $2,4,8,\infty$ as in
[Bounds §1](../StationaryJets/Bounds.md). The sum at the last step is
bounded by $C\sum_{a=0}^3(i+1)^{3-a}m_{i+a}$, giving (3).

Any fixed polynomial in $w$ with analytic coefficients satisfies the
same order-$i$ estimates in $L^2$ and $L^\infty$. To check the
$L^2$ assertion split derivatives by Leibniz, putting the smaller
factor of a binary product in (3). With $j\le i/2$ its cost includes
$(j+1)^{-9}j!$ times the specified power of $A$, while
$(i-j+1)^{-12}\le C(i+1)^{-12}$. The sum of the powers
$(j-1)_++(i-j-4)_+$ is at most $(i-4)_+$ for $i\ge8$, and bounded
orders can always be estimated directly on the fixed fields.
The supremum assertion follows by the same three Sobolev estimates,
allowing iteration of this argument. Analytic coefficients satisfy
the bounds since $A\to\infty$, or one may include them as additional
fixed factors. All contractions here involve a fixed number of
indices. In particular
$$
  \|D_j Q\|_2\le C m_{j-1}\quad(j\ge1),\qquad
  \|D_j Q\|_\infty\le C j^3 M_{j-1} A^{(j-2)_+}\quad(1\le j\le k-2).
                                                                    \tag{4}
$$

Here and below exchanging any fixed number of chosen derivative
slots with slots at prescribed positions in $D_k w$ costs
$o(U_k)$ in $L^2$. Indeed for adjacent slots the commutator is
$D_a$ of at most $Ck$ contractions of the background curvature with
$D_{k-2-a}w$. The same split bounds cost $Ck m_{k-2}$. At most
$O(k)$ adjacent exchanges are needed, all isometric on the other
slots, and $k^2m_{k-2}/m_k=O(A^{-2})$. The estimates apply also
to prescribed permutations accomplished with $O(k)$ exchanges.

Contracting two front slots of $D_k w_I$ with $Q$ gives $o(U_k)$
in $L^2$. Also for $W_I=D_{k-1} w_I$, in the tensor with derivative
indices $L=(l_1,\ldots,l_{k-1})$, we have
$$
 Q^{ij}\bar\nabla_i\bar\nabla_j W_{I,L}
     =-\sum_{\alpha=1}^{k-1}
       (\bar\nabla_{l_\alpha}Q^{ij})
           (D_k w_I)_{ij,L\setminus l_\alpha}
                      + o_{L^2}(k U_k).                            \tag{5}
$$
The deletion in the list is at the indicated position, and the
right side puts both distinguished derivatives first. Here are the
costs for applying $N=k-1$ or $k-2$ derivatives to (1).

* The differentiated right side costs $C m_{N+1}$ by the product
  argument, with one extra derivative. For the term with one
  derivative on $Q$ the cost is $C k m_{N+1}$, and these are the
  displayed terms of (5) for $N=k-1$.
* For $2\le j\le N/2$ derivatives on $Q$, use (4) in supremum
  norm and $C m_{N+2-j}$ on the other factor. Including
  $\binom{N}{j}$, the total is bounded by $C k^2 m_N$.
  In fact $(j-2)+(N+2-j-4)=N-4$ in this range, and the factorial
  ratio before the denominator powers is
  $(N+2-j)(N+1-j)/j$. For $j>N/2$ use $m_{j-1}$ and (3) at
  $a=N+2-j$. The powers are again $N-4$, and the factorial
  ratio is $a(a-1)/j$. The polynomial denominators make both
  sums converge with the indicated bound.
* Moving the two derivatives on the original left side to the
  front costs at most $C k^2 m_N$, by the adjacent commutator
  calculation at order $N+2$, which only needs derivatives through
  $N$ in its products. In (5) moving the two distinguished slots
  within each term costs $O(k A^{-2} U_k)$ in total.

For $N=k-1$, $k^2 m_N=O(k U_k/A)$, and for $N=k-2$ the costs including
the first derivative of $Q$ are $o(U_k)$, as asserted.

## 2. A single real direction in every fixed slot

Let $p=p_0/\sqrt{h_{x_0}(p_0,p_0)}$ and let $L$ be a smooth
$h$-self-adjoint endomorphism on spatial covectors. Put
$h_t(\xi,\xi)=h(e^{tL}\xi,\xi)$. The functions
$$
               \log(A_n(h_t)/r_n)
$$
are convex in $t$. At each order use the positivity of the squared
components in an orthonormal eigenbasis, or Hölder on the spectral
measure of the sum of $L$ on the derivative slots. Taking the
maximum retains convexity. By (1) of Profile the limit is differentiable
at zero with derivative $h_{x_0}(Lp,p)/2$. This follows by bounding
the difference quotients by the values at maximizing points, which
can only accumulate at $(x_0,\pm p_0)$. The derivative of the
active order-$k$ function at zero is between the two corresponding
secant slope bounds for the maximum. Thus it converges to the same
value. Differentiating the norm in each slot and using the uniform
exchange estimate of §1 gives
$$
       U_k^{-2}\int \langle L_{(1)} D_k w,D_k w\rangle_h
                                  \longrightarrow h_{x_0}(Lp,p),  \tag{6}
$$
where $L_{(1)}$ acts on the first derivative slot. Indeed the ratio
$k/(k-4)$ tends to one.

Scalar $L$ shows the base probability concentrates at $x_0$. In
a local $h$-orthonormal frame take the first covector to equal $p$
at $x_0$. The orthogonal projection onto its complement, localized
near $x_0$, shows that the $L^2$ norm outside this one-dimensional
factor in the first slot is $o(U_k)$. The same holds simultaneously
in any fixed number of chosen derivative slots by exchange. Thus
in any quadratic contraction on a fixed number of slots, with all
other slots paired by $h$, one may replace the displayed covectors
in each copy by that unit covector and freeze the fixed smooth
coefficients at $x_0$, up to $o(U_k^2)$. This statement applies to
each array separately with its own mass, passing to a subsequence
for the finite list of masses. For example it applies to the squared
norm of the contraction with $Q$ in §1. Since $H$ is positive,
the first two arrays have limiting mass zero. The curvature array
therefore has mass one and $q(p,p)=0$. This gives the first assertion
of (2).

## 3. Energy identity with the commutator

Use (5) on the curvature array with $Q=q$, $W=D_{k-1}v$. Write $B$
for the pairing using $h$ on the $k-1$ derivative slots and the fixed
value metric, and take a smooth vector field $X$ supported in the
spatial interior. We evaluate
$$
    (kU_k^2)^{-1} \int B(q^{ij}\bar\nabla_i\bar\nabla_j W,\bar\nabla_X W).
$$
By (5) and §2 the limit is
$$
                 -p(X)(\bar\nabla_{hp} q)(p,p) .                 \tag{7}
$$
In fact the differentiated coefficient in a selected derivative
slot is paired by $h$ with $p$ on the other side, and the two
distinguished derivative slots each give a $p$. The other copy
also has its derivative in direction $X$.

Alternatively integrate by parts. Derivatives on $X$, the density,
$q$, or the value metric cost $O(U_k^2)$ before division.
Commuting the second derivatives of $W$ costs
$O(k U_{k-1}U_k)$ in the integral. Symmetrizing the term with
$\bar\nabla_X\bar\nabla_i W$ therefore leaves, up to negligible
errors, the normalized integral of
$$
  -q^{ij}(\bar\nabla_i B)(\bar\nabla_j W,\bar\nabla_X W)
      +\tfrac12 q^{ij}(\bar\nabla_X B)(\bar\nabla_i W,\bar\nabla_j W).
$$
The $k-1$ derivative slots and §2 give the limit
$$
  -p(X)(\bar\nabla_{qp} h)(p,p)
        +\tfrac12 q(p,p)(\bar\nabla_X h)(p,p).
$$
The last term vanishes. Equating to (7) and choosing $p(X)\ne0$
gives
$$
           (\bar\nabla_{qp} h)(p,p)-(\bar\nabla_{hp} q)(p,p)=0 .
$$
The left side is exactly $G h$, since the background connection is
torsion free. Homogeneity gives the assertion at $p_0$ as well.
