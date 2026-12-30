# A Dirichlet operator from the first jets

Use the fixed data of the [statement](README.md), including a
compact interval of speeds. Throughout this file assume
$p\le P\le D$, $v$ large and $0<a\le y\le b<\infty$,
with all these bounds fixed. The radius interval is
$I_v=[\log(v/b),\log(v/a)]$ in $s$. Work on sections of
the complexified symmetric two-tensor bundle on the cut in
character $j$, with Dirichlet ends at $\partial I_v$ and
with the fixed horizon metric and density times $ds$.
All forms are Hermitian, using real parts for diagonal pairings.

## 1. Definition

Use [Critical, Radial §4](../Critical/Radial.md) with the joint
torus mean, as in [Dense, Projection](../Dense/Projection.md).
Write $a_1,z_1$ for the first $\rho$ derivatives of the
normalized angular principal coefficient and radial shift.
Denote the corresponding first-order skew term by
$$
    V_1=\nabla_{z_1}+\frac{1}{2}\operatorname{div}_* z_1,\qquad
    \chi=e^s m .
$$
These coefficients and the fixed cut connection are invariant,
as are the higher coefficients of the mean. Define
$$
 \begin{split}
  Y^0&=i n+\rho V_1+i\chi,\qquad R^0=\partial_s+Y^0,\\
  \mathcal A^0&=\mathcal A_*+\rho\nabla^* a_1\nabla,\\
  \mathcal P^0&=-(R^0)^2+\mathcal A^0+(Y^0)^2 .
 \end{split}                                                       \tag{3}
$$
Here $\mathcal A_*=2\mathcal H/c+1/4$ with $\mathcal H$ of
[Intrinsic jets (6)](../IntrinsicJets/Indicial.md).
This gives precisely $\mathcal P_j^0(\Lambda)$ in (2).
The corresponding full operator $\mathcal P$ has $Y,\mathcal A$
of Critical. On this interval
$$
       Y-Y^0= O(v^{-2})\nabla+O(v^{-1}),\qquad
       \mathcal A-\mathcal A^0=\nabla^* O(v^{-2})\nabla .            \tag{4}
$$
Indeed $\mathcal L_Z=i n$ and $H=i\chi$ act exactly on
the character. The factor $d^{-1}-1=O(\rho)$ multiplying
$i\chi$ costs $O(v^{-1})$ since $|\chi|=P/y$ is bounded.
In (3) $a_1,z_1$ are held fixed when $\Lambda$ varies. In
particular no stationary symmetry away from the horizon is
used to define the model.

## 2. Bounds at energies of order $v$

Here and below $B$ is a test section. Put
$$
  E_v(B)^2=\|(\partial_s+i n)B\|^2+v\|B\|^2+
   \int_{I_v\times M}\big(
       |\partial_t B|^2_{\mathrm{loc}}+
               v^2 d(t)^2 |B|^2+|\nabla B|^2_{\mathrm{far}}\big).
$$
In this notation choose a smooth invariant partition with
sum of squares one into a small principal interval about the
unique orbit of [Critical spin, Cut](../CriticalSpin/Cut.md)
and its closed complement away from the orbit, allowing overlap.
The first and last derivative terms use the corresponding
localized fields. In the principal interval use the parallel
frame there and arclength $t$. Take $d(t)$ bounded, equal to
$|t-t_0|$ near the orbit and bounded below positively off
its neighborhood. Only the square needs to be smooth.
All norm constants can depend on these fixed choices.
For sufficiently large fixed $C$,
$$
 \begin{split}
   \langle\mathcal P^0 B,B\rangle+C v\|B\|^2&\asymp E_v(B)^2,\\
   \|\nabla B\|&\le C\sqrt{v}\, E_v(B),\\
   |\langle(\mathcal P-\mathcal P^0)B,B\rangle|
                               &\le C v^{-1} E_v(B)^2 .             \tag{5}
 \end{split}
$$

To verify, the form $\mathcal A_*-v^2$ near the orbit has
radial derivative coefficient $\Gamma/c$ bounded above and
below, angular potential $v^2 V(t)$ comparable to
$v^2(t-t_0)^2$ and remaining terms bounded by
$C v\|B\|^2+C\|B\|\|\partial_t B\|$. This is the calculation
of [Angular (9)](../CriticalSpin/Angular.md), since $m=O(1/v)$.
All other angular derivatives on the interval in the two torus
directions cost at most $C v$ times the field. Away from the
orbit strict positivity on the annihilator of $W_0$ controls the
full angular gradient up to a bounded zeroth term by adding a
multiple of $W_0^2$ as in Angular. There
$v\|B\|\le C(\|\nabla B\|+\|B\|)$ controls the remaining mass.
Partition derivative terms cost bounded squared norms. These
facts give the second inequality and the claimed equivalence
first with the form of
$-(\partial_s+i n)^2+\mathcal A_*-v^2$. Terms in $Y^0-i n$
cost at most $C(\|B\|+v^{-1}\|\nabla B\|)$ in norm.
The mixed terms with $n$ in the angular square are at most
$C(v\|B\|^2+\|B\|\|\nabla B\|)$. Absorb the off-orbit gradient
terms and the near-orbit $t$ derivatives with arbitrarily small
coefficients. The remaining angular part and the
$\rho\nabla^*a_1\nabla$ correction cost at most $C v\|B\|^2$
in addition. The change in the first square uses the same
bounds and a small fraction of $\|(\partial_s+i n)B\|^2$.
This gives the first line of (5). Lastly,
$$
    \|(Y-Y^0)B\|\le C v^{-3/2}E_v(B),\quad
    \|Y^0 B\|\le C\sqrt{v} E_v(B),\quad \|R^0 B\|\le C E_v(B).
$$
Use (4) in the forms to get the last line of (5).

For each fixed such character the shifted positive form has
domain the Dirichlet $H^1$ space in this character, with equivalent
norm by (5) and the fixed finite value of $v$. The compact
inclusion gives the Dirichlet self-adjoint operators with
discrete spectrum, including for $\mathcal P$. Smooth test
fields in the character with interior support belong to the
operator domains. The min-max principle applied after the shift
$C v$ gives
$$
   (1-C'/v)(\lambda_k^0+C v)\le\lambda_k+C v
                    \le(1+C'/v)(\lambda_k^0+C v)                 \tag{6}
$$
for the ordered eigenvalues with multiplicity. In particular
(2) implies a gap also tending to infinity for $\mathcal P$.
All constants in this comparison can depend on the full
solution. Only the model is used to describe the exceptional set.

## 3. Counting and speed dependence

The number of model eigenvalues $\le v$, counted with
multiplicity, is $O(\sqrt{v})$. To see this, consider their
span. On this span, $E_v(B)^2\le C v\|B\|^2$. Restrict by
a smooth cutoff to the near-orbit interval of §2, equal to
one on a smaller neighborhood. The discarded squared mass is
$O(1/v)\|B\|^2$ by the $d(t)^2$ term. Trivialize on the
interval in the parallel frame, integrate out the torus
character, multiply by the square root of the density and
$e^{i n s}$ and extend by zero in $t$ to the real line.
The resulting map is injective with norm bounded below
uniformly for large $v$. Its image has
$$
    \|\partial_s u\|^2+\|\partial_t u\|^2+
                  v^2\|(t-t_0)u\|^2\le C' v\|u\|^2 .
$$
These are ordinary Dirichlet ends in $s$ on an interval of
fixed length $H=\log(b/a)$. The scalar comparison eigenvalues
are $(\pi k/H)^2+(2r+1)v$ for integers $k\ge1$, $r\ge0$.
Only a bounded number of $r$ and $O(\sqrt{v})$ values of $k$
qualify, with a fixed bundle multiplicity. Min-max gives the
claim.

In the product range under consideration, $P/\Lambda$ is
bounded above and bounded away from zero. The dependence on
speed in (3) is **exactly affine** because the square of
$Y^0$ cancels. The derivative as a form on the common domain is
$$
   -2 i(\chi/\Lambda)(\partial_s+i n)
                   -i\chi/\Lambda-2 n\chi/\Lambda .                \tag{7}
$$
The last summand is $2(P/\Lambda)v/y\ge c v$.
The other two terms together have absolute diagonal form at
most $C\sqrt{v}\|B\|^2$ on any subspace with Rayleigh quotient
at most $v$ at a single qualifying speed, by (5).
Constants are uniform on the fixed compact speed interval.

Write $J_j$ for its intersection with $p\le P\le D$ for this
character, an interval. For $\Lambda_1<\Lambda_2$ in $J_j$
and $\lambda_k^0(\Lambda_2)\le v$, test the $k$th variational
bound at $\Lambda_1$ on the first $k$ eigenvectors at $\Lambda_2$.
For large $v$ this gives
$$
   \lambda_k^0(\Lambda_1)
       \le \lambda_k^0(\Lambda_2)-c'v(\Lambda_2-\Lambda_1).          \tag{8}
$$
This comparison requires neither simplicity nor control of
eigenvectors at intermediate speeds. In particular if $J_j$
is nonempty, the count at its left endpoint bounds the possible
indices of all eigenvalues $\le v$ anywhere on $J_j$.

## 4. Size of the exception

In a dyadic block $N\le v<2N$ there are $O(1)$ characters
with nonempty $J_j$. Indeed, these give points of the lattice
$$
                     (N m_0,n/N)
$$
in a fixed disk. The mapping from characters has rank two
and covolume independent of $N$. If two qualifying points
are independent, at least one has nonzero determinant with
any nonzero lattice vector. This bounds the shortest vector
below by the covolume divided by the disk radius, and packing
suffices. If all qualifying points are collinear, their
primitive lattice generator has $m_0 n<0$ and
$|m_0|\le C/N$ so its product $-m_0 n$ is bounded below by a
fixed positive number by (1) for large $N$. For an integer
multiple the product scales by the square of the integer,
so the multipliers are bounded in this case as well.

Fix an integer $J\ge1$. For each such character in a large
block, the event of an eigenvalue in $[-J,J]$ is covered
by $O(\sqrt{N})$ intervals of length $O(J/N)$ by (8).
For each $\beta>1/2$ the sum of their $\beta$ powers over
dyadic blocks is finite. Hence the limsup has Hausdorff
dimension at most $1/2$. Take the countable union over $J$.
This covers exactly the type of failure of (2), without
fixing a rate of divergence. Exhausting the positive speeds
by countably many compact intervals proves the dimension
assertion, once the implication from (2) is shown.
