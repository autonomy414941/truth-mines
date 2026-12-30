# Angular estimates with the two different multipliers

Use the average and the linearization in
[Dense, Projection](../Dense/Projection.md). In particular (1)–(3)
there apply and the same projection and source will be used below.
All coefficients of the linearized operator commute exactly with
both Lie derivatives. The $u$ dependence in the stationary
reconstruction is by the negative $S$ flow. Retain the notation
of [Critical, Radial §4](../Critical/Radial.md) on one character:
$$
  H=i\chi,\qquad \chi=e^s m,\qquad Z=i n,\qquad
  R=\partial_s+Y,\qquad
  \mathcal Q=\mathcal A+Y^2,\qquad
  \mathcal C=[R,\mathcal Q],\qquad
  \mathcal P=-R^2+\mathcal Q .
$$
The operator $Y$ is skew, $\mathcal Q$ symmetric, on the fixed
angular two-tensor bundle. Put $v=|n|$ and use $V$ for a test
tensor (distinct from the first-order operator in Radial).
The quantities $y=\rho v$ and $P=-mn$ are as in the statement.

## 1. Small multiplier

For constants $M_0,b_0>0$ and all sufficiently large $s$,
with $\sigma=M_0\rho$,
$$
 \begin{split}
   \langle(\sigma\mathcal Q-\mathcal C)V,V\rangle_M
   \ \ge\ & b_0\left(\rho\|\nabla V\|_M^2+
                                    \chi^2\|V\|_M^2\right)\\
      &+\left[2(1-\sigma)\chi n-C_0\rho\right]\|V\|_M^2.          \tag{4}
 \end{split}
$$
In particular the error after removing the mixed term can keep
the small factor $\rho$ on the zeroth order term, irrespective of
the size of $n$.

Here are details. Write $Y=Y_0+i\chi d^{-1}$ where $Y_0$ is
the operator with $H$ omitted and $d$ is the coefficient of
[Critical](../Critical/README.md). In the sequel constants named
$d$ for a lower cutoff in $y$ are distinct from this coefficient.
Use
$$
   \mathcal C=\mathcal A'+[Y,\mathcal A]+Y'Y+YY',
$$
where prime means $\partial_s$. First omit $H$. As in
[Critical, Forms §3](../Critical/Forms.md), the result has
principal quadratic form
$$
           \rho\left(M_0 q_*+q_1-\mathcal L_{z_1}a_*\right)
                              +O(\rho^2).
$$
All lower terms are $O(\rho)$, including those from replacing
the principal part by a divergence form. Indeed the order-zero
family of operators in $\rho$ commutes with $Z$, which is a Lie
derivative. The projection estimate in Forms §1 there holds
on our annihilator because of (1). On a general character apply
it using
$$
           |\nabla_{S_0}V|\le C(1+\rho|\chi|)|V|
$$
for $S=\Lambda S_0,\ \Lambda\ge1$. We get a positive multiple
of $\rho\|\nabla V\|_M^2$ with error bounded by
$$
      C\rho\left((1+\rho|\chi|)\|V\|_M\|\nabla V\|_M+\|V\|_M^2\right)
$$
for $M_0$ sufficiently large.

Restore the terms in $\chi$. Replacing $Y$ by $Z+i\chi$ in
just these terms of the quadratic expression
$-\sigma\|YV\|_M^2+2\operatorname{Re}\langle YV,Y'V\rangle_M$
gives
$$
       ((2-\sigma)\chi^2+2(1-\sigma)\chi n)\|V\|_M^2.
$$
The errors cost at most
$$
   C\rho\left(\chi^2\|V\|_M^2+
                |\chi|\|V\|_M(\|\nabla V\|_M+\|V\|_M)\right),
$$
since $d^{-1}=1+O(\rho)$ with the corresponding derivative
bounds and $Y_0-Z$ is first-order of size $O(\rho)$.
The same cost covers $i\chi[d^{-1},\mathcal A]$.
Young's inequality and small $\rho$ now give (4), with no
order-$v$ remainder. This also explains the uniformity for
$\Lambda\ge1$. Commutations by $S$ use invariance exactly, and
$S_0$ is used in projecting onto its annihilator.

For the other multipliers $1\le\sigma\le3/2$ constant, use
[Dense, Characters (1)](../Dense/Characters.md):
$$
 \begin{split}
  \langle(\sigma\mathcal Q-\mathcal C)V,V\rangle_M
    \ge\ & b\left(\rho\|\nabla V\|_M^2+
                     (\chi^2+\rho v^2)\|V\|_M^2\right)\\
      &+\left[2(1-\sigma)\chi n-B_0(1+v)\right]\|V\|_M^2.         \tag{5}
 \end{split}
$$

## 2. Weighted identity and required controls

Let $l=\Phi'$ be positive with a large lower bound and
$|l^{(i)}|\le C_i l$ for $1\le i\le3$, eventually bounded for
each fixed weight. Write $V=e^\Phi z$ for a test tensor supported
at large $s$ and flat at infinity. The symmetric and skew operators
after conjugation are
$$
             L=-R^2+\mathcal Q-l^2,\qquad A=2l R+l'.
$$
In the integrated identity use the extra pairing $2\langle LV,\sigma l V\rangle$.
Equations (1)–(2) in [Critical, Estimate](../Critical/Estimate.md),
including the square of $A$, give the following bound:
$$
 \begin{split}
 \|e^\Phi\mathcal P z\|^2\ge{}&
   \int (2l^2+4l'+2\sigma l)|R V|^2+
   2\langle l(\sigma\mathcal Q-\mathcal C)V,V\rangle\\
   &+2\int l\big((l^2)'-\sigma l^2\big)|V|^2
      -\int \mathcal E |V|^2 ,\\
 \mathcal E={}& |l'''|+|(\sigma l)''|+2\sigma^2 l^2+(l')^2.       \tag{6}
 \end{split}
$$
Indeed $|2lRV+l' V|^2\ge2l^2|RV|^2-(l')^2|V|^2$.
The positive $l^2|RV|^2$ left at a large rate floor allows either
sign of $l'$ within the given relative bounds. Integrals are
over the fixed cut and $ds$. All passage to the infinite cylinder
in (6) uses flatness and the eventual bound on the slope.

We will obtain estimates of the form
$$
 \begin{split}
   \int l\big(|RV|^2+\chi^2 |V|^2+\rho|\nabla V|^2
                                  +\rho l^2|V|^2\big)
       \le C\|e^\Phi\mathcal P z\|^2 + C\int l\,B_j(s)|V|^2,       \tag{7}
 \end{split}
$$
where $B_j$ is zero except in specified angular bands. The weaker
mass here than in [Dense, Projection (4)](../Dense/Projection.md)
is sufficient. In the conversion there it needs to dominate only
$\rho^2 l^2|V|^2$ with a factor tending to infinity for large
$s$, and $e^{-4s}|b_j|^2$ after substituting $z=e^{-s/2}b_j$
on the tail. Thus for each nontrivial character the same proof
gives
$$
 \begin{split}
  \|e^{\Phi-2s}U_j\|_{s\ge s_r}
   \le C\big(& (1+l(s_2))e^{\Phi(s_2)} D_j
        +\|e^\Phi F_j\|_{s\ge s_r}\\
        &+\| (l B_j)^{1/2}e^{\Phi-s/2} b_j\|_{s\ge s_r}\big).
                                                                    \tag{8}
 \end{split}
$$
Recall $F_j$ is the fixed finite derivative norm of the projected
nonlinear Ricci remainder times $e^{Ns}$, and $D_j$ is the
bounded-strip norm there with $\sum_j D_j^2<\infty$. The lower
end $s_r$ and the fixed larger $s_2$ can be increased in this
calculation. For (8) use the cutoff there and the radial estimates
on a domain with constant outer $r$ boundary. With possibly
nonmonotone $l$, the cost on the fixed strip is still as stated
because $\Phi$ is increasing and $|l'|\le C l$. The radial
inequalities there, including the integration before the elliptic
estimate, require just the large lower bound and relative derivative
bounds for $l$.
