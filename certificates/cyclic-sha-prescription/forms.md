# The weighted minimum and simultaneous choice of auxiliary primes

Use the matrix $D$ and residual spaces of [the determinant argument](presentation.md). A direction $\nu:\Delta\to k=\mathbf F_7$ specializes the augmentation variables to $\nu(\gamma_q)\epsilon$ over $k[\epsilon]/\epsilon^2$ for the chosen generators $\gamma_q$. On the residual kernel of the differential the coefficient of $\epsilon$ maps to the residual cokernel. Pair it with a second kernel vector by Poitou–Tate. Write $b_\nu$ for this bilinear form on $S_\chi$. It is linear in $\nu$. Changes of presentation do not affect it since terms involving the original differential vanish in this kernel-to-cokernel map.

## 1. A determinant calculation

For a collection of auxiliary primes suppose that on each nonzero subspace $J$ of $S_\chi$ the matrix of forms
$$
       \left.\sum_{q\in U} T_q b_{\nu_q}\right|_{J\times J},
                 \qquad \nu_q(\gamma_r)=\delta_{qr},
                                                        \tag{10}
$$
has nonzero determinant as a polynomial over $k$. For (2) we instead require that **one of the two individual forms** be nonsingular on $J$, allowing the choice to depend on $J$.

To verify the weighted formula, substitute $X_q=\pi^j T_q$ in the group ring modulo $\pi^{bj+1}$. This is well defined in the polynomial ring over $O/\pi^{bj+1}$. Indeed terms of degree $h>b$ in $(1+X_q)^{7^n}-1$ vanish, and for $1\le h\le b$ the valuation of the binomial coefficient is at least $e(n-\lfloor\log_7 b\rfloor)$ by factoring out $7^n/h$. The precision hypothesis makes the product zero also in these degrees. A unit of the group ring stays a unit, reducing to a nonzero constant. The minimum valuation of the coefficients, truncated at $bj+1$, is therefore unchanged by unit multiplication. By (9) we apply this after removing the scalar $\pi^{c(\chi)}$.

Use constant Smith changes on $A=D|_{\Delta=1}$, with elementary exponents $\lambda_i\in\{1,2,\ldots,\infty\}$, including infinity for a zero entry. Lift the substituted matrix to polynomials over $O$ using the bounded-degree representatives. Column $i$ is divisible by $\pi^{\min(j,\lambda_i)}$, proving the upper bound for the length even without (10). Divide out these powers and reduce modulo $\pi$. Columns with $\lambda_i<j$ leave unit pivots. On the remaining indices the matrix consists of a constant block plus a linear block from the first derivatives. These indices on the two sides correspond to the **same** intrinsic subspace $J$ by the lifting assertion after (8). Hence the highest possible homogeneous degree of the remaining determinant has coefficient polynomial the determinant in (10), up to scalar from the two bases. It is nonzero, with the empty determinant taken as 1. For two separate expansions use the successful one for this $J$.

Thus the minimum coefficient valuation after substitution is exactly $\sum_i\min(j,\lambda_i)\le bj$, detected at the stated precision. Terms of degree above $b$ cannot lower it. The valuation is the length in (6), proving (2) and (4) given the indicated forms. In the separate case the lifting subspace is independent of the auxiliary prime. At augmentation it comes from the same compact complex, since a silent prime adds an acyclic residue complex.

Two useful choices over $k$ are as follows.

* For $b=3$, use $\mathrm{diag}(1,1,0)$ and $\mathrm{diag}(1,1,1)$. Any subspace projecting injectively onto the first two coordinates has nonsingular first restriction by anisotropy on the pair. Otherwise it contains the third coordinate line, so the second restriction is nonsingular.
* In any dimension up to $b$, group the basis into pairs and a possible singleton. Use the form $x^2+y^2$ on each pair or $x^2$ on the singleton, extending by zero. For every subspace the determinant of the joint restriction is nonzero. Indeed the forms have no common nonzero isotropic vector. If the polynomial matrix were singular, take a nonzero polynomial kernel vector after clearing denominators. Differentiate the kernel equation in each variable and multiply on the left by the transpose of the kernel vector. Symmetry shows that this vector is isotropic for every individual form. The coefficient vector of its lexicographically greatest monomial is then a common nonzero isotropic vector over $k$, by taking the coefficient of the square of that monomial. This is impossible.

## 2. The form on cochains

We show that the required forms can be prescribed *on the common space* $W$ of (8), in the sense that every $S_\chi$ receives its restriction, up to a nonzero scalar. We give the argument since the single-space calculation of [Shaibat, §§2–3](https://hexagonmath.org/pdf/2612.03059v1) has no varying local torsion conditions.

Take $S_0=\{\infty,7,5077\}\cup\Sigma$. Use a new silent prime $q$ and its degree-$7^n$ quotient. For the existence argument require that all finite primes in $S_0$ split there. Take a nonzero direction $\nu$ on that quotient, inflated to the absolute Galois group. At the residual first order the Galois action is $(1-\epsilon\nu)\rho_{V_0}$. At $S_0$ it is undeformed, and the local conditions there are constant since the auxiliary field splits. The global cocycles for $W$ may be taken unramified outside $S_0$. At any prime in $\Sigma$ missing from the conductor of the twist, use the unramified condition, equivalently adjoining the prime to the global set and imposing unramified localization.

Fix $x,y$ in a common $S_\chi$ and take normalized inhomogeneous cocycles representing them. A first-order global lift after relaxing at a finite auxiliary set $Z$ is $x+\epsilon\beta$, with
$$
                       d\beta=\nu\cup x. \tag{11}
$$
Here is one way to choose $Z$. Take primes outside the support splitting in the compositum of $\mathbf Q(V_0)$ and the auxiliary field that detect by localization all nonzero classes unramified outside $S_0\cup\{q\}$. This is a finite-dimensional group. Restriction to the compositum is injective by the central $-I$ lemma, since the perfect special linear subgroup acts over the abelian field. Evaluating each nonzero class on this kernel and applying Chebotarev gives such primes. Any class locally zero at all places in the enlarged set is unramified at $Z$ and hence zero. By Poitou–Tate and self-duality, global $H^2$ now injects into the sum of local groups. The right side of (11) vanishes locally as a class, since $\nu$ vanishes at $Z$ and $S_0$, while $q$ is silent. This proves the lifting assertion. Additional silent primes of the twist may be omitted in this residual deformation by the acyclicity in (8).

For the pairing use the Weil form $e_0:V_0\times V_0\to\mu_7$ additively. Up to an overall sign for the connecting map, the form is
$$
                b_\nu(x,y)=\sum_{v\in S_0\cup Z}\mathrm{inv}_v(\beta\cup y).
                                                        \tag{12}
$$
Indeed the kernel-to-cokernel map is the connecting homomorphism for the first-order coefficient extension. Lift the global class by (11), and locally at $S_0$ and $Z$ take the constant lift with the chosen condition, using the unramified one at $Z$. The discrepancies in the local quotients are represented by $\beta$ there. The connecting class is the image of these discrepancies under the local-to-global boundary of the fiber. Its pairing against $y$ is the sum of the local pairings by Poitou–Tate compatibility, as in (7). At $q$ there is no quotient contribution by local acyclicity. This argument also works when the local condition has degree-zero cohomology, since its reduction accounts for the full local $H^0$ and one may choose equal cocycle representatives by adding local coboundaries. At $Z$ the enlargement is the usual localization triangle imposing unramified conditions. Changes by a global class give zero by reciprocity and changes by finite local lifts give zero by orthogonality.

We will also need symmetry and independence of the target twist in the case $\Sigma=\varnothing$ for **any** silent auxiliary prime, without a splitting requirement. The same lifting argument works since at 7 and 5077 residual $H^2$ vanishes. At 7 replace $\beta$ in (12) by $\beta-\beta_7^+$ where $x+\epsilon\beta_7^+$ is a lift in the formal condition. Such a lift exists by $H^2(\mathbf Q_7,V^+/7)=0$. At 5077 the local cochain can be taken to be a coboundary lift and there is no contribution. All these residual data depend only on $V_0$ and $\nu$, since every twisting character reduces to 1 and silent ramification can be removed. For symmetry pair the lifts of $x$ for $\nu$ and $y$ for $-\nu$. Their cup product is a global cocycle in the constant deformation of $\mu_7$. In its local invariants subtract the products of the finite lifts, which vanish by orthogonality (at 7 use the isotropic formal part). At the silent prime $q$ both deformed classes are zero locally. The coefficient of $\epsilon$ in the sum is $b_\nu(x,y)+b_{-\nu}(y,x)$ because the degree-one cup sign and the alternating Weil sign cancel. Reciprocity and linearity give symmetry.

## 3. Prescribing the restrictions simultaneously

Take a basis of $W$ and choose cocycle representatives linearly on $W$. For each ordered pair $x,y\in W$ for which $x\cup y$ is locally zero as a cohomology class at $S_0$, choose a continuous normalized cochain $\alpha_{xy}$ on $G_{\mathbf Q,S_0}$ satisfying
$$
                      d\alpha_{xy}=x\cup y.
$$
Indeed the localization kernel in $H^2(\mu_7)$ is dual to everywhere locally trivial classes in $H^1(\mathbf F_7)$ unramified outside $S_0$, which are zero over $\mathbf Q$. Only finitely many choices are needed, and they include every pair in a common $S_\chi$ by local orthogonality. There is no claim that all pairs in the relaxed space have locally trivial cup product.

Use the global two-cocycle $\beta\cup y+\nu\cup\alpha_{xy}$ by (11). The sum of its invariants at $S_0$ and $Z$ is (12). At $q$, write $y=dv_q$ locally with
$v_q=(g-1)^{-1}y(g)$ for $g$ arithmetic Frobenius, using that the prime is silent. The cocycle there represents
$$
                       \nu\cup(\alpha_{xy}+x\cup v_q)
$$
by differentiating $\beta\cup v_q$. The second factor is unramified. Since $\nu$ is ramified, local reciprocity pairs it perfectly with the unramified line of $H^1(\mathbf Q_q,\mu_7)$. Global reciprocity therefore identifies (12), up to a single nonzero scalar, with
$$
       A_{xy}(g)=\alpha_{xy}(g)+e_0(x(g),g v_q)\in\mu_7. \tag{13}
$$
Fix an identification of $\mu_7$ with $k$ for this calculation.

Take a finite Galois quotient realizing the chosen cocycles, cochains and the field
$$
       D=\mathbf Q\big(V_0,\mu_{7^n},\ell^{1/7^n}:
                              \ell\in (S_0)_f\big).
$$
We can take its kernel over $D$ to be a 7-group. In fact over this kernel the cocycles are additive and the cochains satisfy
$$
       \alpha_{xy}(hk)=\alpha_{xy}(h)+h\alpha_{xy}(k)-e_0(x(h),h y(k)).
$$
Consequently the simultaneous kernel of all cocycles and cochains over $D$ is a subgroup of 7-power index there. It is open by continuity, and taking the normal core preserves 7-power index over $D$. Equivalently one can first quotient by the cocycles and then by the additive restrictions of the cochains, taking conjugates. The identities ensure the functions descend to the resulting quotient.

The image on $V_0$ over the displayed solvable radical field without $V_0$ is $\mathrm{SL}_2(k)$ by perfectness and the determinant. Lift $-I$ fixing that field to an element $g_0$ of order two in the finite quotient (take an odd power of a lift). Then $A_{xy}(g_0)=0$. Indeed $2\alpha_{xy}(g_0)=-e_0(x(g_0),y(g_0))$ by the cochain equation, and $g_0v_q=y(g_0)/2$ in (13) with $g$ replaced by $g_0$.

On the kernel over $D$, simultaneous evaluations on the basis of $W$ surject onto $V_0^{\dim W}$. Use inflation-restriction and central $-I$ in $\mathrm{Gal}(D/\mathbf Q)$, and the fact that any proper submodule is killed by a nonzero scalar row, as in [the construction](fields.md) §1. If $h,k'$ in this kernel have evaluation lists $u,w$ as linear maps on $W$, then their commutator $z$ has zero evaluations, and
$$
        A_{xy}(z g_0)-A_{xy}(g_0)=\alpha_{xy}(z)
             =-e_0(u(x),w(y))+e_0(w(x),u(y)).
$$
Compare $hk'$ and $zk'h$ in the cochain equation. Products of these commutators add their contributions. The displayed expressions span the symmetric forms on $W$, by taking $u,w$ supported on individual basis vectors, including the same one since 2 is invertible. The computation is for every pair for which $\alpha_{xy}$ was chosen, simultaneously.

Choose the product of commutators giving the desired form and use Chebotarev for its product with $g_0$, choosing a prime above the rational prime to realize the specified element. The resulting $q$ is silent and congruent to 1 modulo $7^n$. The power residues ensure that all primes of $(S_0)_f$ split in its degree-$7^n$ field. Thus (13) gives the required restriction on every $S_\chi$ up to scalar. We can repeat avoiding every previously chosen prime. Each directional calculation is unchanged on taking the product, since it specializes all other factors to the identity.

For (4) use the paired forms of §1 on $W$ and, if needed, pad to $t$ primes by any further such choices. For (2) use the two separate ternary forms there with $\Sigma$ empty. This proves both existence assertions.
