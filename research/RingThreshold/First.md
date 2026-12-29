# The first crossing

## 1. A necessary condition for any crossing on the positive side

Let a sequence of kernel elements be as in [Concentration](Concentration.md), including the possibility of equality $z=z_c$. In its notation let $t\to t_0$. Write the nonzero strong limit on the rescaled plane as $R_0 A$, with $A$ an $L^2$ screen field. We claim
$$
                           \mathcal H_{t_0} A=0 .                 \tag{14}
$$
For any compactly supported smooth screen field $a$ take $f=R_0 a$ and test the local equation by
$$
                          f-d G_0 L_1 f .
$$
For large $k$ this test is inside the region with no cutoff error. Apply $L$ to the test by symmetry. The terms of order $1,d$ vanish by (10) of [Oscillator](Oscillator.md), and at order $d^2$ its projection is $M_t f$. Divide by $d^2$ and take the limit using strong convergence. Only the projection survives against $R_0 A$. This proves (14) by (13).

The scalar oscillator in each direction has eigenvalues $(2j+1)d_i$ by the Hermite basis. One can test (14) against the products of these functions with the constant polarization vectors using cutoffs tending to one, since the tests and their derivatives decay rapidly. By (4) of [Orbit](Orbit.md), necessarily
$$
              0=(2n_1+1)d_1+(2n_2+1)d_2+D t_0+m\omega,
       \quad n_1,n_2\ge0,\quad m\in\{-4,-2,0,2,4\}.              \tag{15}
$$
In particular $t_0\le t_*$ with equality only for the common ground state and $m=-4$. At equality the space of limiting functions is a single complex line. There is a positive gap between $t_*$ and every other possible $t_0$. Equation (2) and $d_1+d_2\le2\omega$ give $t_*>0$.

## 2. Constructing a crossing

Take $t=t_*$, $a$ the Gaussian ground state in the polarization $m=-4$, and $f=R_0 a$. Put
$$
         f_1=-G_0 L_1 f,\qquad
         f_2=-G_0 (L_1 f_1+L_2(t_*) f) .
$$
They are Schwartz functions. For $f+d f_1+d^2 f_2$ the expansion (8a) has no terms of order $1,d,d^2$. Indeed $P_0L_1 P_0=0$, the last complementary part cancels by construction and the projected coefficient vanishes by $M_{t_*}f=0$. Apply the fixed spatial cutoff after undoing the dilation. All scaled errors remain $O(d^3)$ in $L^2$ by the Taylor estimate, including cutoff errors. The resulting field $u$ with the angular exponential has $\|u\|_0\asymp 1$ and $\|u\|_1\asymp k$. Since $L$ represents $\epsilon^2 b_z$ and the dual norm gains $k^{-1}$ by (3) of [Spaces](../RingPerturbations/Spaces.md), we obtain
$$
               \|B_z u\|_1\le C d^3 \|u\|_1,\qquad z=z_c-t_*/k .
$$
Choose a compact parameter interval with $z_c$ in its interior to apply [Crossing §1](../RingPerturbations/Crossing.md). Thus there is an actual kernel at a parameter within $O(k^{-3/2})$ of $z_c-t_*/k$. It lies strictly below $z_c$ and above $z_-$ for large $k$.

## 3. Simplicity and the higher harmonics

Fix a closed neighborhood of $t_*$ with positive endpoints small enough to miss every other value in (15). For all sufficiently large $k$ there is at most one crossing there in the scaled parameter, counted with multiplicity. Otherwise take a sequence with two such parameter and kernel pairs. By (15) both scaled parameters converge to $t_*$. Normalize the vectors in the same fixed scaled first norm, which is equivalent on kernels to normalization in the order zero norm by (3) and (10) of RingPerturbations. After a subsequence their nonzero limits belong to the same complex line. By the last paragraph of Concentration, the two sequences are proportional up to an error tending to zero in the scaled first norm, with a constant nonzero factor along this subsequence.

At equal parameters choose two orthogonal vectors to get an immediate contradiction. At different parameters $z,w$ write the respective vectors as $u,v$. Then in the fixed first norm
$$
             \left\langle u,\frac{B_z-B_w}{z-w}v\right\rangle_1=0
$$
by symmetry and the two kernel equations. After multiplying by $\epsilon^2$, replace the difference quotient by $B_z'$ with an error tending to zero. This uses the uniform bound on two form derivatives in [Spaces](../RingPerturbations/Spaces.md). Replace $v$ by its constant nonzero multiple of $u$ at cost $o(1)$. This contradicts (12) of [Sign](../RingPerturbations/Sign.md) on the normalized kernel element. This proves the assertion, including simplicity.

No earlier zero can occur for large $k$. Such a sequence would have scaled parameters at least as large as the ones in §2, and by compactness and (15) they must converge to $t_*$. This contradicts uniqueness in the chosen neighborhood. At the actual crossing a kernel for a higher harmonic would have scaled parameter $mk(z_c-z_k)$ with $m\ge2$, whose limit inferior is at least $2t_*$. The boundedness and limit test in §1 apply also to varying $m$, giving the same contradiction. The proof even gives the error $O(k^{-3/2})$ in (1) after the leading term. Transversality, horizon regularity, decay and exclusion of pure gauge are those of RingPerturbations.
