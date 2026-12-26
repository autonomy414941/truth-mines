# Hybrid zero density for entire Euler products by reflection

## The theorem

Let $d\ge1$ be an integer. Fix multiplicative complex sequences $a,b$ with $a*b=\delta_1$ for Dirichlet convolution. Suppose that

$$
 b(p^k)=0\quad(k>d),\qquad
 \sum_{n\ge1}|a(n)|^2 n^{-1-h}<\infty\quad(h>0).
$$

The first condition gives local reciprocal polynomials of degree at most $d$. The second is equivalent by partial summation and positivity to $\sum_{n\le x}|a(n)|^2\ll_h x^{1+h}$ for all $h>0$.

Let $\mathcal X$ be any set of primitive Dirichlet characters, each taken at its own conductor $q_\chi$, including level one if desired. Use the unitary normalization and set $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$. For each $\chi\in\mathcal X$ let $\Lambda_\chi$ be entire and put

$$
 L_\chi(s)=\Lambda_\chi(s)Q_\chi^{-s/2}
            \prod_{j=1}^d\Gamma_{\mathbb R}(s+\kappa_{\chi,j})^{-1}.
$$

Assume the following standard analytic data.

* $0<Q_\chi\le A q_\chi^d$ for a fixed $A$. The shifts belong to a fixed finite set and have real parts greater than $-1/2$.
* $\Lambda_\chi(s)=\omega_\chi\overline{\Lambda_\chi(1-\bar s)}$ with $|\omega_\chi|=1$.
* Each $L_\chi$ has finite order, with individual growth constants. On $\Re s>1$ it is $\sum_{n\ge1}a(n)\chi(n)n^{-s}$.

**Theorem.** Fix $\sigma_0>3/4$ and $\varepsilon>0$. Uniformly for $T\ge2$ and $\sigma_0\le\sigma\le1$,

$$
 \sum_{\chi\in\mathcal X}
 \sum_{\substack{\Lambda_\chi(\rho)=0,\ \sigma\le\Re\rho\le1\\
                  q_\chi(1+|\Im\rho|)\le T}}
        \operatorname{ord}_\rho\Lambda_\chi
 \ll_{\mathcal F,\sigma_0,\varepsilon} T^{d(1-\sigma)+\varepsilon}.
 \tag{1}
$$

Here $\mathcal F$ denotes the fixed family. No twists or zeros in the specified range have to be discarded. The Lean theorem `TruthMines.Results.HybridDensity.hybridDensity` quantifies over every finite set of character and point pairs and sums the analytic orders at those points. For fixed $T$ only finitely many characters occur. Each completion is nonzero somewhere by the inverse series, so its zeros in the box are finite. The two formulations agree.

At $d=2$ the power is the density hypothesis exponent throughout the indicated range. The estimate also applies to one fixed function by taking only the level-one character. The loss $T^\varepsilon$ matters as $\sigma$ tends to one. This theorem gives neither a zero-free half-plane nor a result about central nonvanishing.

## Comparison and concrete instances

[Cossaboom, §4, Theorem 4.2 and (15)](https://arxiv.org/abs/2609.27715) gives, for **one** admissible degree-two function with coefficient moment of order at least $8/3$, powers $\frac52(1-\sigma)$ on $[7/10,4/5]$ and $2(1-\sigma)/\sigma$ on $[4/5,1]$, up to $o(1)$. On the common entire, unitary-shift class, (1) improves those powers for every fixed $3/4<\sigma<1$ and requires only the second moment. For example the powers at $\sigma=39/50$ are $11/20$ and $11/25$, respectively, before losses. The source also permits poles and a wider range of archimedean parameters. [Chen, Debruyne and Vindas, Theorem 1.1](https://arxiv.org/abs/2310.14797) give the density hypothesis for full-level holomorphic eigenforms for $\sigma\ge1407/1601$.

A concrete infinite family is given by the normalized weight-twelve eigenform $\Delta$ and all primitive Dirichlet twists. Here $a(n)=\tau_\Delta(n)n^{-11/2}$, the reciprocal factor at $p$ is $1-a(p)X+X^2$, $Q_\chi=q_\chi^2$, and the shifts are $11/2,13/2$. Deligne's bound gives $|a(n)|\le\tau(n)$, where $\tau$ is the divisor function. The standard twist functional equation gives exactly the completion above, since $\Gamma_{\mathbb C}(w)=\Gamma_{\mathbb R}(w)\Gamma_{\mathbb R}(w+1)$. More generally a fixed unitary cuspidal $\mathrm{GL}_2$ form over $\mathbb Q$, including a Maass form, supplies its twists of conductor prime to its level. The unramified factors at primes dividing the twisting conductor become one, the level is multiplied by $q_\chi^2$, and the archimedean character depends only on parity. Sections 3 and 4 of Cossaboom check the individual analytic conditions, including the shifts for an exceptional eigenvalue. These identifications use classical theory on paper. The formal theorem concerns the analytic class itself.

For completeness, the same argument on paper covers **all** primitive Dirichlet twists of each fixed unitary cuspidal $\pi$ on $\mathrm{GL}_d/\mathbb Q$, $d\ge2$. Here are the details of the finite decomposition needed at bad primes.

1. At each prime $p$ of the original level, the standard local factor depends on $(\ker N)^{I_p}$ in the Weil–Deligne parameter. The action of inertia on $\ker N$ has finite image. Only finitely many nontrivial inertia characters $\xi$ can give $(\ker N\otimes\xi)^{I_p}\ne0$, since their inverses must occur in this fixed representation. Under local reciprocity these restrictions specify primitive characters of $p$-power conductor. By the Chinese remainder theorem write $\chi=\theta\chi'$ with $\theta$ the product of exactly those exceptional ramified components. There are only finitely many possibilities for $\theta$, and the two conductors are coprime.
2. Fix $\theta$ and use the coefficients of $\pi\otimes\theta$. At every prime ramifying in $\chi'$ the twisted factor is one, by the choice above at bad primes and by unramifiedness of the base elsewhere. Unramified local twists give the usual coefficient multiplication, including at primes dividing the conductor of $\theta$. Thus the primitive standard series has precisely the required coefficients $a(n)\chi'(n)$. For fixed $\theta$ the map to $\chi'$ is injective and $q_{\chi'}\le q_\chi$.
3. [Humphries and Thorner, §3, (3.1)–(3.10)](https://arxiv.org/abs/2103.05634) give the local bounds, analytic conventions and conductor comparison. In particular $Q\ll_{\pi,\theta}q_{\chi'}^d$. A fixed imaginary norm twist merely translates the variable and the shifts. The order of the ordinary function follows from the completed order and the reciprocal gamma factors. For the second moment, at unramified primes the Cauchy identity expresses each Rankin–Selberg coefficient of the fixed base times its contragredient as a sum of squared Schur polynomials containing $|a(p^k)|^2$. Absolute convergence on the right of one suffices. At the finitely many remaining primes the bound $|\alpha_j(p)|\le p^{\vartheta_d}$ with $\vartheta_d<1/2$ gives convergence of each local squared series. Apply (1) to each of the finitely many bases and add.

For the hybrid comparison see [Lemke Oliver and Thorner, Corollary 1.4](https://arxiv.org/abs/1505.03122), which treats a rectangular range with an absolute constant times $d^4$ in the slope and has the additional virtue of a log-free estimate. The closest precursor of the correlation step is [B. Liu, Lemma 4.3](https://hexagonmath.org/abs/2612.04836v3), for all finite-order twists of a fixed infinite-order Hecke character modulo norm powers. It gives $C^{1-\sigma+\varepsilon}$ for fixed $\sigma>3/4$ in a number field. We use the same cancellation of the fixed coefficients in pairings. The argument below works with higher-degree coefficients, a single band stretching over the detector, and a simultaneous bound for reflected values that closes without estimates for separate dual polynomials.

## Coefficients and vertical bounds

Write $|a|$ for the pointwise absolute value. The local recurrence for $b(p^k)$ gives

$$
 |b|\le |a|^{*d}.
$$

Indeed for $1\le k\le d$ expand the inverse by ordered compositions of $k$ into positive parts. Extend each composition by trailing zeros to length $d$ and use $a(1)=1$. For $k>d$ use the local degree, then use multiplicativity. The second moment condition is stable under fixed convolutions. Apply Cauchy–Schwarz in the divisor sum,

$$
 |f*g|^2(n)\le\tau(n)(|f|^2*|g|^2)(n),
$$

then use $\tau(n)\ll_h n^{h/2}$ and the two convergent series with exponent $1+h/2$.

Set $b_X=b\,1_{n\le X}$, $c_X=a*b_X-\delta_1$ and $M_{\chi,X}(s)=\sum_{n\le X} b(n)\chi(n)n^{-s}$ for $X\ge1$. Then $c_X(n)=0$ for $n\le X$ and

$$
 E_h(c)=\sum_{n\ge1}|c(n)|^2n^{-1-h}\ll_h1
 \qquad(c=a\text{ or }c_X)
 \tag{2}
$$

uniformly in $X$, by domination by $|a|*|b|+\delta_1$. Both $a,b$ have absolutely convergent series to the right of one by Cauchy–Schwarz. In particular $|M_{\chi,X}(s)|\ll X^2$ on $\Re s\ge0$, and the two inverse series give $|L_\chi(2+it)|\asymp1$ uniformly.

For $s=u+it$ and $-1\le u\le1/4$, reflection gives

$$
 |L_\chi(s)|\ll [q_\chi(1+|t|)]^{d(1/2-u)}
                 |L_\chi(1-\bar s)|.
 \tag{3}
$$

For each shift the numerator gamma has real argument bounded away from zero. Shift the denominator gamma by the recurrence once in its ordinary gamma argument to treat negative shifts. Stirling's ratio estimate then costs $(1+|t|)^{1/2-u}$ per shift, with bounded heights covered by continuity of reciprocal gamma. From (3) at $u=-1$ and absolute convergence at $u=4$, apply Phragmén–Lindelöf to $L_\chi(s)/(s+2)^{2d}$ on this strip. The individual finite-order condition suffices, and the uniform boundary bounds give

$$
 |L_\chi(s)|\ll [q_\chi(1+|t|)]^{2d}
 \qquad (1/8\le u\le4).
 \tag{4}
$$

Let a list of $J$ zeros $\rho_j=\beta_j+i\gamma_j$ as in (1) include each occurrence at most as often as its multiplicity. In this region $L_\chi$ and $\Lambda_\chi$ have the same orders. For one character, apply Jensen at $2+it$ with radii $29/16$ and $15/8$ to any nonempty window $|\gamma_j-t|\le1$. The inner disc contains these zeros, the outer one lies in (4), and $q_\chi(1+|t|)\ll T$ for a nonempty window. This gives $O(\log T)$ occurrences. Summing over windows yields

$$
 \sup_j\sum_{\ell:\chi_\ell=\chi_j}(1+|\gamma_j-\gamma_\ell|)^{-2}
       \ll_h T^h .
 \tag{5}
$$

## The correlation estimate

Take $0<\eta\le1/16$ with $\alpha=3/4+2\eta\le\sigma_0$ and $(d+5)\eta\le\varepsilon$. Set

$$
 k=3d+5,\quad e=\eta^2/64,\quad D=d/2+\eta,\quad
 V_Y(n)=(1-n/Y)_+^k,\quad H_{X,Y}=V_Y-V_X .
$$

The input on degree one is the proved theorem `poleFreeLFunction_ne_zero` in `TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.ZeroFree`. Only finite-order Dirichlet characters occur in this input. We explain the required uniform quantitative consequence. For any character $\psi$ modulo $m\le T^2$, including imprimitive ones, and $0<\nu\le1$,

$$
 |L(s,\psi)|\ll_{\eta,\nu} T^\nu V,\qquad
 1/2+\eta\le\Re s\le1-\eta,\quad |\Im s|\le3TV,\quad V\ge1 .
 \tag{6}
$$

Remove the principal pole by multiplying by $s-1$ in the principal case. Denote the resulting function by $f$. In the open disc of radius $3/2$ about $c=2+i\Im s$, take $g=\log(f/f(c))$ vanishing at $c$, using the degree-one theorem. On the disc of radius $1/2$, absolute convergence and the Euler inverse bound give $\Re g\ll1$. On the full disc $\Re g\ll\log(10TV)$ by polynomial growth. For example one can sum by parts the periodic coefficients after subtracting their mean, whose partial sums are $O(m)$, and handle the mean by the pole-removed zeta estimate. Borel–Carathéodory bounds $|g|$ on radii $1/4$ and $b$, where $r=3/2-\eta<b<3/2$, by constants and $O_b(\log(10TV))$ respectively. Apply the maximum principle to $g(z)/(z-c)^l$ on this annulus. On radius $r$ the outer contribution has a factor $(r/b)^l$, so a fixed large $l$ gives $|g|\le C_{\eta,\nu}+\nu\log(10TV)$. Undoing the pole removal costs a bounded ratio $|c-1|/|s-1|$, giving (6).

For any common shift $v\in\mathbb R$ set $s_j=b_j+i(\gamma_j+v)$, where $\alpha\le\beta\le b_j\le1$. For $1\le X\le Y$ and either coefficient choice in (2) we claim

$$
 \left(\sum_j\left|\sum_n c(n)\chi_j(n)n^{-s_j}H_{X,Y}(n)\right|\right)^2
 \ll J\left(J X^{-\eta}T^{2e}
              + Y^{2+\eta-2\beta}T^\eta\right).
 \tag{7}
$$

In fact the $X$ used in $c_X$ can be chosen independently of the lower cutoff here. Choose unit phases to realize the sum of absolute values. Split the weight as two square roots, place $c(n)n^{-(1+\eta)/2}$ in one vector and the phase-weighted sum of $\chi_j(n)n^{(1+\eta)/2-s_j}$ in the other. By Cauchy–Schwarz and (2) it suffices to sum the absolute values of the pairings of the latter rows. For a pair $j,\ell$ write

$$
 w=s_j+\overline{s_\ell}-1-\eta,\qquad
 \psi=\chi_j\overline{\chi_\ell}\pmod {q_j q_\ell}.
$$

Thus $1/2+2\eta\le\Re w\le1-\eta$, $|\Im w|\le2T$, independently of $v$. The pairing is

$$
 \frac{1}{2\pi i}\int_{(2)}
 (Y^z-X^z)K_k(z)L(w+z,\psi)\,dz,\qquad
 K_k(z)=\frac{k!}{z(z+1)\cdots(z+k)} .
$$

This is the Mellin formula for the difference of the two Riesz weights. Move to $-\eta$. The singularity at zero is removable. On the new line use (6) with $\nu=2e$ and $V=1+|\Im z|$ to obtain $O(X^{-\eta}T^{2e})$. The same elementary polynomial growth bound used above and the kernel decay justify moving the contour. A pole at $1-w$ occurs only for a principal quotient, exactly when the primitive characters coincide by uniqueness of primitive induction. Its residue in absolute value is bounded by

$$
 \ll_\eta Y^{2+\eta-2\beta}(1+|\gamma_j-\gamma_\ell|)^{-2},
$$

since the residue of the imprimitive principal function is at most one and $\Re(1-w)\ge\eta$. This treatment keeps all missing Euler factors. Summing with (5) proves (7).

## Closing the estimate by reflection

Suppose $J\ge T^{d(1-\sigma)+\varepsilon}$, and take

$$
 X=T^{\eta/16},\qquad Y=T^D,\qquad V=1+|v|,\qquad Y_v=(TV)^D,\qquad
 m=e+D(\sigma-\alpha).
$$

The margins are

$$
 X^{-\eta}T^{2e}=T^{-2e},\qquad
 D(2+\eta-2\sigma)+\eta\le d(1-\sigma)+\varepsilon-2e.
$$

For the second inequality the excess over $d(1-\sigma)$ is
$\eta[1+2(1-\sigma)+D]$, at most $(d+2)\eta$. Hence (7) at $s_j=\rho_j$, with $c_X$ and $\beta=\sigma$, gives

$$
 \sum_j\left|\sum_n c_X(n)\chi_j(n)n^{-\rho_j}V_Y(n)\right|
 \ll JT^{-e}.
 \tag{8}
$$

Here the lower weight contributes zero by the support of $c_X$. Use (7) again at the common real part $\alpha$, with $a$ and cutoffs $1,Y_v$. Since $V_1$ vanishes on positive integers, $D(2+\eta-2\alpha)\le 2d$ and
$D(2+\eta-2\alpha)=D(2+\eta-2\sigma)+2D(\sigma-\alpha)$, we get

$$
 \sum_j\left|\sum_n a(n)\chi_j(n)n^{-\alpha-i(\gamma_j+v)}V_{Y_v}(n)\right|
 \ll JT^m V^{2d}.
 \tag{9}
$$

Write $u=1-\alpha$. For $G=L_\chi$ or $L_\chi M_{\chi,X}$ let $P_G(s;Z)$ be its Dirichlet series smoothed by $V_Z$. For $\alpha\le\Re s\le1$ Mellin inversion and a contour shift give

$$
 P_G(s;Z)=G(s)+\frac{1}{2\pi i}
            \int_{(u-\Re s)} Z^z K_k(z)G(s+z)\,dz .
 \tag{10}
$$

Only the pole at zero is crossed. The new real part is in $[-7/8,-1/2]$, so the kernel is $O_k((1+|\Im z|)^{-k})$ there. Bound (4) and the finite mollifier bound justify this shift since $k=3d+5$.

Define the finite quantity

$$
 B=\sup_{v\in\mathbb R}
       (1+|v|)^{-2d}\sum_j |L_{\chi_j}(\alpha+i(\gamma_j+v))|.
$$

Finiteness follows from (4). The key is to keep all ordinates together when reflecting the error in (10). By (3) and $q_j(1+|\gamma_j+v+t|)\le TV(1+|t|)$,

$$
 \sum_j |L_{\chi_j}(u+i(\gamma_j+v+t))|
 \ll (TV)^{d(\alpha-1/2)} B V^{2d} (1+|t|)^{3d}.
 \tag{11}
$$

Use (10) at the points of (9) with $Z=Y_v$. After division by $V^{2d}$ the total contribution of the integrals is at most a constant times

$$
 Y_v^{1-2\alpha}(TV)^{d(\alpha-1/2)} B
   =(TV)^{\eta(1-2\alpha)}B\le T^{-e}B .
$$

Taking the supremum gives $B\ll JT^m+T^{-e}B$ with a constant independent of $T$ and of the sample. For sufficiently large $T$ this absorbs to

$$
 B\ll JT^m .
 \tag{12}
$$

Finally use (10) for $G=L_{\chi_j}M_{\chi_j,X}$ at $\rho_j$ with $Z=Y$. Each $G(\rho_j)$ is zero. Even though the contours have varying real parts, all arguments of $G$ after translation have real part $u$. By (11) at $v=0$, (12) and the mollifier bound, the sum of absolute values of these smoothed polynomials is

$$
 \ll Y^{1-\alpha-\sigma} X^2 T^{d(\alpha-1/2)} B
 \ll JT^{-e},
$$

because

$$
 D(1-\alpha-\sigma)+\eta/8+d(\alpha-1/2)+m
       =\eta(1-2\alpha)+\eta/8+e\le-e .
$$

Their coefficients come from $\delta_1+c_X$. By (8) this forces $J V_Y(1)\ll JT^{-e}$, impossible for large $T$ since $V_Y(1)\to1$. For bounded $T$ one can enlarge $T$ to the fixed threshold and use $0\le d(1-\sigma)+\varepsilon\le d+\varepsilon$. This proves (1).

## Formal scope

The statement and proof are in `TruthMines/Results/HybridDensity`. The proof derives (6) from the finite-order theorem in the library. It uses no zero-location hypothesis on the input family. The examples and historical comparisons above are mathematical context outside the formal claim. The proof uses the strict margin $\sigma_0>3/4$ at the displaced pair integral. Replacing this by the endpoint, removing the additive $\varepsilon$, or passing to ideals of arbitrary number fields requires additional work.
