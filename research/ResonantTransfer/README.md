# A forced higher harmonic in a stationary vacuum slab

This paper argument concerns a proposed mechanism for loss of rotation across a stationary, timelike interface. The problem is that two short waves can feed a longer wave with a much larger rate of normal growth. Keeping just the preferred output in each pair can give a putative infinite cascade. We test that step in a vacuum slab. All assertions below refer to Taylor coefficients in **two independent incident amplitudes**, at fixed finite order and then high frequency. They concern the metric satisfying all components of the Einstein equations. They do not give an expansion of an arbitrary smooth symmetry defect.

## 1. Slab and labels

Use the Ricci-flat metric
$$
 g_0=(1+s)^4(ds^2+dx^2+dy^2)-(1+s)^{-2}d\theta^2+(dt+2d\theta)^2, \tag{1}
$$
with $t$ real, $(\theta,x,y)$ of period $2\pi$, $s>-1/2$. This is locally the product of a spacelike line with the Kasner solution in spacelike proper distance $(1+s)^3/3$ and exponents $(-1/3,2/3,2/3)$. The stationary translation $T=\partial_t$ is spacelike, although $dt$ is temporal. Thus this is a model in the interior of an ergoregion. It has no asymptotically flat end or black-hole horizon.

Write $\mu=(1+s)^2$, $v=(1+s)^6-1$. Choose a point $s_*$, use signed outward proper distance $\rho$ with $d\rho=\mu\,ds$ and $\rho(s_*)=0$, and write a star for evaluation there. Work on a fixed interval $[-l,R]$ in $\rho$ with $l,R>0$. Write $g_0=d\rho^2+h_0$, with $h_0$ a constant-coefficient Lorentzian metric on each slice.

Take two independent integral frequencies $k_i=(m_i,n_i)$ in the three angles, $m_1 m_2<0$, such that in an orthonormal Euclidean frame $e_1,e_2$ in the $x,y$ plane
$$
 n_i=\sqrt{1+v_*}\,m_i e_1 + A_i e_2,\qquad A_i>0 .
$$
For a label $\alpha=(i,j)$ of nonnegative integers with $|\alpha|=i+j>0$, sum $k,m,n,A$ with multiplicities $i,j$, e.g. $k_\alpha=i k_1+j k_2$. The basic labels are $(1,0),(0,1)$. Set $a_\alpha=A_\alpha/\mu_*$ and
$$
 p_\alpha=h_0^{-1}(k_\alpha,k_\alpha)
   =\mu^{-2}(A_\alpha^2-(v-v_*)m_\alpha^2),\qquad
 q_\alpha=\sqrt{p_\alpha},\qquad
 \theta_\alpha(\rho)=\int_0^\rho q_\alpha(\sigma)\,d\sigma . \tag{2}
$$
Here $k_\alpha$ denotes also the tangential covector annihilating $T$. Use $q,\theta$ only on intervals with positive radicand. All labels have $q_\alpha(0)=a_\alpha$, additive at zero. Write $\theta_1,\theta_2$ for the input phases.

## 2. The transfer theorem

Fix a mixed target $\nu=(i,j)$, $i,j>0$, with $p_\nu>0$ through $R$. A proper sublabel has $0<|\alpha|<|\nu|$ and $\alpha\le\nu$ componentwise. Assume either
$$
 \frac{|m_\nu|}{A_\nu}<\frac{|m_\alpha|}{A_\alpha}
 \quad\text{for every proper sublabel}, \tag{3}
$$
or the following less discrete condition. Assume $i,j$ are coprime and
$$
 A_\alpha A_\nu-(v-v_*)m_\alpha m_\nu>0
 \quad(0\le\rho\le R)
 \quad\text{for every proper sublabel}. \tag{4}
$$
The proper sublabels need not have positive radicands up to $R$.

Use real vacuum families $g=d\rho^2+h$ near $g_0$, independent of $t$, with parameters $z_1,z_2$. Let $\lambda\to\infty$ through the positive integers. Take the Fourier coefficient of the Taylor coefficient $[z_1^{\alpha_1}z_2^{\alpha_2}]h$ at angular label $\lambda k_\alpha$, denoted $h_\alpha$. Taylor coefficients are divided by the multi-index factorial. We impose the following incident data on the left slice.

* At each positive order $\alpha$, only frequencies $\lambda(b_1 k_1+b_2 k_2)$ with $|b_i|\le\alpha_i$ occur. This ensures that the coefficients $h_\alpha$ at the positive extreme labels form a closed triangular system, even for real waves.
* At the input labels $h_i,\dot h_i/\lambda$ on the left are
  $$
   e^{\lambda\theta_i(-l)}
    \big((H_i^-,q_i(-l)H_i^-)+O(\lambda^{-1})\big).
  $$
  Dots denote $\partial_\rho$. Each $H_i^-$ is transverse and trace free for $k_i$ with respect to $h_0(-l)$, meaning $H_i^-(k_i^\sharp,\cdot)=0$ and $\operatorname{tr}_{h_0}H_i^-=0$. Require the nonzero component specified below.
* For higher labels through $\nu$, $h_\alpha,\dot h_\alpha/\lambda$ on the left are
  $O(\exp(\lambda(i'\theta_1(-l)+j'\theta_2(-l))))$ for $\alpha=(i',j')$. This includes the corrections from the constraints. All constants are allowed to depend on the fixed labels and interval.

The free input tensors can be prescribed arbitrarily. [Construction](Construction.md) proves that such real families exist on the full interval, with a parameter neighborhood which can shrink with $\lambda$.

Transport the input $H_i^-$ by the growing linear system (5) of [Propagation](Propagation.md) to $H_i^*$ at zero. It is an isomorphism on the transverse trace-free spaces. With
$$
 L=d\theta+\sqrt{1+v_*}\,e_1\cdot (dx,dy),\qquad
 c_\alpha(H)=\frac{H(L^\sharp,L^\sharp)}{a_\alpha^2}, \tag{5}
$$
using $h_0(0)$ to raise indices, require $c_i(H_i^*)\ne0$ for both inputs. This is a single open nonvanishing condition on each polarization.

**Theorem.** Under the above assumptions, for $N=|\nu|$,
$$
 \lambda^{-(N-1)/2}e^{-\lambda\theta_\nu(R)}
       (h_\nu(R),\dot h_\nu(R)/\lambda)
    \ \longrightarrow\ (H,q_\nu(R)H),\qquad H\ne0 . \tag{6}
$$
The limiting tensor is transverse and trace free at $R$. The corresponding coefficient of $R_{\rho a\rho b}$, divided by an additional $\lambda^2$ with the same normalization, tends to $-q_\nu(R)^2 H_{ab}/2$ in the convention $R_{\rho a\rho b}=-\ddot h_{ab}/2+(\dot h h^{-1}\dot h)_{ab}/4$. In particular the growth occurs in curvature as well.

## 3. Proof and interpretation

1. [Construction](Construction.md) treats the constraints, existence on a fixed slab and the exact highest-label equations.
2. [Propagation](Propagation.md) gives the spectral projection, its transport and the treatment of purely parallel inputs. The latter uses the normal vacuum equation in addition to the tangential evolution.
3. [Transfer](Transfer.md) proves (6). A projected mixed coefficient is a negative square times the two incident components. At the saddle every binary tree contributing to this component has the same phase and sign after removing the common product of input amplitudes. Higher direct nonlinearities are lower order in the shrinking interaction interval. A uniform gap for proper sublabels after changing the exponential weight controls the part beyond the saddle, including their turning points.
4. [Consequences](Consequences.md) deduces a two-input cost inequality and treats an explicit order-thirteen harmonic. [Exact checks](check.py) cover curvature, projections, the frequency inequalities and a finite tree calculation.

The model, the issue of a competing harmonic and the pointwise polarization product are motivated by [earlier calculations on the real-rate tree](https://github.com/autonomy414941/truth-mines/blob/b15d669c1e344fe4d1b7845d149afca10616db3a/research/ring-spin/kasner_tree.py) and [the five polarizations](https://github.com/autonomy414941/truth-mines/blob/b15d669c1e344fe4d1b7845d149afca10616db3a/research/ring-spin/resonance_polarization.py). Here the aim is to track the full finite-order coefficient, including the sum over interaction histories, in actual vacuum families. This uses a spatially homogeneous background and two isolated input labels. No finite-order theorem here excludes other incident waves, cancellations between different amplitude orders in a single solution, or long cascades without uniform control of their individual coefficients.

For comparison, [Golat–Lim–Rodríguez-Fortuño](https://arxiv.org/abs/1903.09690) discuss the polarization of linear evanescent gravitational waves. [Touati](https://arxiv.org/abs/2206.12318) constructs high-frequency vacuum families in a geometric optics regime with a null dust background. The calculation here concerns high-frequency growth in a spacelike normal direction at fixed amplitude order on the Kasner product. It does not assert stability of a nonlinear geometric optics expansion at fixed amplitude. See also the [direct numerical check](Consequences.md#3-numerical-check-independent-of-the-limiting-recurrence).
