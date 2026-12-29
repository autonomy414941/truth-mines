# Exact stationary separation and the horizon conditions

## 1. The two new coordinates

Use the metric, angular order and polynomials of [Rings §§1,4](../TimelikeTubes/Rings.md), with length scale $R$. In particular
$$
 d=1-ab,\qquad G(x)=(1-x^2)(1+ax)(1+bx),\qquad
 D=x-y,\qquad -1<x<1,\quad -1/a<y<-1 .
$$
The orbit block has determinant $R^4 G(x)G(y)/(d^2D^4)$ and the spacetime density is $R^4 H(x,y)/(d^3D^4)$. For integer labels $(k,l)$ write $\Phi=e^{i(k\phi+l\psi)}u(x,y)$. Multiply $-\Box_g$ on this mode by $R^2 H/(d^3D^2)$. The resulting expression on $u$ is
$$
  -\frac{D^2}{d}\left[\partial_x(D^{-2}G(x)\partial_x)
                      -\partial_y(D^{-2}G(y)\partial_y)\right]
       +\frac{\mathcal X(x;k,\sqrt\nu l)+\mathcal Y(y;k,\sqrt\nu l)}{d^3}.
                                                                    \tag{2}
$$
All signs here use $G(y)<0$. There is no differentiation of the shift in the angular block because of the block form and the Killing coordinates.

Set
$$
 \begin{aligned}
 X&=(x+a)/(1+ax),& v&=-(1+ay)/(y+a),& F&=1+vX,\\
 q&=(a-b)/d,& z&=1-q(a+1/a),& p&=z+q^2=(1-aq)(1-q/a),\\
 P&=(1-X^2)(1-qX),& Q&=v(v+q)(1-v^2).
 \end{aligned}
$$
This takes the base onto $(-1,1)\times(0,1)$ and $v=0$ is the horizon. The transformations are smooth with nonzero derivatives through the endpoints. Direct differentiation gives
$$
  \frac{dx\,dy}{D^2}=\frac{dX\,dv}{F^2},\qquad
 G(x)X_x^2=dP,\qquad -G(y)v_y^2=dQ.
$$
Use $u=F f$. The differential expression on $f$, after dividing by $F$, is
$$
   -\partial_X(P\partial_X)-\partial_v(Q\partial_v)-qX+2v^2+qv.
$$
Indeed the added potential is $-(vP'+XQ')/F+2(v^2P+X^2Q)/F^2$. Thus there is exact separation for **all** stationary characters. In the old coordinates one can use $D$ as prefactor since $F/D$ is a product of one-variable functions. The ansatz without this factor would leave mixed coefficients.

For future reference, the angular potential in (2) is real, and the part depending on $X$ has poles $k^2(1\mp q)/(2(1\mp X))$ at the two axes, with smooth remainders. This follows by substitution, or from the smooth polar metric at those axes. The natural angular realization is the finite-energy one on $L^2(dX)$, with the bounded branch at a zero label. It has a complete orthonormal eigenbasis, as detailed in [Crossings §2](Crossings.md). Projection of $f$ onto any eigenfunction gives an ordinary equation $-(Q f_i')'+V_i(v) f_i=0$ with real potential. On compact interior radial intervals this projection and angular integration by parts are justified by smoothness at the axes. For a scalar with several characters apply torus averaging against a character first. This commutes with the equation and retains smoothness and decay.

## 2. Horizon flux

Use the horizon coordinates of [Chruściel, Cortier and García-Parrado Gómez-Lobo, §§4–4.1](https://arxiv.org/abs/0911.0802). The angular velocities in their (4.6)–(4.7) give the ratio $h$ in the [statement](README.md), and $\Omega_\psi\ne0$. Write
$$
                 \omega_H=k\Omega_\phi+l\Omega_\psi.
$$
Near the future horizon the change from the old angles to the smooth ingoing angles on a stationary mode consists of a radial phase. More precisely, $f=e^{i\theta(v)}w$ with $w$ smooth in $v$ up to zero, with the usual polar dependence in $X$. Smooth terms in $\theta$ may be included in $w$. The following facts are sufficient.

* If $q>0$, the singular term is $c\omega_H\log v$ for a nonzero real constant $c$.
* If $q=0$, it is $c_1\omega_H/v+(c_2\omega_H\pm k)\log v$, with $c_1\ne0$. This is also (6) of [Coordinates](../RingCollar/Coordinates.md), using $v$ as a smooth defining function. The additional shift by one unit of $\partial_\phi$ in the logarithm matters.

Suppose first that $\omega_H\ne0$. The imaginary part of the equation (2) paired with $\bar u$, integrated across $X$, gives constancy of
$$
                  \int_{-1}^1 Q\,\operatorname{Im}(\bar f\partial_v f)\,dX .
$$
This is the spatial current across the $v$ level up to a fixed nonzero factor, since $F$ is real. The current vanishes by decay at infinity. Here are details near the only missing corner. In the asymptotically flat coordinates of [§5.3 of the same paper](https://arxiv.org/abs/0911.0802) with radius $\rho$, the stationary operator on the end is uniformly elliptic, with Euclidean second-order part up to $O(\rho^{-2})$ and first-order coefficients $O(\rho^{-3})$, also with scaled derivative control. The positive function $\rho^{-2}-\rho^{-3}$ is superharmonic sufficiently far out, since the four-dimensional Euclidean Laplacian contributes $-3\rho^{-5}$. Comparison for both signs of the real and imaginary parts, with an additional arbitrarily small constant at the far boundary, gives $u e^{i(k\phi+l\psi)}=O(\rho^{-2})$. Scaled interior estimates give gradient $O(\rho^{-3})$. The flux through a large sphere vanishes in the limit. Apply the stationary divergence theorem between the level and that sphere. There is no axis boundary term, by smoothness.

Now $Q\theta'$ tends to a nonzero constant, and $Q\partial_v w\to0$. Hence $\int |w(0,X)|^2\,dX=0$. For a projected component $w_i$ the equation is
$$
 -(Qw_i')'-2iQ\theta' w_i'+
 \big(V_i+Q(\theta')^2-i(Q\theta')'\big)w_i=0 .                   \tag{3}
$$
The last coefficient is smooth up to zero. In fact the change to smooth angles and division by $F$ conjugates the whole stationary operator, with smooth nonzero normalizing factor at the horizon. Apply it to a radial constant in these coordinates at an interior $X$. This removes all poles of the radial zeroth-order term, which is independent of $X$. Projection only changes a finite constant. If a first nonzero term $v^n$ with $n\ge1$ existed in $w_i$, the coefficient at order $v^{n-1}$ divided by that term's leading coefficient would be
$$
             -n^2 Q'(0)-2in\lim_{v\to0} Q\theta',
$$
which cannot vanish. Thus $w_i$ is flat. Multiply (3) by $e^{2i\theta}$ and integrate the derivative of $e^{2i\theta}Qw_i'$ from zero. Since $Q\gtrsim v^2$ one obtains
$$
               v |w_i'(v)|\le C_i\sup_{0\le r\le v}|w_i(r)|.
$$
Taking the supremum with weight $v^{-N}$ after integrating once more gives a factor $C_i/N<1$ for large fixed $N$. This proves vanishing, followed by ordinary uniqueness through the full interval. All projected components vanish.

## 3. The locked problem

For $k=l=0$ integration of (2) gives zero gradient. At infinity use the same flux estimate for the real energy pairing, and at the horizon the radial flux vanishes by smoothness and $Q(0)=0$. Decay excludes the constant. Now take $\omega_H=0$ and $k\ne0$, so $l=-hk$. With
$$
 U(X)=\frac{1-qX}{1-X^2}
        +\frac{(q+zX)^2-z^2(1-qX)^2}{(1+z)^2(1-qX)},\qquad
 W(v)=h^2\frac{v(v+q)}{1-v^2}-p\frac v{v+q},                       \tag{4}
$$
the angular potential of (2) is $k^2(U+W)$. To check, insert $\sqrt\nu l=-kb(1+a^2)/(a+b)$ into the rational functions in Rings. Substitute $x=(X-a)/(1-aX)$ and $y=-(1+av)/(v+a)$. The differences $\mathcal X/d^3-k^2U$ and $\mathcal Y/d^3-k^2W$ are constants adding to zero, as verified by [polynomial cancellation](check.py). This includes $q=0$ on $v>0$. The equation is
$$
 \begin{split}
  (A+B) f&=0,\\
  A&=-\partial_X(P\partial_X)-qX+k^2U,\qquad
  B=-\partial_v(Q\partial_v)+v(2v+q)+k^2W.                          \tag{5}
 \end{split}
$$

For $q=0$, $W$ is regular at zero. Each projected component has regular singular equation and is $v^{\pm ik}$ times a smooth function. The indicial equation is $\sigma(\sigma+1)=A_i-k^2$, where $A_i$ is its real angular eigenvalue. The imaginary part at $\sigma=n\pm ik$ is $\pm k(2n+1)\ne0$ for every integer $n\ge0$. Thus the smooth factor is flat. The argument after (3) still applies since $Q(\theta')^2$ and $(Q\theta')'$ are bounded. This proves the extremal exclusion. For $q>0$ there is **no** singular angular phase for a locked character. Thus a smooth solution selects the bounded horizon branch. Its other endpoint conditions and the converse construction are given in [Crossings](Crossings.md).
