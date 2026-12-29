# A regular angular turning level on the balanced ring

Use the coordinates and metric identities in [Rings §§1, 4](../TimelikeTubes/Rings.md) with length scale one. Write $a_0=16321/10000$ and let
$$
 q(x,y,a)=\mathcal X(x)+\mathcal Y(y),\qquad
             (u,v)=(1,-a/3)
$$
in those formulas. Thus $q$ is the norm squared of $d\phi-a\,d\psi$ up to the positive factor
$$
 g^{-1}(d\phi-a\,d\psi,d\phi-a\,d\psi)
      =\frac{(x-y)^2}{H(x,y)}q(x,y,a) .
$$
The stationary angular inverse form refers to covectors killing $T$. It is the angular submatrix of the inverse spacetime metric.

## 1. Signs

Take $|a-a_0|\le10^{-5}$ and the rectangle
$$
   -0.39\le x\le -0.29,\qquad -2.31\le y\le -2.11 ,
$$
with all endpoints exact rationals. It is exterior since $1+\lambda y+\nu y^2$ and its derivative are strictly positive at the left $y$ endpoint. On this rectangle we have
$$
 \begin{gathered}
 H(x,y)>0,\qquad H(y,x)<0,\qquad q_a<-3,\\
 q_{xx}>1,\qquad q_{yy}>1/2,\quad q_{xy}=0,\\
 q(-0.34,-2.21,a)<-1/4000,\qquad q|_{\partial\mathrm{rectangle}}>1/1000.
 \end{gathered}                                                    \tag{5}
$$
Here and in [certify.py](certify.py) one can verify each strict inequality by clearing the denominator with its sign tested separately. On each unit box in affine variables write the resulting polynomial as $\sum_i c_i t^i$, multidegree $n$. The coefficients
$$
              \sum_{i\le j} c_i\prod_l
                       \binom{j_l}{i_l}/\binom{n_l}{i_l}
$$
are all strictly positive for $0\le j\le n$. For the edge tests subdivide the free base coordinate and the slope each into four equal pieces first. Otherwise one box suffices. These are the coefficients in the tensor Bernstein basis, a nonnegative partition of unity. The metric and angular formula follow from [Durkee, §§2–3](https://arxiv.org/abs/0812.0235), with the determinant and separation verified in [the earlier checks](../TimelikeTubes/check.py).

Let $D=\{q(\cdot,\cdot,a_0)<0\}$ inside the rectangle, adjoining the boundary when discussing a closed disc. This is strictly convex with regular analytic boundary by (5). The stationary field is spacelike there by $-H(y,x)/H(x,y)>0$. The angular inverse form is Lorentzian, since the orbit block is Lorentzian and $T$ spacelike. These signs hold on a neighborhood of the closed rectangle.

## 2. Levels reaching the interior

For the last mode in [Interior](Interior.md) we also use the bottom of this family of wells. We use a wider interval of slopes to reach the minimum without changing the specified pocket. Put
$$
               a_-=1.6319,\qquad a_+=1.63211 .
$$
On this whole slope interval the derivative, Hessian and edge bounds in (5) still hold. At $a_-$ we have $q>0$ throughout the rectangle. To verify the latter without subdividing a small minimum, use $z_0=(-0.34,-2.21)$ and the lower bound $D^2 q\ge I/2$. Then $q(z,a_-)\ge q(z_0,a_-)-|\nabla q(z_0,a_-)|^2>0$ by completing the square. The last subtraction is checked over the rationals in the script. Thus there is a unique $a_*\in(a_-,a_0)$ with $\min q(\cdot,a_*)=0$. The minimum is at an interior point $z_*$ and has positive Hessian.

On all of $\overline D$ and a slightly larger disc defined by a slope between $a_0$ and $a_+$ there is a unique analytic root $a=\sigma(x,y)$ in that interval $[a_-,a_+]$ by strict monotonicity. Use
$$
                s=a_0-\sigma(x,y),\qquad s_*=a_0-a_*>0 .
$$
The maximum $s_*$ occurs just at $z_*$. On $s<s_*$ the levels are regular circles, by the same convexity and implicit differentiation. The maximum is nondegenerate. Integrating the positive base gradient of $s$ divided by its squared norm transports an analytic periodic parameter $z$ from $s=0$ to any compact annulus avoiding $z_*$. This gives analytic orthogonal base coordinates $(s,z)$ there. An initial analytic parameter is furnished, for example, by radial angles from $z_*$ in the plane of the rectangle. All coefficient bounds in an annulus are uniform on a slightly larger one.

For an integral orbit frequency $p=(m,-k)$ with $k/m=a_0-h$, $h$ near zero, the stationary scalar wave equation on $b(s,z)\cos(p\cdot\alpha)$ reduces, after multiplication by the spacetime volume density, to
$$
       \partial_s(A_1 b_s)+\partial_z(A_2 b_z)
                             -m^2(h-s)C(s,z,h)b=0 .              \tag{6}
$$
Here $A_1,A_2$ are the volume density times the respective positive inverse base coefficients. The function $C>0$ is analytic, since $q(a_0-h)=(h-s)\int_0^1(-q_a)(\sigma+t(s-h))\,dt$. Include the remaining positive factors in $C$. All three coefficients are uniformly positive and have analytic extensions to fixed complex neighborhoods on a fixed closed collar. The factor $h-s$ is exact on the whole circle. The argument uses neither a replacement of $C$ by a constant nor separation of the base variables in the wave equation.
