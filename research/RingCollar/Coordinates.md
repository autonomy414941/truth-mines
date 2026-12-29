# Two regular radial variables and the separated symbol

The geometric input in this file is the exact **reference ring**. Use the conventions and formula for $\mathcal X,\mathcal Y$ in [Rings §§1,4](../TimelikeTubes/Rings.md) from the [Pomeransky–Sen'kov metric](https://arxiv.org/abs/hep-th/0612005) and [Durkee, §3.2](https://arxiv.org/abs/0812.0235). Set
$$
   0<a<1,\quad \lambda=2a,\quad\nu=a^2,\quad
   d=1-a^2,\qquad G(x)=(1-x^2)(1+ax)^2,\qquad
   t=y_{\rm ring}+1/a .
$$
In this file $t$ denotes a **radial** variable, positive on the exterior. Write $y_{\rm ring}=Y$. On the principal region with momenta $(0,k,l)$ for the original stationary and angular coordinates, the principal quadratic form $g^{-1}$ multiplied by $R^2 H(x,Y)/(x-Y)^2$ is
$$
 d^2\big(G(x)p_x^2+a^2(Y^2-1)t^2 p_t^2\big)
              +\mathcal X(x;k,al)+\mathcal Y(Y;k,al).              \tag{3}
$$
Here $R>0$ is the ring scale. The last two arguments are $u,v$ in Rings. In particular the two angular momenta are in the order $\phi,\psi$ there. We use the separated **principal symbol** only. No separation of the full wave equation is needed.

## 1. The radial potential

The two horizon angular velocities have ratio $\Omega_\phi/\Omega_\psi=(1+a^2)/(2a)$ with $\Omega_\psi\ne0$. The cut field is $S=-\Omega_\phi\partial_\phi-\Omega_\psi\partial_\psi$, and its annihilator is given by $al=-(1+a^2)k/2$. With this substitution, direct simplification of the function in Rings gives
$$
\begin{aligned}
 \mathcal Y(Y;k,al)
 &=\frac{-d(1+a^2)^2 k^2}{4a^2(Y^2-1)}
       \left(a^4Y^2+2a^3Y+4a^2Y^2-4a^2-2aY-Y^2\right),\\
 \frac{\mathcal Y(Y;k,al)-\mathcal Y(-1/a;k,al)}{d^3}
 &= V(t) k^2,\qquad
       V(t)=\frac{(1+a^2)^2t^2}{4d(Y^2-1)} .                      \tag{4}
\end{aligned}
$$
The value at the horizon is the removable limit. At $x=-a$,
$$
  \frac{\mathcal X(-a;k,al)+\mathcal Y(-1/a;k,al)}{d^3}
            =-k^2/4 .                                             \tag{5}
$$
Thus positivity of the limiting angular form is unavailable. The radial derivative in (4) is strictly positive everywhere in $-1/a<Y<-1$ for $k\ne0$, since $(Y^2-1)-tY=-1-Y/a>0$. The quadratic vanishing of $V$ in (4) will be used without dividing by a momentum.

## 2. Angular shift and normalization

Write the original coordinates as $(t_{\rm old},\alpha_{\rm old})$, with $\alpha_{\rm old}=(\phi,\psi)$, and let $\widehat\alpha=\alpha_{\rm old}+S t_{\rm old}$ denote corotating angles, viewing constant torus fields as vectors of angular speeds. By [Chruściel–Cortier–García-Parrado, §4.1, pp. 33–36](https://arxiv.org/abs/0911.0802) a smooth horizon chart uses $t,x$ and $(v,\theta)$ defined by
$$
     t_{\rm old}=v-a_0/t+a_1\log t,\qquad
     \widehat\alpha=\theta+B\log t,
           \qquad B=b^\phi\partial_\phi,\quad b^\phi=\pm1 .        \tag{6}
$$
Use the choice regular at the future horizon. The constants $a_0,a_1$ are fixed by (6) and regularity. Our computations of signs below also identify the leading time coefficient by comparison with the normalized Gaussian coordinates. In this chart the generator is $\partial_v$ and $T=\partial_v+S$. The statement at axes uses the usual smooth polar interpretation, with $\phi$ the collapsing angle on the cut and $\psi$ the noncollapsing one. Translations of either angle are smooth rotations there.

Choose an invariant cut and reslice to constant first trace as in [Cut](../IntrinsicJets/Cut.md). The recutting is still invariant by the two rotations by uniqueness up to a constant. Identify the cut by $(x,\theta)$. Gaussian null coordinates based on this cut are equivariant for both rotations and the generator, since their null geodesics are intrinsic to that choice. In particular the reference stationary spatial coordinates on the quotient by $T$ are $(r,\omega)$ at $u=0$ and $(t,x,\theta-Sv)$ at $v=0$. Choose the additive shift of the angular identification on the quotient so that the limiting map of cuts is the identity. More explicitly, if the cut is $v=f(x)$, use $\omega=(x,\theta-Sf(x))$ on it. This is equivariant and smooth. The field $K$ is a constant torus element, since its commuting compact isometry closure with the two rotations has rank at most two as in [Degenerate collar](../DegenerateCollar/README.md).

Use the normalized Gaussian variable $\rho=r/\Gamma$, with $s=-\log\rho$, and let $Z$ denote the field $K/c$ or its Lie action. At the horizon
$$
                      t=L(\omega)\rho+O(\rho^2),\quad L>0 .
$$
This follows from transversality and choice of side. In fact $L$ is constant. To see it, compare the inverse pairing of $d(-\log t)$ with $dx$ in the two coordinates, at zero stationary momentum. In (3) this pairing is zero. In normalized Gaussian coordinates the inverse on these two invariant differentials has limit, up to a positive scalar,
$$
                    Z(x)-a_*(d\log L,dx),\qquad
                    a_*=\Gamma\gamma_*^{-1}/c .
$$
Indeed the leading mixed coefficient with $ds$ is $Z$ on invariant coordinates and the pure angular coefficient is $a_*$. The singular mixed term with $S$ vanishes on both differentials. The changes of $x$ from its value on the initial cut are smooth and $O(\rho)$ with cylinder derivatives. Since $Z(x)=0$ and $L$ is invariant, positive definiteness gives $L$ constant on the open orbit interval, hence everywhere.

Set
$$
 \sigma=-\log t+\log L+f_0(t),\qquad
 \frac{d\sigma}{dt}=-\frac1t\sqrt{\frac{d}{a^2(Y^2-1)}},
 \qquad f_0(0)=0,\quad w=e^{-\sigma}.
$$
Here $f_0$ is smooth since $a^2(Y^2-1)=d$ at zero. Let the new cut variables be
$$
               \omega'=(x,\theta-Sv+B f_0(t)).
$$
These are coordinates on the quotient by $T$, used as a change of variables on the slice $u=0$. They obey
$$
   \sigma=s+O(\rho),\quad \omega'=\omega+O(\rho),\quad
              t=Lw+O(w^2).
$$
All changes apart from the common logarithm are smooth up to zero, equivariant under the torus, and invertible there in the $w,\rho$ variables. The same holds near the axes using the smooth cut. For tensor components at $(\sigma,\omega')$ use the pullback between cut tangent spaces given by the map $\omega'\mapsto\omega(\sigma,\omega')$ at fixed $\sigma$. This is a smooth invertible bundle map tending to identity. It intertwines the Lie actions. The transformation thus defined from the reference will be used unchanged on all unknowns.

## 3. The full stationary angular form

In the singular original coordinates one has
$$
   \omega'_{\rm ang}=\alpha_{\rm old}+S(-a_0/t+a_1\log t)
                                      +B(\sigma-\log L).
$$
Divide (3) by $d^3$. With $p_\sigma$ the new momentum, radial normalization gives exactly
$$
     (p_\sigma+n+\beta(t)m)^2+
       \frac{G(x)}d p_x^2+
             \frac{\mathcal X(x;k,al)+\mathcal Y(Y;k,al)}{d^3},
       \quad
       \beta(t)=\partial_\sigma(-a_0/t+a_1\log t),                 \tag{7}
$$
where $n=b^\phi k$, $m=-\Omega_\phi k-\Omega_\psi l$. They are independent linear functions of the angular pair. In normalized Gaussian variables the stationary symbol with coefficient one on $p_s^2$ is
$$
     p_s^2+2p_s\big(\xi(z)+d_g^{-1} e^s m/c\big)+a_g(\xi,\xi),
$$
where $z,d_g,a_g$ are respectively $z,d,a$ of [Critical](../Critical/README.md). The coefficient on the purely angular part is smooth. Under the change above the coefficient on $p_\sigma^2$ is $1+O(w)$, since $S\sigma=0$. The singular mixed coefficient transforms with the same leading term, and the bounded mixed coefficient on $\xi(S)=0$ has limit $\xi(Z)$. Therefore
$$
      \beta(t)=e^\sigma/c+O(1),\qquad Z=B+\zeta S                \tag{8}
$$
for a real constant $\zeta$. This also identifies the relative sign of $m,n$ required in the theorem. The second relation follows from the equality on the annihilator and constant torus coefficients. The $O(1)$ in (8) extends smoothly in $w$.

Write $q_*=a_*-Z^2$ on **all** cut covectors. The coefficient after the square in (7) has the decomposition
$$
       q_*+V(t)n^2+2C_1(t)nm+C_2(t)m^2+m\,\xi(W_0),             \tag{9}
$$
where
$$
    C_1(t)=-e^\sigma/c+O(1),\qquad
    C_2(t)=-(e^\sigma/c)^2+O(e^\sigma).                         \tag{10}
$$
To check the orders, the transformed **total** purely angular symbol has bounded coefficients, since the singular mixed term acts on new angular variables through their $O(w)$ radial derivative. When $m=0$ its limit is $a_*$. Subtraction of the square in (7) therefore gives the two leading singular terms indicated by (8) and (10), and on $m=0$ it gives the limiting form $q_*$. The radial variation at $m=0$ is exactly (4). In particular (5) applies to $q_*$, with $p_x=0$ and $m=0$.

One must allow the final term in (9), with $W_0$ a fixed smooth invariant cut field, possibly with a meridional component. To obtain it subtract from $\mathcal Y/d^3$ its constant Laurent coefficient in $w$, representing all other terms by $V,C_1,C_2$ as above. The remaining time-independent form agrees with $q_*$ on the annihilator by the preceding limit. Its difference therefrom is smooth on the entire cut, since one can compute it at a fixed positive radius after subtracting smooth torus forms, and is divisible by the linear function $m$ with a smooth invariant quotient. For example split covectors using the smooth invariant one-form $S^\flat/|S|^2$. This proves (9)–(10), with $C_1+e^\sigma/c$ bounded smooth in $w$, and $w(C_2+(e^\sigma/c)^2)$ bounded smooth as well.
