# Two limits of the zero set

## 1. Geometric spacing at fixed angular data

Fix the labels and index $i$ with $\delta=\sqrt{\Delta_i}>0$. In the radial equation at energy $-A_i(z)$ use
$$
  M=\log(1/q),\quad s=-\log v,\quad t=\log(v/q)=M-s,\qquad
  K=(1-v^2)(1+q/v),\quad V=v(2v+q)+k^2W+A_i(z).
$$
Here $s$ and $t$ are both radial variables. Denote the radial factor by $u$. For $f=\sqrt v\,u$ its equation is
$$
          -(K f_s)_s + H f=0,\qquad H=V+K/4-K_s/2 .               \tag{10}
$$
In coordinate $t$ the same equation holds with $H=V+K/4+K_t/2$. This follows directly from the substitution in the last section of [Crossings](Crossings.md). On the interval $\log 2\le s\le M$ one has
$$
        |K-1|+|H+\delta^2|\le C(e^{-s}+e^{-t}),\qquad K\ge 3/4.   \tag{11}
$$
Use $A_i(z)-\Lambda_i=O(q)$, $p-1=O(q)$ and $v/(v+q)=(1+e^{-t})^{-1}$. Constants in §1 may depend on $k,l,i$.

Take the real solution regular at $v=1$, positive with leading coefficient one in $(1-v)^{|l|/2}$, and use increasing $s$ for its angle $\alpha(s)$. Separately take the real solution regular with value one at $v=0$, and use increasing $t$ for its angle $\beta(t)$. Both angles are defined on the interior by
$$
      (f,K f'/\delta)=R_0(\sin\theta,\cos\theta),\qquad R_0>0
$$
in the increasing variable, with the lifts starting in $(0,\pi)$ near the respective endpoints. Neither vector can vanish. At a zero of $f$ the angle crosses a multiple of $\pi$ upwards, since
$$
       \theta'=\frac{\delta}{K}\cos^2\theta-\frac{H}{\delta}\sin^2\theta .
$$
In particular $|\theta'-\delta|\le C(e^{-s}+e^{-t})$ on (11).

We justify the limiting phases as $q\downarrow0$. On compact $s$ intervals inside $(0,\infty)$ the outer solution and angle converge to those of (10) with $q=0$ and $p=1$. In the inner problem use $\xi=v/q=e^t$ before passing to the limit. Its leading coefficient for $u$ is $\xi(1+\xi)(1-q^2\xi^2)$, and the bounded potential converges on fixed compact $\xi$ intervals to
$$
                   \Lambda_i-k^2 \xi/(1+\xi).
$$
The horizon branch has value one, and in defining its angle one may multiply the inner $f$ by $q^{-1/2}$ so it becomes $\sqrt{\xi}\,u$. Hence $\beta$ converges on compact $t$ intervals as well. For both assertions the regular endpoint series have a common small interval of convergence. After removing the indicated positive power or using the bounded branch, the recurrence denominators at order $n\ge1$ are a nonzero leading factor times $n(n+|l|)$ at the outer end or $n^2$ at the inner end. Coefficients after division by the nonvanishing analytic factor have uniform geometric bounds on their Taylor coefficients. Substitution in the recurrence and majorization by $C^n$ with sufficiently large $C$ give uniform convergence and a uniform positive interval for the normalized branch. Ordinary continuous dependence away from the endpoint then applies, including to the angle lifts.

It follows that there are finite constants $c_o,c_i$ such that
$$
   \alpha(M/2)=\delta M/2+c_o+o(1),\qquad
   \beta(M/2)=\delta M/2+c_i+o(1).
$$
Indeed first stop at any fixed large value $B$ of the respective variable. The integrated error beyond $B$ up to $M/2$ is bounded by $C(e^{-B}+e^{-M/2})$, by (11). The limiting angles have integrable derivative errors on their tails by the same estimate.

At a zero of the separated eigenvalue sum, the two solutions are proportional. At the midpoint the momenta in their angle definitions have opposite orientations. Thus the two angles sum to an integer multiple of $\pi$. The multiple is $j+1$ for a radial eigenfunction of index $j$, by counting zeros from both ends. If the midpoint is a zero, count it just once. We conclude
$$
   \delta\log(1/q_{ij})=\pi(j+1)-c_o-c_i+o(1).
$$
Since $1-z=qL$ and $L\to2h$, this proves the stated spacing with positive constant $2h\exp((c_o+c_i-\pi)/\delta)$.

## 2. Density for growing labels

The sign condition in the [statement](README.md) is open by evaluation at one point. It holds near the extremal end of every fixed $h>1$ curve, since at $q=0$ one has $U(0)=3/4$ and $W(v)\to-1$ as $v\downarrow0$. First fix a small positive $v$ and then take $z$ close to one.

Fix a rational $h>1$ and a point of its curve in this region. Choose interior coordinates $X_0,v_0$ with $U(X_0)+W(v_0)<0$. Select real $\xi,\eta$ so that
$$
     P(X_0)\xi^2+Q(v_0)\eta^2+U(X_0)+W(v_0)=0 .
$$
For each large allowed $k$, multiply the plane wave with phase $k(\xi X+\eta v)$ by a smooth compactly supported bump dilated to radius $k^{-1/2}$ about this point. Normalize in $L^2$. Its image under (5) has norm $O(k^{3/2})$. The constant quadratic part cancels, coefficient variation costs $O(k^2 k^{-1/2})$, one derivative on the bump costs $O(k^{1/2})$ before pairing with one phase derivative, and the remaining terms cost $O(k)$. All estimates are on an interior compact set. The product eigenbasis gives a sum $A_i+B_j$ within $O(k^{3/2})$ of zero. In a fixed neighborhood along the same curve, (8) bounds the rate of decrease of the sum divided by $p$ below in magnitude by $c k^2$. It must cross within distance $O(k^{-1/2})$, as asserted. The indices here may depend on $k$. Finally use openness and the coordinates (6) to approximate irrational values of $h$ by rationals within the negative region.
