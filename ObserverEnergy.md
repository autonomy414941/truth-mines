# Local vacuum energy with a timelike multiplier and a separate time function

**Paper estimate.** We bound the spacetime curvature and its first two covariant derivatives using a unit observer and its first covariant derivatives. The observer need not be hypersurface orthogonal. No second derivative of the time function is needed. This matters in ExteriorDelay.md where it has two different smooth expressions joined on a characteristic interface, and the observer has to interpolate between different frames.

## 1. Setting

On a smooth four-dimensional vacuum spacetime let $T$ be a smooth future unit timelike field and $G=g+2T^\flat\otimes T^\flat$ the observer metric. Put
$$
      F_i=|\nabla^i W|_G,\qquad W=\operatorname{Rm}(g),\quad i=0,1,2 .
$$
Use Lorentzian volume, the same positive density as for $G$. On a region between levels $f_0$ and $f_1$ suppose $f$ is a future increasing temporal function, possibly continuous piecewise smooth across a smooth interface, with
$$
         c|X|_G\le df(X)\le C|X|_G\quad (X\text{ future causal}).       \tag{1}
$$
This is a uniform timelike margin on both sides. We use slabs with piecewise smooth spacelike levels as in the application, with the same interface trace. The future unit level normals have bounded $G$ norm. The estimates also work with Lipschitz spacelike graph levels and the corresponding almost everywhere inequalities.

Suppose $r=r(f)\ge1$, $|r'|\le C$, and
$$
            |\nabla T|_G\le C/r,\qquad
       I=\int_{f_0}^{f_1}r(z)^{-1}\,dz .
$$
Use a Lipschitz cutoff $0\le\phi\le1$ with compact support relative to the slab, zero near any side boundary and near its upper end, nonincreasing on future causal curves, with
$$
                       |d\phi|_G\le D/r,\qquad D\ge1 .              \tag{2}
$$
It may be nonzero at the lower end. Only the indicated support and neighborhoods of it matter. We use $dA$ for the induced three-volume on each spacelike level.

**Lemma.** Put
$$
 B=1+\int_{\{\phi>0\}\cap\{f=f_0\}}
         \left(F_2^2+r^2 F_0^5+r^{-1/2}F_1^{5/2}\right)\,dA
            + D^6\int_{\{\phi>0\}}r^{-9}\,d\mu .
$$
Then, with fixed constants independent of $I,D,B$,
$$
 \begin{split}
  &\sup_{z\in[f_0,f_1]}
    \int_{\{f=z\}}\phi^6\left(F_2^2+r^2 F_0^5+r^{-1/2}F_1^{5/2}\right)\,dA\\
  &\qquad+\int\phi^6\left(r^{-1}F_2^2+r^3F_0^6+F_1^3\right)\,d\mu
                         \le C_1 e^{C_1 I} B .                       \tag{3}
 \end{split}
$$
A bound for almost every level is sufficient, with the usual continuous interpretation on regular patches. The coefficients of $I$ are independent of pointwise curvature. The critical feature of (2) is that large cutoff derivatives enter the **additive** volume term. There is no factor $D$ in the exponent.

## 2. Spacetime interpolation with an exponential weight

For a constant $A\ge1$ to be fixed, set
$$
 w=\exp\left(-A\int_{f_0}^{f}r(z)^{-1}\,dz\right),\qquad
 \begin{array}{ll}
 U^6=\int w\phi^6 r^3 F_0^6,& V^3=\int w\phi^6 F_1^3,\\
 Z^2=\int w\phi^6 r^{-1}F_2^2,&
 X=(1+A+D)^6\int_{\{\phi>0\}} w r^{-9}.
 \end{array}
$$
Spacetime volume is understood. Let $B_0$ be 1 plus the initial integral in $B$. All terms are finite on this compact support. We claim
$$
                       U^6+V^3\le C(B_0+X+Z^2)                      \tag{4}
$$
with $C$ independent of $A$.

For $V^3$ integrate a derivative of $W$ by parts in **spacetime** against $w\phi^6 F_1$ times the remaining derivative, using $G$ to raise indices. This is the Lorentzian divergence theorem applied to the contracted vector. A derivative of $G^{\pm1}$ costs $C/r$, and $|d F_i|_G\le C(F_{i+1}+F_i/r)$ where used, by metric compatibility of $\nabla$ with $g$ and the observer bound. One can regularize the norm at its zeros. The weight derivative is at most $C A w/r$. Only the lower boundary contributes since the cutoff vanishes at the top. Its term $C F_0 F_1^2$ is bounded by $C(r^2 F_0^5+r^{-1/2}F_1^{5/2})$. Thus
$$
       V^3\le C\left(B_0+ U V Z+U V^2 X^{1/6}\right).                \tag{5}
$$
The two bulk products before Hölder are $w\phi^6 F_0 F_1 F_2$ and $C(1+A+D)w\phi^5 r^{-1}F_0 F_1^2$. In particular this avoids any tangential projection involving second derivatives of $f$.

For $U^6$ use $B_{\alpha\beta}=\nabla_\alpha T_\beta$, so the covariant curl in the first slot is $P_{\alpha\beta\gamma}=W_{\alpha\beta T\gamma}$ up to sign. In four dimensions $|P|_G$ controls $F_0$ in vacuum. In the adapted frame the purely spatial curvature has Ricci trace known from the components with a time index, and in dimension three this determines the spatial curvature. Test the curl against $w\phi^6 r^3 F_0^4 P$ with the $G$ contractions. The lower boundary costs at most $C r^2 F_0^5$ and the top gives zero. In the interior $|B|_G\le C/r$ and $|\nabla P|_G\le C(F_1+r^{-1}F_0)$ yield
$$
 \begin{split}
   U^6&\le C B_0+C\int w\left(\phi^6 r^2 F_0^4 F_1+
                         (1+A+D)\phi^5 r F_0^5\right)\\
      &\le C\left(B_0+U^4 V+ U^5 X^{1/6}\right).                    \tag{6}
 \end{split}
$$
These integrations use only first weak derivatives of the scalar weights. Internal boundary terms cancel between the two sides of a continuous piecewise smooth weight.

By (6) and Young, $U^6\le C(B_0+X+V^3)$. In (5), $U V Z$ and $U V^2 X^{1/6}$ are bounded by an arbitrarily small multiple of $U^6+V^3$ plus a fixed multiple of $Z^2+X$. Choose that small multiple after the constant from (6). This proves (4).


## 3. Closing the energy estimate

View $\nabla^2 W$ as a two-form in the first curvature pair with the derivative indices and the last curvature pair as spectators. Use the Maxwell energy current $J$ for this two-form with multiplier $T$, contracting spectators with $G^{-1}$. Concretely sum the negative mixed stress tensor applied to $T$ over a $G$-orthonormal basis of the spectator slots. This is future causal, with density $-g(T,J)$ comparable to $F_2^2$. Indeed each real two-form contributes energy $(|E|^2+|B|^2)/2$ and flux of norm $|E\times B|$ in the adapted frame. By (1), $df(J)$ and the future flux density on the levels are comparable to $F_2^2$.

Vacuum Bianchi supplies the two Maxwell equations for $W$ with spectator indices. Commuting two derivatives gives right sides bounded by $C F_0 F_1$, since the curvature commutator acts algebraically on a differentiated tensor or one derivative falls on a product of two curvature tensors. The Maxwell divergence identity thus gives
$$
                  |\operatorname{div}J|
                   \le C(r^{-1} F_2^2+F_0 F_1 F_2).                 \tag{7}
$$
The first term includes all derivatives of the multiplier and spectator contractions. This uses no derivative of the time function. In the divergence of $w\phi^6 J$ the derivative of $\phi$ gives a nonpositive term. The derivative of $w$ gives $-A w\phi^6 df(J)/r$. Integrating from the bottom to the top, with the future flux on the left, yields
$$
           c A Z^2\le C B_0+C Z^2+C U V Z
                     \le C'(B_0+X+Z^2)                             \tag{8}
$$
by (4). In this orientation the volume integral of a divergence is future outgoing positive flux minus initial positive flux. Fix $A$ large enough to absorb the last term on the right. The appearance of $A$ in $X$ has caused no dependence of $C'$ on $A$. We now have $U^6+V^3+Z^2\le C B$. Using (7) up to any intermediate level gives the same bound on its weighted top flux.

For the lower powers apply divergence to the currents
$$
          w\phi^6 r^2 F_0^5 T,\qquad w\phi^6 r^{-1/2} F_1^{5/2}T .
$$
The terms from differentiating $w,\phi$ have favorable sign. The remaining volume integrals are bounded respectively by $C(U^4 V+U^5 X^{1/6})$ and $C(V^{3/2} Z+ V^{5/2}X^{1/6})$, including the derivatives of the observer, $r$ and the norm factors. The initial costs are bounded by $C B_0$. This proves the two other weighted flux estimates. Removing $w$ gives (3).

## 4. A local pointwise consequence

Suppose near a point of interest the cutoff is one on a box of fixed positive size, with $G$ uniformly comparable to Euclidean metric, $f$ a graph time with uniformly spacelike levels and uniformly comparable level charts of fixed size. Suppose also $r\le P$ there, $P\ge1$. Then
$$
                      F_0\le C P^C e^{C I} B^C                     \tag{9}
$$
on a smaller box. Indeed on each such three-dimensional level, (3) gives $L^2$ bounds for $F_0,F_1,F_2$ of this size by Hölder and the fixed volume bounds. The scalar derivative inequalities for $F_1,F_0$ along the charts give an $L^6$ bound on $F_1$ by ordinary Euclidean Sobolev, and then $W^{1,6}$ and a supremum bound on $F_0$ by the same argument and embedding, using slightly smaller disks. The argument works on a Lipschitz graph across the interface, since the restrictions are continuous there with the indicated weak derivatives. Almost everywhere estimates give the full bound by continuity in spacetime. No derivative of the level charts above first order enters.
