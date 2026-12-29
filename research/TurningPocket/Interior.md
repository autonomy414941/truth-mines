# Closing the source-free example on the disc

Use the construction (12)–(14) of [Switch](Switch.md). For any fixed integer $l\ge0$ and tolerance $\epsilon>0$ we make the total angular inverse change arbitrarily small in $C^l$ on the compact spatial region. All choices may depend on $l,\epsilon$. This implies the desired sequence by taking $l\to\infty$ and $\epsilon\downarrow0$. The final metric change has the same convergence by (14). Take the initial index $j_0$ large enough to make the tail cost smaller than $\epsilon/4$ and the starting level $s_{j_0}$ as close to zero as required. The last mode is used up to an interval about $s_{j_0}$ where it is the only one, uncut with positive amplitude.

We specify a mode for the center, describe how to join it to a positive exact mode on a fixed intermediate annulus, and then show that the latter mode can be reached from $s_{j_0}$. In this section an angle-independent mode equation for frequency $p$ is
$$
        (\Delta_b-Q_p)a=0,\qquad Q_p=g^{-1}(p\cdot d\alpha,p\cdot d\alpha),
$$
where $\Delta_b$ is the base divergence operator with orbit-spacetime density inherited from $g$. It is elliptic on the entire disc in the original $x,y$ coordinates. Derivatives of the amplitudes are taken in regular coordinates throughout.

## 1. A concentrated mode at the center

Use the unique minimum $a_*,z_*$ and the slightly larger disc $D'$ in [Region](Region.md). For a positive integer $m$ put $p_m=(m,-\lfloor a_* m\rfloor)$. For all large $m$, the potential $Q_{p_m}$ on $D'$ satisfies
$$
     c m^2 |X-z_*|^2\le Q_{p_m}(X)
              \le C(m^2 |X-z_*|^2+m),\qquad X=(x,y).
$$
Indeed the potential at the limiting slope has a unique quadratic zero with a positive definite Hessian, and the rounding error increases it by at most $C m$ by the strict slope sign. Take the first Dirichlet eigenpair
$$
   (-\Delta_b+Q_{p_m})b_m=\lambda_m b_m,\qquad
         \max b_m=1,\qquad b_m>0\ \text{inside }D' .
$$
Use the density defining $\Delta_b$. Then $0<\lambda_m\le C m$ by a smooth test supported on scale $m^{-1/2}$ at $z_*$. This uses only the Rayleigh quotient and the ordinary first eigenfunction theorem. At its maximum $Q_{p_m}\le\lambda_m$, so that point is within $C/\sqrt m$ of $z_*$. All fixed derivatives on compact subsets of the interior of $D'$ grow at most polynomially in $m$ by interior elliptic estimates on balls of radius $1/m$.

For the two switches in this last step, nearly constant values of the leading decay exponent around a curve are important. Use the quadratic part $Q_2$ of $Q_{(1,-a_*)}$ at $z_*$. Choose the positive quadratic form $S(X-z_*)$ such that
$$
                   |dS|^2_{g_{\rm base}(z_*)}=Q_2 .
$$
For example in linear coordinates orthonormal at $z_*$ take half the quadratic form with matrix the positive square root of the matrix of $Q_2$. Thus
$$
 \big||dS|^2_{g_{\rm base}}-Q_{(1,-a_*)}\big|\le C S^{3/2},
                     \qquad Q_{(1,-a_*)}\asymp S .
$$
Fix a sufficiently small $0<\eta<1/20$, then take $\rho>0$ sufficiently small depending on $\eta$. On $m^{-1/2}\le S\le4\rho$, put $L_m=\Delta_b-Q_{p_m}+\lambda_m$. For either sign of $\alpha$ one has
$$
 \frac{L_m e^{m\alpha S}}{e^{m\alpha S}}=
    m^2\big((\alpha^2-1)Q_{(1,-a_*)}+O(S^{3/2})\big)+O(m)
$$
for bounded $\alpha$. Thus $e^{\pm m(1-\eta/4)S}$ are supersolutions and $e^{-m(1+\eta/4)S}$ is a subsolution there, for all sufficiently large $m$. The zeroth order coefficient of $L_m$ is strictly negative. On the inner boundary $b_m\ge\exp(-C m^{3/4})$ by a chain of $O(m^{3/4})$ interior Harnack balls of radius comparable to $1/m$ from the maximum. The constants per ball are uniform by rescaling the equation.

Write $a_\pm=1\pm\eta/4$. By comparison at both boundaries we obtain
$$
 e^{-C m^{3/4}}\left(e^{-m a_+ S}-e^{-4m a_+\rho}\right)
       \le b_m\le e^{-m a_-(S-m^{-1/2})}+e^{-m a_-(4\rho-S)} .
$$
The subtraction of a positive constant helps the subsolution inequality. Set $I_1,I_2$ to be thin closed annuli with $S/\rho$ within $\eta/8$ of $1-\eta,1-5\eta$ respectively. For the rescaled positive amplitude $b_m^*=e^{(1-3\eta)m\rho} b_m$ these bounds imply
$$
           b_m^*\le e^{-\eta m\rho}\quad\text{on } I_1,             \tag{15}
$$
$$
           b_m^*\ge e^{\eta m\rho}\quad\text{on } I_2 .             \tag{16}
$$
On both annuli every fixed derivative of order $i$ costs at most $C_i m^i$ times the value at the point by Harnack and interior elliptic estimates on scale $1/m$. No norm constraint on the solution in the central disc is needed.

## 2. The final changes

Suppose a fixed mode of frequency $p_B$ has been obtained with positive amplitude throughout the region from slightly before $I_1$ through slightly beyond $I_2$, with no other mode or change present there. Require its direction to be distinct from $(1,-a_*)$. All constants depending on this already chosen mode are fixed when $m$ is sent to infinity.

Before $I_1$ insert an angular inverse correction
$$
                   H_c=-\zeta(S)\lambda_m X_m\otimes X_m ,
$$
where $X_m$ is the constant angular vector with $p_B(X_m)=0$, $p_m(X_m)=1$. Here $\zeta$ increases smoothly from zero to one in the inward direction, with its transition in a pure annulus of the $p_B$ mode near $S/\rho=1-\eta/2$, strictly before $I_1$. Use $\zeta=1$ through the center. This change is $O_l(1/m)$ in every fixed norm by $X_m=O(1/m)$. It has zero effect on the $p_B$ mode, and where $\zeta=1$ the center mode is now exact since the stationary equation gains $+\lambda_m$ on this mode. The volume compensation (14) does not change these facts.

Turn on the center mode inside $I_1$, leaving the other one unchanged, then turn off the other mode inside $I_2$. The errors are just the cutoff derivatives on the respective modes. Apply (12) twice. In the first transition the numerator errors are exponentially small with all fixed derivatives by (15), and the uncut amplitude is fixed positive. In the second the uncut amplitude is exponentially large by (16) and the weak amplitude and errors are fixed. Derivatives of the reciprocal of the large amplitude cost at most polynomial factors times that reciprocal by the relative derivative estimate. The angular vector costs are polynomial. All changes can therefore be made smaller in total than $\epsilon/4$ by the last choice of $m$. Beyond $I_2$ use the pure center mode, smooth in the original base coordinates. This closes the disc **without any scalar potential**.

## 3. Reaching the intermediate annulus

We now justify the assumption of §2. Take two distinct rational slopes just below $a_*$ but strictly above $a_-$ of Region. They can be chosen with positive $Q_p$ everywhere on $D'$ by the strict slope sign. Use integral representatives $p$ and frequencies $N p$ with arbitrarily large positive integer $N$. Alternate the two directions, so the direction always differs from that of the preceding mode. They differ also from the last mode of the tail.

On any closed annulus with a smooth foliation by regular levels we can pass from an existing pure positive mode on an arbitrarily short open interval about a level $\xi=b$ of the inward increasing parameter $\xi$ to an exact positive mode on an interval extending a **uniform** distance farther inward. Work on a slightly larger compact annulus. For the new direction take the signed distance $F$ from this level, positive inward, in the base Riemannian metric $Q_p g_{\rm base}$. It satisfies
$$
                        |dF|_{g_{\rm base}}^2=Q_p.
$$
There is a common tubular width $\delta>0$ for the smooth levels in the compact family and for the two choices of direction. This follows from smooth dependence in the normal exponential map, uniform invertibility at the zero section and compactness, including injectivity after shrinking. The derivative $\partial_\xi F$ is bounded above and below by positive constants in a uniform smaller tube since it has those bounds at the central level.

On $|F|<\delta$ solve the coercive Dirichlet problem for $\Delta_b-N^2 Q_p$ with data $e^{NF}$ on both boundary circles. The positive amplitude $A_N$ satisfies
$$
          e^{(N+C)F-C\delta}\le A_N\le e^{(N-C)F+C\delta}           \tag{17}
$$
for fixed sufficiently large $C$ and $N>C$. Indeed the operator on $e^{\lambda F}$ divided by that exponential is $(\lambda^2-N^2)Q_p+\lambda\Delta_b F$, so the displayed functions give the two comparison signs and the boundary inequalities. Thus $A_N\asymp e^{NF}$ uniformly. On a smaller tube interior estimates on scale $1/N$ give $|D^i A_N|\le C_i N^i A_N$ by (17) and the bounded first derivatives of $F$.

Choose the two transitions strictly within the given pure interval, one at a fixed negative distance in $\xi$ from $b$ and one at a fixed positive distance. The distances can be arbitrarily small but are independent of $N$. Turn on $A_N$ first, where $F$ is uniformly negative, and turn off the previous mode where $F$ is uniformly positive. Formula (12) and (17) make both changes exponentially small with all fixed derivatives as $N$ grows, with constants allowed to depend on all previous choices. The usable interval of $A_N$ beyond the switches has a uniform positive length even if the starting pure interval was short. One can put the switches within one eighth of a common available length and place the next central level half that length farther inward.

For the **last** such mode take the central curve $S=\rho$ of the distance construction. Its usable tube after switching includes $1-6\eta\le S/\rho\le1-\eta/3$, provided $\eta$ is chosen sufficiently small, independently of all sufficiently small $\rho$. Indeed rescaling $X-z_*=\sqrt\rho\,Y$ gives a fixed ellipse in a metric converging smoothly, after a constant rescaling, to a positive constant metric. Both available rational directions have this property. The regular normal tube has a uniform positive rescaled radius by the same compactness argument. Take the last two transitions close enough to $S=\rho$ to finish before $S/\rho=1-\eta/3$. In (17) only for this last mode one may take the constants and width depending on the fixed $\rho$. This gives the single positive mode required throughout §2, including the turn-on of the angle-independent change.

To reach the last central curve, join the initial level $s=s_{j_0}$ to the ellipse $S=\rho$ by interpolation of the radial functions of these two curves about $z_*$. Both curves are strictly convex with $z_*$ inside and the latter lies strictly in the former by the choice of $\rho$. The initial curve can be taken in the open pure interval at the end of the tail. The radial functions give a smooth nested foliation with nonzero transverse derivative, extendible slightly past both endpoints. Apply the uniform distance construction along this compact foliation with equally spaced levels sufficiently close together. There are finitely many levels. The first switches are as close to the initial level as needed, all subsequent ones lie in disjoint small bands in the pure regions, and the last central level is exactly the chosen ellipse. There is no need to continue a distance function beyond its smooth tube.

Allocate less than $\epsilon/4$ in total to these finitely many steps by choosing the integer frequencies successively large, with the previously fixed amplitudes allowed in the constants. Then choose the center frequency as in §2. All corrections are supported on the indicated compact disc and are smooth through its boundary. Together with the tail estimate this proves (1) with arbitrarily small change through the prescribed fixed order.
