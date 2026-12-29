# Prescribed equal-charge exteriors with a uniformly bounded critical norm

**Paper argument for audit, 29 December 2026.** We give an annular construction using [Mao–Oh–Tao (MOT), Theorem 1.7 and Remark 1.9](https://arxiv.org/abs/2308.13031). This is a strengthening, in the subcritical range, of the same-charge approximation in §5 of [charge-closure.md](charge-closure.md). There is no use of the projected inverse or the long-annulus contraction of [critical-ends.md](critical-ends.md). A useful feature here is a bound at weight one independent of how far out the replacement is performed, even when the two leading tails differ by a large amount. No Baire density assertion at that weight follows.

## Statement

Use $p_{m,\sigma}$ and the ADM vector $Q=(E,P)$ of the charge note. A vacuum end in this note is a smooth solution on some marked exterior of $\mathbb R^3$ with $p_{m,1}(g-e,k)$ finite there for all $m$. It need not have a specified complete filling. Dilation is $a_\lambda=(g(x/\lambda),\lambda^{-1}k(x/\lambda))$.

**Theorem 1.** Let $a,b$ be vacuum ends of the *same* future timelike ADM vector $Q$. Fix $m<\infty$ and $p>1$. For all sufficiently large $L$ there are $\lambda_L=1-O(L^{-1})<1$ and a smooth vacuum end $c_L$ such that
$$
 \begin{split}
     c_L&=a_{\lambda_L}\quad(r<2L),\qquad c_L=b\quad (r>L^p),\\
    p_{m,1}(c_L-a)&\le C_{m,p},\\
    p_{m,\sigma}(c_L-a)&\le C_{m,p} L^{\sigma-1} \qquad(0<\sigma<1).
 \end{split}                                                        \tag{1}
$$
The inner assertion is on the common domain, which may start at a larger fixed radius than the original end. For complete data $a$ on the marked $\mathbb R^3$ the whole interior may be retained as $a_{\lambda_L}$. The resulting data are then complete and positive. All estimates at a fixed finite order are uniform in $L$. No uniform claim over $m$ is needed. If $t_m(a-b)>0$ the critical norm of the difference is also bounded below by $t_m(a-b)$.

More generally, instead of $a_\lambda$ one can use a smooth family $a[\lambda]$ on a common end with charge $\lambda Q$, uniform original-weight bounds through sufficiently many fixed orders, and $p_{m,1}(a[\lambda]-a[1])\le C|1-\lambda|$, with $a[1]=a$. It is the chosen member of this family that is preserved on the inside. This version includes changing the mass and spin parameter of a fixed Kerr bridge by common dilation before attaching the other end to an arbitrary interior.

The difficulty with a single annulus is that boost and rotation fluxes can have a discrepancy of order $\log L$. The one-annulus positive jump then costs extra logarithms in the original norm. We distribute the *first moments* using explicitly chosen vacuum data on the **gaps** between successive gluing annuli. The *energy* paid on successive annuli is geometrically decreasing in physical units.

## 1. Normalizations and estimates for any one end

For physical radius $s$ use the averaged charges of MOT (1.4)–(1.8) on $A_s=\{s<r<2s\}$. Write $T_s$ for the first four and $H_s$ for the remaining six in order $(C,J)$. Put $h=g-e$. For example the boost and rotation integrands on a sphere are
$$
  \frac12\left[x_i(\partial_j h_{jk}-\partial_k h_{jj})
                   -h_{ik}+\delta_{ik} h_{jj}\right]n_k,\qquad
       (k_{jl}-\delta_{jl} k_{aa})(e_i\times x)_j n_l ,
$$
with $n=x/r$ and flat contractions. Use the indicated Euclidean orientation of the three rotations. Changing the convention on their sign only changes the sign of the spin template below. As in (2)–(3) of the charge note,
$$
       T_s=8\pi Q+O(1/s),\qquad |H_s|\le C(1+\log s).                 \tag{2}
$$
This uses the flat divergence expressions for the constraints and the $O(r^{-4})$ nonlinear remainder. Each rotation or boost test costs one factor $r$. The estimates hold uniformly on the inner family for $\lambda$ near one. After rescaling $x=R y$ and replacing $k$ by $R k(Ry)$, the translations divide by $R$ and the first moments by $R^2$.

## 2. Intermediate data with bounded errors in first moments

We construct a smooth vacuum pair on $A_{32R}$ through $A_{128R}$, including the entire intervening region, for prescribed $Q'=(E',P')$ in a fixed bounded set and prescribed $H'=(C',J')$ with $|H'|\le R$. Its rescaled norm relative to flat on $32\le|y|\le256$ is $O_s(1/R)$ through every fixed Sobolev order $s$ for the pair. On **both** indicated annuli,
$$
             T=8\pi Q'+O(R^{-1}),\qquad H=H'+O(1).                   \tag{3}
$$
The constants are uniform over the given parameter bounds, including the entire range $|H'|\le R$.

Here is the construction. In the physical variables set
$$
\begin{split}
  u_0&=1+\frac{E'}{2r}+\frac{C'\cdot n}{16\pi r^2},\\
  B_{ij}&=\frac{3}{2r^2}
    \left(P'_i n_j+P'_j n_i-(\delta_{ij}-n_i n_j)(P'\cdot n)\right)\\
       &\hspace{7mm}+\frac{3}{8\pi r^3}
          \left[(J'\times n)_i n_j+(J'\times n)_j n_i\right].
\end{split}                                                        \tag{4}
$$
Both terms in $B$ are Euclidean trace-free and divergence-free by differentiation. The function $u_0$ is harmonic on the annulus. In variables $y$ solve on $16<|y|<512$
$$
   u(Ry)=u_0(Ry)+w(y),\qquad
   \Delta_y w=-\tfrac18 |R B(Ry)|^2\big(u_0(Ry)+w\big)^{-7},
                   \qquad w|_{\partial}=0 .
$$
The coefficients $u_0(R\cdot)-1$ and $R B(R\cdot)$ are $O_j(1/R)$ in all fixed smooth orders by $|H'|\le R$. The fixed-domain Dirichlet inverse and Hölder multiplication give a contraction in a $C^{2,1/2}$ ball of radius $C/R^2$ for large $R$, since the source and its local Lipschitz bound are $O(R^{-2})$. Elliptic regularity gives $O_j(R^{-2})$ for $w$ to every fixed order on the retained closed subannulus. The conformal pair $g=u^4 e,\ k=u^{-2}B$ satisfies vacuum by the trace-free divergence law and the scalar curvature formula $R_{u^4e}=-8u^{-5}\Delta u$.

Its metric perturbation and rescaled second form differ from $4(u_0-1)e$ and $RB$ by $O_j(R^{-2})$ in the scaled chart. For the linear reference fields, the energy flux is $8\pi E'$ and the momentum flux $8\pi P'$. For $h=f e$ the boost integrand reduces to $(-r\partial_r f+f)n_i$. The dipolar term of $f$ therefore integrates to $C'_i$ since $\int_{\mathbb S^2} n_i n_j\,d\omega=(4\pi/3)\delta_{ij}$. The spin term contributes $J'$ by the same identity applied to $(J'\times n)\cdot(e_i\times n)$. Its momentum integral is zero and the boost of the monopole is zero. The momentum tensor has zero rotation integral by parity. These identities hold on each sphere and are preserved by MOT averaging. The error $O(R^{-2})$ in scaled variables costs $O(R^{-1})$ for physical translations and $O(1)$ for physical first moments. This proves (3). Using only bounded errors here avoids any inverse function theorem for conserved charges on a finite annulus.

## 3. Choice of all parameters

Choose a small fixed $\theta>0$ with $1+\theta\log 128<p$. Set
$$
 N=\lceil\theta\log L\rceil,\qquad R_i=128^{i-1}L\quad(1\le i\le N).
$$
Then $64R_N<L^p$ for large $L$. For a constant $K>0$ chosen below, define
$$
       Q_i=\left(1-K\sum_{j=i+1}^N R_j^{-1}\right)Q
                 \quad(0\le i\le N),\qquad Q_0=\lambda_L Q.
$$
Thus $Q_N=Q$, $Q_i-Q_{i-1}=KQ/R_i$ and $1-\lambda_L\le(128/127)K/L$. Work for now with $\lambda_L\ge1/2$ in a fixed compact interval about one on which the family is defined. This is achieved by enlarging $L$ after $K$ is chosen.

Prescribe the initial and terminal first moments by
$$
  H_0=H_L(a[\lambda_L]),\qquad H_N=H_{32R_N}(b),\qquad
                         H_i=H_0+\frac{i}{N}(H_N-H_0).
$$
The bounds (2) give $|H_i|\le C_\theta(1+\log L)$, $|H_i-H_{i-1}|\le C_\theta$ uniformly, with constants independent of $K$ under the compact-interval condition. In particular $|H_i|\le R_i$ for all large $L$. On each gap $1\le i<N$, use §2 with scale $R_i$ and parameters $(Q_i,H_i)$. The gap begins on $A_{32R_i}$ and ends on $A_{R_{i+1}}$. These overlaps give actual solutions to use as input on **both sides** of every gluing annulus.

## 4. Gluing and bounds

At stage $i$ use the inner solution on $A_{R_i}$ and the outer solution on $A_{32R_i}$. At the first and last stages the missing gap is replaced by $a[\lambda_L]$ and $b$, respectively. With scaling radius $R_i$, (2)–(3) and $R_i/R_{i-1}=128$ give
$$
 \begin{split}
  (\Delta E,\Delta P)_i&=R_i^{-2}\big(8\pi K Q+O(1)\big),\\
  |(\Delta C,\Delta J)_i|&\le C_\theta R_i^{-2},\\
  \sum_{\mathrm{in,out}}\|(g-e,k)_{\rm scaled}\|^2_{H^s\times H^{s-1}}
     &\le C_s R_i^{-2}.
 \end{split}                                                       \tag{5}
$$
The factor 128 may enter the constants. In (5) none of the error constants depends on $K$, $N$ or $L$. Indeed for the gaps this uses the bound $|H_i|/R_i\le1$ and the uniform bounded set of translations. The only exterior constants are those in (2) and finitely many original end derivative estimates.

Choose $s\ge m+4$ and then fix $\Gamma>E/\sqrt{E^2-|P|^2}$. First choose $K$ sufficiently large so the translation jumps are future timelike with boost ratio strictly less than $\Gamma$, and so that both the first-moment and the squared-norm errors satisfy the strict MOT bounds $\mu_0(s,\Gamma)\Delta E_i$. This works because the time component of the leading vector is $8\pi K E$. Then increase $L$ to meet all preliminary conditions and the absolute smallness of $\Delta E_i$. MOT Theorem 1.7 gives norm at most $C_{s,\Gamma}\sqrt{K}/R_i$ relative to flat on $1<|y|<64$ at that scale. We use persistence of regularity in their Remark 1.9 for the smooth inputs. Overlapping regions are identical actual solutions. Pasting yields vacuum, and positivity follows by small scaled errors and the input assumptions.

By Sobolev embedding there is a uniform bound in $p_{m,1}$ on every bridge, and by §2 on every gap. On a fixed number of derivative orders the sum of suprema introduces no dependence on the number of bridges. On $r\ge L$ reducing the weight from one to $\sigma$ gains $L^{\sigma-1}$ there. On the retained interior the difference from $a$ is $O_{m,p}(L^{-1})$ even at weight one. For the dilation family this follows by one more derivative of the original datum. This proves (1).

## 5. Applications and limits

If a stability estimate accepts bounded $p_{m,1}$ input and sufficiently small $p_{m,\sigma}$ differences for some $\sigma<1$, (1) allows substituting **any** exact exterior of the same four-momentum while keeping the inner family. The bound at weight one is chosen first. The amount of subcritical smallness can be specified arbitrarily afterwards. The gluing scale may depend on both. Likewise the construction works when smallness on any fixed compact reach and boundedness at weight one suffice. A hypothesis asking for *smallness* at weight one is a genuine additional restriction, because $p_{m,1}(c_L-a)\ge t_m(b-a)$.

The cone condition in MOT is used at each finite annulus. The total prescribed outer and original inner charges coincide, while the actually retained inner charge is slightly smaller. Setting $\lambda_L=1$ and keeping all gap jumps strictly timelike would break the budget. Nor does the construction make a large radiative end close to Schwarzschild at weight one. The result does not show that solutions from all bounded critical balls enjoy uniform future estimates.
