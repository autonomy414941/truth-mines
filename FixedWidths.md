# A criterion for future null infinity on fixed proper-time intervals

**Paper theorem for audit.** We remove the growing proper-time width requirement in SquareRootCollar.md. The bounds may be completely nonuniform as the requested proper time increases. This matters for the distinction between the extension of individual null geodesics and their continuing to generate an actual causal boundary. The proof needs one-sided regularity at the top of a timelike flow region and a truncated version of the action calculation for translated null generators.

## 1. Statement

Use the smooth four-dimensional maximal globally hyperbolic development of complete asymptotically flat vacuum data on $\mathbb R^3$, with the end bounds, marking and known exterior of SquareRootCollar.md §1. In particular for some $\lambda>1/2$ the metric and second form satisfy the decay $O_8(|x|^{-\lambda}), O_7(|x|^{-1-\lambda})$ relative to Euclidean data, with additional inverse powers per derivative. Write $C_0$ for the outgoing boundary from a sufficiently large initial coordinate sphere of area radius $w_b$. On the known side
$$
     u|_\Sigma=-w,\quad v|_\Sigma=w,\quad C_0=\{u=-w_b\},\qquad
     V=-\nabla u,\quad e_4=2\Omega^2 V,\quad e_3=-2\nabla v,\quad
     T_o=e_4+e_3/4 .
$$
Here $w$ is initial area radius. Use the observer metric $G_Y=\mathbf g+2Y^\flat\otimes Y^\flat$ for a unit timelike field $Y$. As in the preceding notes, $\mathbf g$ is the Lorentz metric.

**Theorem.** Fix any $1/2<\beta\le 1$ and $K_0<\infty$. Suppose that for arbitrarily large **fixed** $D$ the following holds. For some $v_D$ there is a smooth future unit timelike field $T$ defined near the following region. Its forward proper-time flow from the part $v\ge v_D$ of $C_0$ exists throughout $0\le h\le D$, with
$$
      -\mathbf g(T,T_o)|_{h=0}\le K_0,\qquad
      |\nabla T|_{G_T}\le K_D v^{-\beta}\quad(0\le h\le D).           \tag{1}
$$
Here $v$ in (1) is the crossing label, constant on each observer line. Both $T$ and the finite constants $K_D,v_D$ may depend on $D$. Then future null infinity is complete in the sense of [Christodoulou A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf). With one fixed outgoing boundary $C_0$, for each $A>0$ and **all sufficiently large** $R$, every inward generator of the positive-time dependence boundary of the coordinate ball with rim $w=R$ crosses $C_0$ and continues on that boundary for at least affine length $A$ beyond it. Use initial velocity $T_\Sigma-N_\Sigma$, with $T_\Sigma$ the future normal and $N_\Sigma$ the outward unit normal at the rim.

No rate of increase of $D$ with crossing label, no derivative above the first of the observer, and no bound on curvature growth or on the central region is assumed. A single observer on a domain eventually containing every fixed interval is a special case. The theorem is a sufficient criterion. In particular there is no assumption here that finite proper-time extension of a family of observers is automatic from existence of the known exterior.

## 2. Charts and estimates up to a fixed future edge

Throughout, constants used in choosing widths depend only on the end comparisons, $K_0$ and fixed exponents. Call these constants uniform. After fixing the widths we take the crossing label sufficiently large. Bounds with constants depending on all the fixed widths and on (1) are allowed in estimates tending to zero. This order will be important.

Fix
$$
  1/2<\alpha<\alpha'<\beta,\qquad 0<\xi<1-\alpha',\qquad
  \alpha(1+\delta)>1,\qquad 0<\delta<1 .
$$
Take the end sufficiently far out for the estimates with this $\xi$, as in ExteriorDelay.md §2. The input is [Shen, arXiv:2405.00735v2, Theorem 3.3](https://arxiv.org/abs/2405.00735v2) with the initial smallness and domain checks of IntegrableExterior.md §1.1. Take $0<\kappa<1-\delta$ and $e>0$ sufficiently small, with
$$
   e<10^{-4},\qquad 100e<\min(\kappa,1-\delta-\kappa),\qquad p=4/e .
$$

Write $\bar v$ for the crossing label in the observer coordinates. Extend $T$ to the known side as in SquareRootCollar.md §2. That argument uses only the crossing estimates of (1), smoothness near the crossing for each finite value and the incoming curvature flux on the known side. We obtain negative proper times $-c_0\bar v^{\alpha'}\le h\le0$ with bounded boost and derivative $O_D(\bar v^{-\alpha'})$. The boost bound here can be chosen uniform, using transport from $K_0$ and the uniformly bounded integral of the optical coefficients, and interpolating arbitrarily close to $C_0$.

Use the flow coordinates $(h,\bar v,y)$ of ExteriorDelay.md §§2–3, where the angular labels $y$ are scaled by $R$ at the central crossing $\bar v=R$. Set $L=c_1 R^\alpha$ with a small fixed $c_1>0$. On boxes
$$
              -3L\le h\le D,\qquad
              |\bar v-R|+|y|\le 4L                                 \tag{2}
$$
the metric $G_T$ is uniformly comparable to the coordinate Euclidean metric. Indeed at the crossings use the optical sphere comparisons and boost bound. The logarithmic cost of transport in $h$ is at most $O_D((D+3L)R^{-\alpha'})=o(1)$ by the bound on $\mathcal L_T G_T$. The time $f=u+v$ on the known side and $f=\bar v-w_b+C_*h$ on the inner side, for a fixed sufficiently large $C_*$, has the same uniform temporal margin as in ExteriorDelay.md §3 throughout the boxes. We can make the same smooth transition of observer from $T$ to $T_o$ on the known side, at negative $h$ comparable in absolute value to a small fixed multiple of $\bar v^\alpha$. Thus on $f\ge f_0$ for $f_0$ sufficiently large,
$$
     c|X|_{\widehat G}\le df(X)\le C|X|_{\widehat G},\qquad
        |\nabla\widehat T|_{\widehat G}\le C_D(1+f)^{-\alpha},       \tag{3}
$$
for future causal $X$, where $\widehat T$ is the interpolated observer, $\widehat G=G_{\widehat T}$. Use the one-sided differentials at the interface. The only positive-side region considered is $0\le h<D$ and $\bar v\ge v_D$ with $f\ge f_0$. The values of $f$ in (2) are comparable to $R$.

Divide lengths by $L$ near each such crossing, placing the top of the flow chart at $t=(D-h)/L=0$. The field in the scaled units is $L T=-\partial_t$. The comparison and the scaled bound $O_D(L R^{-\alpha'})=o(1)$ give the smooth version of HalfBox.md, with $p$ as chosen. Take a smaller cylinder with fixed margin from the sides and bottom. We have uniformly bi-Lipschitz coordinates with $W^{1,p}$ control of the scaled spacetime metric $g$ and scaled observer up to the top. Its time axis can be taken uniformly timelike by the coframe comparison there. In these coordinates the known-side $e_4$ in scaled units has bounded $W^{1,p}$ norm up to $C_0$ since its covariant derivative is $O(L R^{-1+\xi})$. For the Hölder bound at $C_0$ one may pull its coordinate components back to the original scaled box and apply Morrey on its known half. The angular and generator derivatives of $\log\Omega$ on $C_0$ are bounded in scaled units by ExteriorDelay.md (6). Thus the affine field $LV$ in these units has a $C^{0,1-e}$ bound on the sheet.

The sheet is a graph over a fixed spatial disk in the new coordinates. Projection along the timelike axis on the tangent hyperplanes has uniform lower bound, and the original three sheet coordinates have a uniform metric comparison. Lifting spatial segments on the sheet thus gives the graph on a fixed disk. Achronality gives uniqueness on a local branch wherever a vertical segment remains in the chart. Only this lifted branch is needed, and all its smaller neighborhoods use the same crossing labels. Its conormal gives a uniform $C^{1,1-e}$ bound on the graph from the field and metric estimates. In addition the coordinate domain contains the ordinary Euclidean neighborhood of this smaller graph of radius
$$
                            c_2 D/L                                 \tag{4}
$$
for a uniform $c_2>0$ and sufficiently large $R$. This follows by the inverse comparison and the original box margin at $h=0$. In particular nothing asserts that a ball of fixed scaled size on the inner side is present.

## 3. The action bound next to the top

Fix $B>0$. In this and the next section take $D\ge C_2 B$ and $D\ge1$ with a sufficiently large **uniform** $C_2$. Use the affine delay
$$
                 H=h[-\mathbf g(T,V)]_{\rm crossing}.
$$
We show that for $f_0$ sufficiently large the past containment assertion of ExteriorDelay.md §4 still holds for $0<H\le B$. It is enough to bound the loss on a future causal arc with $B\le H\le2B$. Such an arc uses $h\le C B$ by the uniform optical lapse and boost comparisons. At a starting point use scaled units as in §2 and put $b=H/L$, so $b\asymp B/L$.

We first detail the change in NullAction.md required by (4). In its notation we need (6) there only for translations of size $\le C_3 b$, where $C_3$ is a fixed uniform constant large enough for the initial projection and the stopping argument below. Take $C_2$ sufficiently large depending on $C_3$ and the chart constants, so the graph neighborhood contains all translations of size $10(C_3+1)b$ on the smaller patch. In particular every moving disk of §3 there lies within the patch for small enough $b$. The disk has radius $\rho^{2e}$, which can be much larger than $b$, but its unsmoothed center surface is **the graph itself**. Its normal displacement due to smoothing of the defining function is at most $C\rho^{2-e}$. For the full calculation we use only
$$
                 b^3\le\rho\le t_*=b^{1+e}.                         \tag{5}
$$
The disk consequently stays within $o(b)$ of the graph before translation, by the defining function and transversality.

Use a single cutoff in the original coordinates of that action calculation equal to one through distance $4(C_3+1)b$ of the smaller graph and supported through distance $8(C_3+1)b$, with a tangential margin. It can be made with derivative bounds $C_j b^{-j}$ by smoothing a slightly larger neighborhood. On all the translated disks the errors of differentiating the cutoff in the convolution proof of NullAction.md (9) are bounded by a polynomial in $b^{-1},\rho^{-1}$ times $\exp(-c b^2/\rho^2)$, using the bounds through one derivative. The same holds for the tails in the heat semigroup argument by using (3) there for translations up to $(C_3+1)b$ and the elementary polynomial bound outside. When the input scale is divided by $\sqrt2$ for the semigroup, the Hessian proof applies unchanged down to that smaller scale. By (5) all these tails are smaller than any power of $b$. At smaller scales when identifying a derivative at zero use the estimates all the way to zero, with the same Gaussian margin. Thus for $|Z|\le C_3 b$ the conclusions (3) and (20) of NullAction.md hold on (5), with uniform constants.

One must adjust the upper limit in the proof of the derivative estimate there, since it need not be permissible to smooth at $|Z|$. At the scale $t_*$ the Hessian estimate and the centered derivative comparison give, with $I_l$ the translated integral in that note,
$$
 |D I_l^{t_*}(Z)-D I_l(0)|
   \le C t_*^{-10e}\big(t_*+|Z|+|Z|^2/t_*\big)
   \le C b^{1-12e}.
$$
Here $D I$ denotes a translation derivative. Integrating the scale derivative down to $b^3$ adds at most
$$
      C\int_{b^3}^{t_*} s^{-10e}(1+C_3 b/s)\,ds\le C b^{1-30e}.
$$
All estimates are uniform for the upper parameter $l$ of the translated integral. By the chain rule of §6 there, any absolutely continuous translation $Y(v)$ with $\sup|Y|\le C_3 b$ therefore satisfies
$$
 \left|\int_0^l (g_{\Gamma+Y}-g_\Gamma-\partial_Yg_\Gamma)(V,V)\,dv\right|
     \le C\left(l b^{3(1-e)}
            +b^{1-30e}\left(\sup|Y|+\int_0^l |Y'|\right)\right).      \tag{6}
$$
In (6) all velocities and parameters are in the scaled units. In particular the affine parameter here is local and is not the optical crossing coordinate.


## 4. Stopping by transverse displacement

Use the constant affine frame at the crossing of the starting observer line as in NullAction.md §7. The graph and (4) suffice for the initial projection along the constant spatial direction $U$, the timelike axis being the initial observer. The reference generator $\Gamma$ starts at that projection on the graph. The translation $Y$ from $\Gamma$ to the causal path at equal coordinate times has
$$
            |Y(0)|\le C_4 b,\qquad C_3>2C_4+1 .
$$
Here $C_4$ is uniform, and this is how we fix $C_3$. Stop at the first of the end of the arc, parameter length $d=b^\kappa$, or $|Y|=C_3 b$. There is no other chart exit up to this stop by (4) and the fixed tangential margin. The constant linear change of coordinates at the start is uniformly conditioned, and is included in the choice of $C_2$. While on the arc the crossing foot of any such point is $O(b)$ away in scaled coordinates along the observer line by the delay comparison. Thus the linear delay formula (21) in NullAction.md uses only the available graph and the uniform Hölder estimates in the box.

Set $J=\int_0^l |Y'|^2$ up to the stop. The spatial kinetic term from the causal inequality bounds $cJ$. Apply (6) and the affine first variation as in NullAction.md (22). The action error is at most
$$
        C\left(d b^{3(1-e)}+ b^{1-30e}(C_3 b+\sqrt{dJ})\right).
$$
The error from the linear velocity term is at most $C b^{1-e}\sqrt{dJ}$ and the two endpoint errors cost $C b^{2-e}$. Young's inequality absorbs a small part of $J$, leaving
$$
                 H_{\rm end}/L-b\ \ge\ c J-C b^{2-60e}.             \tag{7}
$$
If the stop was due to displacement, $J\ge (C_3-C_4)^2 b^2/d$. Since $\kappa>60e$, the right side of (7) is positive for small $b$. In particular there is **no loss** at such a stop, even if its parameter length was very short.

Restart with new coordinates at every stop. On an arc contained in a finite $f$ range only finitely many restarts are needed. Full steps have physical length comparable to $L d$, and displacement stops have physical length bounded below by a positive constant times $L b$ by the uniform speed bounds. For full steps the possible loss is at most $C L d b^{1+\delta}$, using $2-60e>1+\delta+\kappa$, hence at most $C_B L^{-1-\delta}\Delta f$ by (3). A final partial step costs at most $C_B L^{-\delta}$. As in SquareRootCollar.md §3, $L\asymp(1+f)^\alpha$ and $1+f$ changes by a bounded factor on each step. Consequently total possible loss on an arc in $f\ge f_0$ tends to zero as $f_0\to\infty$ by $\alpha(1+\delta)>1$. This excludes an arc from $2B$ to $B$. In particular the top edge $h=D$ cannot enter the past of $H\le B$ while on the inner side at late times. Backwards on the known side a causal path stays there by the exterior domain property.

## 5. Curvature in a fixed smaller region

Let $D_0\ge2$ be any desired fixed width. We can arrange, with $D$ greater than a uniform constant times $D_0$, that
$$
       \sup_{\max(|\bar v-R|,|h|)\le D_0}|W|_{G_T}
                         \le M=\exp(C_D(1+R^{1-\alpha})).            \tag{8}
$$
To check the choice, take a smooth bump equal to one through width $D_0+2$ with support through twice that width in the observer coordinates. All points of its positive-side support have $H\le B$ for $B=C_5(D_0+2)$ with a uniform $C_5$. Use $D\ge C_2 B$ as in §3 and take $f_0$ sufficiently large. The causal supremum (10) of ExteriorDelay.md is then supported away from the upper flow edge by the preceding section. Precompactness of its past portion up to the bottom follows from bounded positive-side labels and compact optical triangles on the known side. On that side $v$ is nondecreasing in the future and at a crossing $v=f+w_b$. On the positive side $f=\bar v-w_b+C_*h$. Thus the supports remain in the same $O_D(R)$ ranges as in that proof. The Lipschitz estimate of ExteriorDelay.md §5 uses (3) and a positive support margin for each fixed problem, with no derivative of an edge function. The weighted estimate of ObserverEnergy.md and the bottom bound in ExteriorDelay.md §6 apply with $r(f)=(1+f)^\alpha$, proving (8). The positive-side bottom is compact. No norm on a part of it approaching $h=D$ is needed.

## 6. A frame estimate on small packets

We need a smooth frame of small derivative over each fixed-size packet near the crossing. Its connection bound cannot be obtained by inserting the fixed distance to the edge as the chart radius in the estimate of OpticalShear.md (4). We use the quantitative frame and coordinate bounds in HalfBox.md first.

Work now in **physical** units and put $s=R^\alpha$. Fix a sufficiently large physical coordinate ball of radius $D_2$ about the crossing in the coordinates of §2, restored to these units. By (4) this is possible if $D$ is a sufficiently large uniform multiple of $D_2$. The same comparison gives (8) on the whole ball by choosing $D_0$ a sufficiently large uniform multiple of $D_2$ before $D$. The estimates of HalfBox.md give a frame $E$ and, for its connection matrix $A$, the bounds
$$
    \|A\|_{L^p}+\|\partial\mathbf g\|_{L^p}
                  +\|\partial E\|_{L^p}\le C s^{-1+e}.              \tag{9}
$$
Indeed the unit-box estimates can be taken bounded independently of $R$, and the rescaling factor is $L^{-1+4/p}$. The ordinary frame derivative follows from the covariant bound and the metric derivative in these coordinates.

Make a local correction on the physical ball as in OpticalShear.md §2.2. In the frame $E$ solve for $P_*$,
$$
     q=dP_*+A P_*,\qquad \partial_i q_i=0,\qquad P_*|_{\partial}=I .
$$
The ordinary Dirichlet estimate and (9) give existence by contraction for large $R$, with $\|P_*-I\|_\infty+\|dP_*\|_p+\|q\|_p\le C_{D_2}s^{-1+e}$. The curl is $d q=F P_*-A\wedge q$ with $F$ the curvature matrix in the frame. By (3) of HalfBox.md and (9),
$$
        F P_*=\partial B_1+B_2,\qquad
            \|B_1\|_\infty+\|B_2\|_p\le C_D/s .
$$
Here the terms from differentiating the frame and basis identifications and $P_*$ use (9), and $|\nabla T|\le C_D/s$ by (1) and its extension. The other bound on $F P_*$ is $C M$ by (8).

On a fixed smaller fraction of the ball, express a cutoff times $q$ by the Newton kernels of its divergence and curl. The cutoff terms cost $C_{D_2}s^{-1+e}$ and $A\wedge q$ costs $C_{D_2}s^{-2+2e}$ by $p/2>4$. For the curvature part split smoothly at radius $(s M)^{-1}$ about the evaluation point. The near part costs $C/s$ by the $C M$ bound against the first derivative kernel. In the rest integrate the divergence term by parts, costing $C_D s^{-1}(1+\log(s M))$ from the derivative kernel and the two cutoffs. The $B_2$ term costs $C_D/s$ by Hölder. The resulting frame $E P_*$ can be projected and orthonormalized with first vector $T$ since $P_*$ is close to the identity. Hence
$$
             |\nabla\text{frame}|_{G_T}
            \le C_D\left(s^{-1+e}+s^{-1}\log(2+s M)\right).         \tag{10}
$$

## 7. The generator test and quantifiers

Take the prescribed length $A_0>0$ in the original rim normalization. Use the parameter $\tau$ with tangent $p=P/(-\mathbf g(T,P))$ for the incoming affine velocity $P=e_3$ at $S_R=C_0\cap\{v=R\}$. The boost bound at zero, (1), the establishment of the negative strip in §2 and $\left|\partial_\tau\log(-\mathbf g(T,P))\right|\le C_D R^{-\alpha'}$ give uniform two-sided comparisons for each fixed parameter interval, after taking $R$ sufficiently large. The fixed interval needed to attain $A_0$ thus has a length bounded by a uniform multiple of $1+A_0$. All individual geodesics exist on each fixed interval for which $D$ is a large enough uniform multiple of its length plus one. In fact the coordinate speeds in (2) are uniformly bounded and the energy and its reciprocal stay bounded, so ordinary smooth geodesic continuation applies in the interior of these boxes. The factor $2N_\Sigma(w)$ converting the affine velocities at the initial rim is uniformly comparable to one.

For a proposed competing arrival in the target interval the endpoint has delay $\le C(1+A_0)$ and $f\le R-w_b+C(1+A_0)$ by (2)–(3). Use the past assertion with $B$ greater than these delay bounds. A second generator must have crossed at $S_R$ on the known boundary segment. Traced backwards to that crossing it cannot leave at the inner edge, and cannot go through the bounded-delay part of $f=f_0$ for large $R$ by compactness of that part and its initial shadow. Thus (3) bounds its $\tau$ and the initial label distance by uniform multiples of $1+A_0$, as in ExteriorDelay.md §8.

Take the larger parameter interval $[-D_1,D_1]$, $D_1\ge8$, needed for the projected inverse in that section. Its size can be a uniform multiple of $1+A_0$, since the differential and inverse bounds there follow from the fixed comparison and the cut metric comparison below, with relative errors tending to zero. Choose the ball of §6 with $D_2$ a sufficiently large uniform multiple of $D_1+1$, so that its smaller fraction contains each fixed label packet needed around its center throughout this interval. Use the coordinate comparisons of (2) and the bi-Lipschitz bound of §2. Next choose $D_0$ and then one of the available $D$ as in §§5–6, also large enough for the competing-arrival delay bound. All these choices precede $K_D,v_D$ and the final threshold in $R$. The uniform constants of §2 are achieved for this $D$ by increasing that threshold. In particular no estimate must hold with an unknown multiplicative loss in $D$ in the width choices.

With $q_0=(1-\alpha)/\alpha<1$ choose $0<k_0<\min(1/2,1-q_0)$. Then (10) is $o(s^{-k_0})$ since $\log M=O_D(s^{q_0})$. The initial shape, derivative and trace oscillation bounds in SquareRootCollar.md §4 are unchanged. Apply the tangential time and two-angle estimate of that section to the parametrized incoming sheet with bootstrap $|C|\le s^{-k_0}$ on our fixed interval. Its inputs are the observer derivative $O_D(1/s)$, the frame just obtained over the **fixed packets**, and (8) on the sheet. The sum of the small-scale costs there is $O_D(s^{-1}(1+\log M))=o(s^{-k_0})$. The resulting $|C|=o(1)$ and immersion give cut metrics with relative error $o(1)$ and uniformly bounded variations on this interval. These estimates use only fixed intervals after the sizes have been chosen.

Finally the inverse projection along $T$ on a larger parameter ball, followed by the compact-slab limit and boundary graph argument of ExteriorDelay.md §8, excludes the competing arrival and first loss of the generator property. All parameters in that inverse argument are covered by the preceding choices. This proves the claimed result on every sufficiently large ball and hence A26.

**Limits of the conclusion.** The use of all fixed widths has two separate features. The required width for a given length is finite and can be chosen without knowing the decay constant for that width. The threshold crossing label may depend on both. A bound on an arbitrary short interval of a single width would not give the theorem, and no existence statement for the positive-side flow of (1) is implicit in the coordinate result.
