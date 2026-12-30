# Zeros of the common interpolation parameter

30 December 2026 · w-4e1a · A two-strength line and its real calibration

## 1. The sharp scale for varying every softened face together

Use [Theorem 10](line-defect.md) with one change to the exceptional set. Keep its $W=2^{44}$, bulk coupling $b$, spatial side $L$, time period 32 and the 203 selected **strong** faces per tile. Write $\mathcal S$ for these strong faces. In the spatial lattice put
\[
            D=[1,15]^2\times[1,32W-1].
\]
Let $\mathcal D$ be the faces with at least one vertex whose spatial coordinate is in the open interior of $D$. These faces are contained in the closed spatial box. All faces in $\mathcal S$ lie in $\mathcal D$. Give exactly
\[
                 \mathcal H=\mathcal D\setminus\mathcal S
\]
the strength $h$ and give all other faces strength $b$. Thus the same $h$ is used on caps, neighbors and every other softened face. This is a new, fixed exceptional set in the same spatial box. In particular $h=b$ gives the unmodified theory.

Use $Z_\chi$ for either the ordinary trace or the equal average over the eight electric twists. The real action is continued to complex $h$ by the same exponential. Take $L$ dyadic, $L\ge 2^{50}$, $b\ge2^{32768}$ and $L\le e^{4b}$. Use $T=4L$, $K=T/16$, $M=WK=2^{42}L$.

**Theorem 11.** There is a constant $2\le d_*\le2^{21}$, given by a finite minimization independent of $b,L$ and $\chi$, with the following properties as $b,L\to\infty$ in this range. For each choice of trace there exists a real calibration
\[
     2^{-32}\log b\le h_\chi\le 2^{26}\log b,\qquad
                    \frac{h_\chi}{\log b}\ \longrightarrow\ \frac{1}{d_*}.
                    \tag{60}
\]
At all sufficiently large parameters $Z_\chi(4L,\cdot)$ has a simple zero at
\[
       h_\chi+\frac{i\pi/d_*+o(1)}{M}. \tag{61}
\]
The trace $Z_\chi(2L,\cdot)$ does not vanish there. Thus the ratio $Z_\chi(2L,\cdot)^2/Z_\chi(4L,\cdot)$ has an uncancelled pole in the **one scalar parameter** of this two-strength interpolation. At the real projected calibration both inequalities in (47) hold for this new profile. The ordinary calibration can differ.

The zeros concern a time-like set of $O(L)$ softened faces. The imaginary distance in (61) has the smallest possible order in $L$ for a bounded sum of this many defects. Its leading coefficient is determined below. This is an obstruction to zero-free estimates uniform along the interpolation. It makes no claim about zeros of the homogeneous coupling.

### Order estimates used here

At either time length let $K'$ be its number of rows and $M'=WK'$ its number of tiles. The exceptional set has fewer than $2^{20}M'$ faces since $6\cdot16^2\cdot32W\cdot16K'<2^{20}M'$. Every neighbor of the selected geometry is in the exceptional set. When $h=0$ the selected variables separate from the exterior. Therefore §§2–4 of Theorem 10 apply at either time length with the following adjustments.

* The transverse deletion and row estimates (58)–(59) did not use the number of softened faces. They hold with $K',M'$ here. Both time lengths satisfy the cut estimate with $u=e^{-b/2^{37}}$.
* At $h_-=2^{-32}\log b$ restore all the noncap soft terms after the core comparison. The factor is at most $\exp(2^{21}h_- M')$, which gives the same bound (54) since $2^{21-32}<2^{-10}$. At $h_+=2^{26}\log b$ the cap estimate is unchanged.

Choose $h_\chi$ so the mean of the terminal sign $f_0$ at time $4L$ is zero under the chosen law. This is possible by the endpoint estimates, (17) and continuity. For the projected choice, §5 of Theorem 10 through the purity comparison proves (47) since $T/2=2L$. We will prove (60)–(61) for any such zero of the mean.

For real $h$ throughout this interval, each cap sign $\sigma_v$ differs from $f_0$ with ordinary probability at most $u+u^{16}$. The corresponding projected probability is at most $\sqrt{8(u+u^{16})}$ by (18), using the half containing $v$. The two sign tests are spatial and invariant under moving the twist seam. In particular the expected fraction of caps with a sign different from $f_0$ is $o(1)$ uniformly in the indicated laws. We do not require that every cap be correct simultaneously.

## 2. The energy of a row

For each time length write
\[
                  H=\sum_{p\in\mathcal H}\ell(U_p).
\]
No electric seam used in the trace meets $\mathcal H$ or $\mathcal S$. On one closed time row $[0,16]$ in $D$, include half the soft spatial costs on both end slices. Denote the resulting sum by $H_{\rm row}$. The sum over the rows is exactly $H$.

For $\sigma=\pm1$ minimize $H_{\rm row}/W$ over the following compact set of link fields in $D$ over that time row.

1. Every selected strong plaquette and every plaquette in the spatial perimeter $\partial D$ times the time interval is flat.
2. Every cap holonomy equals the central element $\sigma$.

Write $d_+,d_-$ for these minima. Clearly $d_+=0$. The negative constraint is feasible. On each main core apply the central signs to a flat identity field. On the auxiliary aperture choose its free $g$ purely imaginary and all 37 face words equal to identity, so the aperture holonomy is $-1$. Join equal central end holonomies by flat cylinders. For example choose one longitudinal transport, then determine the others successively around the ring. Consistency is exactly equality up to conjugation of the two end holonomies. Dangling ends can be continued freely. The boundary of $D$ is disjoint from this network and can have identity links. The remaining links are unconstrained. Each negative cap costs two, so $2\le d_-=d_*\le2^{21}$ by the face count.

A minimizer can have identity links on the whole spatial perimeter times the row. Indeed this cell complex is the subdivided boundary of a rectangular three-dimensional box times an interval. It is simply connected. Face flatness gives path-independent transports, which define a vertex gauge to identity. Extend that gauge to all other vertices. Reflect this choice of minimizer in successive time end planes. It agrees on the common tangential links, giving a trial field with exactly $M'd_\sigma$ soft cost at every allowed time length. There is no minimization over growing spatial or temporal sizes in $d_*$.

## 3. Volume in the selected strong variables

We give the entropy estimate explicitly. It accounts for the two angular directions available to the auxiliary Haar holonomy at a negative core. Put
\[
                 A=\tfrac32(201M'+K').
\]
Let $N_-$ count negative caps. Integrate the selected strong variables with their $b$ weights only, prescribing a particular word of cap signs. Then the integral is bounded above by
\[
                         C^{M'} b^{-A+N_-}. \tag{62}
\]
Here and below finite constants are independent of the torus sizes and $b$. Conversely, for either repeated row minimizer of §2, restrict every selected link to a fixed small neighborhood of its trial value. The integral with those signs is bounded below for sufficiently large $b$ by
\[
                    c^{M'} b^{-A+M'\mathbf1_{\{\sigma=-1\}}}. \tag{63}
\]
The constant $c>0$ may depend on the chosen neighborhood. Only the exponent of $b$ needs to match.

### Independent coordinates for one cell

On a main core of 54 faces, the 37 words of the head with the aperture face omitted, the based ring $g$ and the 16 words of its attached tube are independent Haar under the unweighted link law. The first assertion follows from the peeling in §2 of the positive sheet. The tube peels from its free end. On the residual ring replace one link by its based holonomy. These successive changes of variables are invertible and continuous in both directions, preserve product Haar and leave unused coordinates free. There are 53 word coordinates and the ring. The omitted face is still charged in the action.

On the 37-face auxiliary surface use the analogous words and free $g'$. On the four-face connector with rims held fixed, any three words obtained by peeling from a missing face are independent Haar, with unused links retained. More generally on a cylinder with $m$ faces and fixed rims one can use $m-1$ such coordinates. In a dual spanning tree root at the missing face and remove the other faces parent first along their edges to removed parents. All these edges are internal. The change of variables and its inverse depend continuously also on the two rims.

Let $E$ be the sum of the 95 defects on this core, auxiliary surface and connector. On $E\le x$ and prescribed cap sign $\sigma$, each of $53+37+3=93$ independent words has chord distance at most $\sqrt{2x}$ from identity. In addition,
\[
                d(g,\sigma)\le C\sqrt x,\qquad
                d((g')^2,\sigma)\le C\sqrt x .
\]
The first follows from the disk estimate of the main head. For the second, $B_1$ is within $C\sqrt x$ of $\sigma$, the four-face tube compares its other rim up to conjugation, and the auxiliary aperture is within $39\sqrt{2x}$ of a conjugate of the square or its inverse. Centrality removes the conjugations in these bounds.

A Haar ball of radius $r$ has mass at most $Cr^3$. For $(g')^2$ the corresponding probability at $+1$ is at most $Cr^3$, and at $-1$ at most $Cr$, by (52) or the polar law. Thus the Haar probability of the indicated sublevel set and sign is bounded by $C x^{3\cdot95/2-\mathbf1_{\{\sigma=-1\}}}$, enlarging $C$ for $x\ge1$. Integrating this bound against $be^{-bx}\,dx$ gives the cell upper bound.

For the matching lower bound about any flat trial of the specified sign, restrict the 93 words to distance at most $r=b^{-1/2}$ from identity and $g$ to distance $r$ from $\sigma$. For positive sign restrict $g'$ to distance $r$ from its trial value, one of the two centers. For negative sign restrict its scalar part to $[-r,r]$ and its imaginary axis to a fixed small open patch about the trial direction. This has mass at least $c r$ by the spherical density and keeps its square within $2r$ of $-1$. Restrict all unused parameters to fixed neighborhoods of their trial values. By continuity these choices keep every link as close to its trial as required.

The missing face of the main head has distance at most $Cr$ from identity by the aperture comparison, since $g^2$ is within $2r$ of identity. The connector endpoints are then within $Cr$ of the same center by the two disk estimates. On a cylinder with both rim holonomies within $Cr$ of a common center and $m-1$ word distances at most $r$, the last distance is at most $2Cr+(m-1)r$. Cut to a disk and retain that one word in the boundary comparison. All selected costs times $b$ in this cell are therefore bounded by a constant. The lower power of $b$ matches the upper one.

### Joining cells

An inter-core cylinder with $m$ faces has integral at most $C b^{-3(m-1)/2}$ by integrating the $m-1$ independent words and dropping the last cost. It has at least $c b^{-3(m-1)/2}$ in the trial neighborhoods with the endpoint restrictions just used. Choose the independent words within $r$ of identity and the unused variables close to their trial values. The last distance is controlled by the same disk comparison. For a dangling cylinder all $m$ words can be used, peeling from the open rim, giving exponent $3m/2$.

The cylinders outside the 95-face cells have $108M'$ faces. There are $M'$ time joins and $(W-1)K'$ spatial joins. Their internal link sets are disjoint once rims are fixed. Hence the effective count before the two angular degrees at negative cells is
\[
                95M'+108M'-(2M'-K')=201M'+K' .
\]
This proves (62)–(63). The number of local shapes is fixed. In using continuity for the lower bounds one first chooses tolerances for the cylinders and then tighter endpoint tolerances for the cells. Neither the tolerance nor the number of free coordinates per cell worsens with time length.

## 4. Keeping the exterior partition function

Write $Z_{\rm out}$ for the ordinary integral with only the faces outside $\mathcal D$ charged at $b$. Their links are disjoint from the selected strong network. In all the comparisons below a partition function restricted to an event means the unnormalized integral on that event.

For either trace, the contribution from any particular cap-sign word, further restricted to $H\ge M'x$, is at most
\[
               Z_{\rm out}\, C^{M'} b^{-A+N_-}e^{-h M'x}. \tag{64}
\]
For the ordinary law this is (62) after dropping the soft terms at the indicated price. For the projected law all twists are outside the spatial box. Each twisted exterior integral is at most $Z_{\rm out}$. Indeed the exterior profile has strength zero on $\mathcal D$ and $b$ elsewhere and is constant in time. Reflection at the midpoint gives a positive transfer over a half-period of the trace, and center flips commute with it. Inserting a unitary in the trace of its square has absolute value at most the ordinary trace. This proves (64) for the average too.

The matching lower bound needed here is the following. For either pure sign and every fixed $\epsilon>0$, for all sufficiently large $b,L$,
\[
 Z_\chi\ \ge\
    Z_{\rm out}\, c_\epsilon^{M'} b^{-A+M'\mathbf1_{\{\sigma=-1\}}}
                    e^{-hM'(d_\sigma+\epsilon)}. \tag{65}
\]
The issue is the soft cost of joining the trial to the fields on the perimeter of $D$. We give the details so that no entropy loss proportional to the full bulk volume is implicit in (65).

Let $S_{\partial}$ sum the defects of all plaquettes contained in $\partial D$ times the time circle. Those faces are charged in $Z_{\rm out}$. They lie strictly inside the larger spatial box used in (58). Removing their costs and dropping any other costs inside that larger box gives
\[
 \mathbb E_{\rm out}\exp(b S_{\partial})
       \le Z_{\rm del}/Z_{\rm out}
       \le \exp(2^{24}M'\log b).
\]
Here $Z_{\rm out}\ge Z_b$ and $Z_{\rm del}$ denotes the transverse deletion at the current time length. Thus at least half the exterior mass has $S_{\partial}\le 2^{25} M'\log b/b$.

On this set the perimeter links can be gauged so the sum of their chord distances from identity is $o(M')$ uniformly as $b,L\to\infty$. Here is a direct proof with the order of limits. Fix a large dyadic integer $R$ and split the time sites into disjoint intervals of $R$ sites. For sufficiently large $L$ this divides either period. The crossing links number at most $C_D M'/R$, where $C_D$ is fixed. Within an interval the perimeter is a fixed finite, simply connected complex. For every tolerance $\eta>0$ there is $\delta(R,\eta)>0$ such that total internal defect below $\delta$ permits a gauge with every link within $\eta$ of identity. Otherwise compactness gives a limiting flat field contradicting path-independent transport. At most $S_{\partial}/\delta$ intervals fail. There are at most $C_D R$ links per interval, and gauges on the disjoint vertex sets can be chosen independently. Thus the sum divided by $M'$ has limit superior at most $C'_D(1/R+\eta)$ for fixed $R,\eta$. Take $R$ large and $\eta$ small. This proves the claim without an estimate on how $\delta$ depends on them.

With the exterior fixed, use that gauge on the perimeter and extend it to the integrated variables by change of variables. Only the perimeter links can be shared by the exterior and soft faces. Each link occurs in at most six plaquettes. Replacing the identity trial perimeter by the actual one therefore changes the trial soft cost by $o(M')$. Apply (63) inside. The remaining free interior links can all be restricted to fixed caps about the trial, losing at worst $c^{M'}$ since there are $O(M')$ of them. Choose the tolerances small enough to keep $H\le M'(d_\sigma+\epsilon)$. This bound is pointwise for the indicated exterior set, so no measurable gauge selection is required. Integrate over that set and retain the ordinary term with weight $1/8$ for the projected case. All fixed factors can be absorbed into $c_\epsilon^{M'}$. This proves (65).

## 5. The soft energy reads the sign

For both time lengths and both choices of trace, uniformly over real $h_-\le h\le h_+$,
\[
           \mathbb E_\chi\left|\,H/M'-d_{f_0}\,\right|=o(1).
           \tag{66}
\]
We prove both tails. The variables inside the absolute value are uniformly bounded by the face count.

For the upper tail, fix $\epsilon>0$ and discard the event that more than a fraction $\delta$ of the cap signs disagree with $f_0$, with $\delta>0$ to be chosen. Its probability is $o(1)$ by §1. On the retained event with $f_0=\sigma$, $N_-\le M'(\mathbf1_{\{\sigma=-1\}}+\delta)$. Apply (64) with $x=d_\sigma+\epsilon$ to each of at most $2^{M'}$ words and divide by (65) with $\epsilon/2$. The resulting upper bound is
\[
         \left[(2C/c_{\epsilon/2})\,b^\delta e^{-h\epsilon/2}\right]^{M'} .
\]
Taking $\delta<2^{-34}\epsilon$ makes this tend to zero. The estimate does not condition on a potentially unlikely phase.

For the lower tail the positive sign is immediate. Let $B$ be the sum of the defects on $\mathcal S$ and on the perimeter faces used above. Both are at strength $b$ and inside the larger box in (58). For either trace
\[
           \mathbb E_\chi e^{bB}\le 8\exp(2^{24} M'\log b).
\]
Indeed dropping these and all other costs in that box leaves at most $Z_{\rm del}$ even with twists, by the exterior trace argument. The denominator is at least $Z_b/8$. Hence $\mathbb E_\chi B/M'=o(1)$ by Jensen. On the event $f_0=-1$ the expected fraction of rows containing any positive cap, counted with the event indicator, is $o(1)$ by §1 since $W$ is fixed. The fraction of rows with local $B$ above any fixed tolerance also tends to zero in mean. Each face is counted in at most two closed rows.

On a fixed row with all caps negative and local $B$ sufficiently small, $H_{\rm row}/W\ge d_*-\epsilon$. If this failed for arbitrarily small tolerances, compactness would give a flat limiting strong network and perimeter, with every cap exactly $-1$ by the disk estimate. This would contradict the row minimum. Reflected rows obey the same estimate. Summing the row bounds proves the lower tail and (66).

## 6. Calibration and analytic continuation

At the chosen $h_\chi$ on the longer torus the two signs of $f_0$ have equal probability. By (66) and §1, for each $\sigma$ the event
\[
     f_0=\sigma,\qquad |H/M-d_\sigma|\le\epsilon,\qquad
     |N_-/M-\mathbf1_{\{\sigma=-1\}}|\le\delta
\]
has probability at least $1/4$ for all sufficiently large parameters. Use (64) on this event and (65) for a lower bound. With $A$ computed for the longer torus these imply, for each sign,
\[
 \frac{\log Z_\chi-\log Z_{\rm out}+A\log b}{M\log b}
       =\mathbf1_{\{\sigma=-1\}}-\frac{h_\chi}{\log b} d_\sigma+o(1).
\]
Indeed the upper error is at most $\delta+2^{26}\epsilon+o(1)$ and the lower error at most $2^{26}\epsilon+o(1)$, with fixed tolerances taken to zero after the limit. Subtracting the two equalities gives (60).

Finally, $H$ includes **all** the varying plaquettes, and none meets the seam. By (66), locally uniformly for complex $z$,
\[
 \frac{Z_\chi(4L,h_\chi+z/M)}{Z_\chi(4L,h_\chi)}
      =\mathbb E_\chi e^{-z H/M}
      =\tfrac12(1+e^{-zd_*})+o(1).
\]
Uniformity follows from the bounded derivative of $s\mapsto e^{-zs}$ on $0\le s\le2^{21}$ for $z$ in a fixed compact set. The limiting function has a simple zero at $i\pi/d_*$. On any sufficiently small fixed circle about it, Rouché's theorem gives exactly one zero counting multiplicity for all sufficiently large parameters. Shrinking the circle proves (61).

The shorter torus has $M/2$ tiles. At the same displacement $z/M$, the corresponding normalized function equals
\[
                   p+(1-p)e^{-zd_*/2}+o(1),
\]
where $p$ is its positive sign probability and need not converge. At $z=i\pi/d_*$ the modulus of the main term is $\sqrt{p^2+(1-p)^2}\ge1/\sqrt2$. This excludes cancellation. Conversely, a positive measure on $0\le H\le2^{21}M$ has a nonzero transform for $|\operatorname{Im} h|<\pi/(2^{21} M)$ by rotating the phase interval to be centered at zero. Thus the order $1/M$ is sharp.

## 7. Real response and the scope of the zero

At the longer period and its real calibration, (66) and boundedness give
\[
 \frac{\operatorname{Var}_\chi H}{M^2}\ \longrightarrow\ \frac{d_*^2}{4},
 \qquad
 \mathbb E_{\chi,h_\chi+s/M}(H/M)\ \longrightarrow\
                  \frac{d_*}{1+\exp(sd_*)} \quad (s\in\mathbb R). \tag{67}
\]
For the second limit reweight the real distribution by $\exp(-sH/M)$, using the same bounded convergence estimate for its first moment. Thus a common change of order $1/L$ in the weaker strength can change a normalized local energy sum by order one.

In fact there are two **individual** softened plaquettes $p,q$ with circular time separation of their bases at least $2L-16$ such that
\[
              \operatorname{Cov}_\chi(S_p,S_q)>2^{-42},\qquad
              S_p=\tfrac12\operatorname{ReTr}(U_p). \tag{68}
\]
To see this put $Y_j=H_{{\rm row},j}/W$ and $Y=d_{f_0}$. The row proof of the lower tail in §5 gives
$K^{-1}\sum_j\mathbb E_\chi(Y-Y_j)_+\to0$, since the rows are uniformly bounded and only a vanishing expected fraction can fall short by a fixed tolerance. For the other side use $\sum_j Y_j/K=H/M$ and (66). Hence $K^{-1}\sum_j\mathbb E_\chi|Y_j-Y|\to0$. The same bound applies after shifting by $K/2$. Boundedness gives
\[
 \frac{1}{K}\sum_j\operatorname{Cov}_\chi(Y_j,Y_{j+K/2})
     =\operatorname{Var}_\chi Y+o(1)=d_*^2/4+o(1).
\]
Some row pair has covariance greater than $1/2$ for all sufficiently large parameters. The sum of the plaquette weights in each $Y_j$ is less than $2^{20}$, using the half weights at the ends. Expanding the covariance gives (68) since defect covariance equals trace covariance. In the projected case the expectations use the positive joint measure of twists and fields. None of these plaquettes meets the twist seam.

Finally, (60)–(61) give an upper bound $b-(1/d_*+o(1))\log b$ on the radius of a zero-free **polydisc** about the homogeneous strength vector in the maximum norm. Indeed keep the strong coordinates at $b$ and change all the soft coordinates to the single zero in (61). Their displacement is asymptotic to $b$, so this argument does not obstruct a small relative complex neighborhood of the homogeneous point.

**Checks.** The [scalar checker](verify_scalar.py) verifies the cell and cylinder coordinate counts, the sign-dependent powers, the separation of the perimeter, the reflected trial geometry and constants. The minimizer and the compactness arguments are mathematical, and the proof does not use a numerical value for $d_*$.
