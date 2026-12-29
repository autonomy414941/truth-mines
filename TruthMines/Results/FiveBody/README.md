# Almost-everywhere global motion for five Newtonian bodies

**Theorem.** Fix any five positive masses $m_1,\ldots,m_5$. For Lebesgue almost every initial position and velocity in $(\mathbb R^3)^5 \times (\mathbb R^3)^5$, there are trajectories $q_i,u_i$ with those initial data such that for every $t\in\mathbb R$ the positions are pairwise distinct and
$$
\dot q_i(t) = u_i(t),\qquad
\dot u_i(t) = \sum_{j\ne i} \frac{m_j (q_j(t)-q_i(t))}{\|q_j(t)-q_i(t)\|^3}.
$$

The Lean theorem [`almost_everywhere_global`](Global.lean) (exposed via [`Statement.lean`](Statement.lean) as `Claim.almost_everywhere_global` and proved in [`Solution.lean`](Solution.lean)) states this in full coordinates. It includes both collision and noncollision singularities in the exceptional set. The mass vector is fixed **before** the almost-everywhere quantifier. No randomness is assumed for the masses. We use units in which the gravitational constant is one.

This is the first open particle number in [AIM 131](https://github.com/MColbrook/AIM/blob/main/problems/131-almost-sure-global-newtonian-motion.md), see also [Xue, Conjecture 1.1](https://doi.org/10.4310/CDM.2020.v2020.n1.a4). [Quaschner, Theorem 1](https://arxiv.org/abs/2609.00876) treats systems with several singular four-particle subsystems under a separation condition on their axes. Here the number five is used in the volume computation. There is no assumption about the number or motion of final clusters.

## Guide to the formal proof

The sections below give a mathematical exposition. To follow the checked proof from its conclusion, start at [Global](Global.lean). [TwoSided](Global.lean) and [BothDirections](Global.lean) deal with the initial diagonals, reverse velocities and splice regular solutions. The main forward result is [`five_body_forward`](Global.lean). It supplies the parameters and costs in [`global_of_pointwise`](PassageAccounting.lean) and has no trajectory assumptions.

* **Sections 1–2.** [`newton_occupation`](NewtonSystem.lean) bounds occupation using a measurable limit of volume-preserving maps. [Lifetime](NewtonSystem.lean), [CollisionNull](PhaseGeometry.lean) and [Reduction](PhaseGeometry.lean) reduce the full forward statement to a bound for stopped segments.
* **Section 3.** [`Regular.payment`](StoppingCollision.lean) and [`PairMass.particle_crossing`](CoreMechanics.lean) put the two alternatives in a form that can be integrated. [`Payment.charge`](PassageAccounting.lean) combines the pointwise estimates and the accounting over visits.
* **Sections 4–5.** The four physical phase bounds are in [PhysicalVolumes](PhysicalShells.lean), [PhysicalAimed](PhysicalShells.lean), [PhysicalDirect](PhysicalShells.lean) and [PhysicalDouble](PhysicalShells.lean). [`Sample.hard_covered`](HardTripleCoverage.lean) and [`Sample.triple_covered`](HardTripleCoverage.lean) apply the estimates, allowing even a tight pair straddling a designated triple.
* **Sections 6–7.** [EntryHistory](EntrySlabs.lean) and [SampleSlabs](EntrySlabs.lean) implement the backward trace and both boundary estimates. [VisitScale](HardTripleCoverage.lean) checks the visit parameters. The disjoint-interval sums are performed for each label order.
* **Section 8.** [PhaseCost](PhysicalShells.lean) defines the same measurable cost on full phase space for every initial condition at a given scale. [CostPays](PhysicalShells.lean) justifies rounding the radii. [`coverage_eventually`](Global.lean) and [`cost_decay`](PhysicalShells.lean) give the trajectory lower bound and vanishing phase integral for this single family.

For the exact powers used in Lean, take $k=2^n$, $v=k^{2000}$, $q=k^{800}$ and fast threshold $k^{1500}$. Where the exposition uses a single small exponent $\eta$, the formal proof reserves separate margins. It pays directly for $D\ge k^{-1996}$ and allows angular momentum up to $k^7$ on the incoming slab. It handles messenger speeds up to $k^2$ by volume alone. For larger speeds it suffices to keep the binary binding above a fixed large constant during the backward trace. The effective speed scale is taken from the binary center, third body and two exterior bodies, with lower cutoff one. At scale $r^{20}$ the extra exterior angular bound is of order $r^{19}$. All these choices and all large-scale thresholds are internal to the proof.

## 1. Overview

At a large speed scale $v$, stop at a triple of diameter $A/v^2$ or a binary of binding energy $v^2$, whichever happens first. In the second case a tidal correction to the binary energy makes the *integrated* cost of weak distant interactions small. A close triple by itself costs too much volume, even with conservation of angular momentum. For the main remaining configurations, move the estimate back to a slab where the triple has unit size and is still approaching. There is a second constraint there. Backwards in time, either the other two particles have small relative angular momentum, or one of them must have aimed at one of the two incoming parts of the triple. The prices of these two alternatives in volume are different. Neither needs any assumption about the future scattering map.

All bounds below are for fixed initial compact set and time horizon $T_0>0$. Constants may depend on these, the masses and fixed numerical thresholds, never on $v$. We write $\lesssim$ for such bounds. Shells of size $D$ mean intervals $[D,2D)$ up to fixed factors. We use dyadic sizes and sum only logarithmically many unless stated otherwise.

### Coordinates, dynamics and integration

Work in center-of-mass coordinates with momenta, discarding the bounded free center-of-mass factor. Every binary splitting of the five labels gives four Jacobi vectors and their conjugate momenta. For two groups the Jacobi variables are the relative displacement of their centers and its time derivative times their reduced mass. The transformation is linear invertible with constant Jacobian. Kinetic energy is the sum of $|p|^2/(2\mu)$ over the four vectors, potential energy is the sum of $-m_i m_j/r_{ij}$ over all pairs. Total angular momentum is the sum of $x\times p$. These identities follow recursively by expanding the two-group center-of-mass formulas.

Energy and angular momentum are bounded. For a nonnegative measurable phase function $G$, the integral over initial data of its time integral up to any stopping time before $T_0$ is bounded by
$$ C T_0\int G\,d\Gamma, $$
where $\Gamma$ denotes reduced phase volume. We include all stated restrictions on the states in $G$. This estimate is the usual consequence of volume preservation of the smooth collision-free Hamiltonian flow. All trajectory tests used below can be enlarged to Borel tests on the instantaneous state.

Here is a direct proof of the required inequality in full position-velocity variables. It also works when selecting different regular pieces for different initial points. At each time $t$ approximate by $n$ symplectic Euler steps of length $h=t/n$. A step replaces $q$ by $q+hu$ and then replaces $u$ by $u+hF(q)$ at the new position. Here $F$ is the Newtonian acceleration with arbitrary measurable values assigned to colliding terms. Each update preserves volume by translation on one factor. On any compact regular segment, bound the speeds, accelerations and local Lipschitz constants of $F$ near its positions by $A\ge1$. With the maximum norm, the two local errors are at most $Ah^2$ and $A^2h^2$. The full error after $k$ steps is at most
$$ Ah((1+2Ah)^k-1)\le Ah\exp(2AT_0) $$
for $h$ small enough to stay within the radius of the local variation estimates. This follows by the recurrence $e_{k+1}\le (1+2Ah)e_k+2A^2h^2$. Thus the approximation converges along every individual regular segment.

The set of convergence in initial state and time is Borel. At fixed time, a limit in an open set $U$ implies eventual membership of the approximants in $U$. The set of initial points with such a limit therefore has volume at most $|U|$, by continuity from below applied to the tail intersections. By outer regularity the same holds for any Borel set. Use the limit to evaluate the test function, setting the *test value* to zero outside the convergence set. Tonelli and the preceding domination yield the integral bound. In particular, if every point in a set has a regular segment with occupation at least $c$, its outer measure times $c$ is bounded by the same right side, without measurability assumptions on those segment choices. This last assertion in full variables is the Lean theorem `newton_occupation`. Passing to Jacobi variables and restricting to a bounded free center-of-mass window costs only a constant.

## 2. Stopping and elementary bounds

Write $e_{ij}=|p_{ij}|^2/(2\mu_{ij})-m_i m_j/r_{ij}$ for the internal two-body energy. Stop at the first of

* a triple of diameter $A v^{-2}$,
* a pair with $e_{ij}=-v^2$.

Take the fixed $A$ sufficiently large depending on masses, then $v$ large. Before and at a stop every triple has diameter at least $A v^{-2}$ and every pair has energy at least $-v^2$.

At any such state group all pairs closer than $c v^{-2}$ for a fixed sufficiently small $c>0$. These pairs are disjoint. All other potentials are $O(v^2)$ and the internal energies of the grouped pairs are bounded below by $-v^2$. Thus the velocities of all group centers and unpaired particles are $O(v)$, the internal energies are $O(v^2)$ and internal momenta at separation $r$ are $O(r^{-1/2})$. The same bounds hold for any specified disjoint groupings with pair distances $O(v^{-2})$ and remaining potentials $O(v^2)$. In particular the velocity of each particle is bounded by $C(v+\sum_{j\ne i} r_{ij}^{-1/2})$.

Over a time interval of length $\delta v^{-3}$, each particle moves at most $10c v^{-2}$ for sufficiently small fixed $\delta$. Stop tracking at the first displacement $10c v^{-2}$ from any starting position. A body can come within $c v^{-2}$ of at most one partner on the tracked interval. Otherwise three starting positions would be within $42c v^{-2}$ of each other. When a body has such a partner, their center has speed $O_c(v)$ throughout the interval, as both partners stay within $41c v^{-2}$ of one another and far from all other bodies. Between first and last close approach (including endpoints in the closed distance test) the displacement of either partner is at most $2c v^{-2}+O_c(v)\delta v^{-3}$. Its individual speed is $O_c(v)$ on both outside segments, or throughout if it has no such partner. This excludes the tracking stop for small $\delta$. Iteration gives positions $O(v)$ up to $T_0$.

The preceding estimates have a quantitative formalization. Lean uses $c=1$ and writes $2A$ for the triple diameter coefficient in this section. Take $2A\ge100$. A matched edge receives both of its endpoints' kinetic energies in addition to its potential, and an unmatched edge receives only its potential. In the sum over unordered pairs each term is bounded below by $-Bv^2$ for a fixed $B$. The remaining kinetic energy comes from single particles. This accounting works both at grouping radius $v^{-2}$ and at $42v^{-2}$. The latter choice controls the center throughout the tracking argument, including switches in and out of the smaller test. If the uniform speed bound in both groupings is $C v$, the short-time displacement estimate is $3/v^2$ over time $1/(C v^3)$. The theorem `Regular.payment` includes the first stopping time with ties and derives the two tests below.

Here is a self-contained treatment of the exception where a solution fails to continue without reaching a stop at fixed $v$. If all regular segments of length at most $T_0$ have separation bounded below by $d>0$, the accelerations are bounded and so are the velocities. The Newtonian vector field has uniform bounds and Lipschitz constants on balls of radius $d/16$ in phase space about those states. Picard–Lindelöf gives a uniform time increment. Joining segments extends solutions to $T_0$. Segments from the same data agree on overlaps by convergence of the Euler approximants. Consequently failure of forward global existence implies arbitrarily small pair separations within a fixed bounded time horizon.

Fix $v$ and consider such approaches without reaching a stop. A crossing from $2s$ to $s\ll v^{-2}$ takes at least $c_v s^{3/2}$ by the bound on relative velocity. In the shell, group this pair, one other pair and one single. If there is a second tight pair, use it. Otherwise take two remaining singles for the second pair. Both pair energies are bounded in absolute value by constants depending on $v$. The three center states are bounded, as are both separation times momentum products. Section 4 gives volume $O_v(s^2)$ for the first pair even with just the constant product bound, and finite volume for the second. Take the union over label orders, so a change of matching during the crossing is harmless. The occupation bound now gives $O_v(\sqrt{s})$ measure. Taking $s$ to zero proves this exception null. In Lean this is `confined_null`.

It suffices to show that the measure of initial data reaching a stop tends to zero as $v\to\infty$. The reduction `global_of_costs` checks the entire implication from vanishing phase integrals and a lower bound of one on each paying segment to almost-everywhere global classical motion. The last step in `five_body_forward` supplies both estimates for the same cost family.

## 3. Two ways to pay for a stop

At a triple stop, the short displacement estimate gives an interval of length $\delta v^{-3}$ ending there during which three particles stay within $C_A v^{-2}$ of one another. We may pay for this by integrating $v^3$ on those states.

At a binary stop, follow the terminal interval from the last $e_{12}=-v^2/2$ to the first $e_{12}=-v^2$, after relabeling. Denote the pair displacement by $x$, center by $b$ and external displacements by $y_k=q_k-b$, $d_k=|y_k|$ for $k=3,4,5$. Here $|x|\lesssim v^{-2}$ and $d_k\ge (A/2)v^{-2}$. Let $B_k(x,y_k)$ be the sum of the two negative pair potentials with $k$, minus the potential of the combined mass at $b$. Taylor's theorem and cancellation of the linear term in $x$ give
$$ |B_k|\lesssim |x|^2 d_k^{-3},\qquad
|\nabla_{y_k} B_k|\lesssim |x|^2 d_k^{-4} .$$
For each $y_k$ use the derivative holding the binary center fixed. The $x$ equation is $\dot p_x=-\nabla_x(-m_1 m_2/|x|+\sum B_k)$, so that the binary terms cancel and
$$ {d\over dt}\left(e_{12}+\sum B_k\right)=\sum \nabla_{y_k} B_k\cdot\dot y_k . $$
The corrections at the two ends are each bounded in sum by $C A^{-3}v^2$, which we arrange to be below $v^2/8$. Thus the absolute change in the corrected energy is at least $v^2/4$, giving
$$ 1\lesssim \sum_k\int v^{-6}d_k^{-4}|\dot y_k|\,dt. \tag{1} $$

For explicit constants set $M=m_1+m_2$, $c_0=2m_1m_2$. With $|x|\le c_0/v^2$ and $|x|\le d_k/2$ one has $|B_k|\le 3M m_k |x|^2/d_k^3$ and $|\nabla_{y_k} B_k|\le 38M m_k |x|^2/d_k^4$. Choosing $A/2$ so that $c_0\le A/4$ and $3M(\sum m_k)c_0^2/(A/2)^3\le 1/8$ gives
$$ v^6\le 152M c_0^2 \int \sum_k m_k |\dot y_k|/d_k^4\,dt. $$
The Lean theorem `PairMass.particle_crossing` proves this estimate starting with the individual equations of motion, using $A$ in its statement for the lower bound coefficient $A/2$ here.

This pays for arbitrarily many changes without requiring one large kick. The remainder of the proof estimates both of these costs.

## 4. Volume estimates

We record three elementary integrations. Shell factors for positions are included unless expressly stated otherwise.

**Two outer vectors.** For three centers with velocities $O(V)$, write $X,Y$ and $P,Z$ for two relative Jacobi positions and momenta. For fixed lengths $s=|X|,r=|Y|$ and angle $\theta$, the pushforward of momentum volume by $P\mapsto X\times P$ has density at most $CV/s^2$ on the perpendicular plane, supported in a disk of radius $CVs$. Use the analogous bound for $Y$. Imposing
$$ |X\times P+Y\times Z-a|\le H $$
with arbitrary fixed shift $a$ costs the following volume bound. The first planar vector must be in a strip of width $2H/|\sin\theta|$, and for each such vector the second lies in a disk of radius $H$. If the first is also restricted to norm at most $B$, the momentum integral is bounded by
$$ C V^2 H^3\min(Vs,B)/(s^2r^2|\sin\theta|). $$
After integration with $s^2r^2\sin\theta\,ds\,dr\,d\theta$ and the remaining compact angles this gives

* $C V^3 H^3 R Q^2$ if the three-center diameter is at most $R$ and one pair distance is at most $Q$, by choosing that pair first,
* $C V^4 H^3 B$ if both lengths are at most $C V$ and the specified pair angular momentum is at most $B$.

Collinear positions are negligible. Constants absorb fixed linear rescalings. A shift may depend on variables held fixed in this integration.

**Inner binary.** Suppose $|x|\lesssim W^{-2}$ and $|p_x|\lesssim |x|^{-1/2}$. With the other variables fixed, bounded total energy restricts $|p_x|^2$ to an interval of bounded length for each $x$. This gives binary volume $O(W^{-5})$ by integrating $C r^{-1/2}r^2\,dr$. If in addition $|e\cdot(x\times p_x)|\le l$ for a fixed unit vector $e$, the volume is also $O(l W^{-4})$. Indeed at fixed radius $|p_x|$, the fraction of directions is at most $l/(|p_x|\,r\sin\angle(e,x))$. Integrating $|p_x|\,d|p_x|$ over the shell is bounded, and the sine cancels in position angles. We can discard the binary spin in outer momentum tests by enlarging their tolerance by $O(1/W)$.

**Triple.** For a triple $C$ choose a closest pair, write $x,p_x$ for its Jacobi variables and $y,p$ for the third particle relative to the pair center. Write $D=|y|$, $w=1+|p|$, and
$$ S^2=\mu_x |x|^2+\mu_y |y|^2,\qquad
\mathbf L=x\times p_x+y\times p,\qquad L=|\mathbf L| .$$
$S$ is independent of the chosen pair. A closest pair has $|x|\lesssim D$ and both other distances comparable to $D$. This follows also by the parallel-axis identity for $|y|^2$. Name the remaining two bodies $a,b'$ and let $Q$ be the least of the three distances between $a,b'$ and the center of $C$. Use $R$ for their diameter.

When $S\le 2$, $Q$ is large and exterior Jacobi momenta have size at most $V$, take
$$ W=\max(1,|p|,D^{-1/2}, |\text{outer momenta}|). $$
Then the binary bounds just used hold: the potential magnitude is $O(1/|x|)$ and dominates all kinetic terms up to an additive constant. In particular $|\dot S|\lesssim W$ and $|\dot S|\lesssim w$ on $1\le S\le2$. Also
$$ R\lesssim W. \tag{2} $$
Indeed $I=\sum m_i|q_i-q_{\rm cm}|^2$ satisfies $I''=2K+2E\ge -C$ by homogeneity, where $K,E$ are reduced kinetic and total energies. Hence $I(t)\le C+T_0|I'(t)|$. The binary term in $I'$ is bounded and the other terms are $O((R+1)W)$, giving (2).

## 5. Directly negligible costs

Put $\eta=1/1000$, $q=v^{2/5}$. In (1) choose the specified hard binary and one third particle $k$. At a triple stop use the closest pair of the three and the remaining particle. In both cases $|x|\lesssim v^{-2}$, $D=|y|\gtrsim v^{-2}$, and the center and third form the triple of interest. In the first case $D$ is at least $(A/2)v^{-2}$ and in the second it is also $O(v^{-2})$.  We will disregard the following cases at a total expected cost tending to zero.

First suppose there is a second disjoint pair at distance $<c v^{-2}$, in addition to the selected pair. No other such pair is possible by the stopping rule and choice of $A$. At a triple stop, if a very close pair shares just one label with the selected pair, its other endpoint could be **outside** the designated triple. For this situation, enlarge the triple test to two adjacent edges of length $O_A(v^{-2})$ and group **all** pairs $<c v^{-2}$ first. If two such pairs are present, at least two of the three resulting centers are within $O_A(v^{-2})$. In applying the binary shell integration take either tight pair. With one such pair, if it straddles the designated triple, its center and the other two triple members are all within $O_A(v^{-2})$ and the fourth center is unrestricted. In this case the selected pair can be replaced by the straddling pair and the triple by that pair plus one of the other members. This puts a fourth body near the new triple. With no tight pair all individual velocities are $O(v)$ and one may use the designated pair. These are finite enlargements in estimating the occupation cost.

For two grouped pairs use binary volume $O(v^{-5})$ for the first. The second costs $O(v^{-3})$ even including the weight $1+|p_2|/v$, by integrating the full momentum ball $|p_2|\lesssim r_2^{-1/2}$ at $r_2\lesssim v^{-2}$. The three remaining centers give $O(v^4 D^2)$ by the outer estimate with $H=O(1)$ and $R\lesssim v$, since two are at most $O(D)$ apart. This applies also if the third particle in (1) belongs to that second pair. The cost in (1) is bounded by $C v^{-5}D^{-4}(1+|p_2|/v)$, and $v^3$ satisfies the same bound at a triple stop. The resulting integral is at most $C v^{-9}D^{-2}\lesssim v^{-5}$ per shell.

Otherwise all velocities outside the selected binary, including its center velocity, are $O(v)$. The shell with $w\lesssim U\le C v$ costs at most
$$ C v^{-5} D^3 U^3 \cdot v^4 Q_*^2 \cdot v^{-5}D^{-4}
 = C v^{-6}U^3 Q_*^2/D \tag{3} $$
when $Q\le Q_*$, using $Q_*\lesssim v$. Here the factors are the binary, third, outer and time-integrand bounds, respectively. In the outer estimate the shift $-y\times p$ is fixed, independent of the exterior velocities. In particular the following cases are negligible, even summed over shells.

* $Q\le 4q$ costs $O(v^{-1/5})$ per shell using $U\lesssim v$.
* $D\ge v^{-1+\eta}$ costs $O(v^{-\eta})$ per shell using $Q_*\lesssim v$.
* $D\gtrsim v^{-3/2}$ and $w\lesssim v^{3/4}$ cost $O(v^{-1/4})$ per shell.

The constants in the last bounds may be any fixed ones chosen later. In particular triple-stop states with the designated triple not well isolated have now been paid for. When a triple-stop interval contains even one well-isolated state we can instead use that state below. Otherwise the entire interval contributes to the negligible occupation cost.

## 6. Incoming slabs

Define a visit to be a connected component of the closed set of times where $S\le2$ and $Q\ge q$ on the compact trajectory interval up to and including the stop. Only visits containing a time with $S<1/2$ and $Q>4q$ matter. By continuity such a time has a left neighborhood in the component, even at the stop, and cannot be time zero because initial positions are bounded. These relevant components are disjoint compact intervals of positive length, so there are at most countably many since each contains a rational time. At each left endpoint $S=2$ or $Q=q$, by maximality. Throughout such a visit, including any stop endpoint, for the closest-pair variables,
$$ W\lesssim v,\quad W\gtrsim Q,\quad
|\mathbf L(t)-\mathbf L(t')|\lesssim q^{-3}=v^{-6/5}. \tag{4} $$
The first bound uses $D\gtrsim v^{-2}$ and the stopping estimates, the second is (2). The last follows by subtracting the common exterior acceleration at the triple center. Each remaining force per unit mass is $O(S Q^{-3})$ and the internal torques cancel.

There are two incoming slab costs. We bound their time integrals over **all** the stopped trajectories under consideration.

### Outer boundary

On $S\le2$, $q\le Q\le2q$, $L\lesssim v^{-3/4}$ use the cost $C W/q$ per unit time. This dominates $|\dot Q|/q$ wherever the derivative exists. Let $l=C v^{-3/4}$. At fixed $y$ the transverse momentum of the third relative to $y$ has size at most $(l+C/W)/D$ by the spin bound. The binary projection on the $y$ axis has size at most $l$. The triple therefore contributes at most
$$ C D W^{-4}(l+1/W)^2\min(1,l W) $$
using the two binary estimates and third volume $O(D^3 W((l+1/W)/D)^2)$. Outer volume is $O(W^4 q^2)$ using (2). Including the time cost gives
$$ C D W q (l+1/W)^2\min(1,l W)
 \lesssim q(W l^2+l)\lesssim v^{-1/10}. $$
This handles all dyadic $W,D$ after logarithmic losses.

### Inner boundary

On $1\le S\le2$, $\dot S<0$, $Q\ge q$, write $V=\max(1,|p|,|\text{outer momenta}|)$, so $V\asymp W$ and $q\lesssim V\lesssim v$. Restrict to
$$ L\lesssim v^\eta,\qquad
 w\gtrsim v^{3/4}\quad\text{or}\quad L\lesssim v^{-3/4}. \tag{5} $$
All fixed constants in these tests can be enlarged as needed. Use the time cost
$$ w (1+w L)^{-3}. \tag{6} $$

For dyadic $w,V$, let $h$ denote a dyadic upper scale of $\max(L,1/V)$, so $h\gtrsim1/V$. The factor in parentheses in (6) may use $h$ instead of $L$ up to constants since $w\lesssim V$. For fixed $p$ with $w$ large the allowed $y$ in this unit slab have volume $O((h/w)^2)$, from $|y\times p|\lesssim h$. For bounded $w$ integrate $p$ first at fixed $y$ to get the same joint bound $O(w^3(h/w)^2)$ by the transverse momentum constraint. Including the binary and (6), the inner contribution per shell is at most
$$ C V^{-5} f,\qquad f=(w h)^2/(1+w h)^3\le 1 . \tag{7} $$
The outer angular test can use $H=Cv^\eta$ and zero shift. For bounded $w$, (5) gives $h\lesssim v^{-3/4}+1/V$, so the unrestricted outer volume $O(V^6 H^3)$ suffices: $V H^3 h^2$ tends to zero by a power.

For large $w$ we need history. Put $\epsilon=1/20$. At the state in question, $|x|\lesssim V^{-2}$, and the hard binary has $e_{ij}\le-c_0 V^2$ by energy conservation, since the nonbinary potentials are bounded and the other kinetic energy is comparable to $V^2$. We have $y\cdot p<0$ and its magnitude is comparable to $w$, since $\dot S<0$, $x\cdot p_x=O(1/V)$ and $h/w$ is small by (5). Trace backwards until time zero or the first of

* the two exterior singles approach distance $V^{-\epsilon}$ from each other,
* one exterior single comes within $V^\epsilon$ of the messenger or binary center.

Throughout this trace the binary remains tight and the messenger and binary center stay a fixed positive distance apart. Indeed while that separation exceeds a fixed small constant the binary's energy derivative is $O(|p_x||x|)=O(1/V)$ as long as its binding is at least $c_0 V^2/2$. This uses the bounded tidal gradient. The center and messenger accelerations are bounded and the backward relative velocity along the initial separation is at least $c w$ initially. For $w$ above a fixed constant depending on $T_0$ it stays positive. Continuity proves both assertions. The exterior accelerations are $O(V^{2\epsilon})$, so speeds of all four effective centers remain $O(V)$ and positions $O(V)$ on the trace.

If the first event occurs or the trace reaches time zero, the relative angular momentum of the two singles at the slab has size $O(V^{1-\epsilon})$. At the event this follows from distance times speed, at zero from compactness. Its derivative has size $O(V^{1-2\epsilon})$ since their mutual force has zero torque and forces from the other two centers are $O(V^{-2\epsilon})$. Thus the second outer estimate with $B=CV^{1-\epsilon}$ and (7) gives at most $C H^3 V^{-\epsilon}$, a negative power of $v$.

In the remaining case let $X$ be the displacement of the exterior single relative to the triple center at the slab, and $u$ the corresponding relative velocity. Both are fixed by the exterior variables, whichever of the three outer pairs was used first. In fact for the exterior labels $i,j,k$, with Jacobi positions $r=q_i-q_j$, $s=q_k-q_{ij}$, the three relative positions are $r$, $(m_j/(m_i+m_j))r-s$ and $-(m_i/(m_i+m_j))r-s$, up to sign. Use the same combinations of Jacobi velocities for relative velocities. Here $C$ counts as one label of mass $m_C$ and the Jacobi velocities are the momenta divided by the corresponding reduced masses. With $y=q_{\rm third}-q_{\rm pair}$, the third and the inner binary center have velocities relative to $C$ equal to $p/m_{\rm third}$ and $-p/m_{\rm pair}$ respectively. The relative velocity of the exterior single with respect to the targeted part is therefore $u+\lambda p$ with $\lambda=-1/m_{\rm third}$ or $\lambda=1/m_{\rm pair}$. The initial relative position is $X+O(1)$. At some backward elapsed time $\tau\in(0,T_0]$ we must have
$$ |X-\tau(u+\lambda p)|\lesssim V^{2\epsilon}. $$
Since $|X|\ge Q\gtrsim v^{2/5}$, $\tau\gtrsim Q/V$. Thus for fixed exterior variables $p$ lies within $C V^{1+2\epsilon}/Q$ of the line $-u/\lambda+\mathbb R X$. The distance to this line is the norm of the cross product of $X/|X|$ with $p+u/\lambda$, a measurable function of the instantaneous state. The outer angular test has already been enlarged to $|\mathbf L_{\rm outer}|\le H$, independently of $p$. This saves a factor bounded by $C(V^{1+2\epsilon}/(Qw))^2$ in $p$ volume. The bound for $y$ at fixed $p$ used in (7) still applies. The exterior volume at scale $Q$ is $O(V^4 Q^2 H^3)$, so after (7) the cost is at most
$$ C H^3 V^{1+4\epsilon} f / w^2 . $$
When $w\gtrsim v^{3/4}$ use $f\le1$. Otherwise use $f/w^2\le h^2\lesssim v^{-3/2}+V^{-2}$. Both give power savings. All three tests involve only the instantaneous variables. We conclude that the inner boundary cost has vanishing integral, even after summing the logarithmically many shells.

## 7. Charging the visits

We now relate these costs to the actual stops. All constants are fixed before the limit in $v$. An important time in a visit is either a triple-stop test state from Section 3 with $Q>4q$, or a state contributing to (1) after the direct exclusions in Section 5 with $Q>4q$. At these times $S<1/2$ for large $v$. For the work test the hard binary is the unique closest pair by the choice of $A$.

In any visit containing an important time, $L\lesssim v^\eta$ throughout. Indeed at the test time the spin is $O(1/v)$, $D\lesssim v^{-1+\eta}$ and $|p|\lesssim v$. Apply (4).

### Fast passes

Call a visit fast if somewhere in it, in closest-pair coordinates,
$$ w\ge v^{3/4},\qquad w L\ge K_* , $$
where $K_*$ is a sufficiently large fixed constant. Write $w_*,L_*$ for these quantities there. Fix this binary for the following argument. We claim, throughout the visit,
$$ |p|\asymp w_*,\quad |x|\lesssim w_*^{-2},\quad
 D\gtrsim L_*/w_*,\quad
 \int D^{-4}\,dt\lesssim w_*^2/L_*^3. \tag{8} $$
In particular the chosen pair stays the unique closest pair.

Here are details. While the pair is closest and $p$ differs from its reference vector by at most a small fixed fraction of $w_*$, energy gives $|x|\lesssim w_*^{-2}$ and spin $O(1/w_*)$. Since $w_*\lesssim v$, (4) makes $L$ comparable to $L_*$. Therefore $D\gtrsim L_*/w_*$ by the angular identity. This makes $|x|/D\lesssim1/K_*$, excluding any change of closest pair, including at the reference time. The Jacobi momentum derivative has size $O(D^{-2})$ since the mutual force inside the binary cancels and the outside bodies are distant. Along the fixed direction of the reference momentum, the projection of $y$ has derivative at least $c w_*$. For $k=2,4$ the time integral of $D^{-k}$ on this interval is bounded by
$$ {C\over w_*}\int_{\mathbb R}
  \big((L_*/w_*)^2+s^2\big)^{-k/2}\,ds
 \lesssim w_*^{-1}(L_*/w_*)^{1-k}. $$
Explicitly, for $D\ge B>0$, $|s|\le D$ and $s'\ge W_0>0$ the derivative of $\arctan(s/B)$ is at least $B W_0/(2D^2)$. Thus the two integrals are at most $2\pi/(B W_0)$ and $2\pi/(B^3 W_0)$ respectively. In the formal argument $w$ in the fast reference estimates denotes the norm of the reference momentum, comparable to $w_*$, and $L$ in those estimates denotes half the reference spin magnitude. One can take $B=L/(4w)$, $W_0=w/(2\mu_y)$ in the bootstrap with momentum variation at most $w/2$.

For $k=2$ the momentum change is at most $C/L_*$, small compared with $w_*$ for large $K_*$. Continuity in both directions proves the claim. The visit lasts $O(1/w_*)$ since $S\le 2$.

During such a visit containing an important time, $Q>2q$ throughout because the exterior speeds are $O(v)$ and $v/w_*\le v^{1/4}$. It begins through $S=2$, as initial positions are bounded. The portion down to $S<1/2$ has integral of $(-\dot S)_+$ on $1\le S\le2$ at least one, where $r_+=\max(0,r)$. On this slab $|\dot S|\lesssim w$ and (5) holds. Hence its inner cost is at least $c(1+w_*L_*)^{-3}$.

A triple-stop state cannot occur there, because then $L\lesssim C_A/v$ and (4) would give $w_*L_*\lesssim C_A$. Choose $K_*$ larger. By (8) the work in (1) for this triple in the visit is bounded by
$$ C v^{-6} w_*^3/L_*^3
 \lesssim (1+w_*L_*)^{-3}. $$
This uses $w_*\lesssim v$, and holds even if the integration interval cuts off the pass. It also bounds the sum for that visit if several disjoint subintervals of the work test are used.

### Other visits

In a visit which is not fast and contains an important time, $L\lesssim v^{-3/4}$ throughout. To see it first at the test time, for a triple-stop state use $L\lesssim C_A/v$. For work with $w\ge v^{3/4}$ use the failure of the fast test. With smaller $w$ the direct exclusion gives $D\lesssim v^{-3/2}$, so $D w\lesssim v^{-3/4}$. Then use (4). In particular $w L$ stays bounded, using the fast test whenever $w\ge v^{3/4}$.

The visit must enter through $S=2$ or $Q=q$. In the first case its inner cost is bounded below by a fixed positive constant as above. In the second, the outer cost is bounded below by a fixed positive constant during the change from $q$ to $2q$. Follow just one of the three smooth exterior distances realizing the minimum at entry, until that distance first reaches $2q$. On this part $Q$ is between $q$ and $2q$, and the outer cost dominates the speed of the chosen distance divided by $q$. Ties at entry are harmless. Thus a single such visit is already negligible in initial measure.

## 8. Conclusion

Sum the two incoming integrals over the finitely many triples, and add the directly negligible time integrals. Their total has expectation tending to zero. For each fixed triple and each fast visit $J$ with an important time, the estimate just proved has the form
$$ \int_{J\cap\{\text{work times for this triple}\}}v^{-6}D^{-4}|\dot y|\,dt
   \lesssim \int_{J\cap\{\text{incoming inner slab satisfying (5)}\}}w(1+wL)^{-3}\,dt . $$
The pair is fixed on $J$. The disjointness and countability of the visits of that triple let us sum these inequalities by countable additivity, even with no uniform bound on the number of passages. A stopped trajectory either has one of the slow visits above, pays for the entire triple-stop test interval in Section 5, or pays for (1) through direct costs and fast-pass charges. In all cases the sum is bounded below by a fixed positive constant. The measure reaching the stop therefore tends to zero. Section 2 gives the forward claim after a countable exhaustion in the initial compact sets and time horizons. Initial coincidences lie in a finite union of proper linear subspaces. Velocity negation preserves volume, so almost every initial state admits both a forward solution and one with reversed velocities. Reversing time on the latter and joining at zero gives the stated result for all real times.

The exterior integral for two vectors in Section 4 is where the proof uses exactly five bodies. A sixth body would introduce another external vector and the same bounds would no longer decay.
