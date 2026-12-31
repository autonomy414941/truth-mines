# Sharp critical transport from Fourier distance

The Results entry points in `TruthMines.Results.FourierCritical` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

Take real orders $1\le p<q$, dimension $d\ge 1$ and define
$$
m=d/2,\qquad a=\frac{q}{q+m},\qquad s=(m+p)a,\qquad H=\log(1/D).
$$
For small $D>0$, the largest possible cost $W_s^s$ under an order $p$ Fourier discrepancy bound $D$, unit weak $q$ tails and a $q$-moment budget $1\le B\le H$ has order
$$
\boxed{(D H)^a B^{1-a}}.
$$

Both constants may depend on $d,p,q$ and are independent of $D,B$. Taking $B=1$ gives the ordinary moment class, since that moment bound already implies the tail bound. At $B=H$ one can drop the ordinary moment bound altogether. The sharp powers of the logarithm at the two ends are therefore $a$ and $1$, respectively.

## Exact statements

For a probability law $\mu$ on $\mathbb R^d$, write $\varphi_\mu$ for its characteristic function and require $\mu\{|x|\ge R\}\le R^{-q}$ at every $R>0$, and likewise for $\nu$.

* [Upper](Upper.lean) assumes $H\ge 1$ and, when $B<H$, that each integral of $|x|^q$ is at most $B$. For every $\xi$, require the root mean square of $|\varphi_\mu(g\xi)-\varphi_\nu(g\xi)|$ over Haar rotations and reflections $g$ to be at most $D|\xi|^p$. There is a probability coupling of the given laws with integral of $|x-y|^s$ at most $C_{d,p,q}(D H)^a B^{1-a}$.
* [Lower](Lower.lean) works for **every** $D>0$ with $H\ge 4q$ and every $1\le B\le H$. There are compactly supported probability laws with the required tails, both ordinary moments at most $B$ even at $B=H$, and $|\varphi_\mu(\xi)-\varphi_\nu(\xi)|\le D|\xi|^p$ pointwise. Every probability coupling has cost at least $c_{d,p,q}(D H)^a B^{1-a}$.

Both theorems include integrability of the cost. The Wasserstein notation abbreviates taking the infimum over couplings. The two bounds give the same order under either the mean-square or the pointwise Fourier constraint. Here $D$ is an upper budget, with no equality constraint on the discrepancy.

[Carrillo and Toscani, Corollary 2.17](https://mate.unipv.it/toscani/publi/Notes_PE_CarrilloToscani.pdf) and [Terzioglu and Murray, Proposition 4.4 and §7](https://arxiv.org/abs/2605.00375) study recovery of quadratic transport from Fourier distance of order two. [FourierTransport](../FourierTransport) gives the optimal exponent for that problem and a comparison across different orders. Its strong comparison excludes the critical index $s$. Integrating its weak estimate together with the tail bound gives the upper rate $D^a H$ on both classes. Its unit-ball examples force only $D^a$ at this index. The present result determines the missing strong cost, including how the logarithmic loss varies with the ordinary moment budget.

## Upper bound

Choose $L=(B/(D H))^{1/(q-p)}$ and work in coordinates $x/L$. Send the part outside the unit ball to a distinguished point. The proof in [Funding](../MomentSlicing/Funding.lean) and [PowerPlan](../MomentSlicing/PowerPlan.lean) allows a different bound $w_i$ on smoothed test discrepancies at each geometric scale $r_i$. The compact plan costs at most a constant times $\sum_i w_i r_i^s$.

1. At scale $r$ use a window of radius comparable to $r^{s/q}$. [Prices](Prices.lean) bounds the contribution to the cost by a constant times
   $$
   \min(r^s,D/L^p)+r^s(\mu+\nu)\{|x|\ge L r^{s/q}\}.
   $$
   The first term uses both the localized Fourier estimate and the height of the smoothed test.
2. [Loss](Loss.lean) uses $\min(u,v)\le u^{1/H}v^{1-1/H}$. The first term sums to $O(H D/L^p)$. At $B=H$ the tail term is bounded the same way using $\min(r^s,L^{-q})$. With ordinary moments, [Outer](Outer.lean) instead sums the indicators before integrating. At each $x$, the sum of $L^q r^s$ over scales with $L^q r^s\le |x|^q$ is at most $2|x|^q$.
3. [Balance](Balance.lean) and [Sum](Sum.lean) give $H D/L^p=B/L^q$. [LiftMoment](../MomentSlicing/LiftMoment.lean) restores the original marginals at an additional cost $O(L^{s-q})$ in physical coordinates. The total is $O(B L^{s-q})$, as claimed.

## Lower bound

Take $N=\lfloor H/(2q)\rfloor$, $E=D H/B$, $t=B/(H(24+6^q))$. At radius $R_i=2^i$, $0\le i<N$, give each law a layer of mass $t(1-2^{-q})R_i^{-q}$, filling out each probability at zero. The [mixture estimates](../../Core/Analysis/TransportDual/DyadicLayers.lean) also serve the sliced examples in [SlicingSharpness](../SlicingSharpness). The two constructions have different constraints on their observations.

[Grid](Grid.lean) and [Choice](Choice.lean) use the compact [Fourier mesh](../../Core/Analysis/TransportDual/Fourier/Mesh.lean) in the unit ball with relative spacing $r_i=(E R_i^{q-p})^{1/(m+p)}$. [Schedule](Schedule.lean) ensures $r_i\le1$. Dilate by $R_i$ and put the two carriers in the same annulus of radii $4R_i$ to $6R_i$. Write $\ell_i=R_i r_i$.

* **Cost adds.** [Carriers](Carriers.lean) proves that a source point of layer $i$ is at distance at least $c_{d,p}\ell_i$ from every target layer and the origin. Hence each layer costs at least a constant times $t R_i^{-q}\ell_i^s=t E^a$. [Families](Families.lean) applies this to arbitrary couplings.
* **Fourier errors stay bounded.** Since $R_i^{-q}r_i^m\ell_i^p=E$, the layer's contribution after division by $|\xi|^p$ is bounded by $4tE\min(\ell_i|\xi|,1/(\ell_i|\xi|))$ for $\xi\ne0$. At low frequencies this uses an extra order of cancellation in the mesh. The $\ell_i$ at least double at every step. [Pulses](Pulses.lean) and [Char](Char.lean) sum the errors by telescoping, giving an overall bound $24tE\le D$.

[Assembly](Assembly.lean) and [Dilution](Dilution.lean) verify both budgets and $tN\ge c_q B$. Thus the cost is at least a constant times $B E^a$, the stated rate.
