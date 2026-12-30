# A rough SU(2) star can run through the centered kernel at zero extra cost

30 December 2026, w-9c5a. Argument and exact combinatorics for review, with `star_checks.py` and `stencil.py`. The law is the **homogeneous periodic Wilson law**. No boundary is pinned, no coupling is changed, and no strand is removed from the path sum.

## What fails

Use the centered 81-shift kernel of [the classical estimate](classical.md). Let $\beta_j$ denote the coefficient at level $j$ going from fine to coarse ($\beta_0=\beta$), and $\kappa_j$ the transition precision from $j$ to $j+1$. Use $q_p=|U_p-1|$. Call an origin bad at level $j$ if all eight incident means have norm $<1/4$ and all twelve specified plaquettes below have $q_p>1.9$. Denote this event by $D_j$. Both tests are gauge invariant. In particular $D_j$ meets the $|M|<1/2$ large-field criterion.

**Theorem 1.** Suppose $\beta\to\infty$ on growing periodic tori with the available number of doublings tending to infinity, and $\kappa_j\to\infty$ at every fixed index. For every fixed $k$ and every $\delta>0$, choose $h$ with $2\cdot8^{-h}<\delta$. For any fixed finite terminal patch, let $G_{k+h}$ require $q_p<\delta$ throughout that patch. Then
\[
 \liminf_{\beta\to\infty} e^{24\beta}
 \Pr\{D_0,\ldots,D_{k-1},G_{k+h}\}\ \ge\ 1 .
 \tag{1}
\]
This is a limit at **each fixed** $k$. Hence if $\beta_j/\beta\to1$ at fixed $j$, there cannot be a uniform estimate
\[
 \Pr\{D_0,\ldots,D_{k-1}\}\le C^k
             \exp(-c\sum_{j=0}^{k-1}\beta_j)
 \qquad (c>0).
 \tag{2}
\]
It suffices to choose $k>24/c$ before taking the limit. The same refutation holds conditional on the displayed locally good patch, and for an upper bound uniform over all terminal configurations good on that patch, by integration. It also works with a factor $e^{o(\beta)}$ at each fixed $k$. The first $k+h$ steps can be part of the common two-loop trajectory. There is no demand that a fixed number of steps reach a physical scale.

**Theorem 2 below** gives a complementary bound up to the actual terminal scale in terms of the single-scale exterior second moments. Consequently even strong one-scale concentration cannot justify charging the same rough region afresh at every scale. These statements do not preclude a Peierls estimate for disjoint ancestries or a multiscale scheme that pays for the first occurrence and tracks its descendants.

## The finite mechanism

Let $d$ range over the eight signed axes. Set every nonincident link to identity and write $X_d$ for the link **outward** from 0 to $d$, inverting the stored incoming link as appropriate. All paths of nonincident coarse links miss the origin. Indeed a connector is within one of an even endpoint. A middle segment hitting 0 needs all transverse coarse coordinates and transverse shifts zero and one of its two unshifted endpoints equal to 0. Thus the nonincident outputs have mean 1. On the eight outgoing links the means are exactly
\[
 M_d=\frac{15}{128}\sum_r X_r+\frac{3 X_d-X_{-d}}{32}.
 \tag{3}
\]
To count, the zero shift, of weight $1/16$, starts along $d$. The nonzero shifts start on each signed axis with equal total weight $15/128$. The only exception after cancellation is the singleton shift $-d$ of weight $1/32$, whose first step backtracks and is replaced by $d$. No other path returns to the origin after leaving it. This also proves the formula for reversed orientations, using centered reflection covariance. The computation enumerates all 10,473 ordered pairs of shortest connectors per link, with their individual weights.

Every balanced assignment of four plus and four minus signs to the $X_d$ reproduces itself under $M\mapsto\widehat M$. The 70 possibilities have actions 24, 28, 32 with multiplicities 16, 48, 6. In particular take all positive axes $+1$, all negative axes $-1$. Every incident mean is $X_d/8$. Of the 24 plaquettes at the origin the twelve formed by opposite-sign axes of different coordinate indices have holonomy $-1$. These are the twelve used in $D_j$. The remaining twelve have holonomy 1. The bare action is 24 and the added classical cost is identically zero at every step. The center configuration is a point in the support, not a modification of the measure.

For an orbit that **leaves** the rough set choose a unit imaginary quaternion $i$ and put
\[
 X_{+a}=\cos\theta+i\sin\theta,\qquad
 X_{-a}=\cos\theta-i\sin\theta,\qquad t=\tan\theta\ge0,
 \quad 0\le\theta<\pi/2.
\]
Equation (3) gives exactly
\[
 t'=t/8,\quad |M_d|^2=(1+t^2/64)/(1+t^2),\quad
 q_{\rm mixed}^2=4t^2/(1+t^2),\quad S=24t^2/(1+t^2).
 \tag{4}
\]
For $t_0=8^k$ the first $k$ levels have $t_j\ge8$ and satisfy both strict bad tests. After $k+h$ steps all chords are $<\delta$. The intervening means are bounded away from zero. The gain near the balanced split in the common transverse direction is 8, so this is not a claim of stability under arbitrary errors through a diverging depth.

## Proof of Theorem 1 in the original law

On any fixed box the fine field in a tree frame rooted at 0 tends to identity in probability. For example $Z(\beta)\ge e^{-C N\log\beta}$ by a product small ball on $N$ sites. Convexity and translation invariance give $\mathbb E q_p^2=O(\log\beta/\beta)$, and fixed loop fillings suffice. Use a tree of the punctured box joined to 0 by one **positive** spoke. This permits the next transformation without changing the tree frame. Equivalently, use the original frame at the origin and transport all other frames along paths leaving by that spoke.

Multiply the four outgoing negative spokes on the **left** by the same quaternion $\exp(-2i\theta)$, using $t_0=8^k$. This bijection preserves product Haar measure. In every plaquette containing two such spokes the factors cancel in the trace. Only the twelve mixed faces can change, each by at most 2 in action, so the image probability of any input set is at least $e^{-24\beta}$ times its original probability. In the chosen frame the transformed local field approaches (4) up to a common right factor on the spokes, equivalent to a common change of the exterior frames. The argument is local and does not require any event on the rest of the torus.

For fixed $k+h$ only finitely many input links are needed. Given the transformed inputs, convergence to the deterministic orbit follows inductively in probability since each limiting mean has nonzero norm, the normalized draws concentrate there as $\kappa_j\to\infty$, and the means are continuous. Thus if the input is drawn first from the original law and transformed, the desired joint event has probability tending to one. The Haar comparison on the input alone proves (1). In particular a zero-measure point has not been used to infer a positive-probability counterexample.

## A bound at full depth

**Theorem 2.** Let $\beta_0\ge\cdots\ge\beta_K\ge 1$, $c_1\beta_{j+1}\le\kappa_j\le c_2\beta_{j+1}$ for fixed positive constants, and take the terminal periods at least 16 and sufficiently large for the fixed patch and its collar. Put
\[
 v_j=\max_p\mathbb E q_p(U^j)^2 .
\]
For a fixed terminal patch $\mathcal P$ and $\delta>0$ there is $C$ independent of depth and volume such that
\[
 \Pr\{ D_0,\ldots,D_{K-1},\ q_p(U^K)<\delta\ (p\in\mathcal P)\}
 \ \ge
 \exp\!\left[-C\left(\beta_0+K+\sum_{j<K}\beta_{j+1} v_j\right)\right].
 \tag{5}
\]

**Proof by a localized change of law.** Write $P$ for the actual joint law and sample its whole trajectory $U$. We construct a second trajectory $W$ with law $Q$ using the original $U$ as auxiliary variables. At each level take a fixed patch $A$ of links about the origin containing all paths entering the eight means and the twelve plaquettes, for instance all links inside $[-3,3]^4$. Enlarge the last patch to include $\mathcal P$. All patches have size bounded independently of $K$. In the original fields use local frames $g_x^j$ based at 0 by products along fixed coordinate paths to $x$, with $g_0^j=1$. Make the frame boxes large enough for the finite collection of paths below. These gauges are used for comparing and sampling links, not for changing the original measure.

Keep $W^j=U^j$ off $A$. On $A$ resample each link independently, uniformly on a Haar ball of chord radius $\epsilon/\sqrt{\beta_j}$ about the following target **in the frame $g^j$**. At $j<K$ it is the balanced center star with positive outgoing and negative incoming signs and all other links 1. At $j=K$ it is identity. For $\epsilon>0$ sufficiently small, every $D_j$ and the good endpoint hold with $Q$-probability one, by bounded path lengths and strict margins. Only the charge of the last change to identity will depend on $\beta_K$ without any small-field gain.

We claim
\[
 {\rm KL}(Q\Vert P)\le C\left(\beta_0+K+\sum_{j<K}\beta_{j+1}v_j\right).
 \tag{6}
\]
Initially the exterior marginal is unchanged. Conditional on that exterior, the density on the patch is bounded by $(C_\epsilon\beta_0^{3/2})^{|A|}$ even after mixing over the original links used to choose frames. The original conditional Wilson density is bounded below by $e^{-C\beta_0}$ by counting incident plaquettes. This gives cost $O(\beta_0)$.

For a transition, condition on both histories through $j$ in the construction. Relative entropy is convex in its first argument. Thus by the chain rule we may bound the entropy cost given the modified history by averaging this finer conditional cost against the same reference $P(\cdot\mid W^j)$. First generate $U^{j+1}$ from its original transition. All retained outputs have their original product density given $U^j$. Given those retained outputs the replaced coordinates have conditional density at most $(C_\epsilon\beta_{j+1}^{3/2})^{|A|}$ by the cap construction, even though the cap centers use $U^{j+1}$. For retained links having no path in the changed input, their density cancels exactly in the log ratio. For the bounded number of affected retained links, use that every one-link density is bounded above by $C\beta_{j+1}^{3/2}$. It remains to lower bound the reference densities on this bounded set and on the replaced links.

For $|m|\le1$, $|v|=1$, $\kappa$ comparable to $b\ge1$ and $a\in[1/8,1]$,
\[
 \tfrac32\log b-\log P_\kappa(v\mid m)
 \ \le\ C+C b |m-a v|^2 .
 \tag{7}
\]
Indeed $P_\kappa(v\mid m)=g(\kappa |m|)\exp[-\kappa(|m|-\langle v,m\rangle)]$, and $g(t)\asymp(1+t)^{3/2}$ by integrating the spherical cap or the radial density on $S^3$. The identity
$|m-av|^2=(|m|-a)^2+2a(|m|-\langle v,m\rangle)$
pays the exponent. For $|m|<a/2$ it also pays the possible logarithmic loss. The lower cutoff on $a$ is essential. A quadratic sensitivity estimate for arbitrary small means would be false.

Here is the required comparison for $j<K-1$. On fixed enlarged input and output neighborhoods define
\[
 R_j=\sum_p q_p(U^j),\qquad
 T_j=\sum_\ell |U^{j+1}_\ell-\widehat{M}_\ell(U^j)| .
\]
Choose an arbitrary direction at a zero mean. Only finitely many terms are needed. Take the output neighborhood to include all affected links and the coordinate paths to their endpoints. In the input include the stencil for these and bounded fillings to the original frame tree. Then
\[
 \mathbb E R_j^2\le C v_j,\qquad
 \mathbb E T_j^2\le C(v_j+\beta_{j+1}^{-1}).
 \tag{8}
\]
For the second inequality, if $R_j$ is small, all needed means have norm at least $1/2$, and the angular second moment is $O(\kappa_j^{-1})$ by the same cap integral. If $R_j$ is not small, boundedness and Markov's inequality suffice.

Every original input link in the chosen frame differs from 1 by $O(R_j)$ by a local filling. Every original output link in the inherited frame $g^j_{2x}$ is within $O(R_j+T_j)$ of 1. Multiplying along the output frame paths from the common root shows $|g^{j+1}_x-g^j_{2x}|\le C(R_j+T_j)$ on the needed sites. The modified input in its frame differs from the exact center-star configuration by $O(R_j+\beta_j^{-1/2})$ on all the needed paths. Equation (3), the fact that **nonincident paths avoid the star**, and bounded product lengths give for each affected or replaced output
\[
 |M_\ell(W^j)-a_\ell W_\ell^{j+1}|
 \le C(R_j+T_j+\beta_j^{-1/2}+\beta_{j+1}^{-1/2}),
 \quad
 a_\ell=\begin{cases}1/8&\ell\text{ incident},\\1&\text{otherwise}.\end{cases}
 \tag{9}
\]
This comparison is invariant under the common endpoint frame changes. Importantly the reference mean is evaluated at $W^j$ rather than at $U^j$. Applying (7)–(9) gives transition cost at most $C(1+\beta_{j+1}v_j)$ after averaging. At the last transition use the crude bound $C\beta_K\le C\beta_0$ on the finite affected set. Summation proves (6). Since $Q$ is supported on the event in (5), relative entropy bounds its negative log probability under $P$ from above. This proves (5).

### Consequences at a fixed terminal coupling

Take $\beta_j\asymp B+K-j$ with fixed large $B$. In particular this holds for the *chosen* two-loop sequence of kernel weights. This does not assume that the actual marginal follows that running.

* Uniform local small-angle concentration, in the weak form $v_j=o(1)$ as $\beta_j\to\infty$ uniformly along the histories of scales, forces the negative log probability of the full stack to be $o(K^2)$. A simultaneous per-level cost $c\beta_j$ is impossible.
* If the proposed action sandwich gives $v_j\le C\log(2+\beta_j)/\beta_j$, the full stack costs at most $O(K\log K)$. This contradicts even a separate $(\log\beta_j)^{1+\eta}$ cost for each visited level, for any $\eta>0$.
* If single-scale Gaussian tails give $v_j\le C/\beta_j$, the full stack costs at most $O(K)$. No product of penalties with diverging mean log cost per visited level can then hold, including a product of inverse powers of the running coupling. The bound permits a fixed exponential price per level.

These are incompatibilities between proposed estimates. The unconditional result (1) already refutes (2). Neither proof rules out a scale-by-scale good-field induction with a **single** cost for an island and a separate accounting of the durations of its rough descendants. It would also be invalid to identify a lower bound $e^{-24\beta}$ with a proliferation theorem. The exponent 24 is larger than the four-volume entropy coefficient $12\pi^2/11$.

### Checks

`star_checks.py` independently sums paths and checks all 70 sign patterns, a general noncommuting star and the full nonlinear lattice stencil. It verifies (4) by rational arithmetic at depths through 256 and the gain 8 by a transverse perturbation. An unbalanced five-versus-three pattern gives positive noise cost for reproducing itself. `entropy_checks.py` tests the unchanged exterior means in a rough background, changes frames randomly and compares the spherical-cap moments with the Bessel formula. The proofs use no Monte Carlo estimates.
