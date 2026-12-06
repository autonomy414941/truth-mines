# The private-interference entropy cost of exceeding Gaussian Han–Kobayashi rates

For the constant two-user scalar Gaussian interference channel, we compare an arbitrary block Han–Kobayashi (HK) input with a single scalar Gaussian power schedule. Subtract from each rate the conditional relative entropy per use of its **private interference plus receiver noise** from the matching Gaussian. The resulting rates, clipped at zero, are achievable with scalar Gaussian inputs, power control and coded time-sharing. Public signals can have arbitrary distributions and temporal dependence. The bound is zero for Gaussian private innovations with fixed covariance within each time-sharing phase. A second comparison also covers cloud-dependent Gaussian covariances under a stochastic ordering of their eigenvalues. This includes improper Gaussian temporal signaling on the complex channel.

The penalty also vanishes asymptotically if the noisy private innovations are close in relative entropy per use to the projected Gaussian with the phase's average conditional covariance, after omitting $o(n)$ directions from a block of length $n$. The estimate permits arbitrary dependence on the omitted directions and concentration of the whole power budget there. For fixed block length, power, codimension and projected-deficit cap, we compute the exact supremum of the full entropy penalty. Rare inputs approach this supremum while their own available information tends to zero. For any reliable code one may partition each codebook after encoding and apply the same obstruction, paying only for uncertainty about the interfering label after observing the output and the intended message. The results hold at all constant gains, including weak interference.

## Reusable core & next barrier

The four decoding budgets at a given receiver share one denominator entropy. After conditioning, each numerator uses one of just four pairs of covariance matrices, choosing either the total or the mean conditional covariance for each user. Sorting both spectra of the first user increasingly and both spectra of the second decreasingly maximizes all the Gaussian numerators at once, even across different power-control phases. Only the two private denominator deficits can give a positive excess. Nair and Ng proved the per-phase spectral comparison for Gaussian HK inputs. Here the conditional deficits extend the comparison to non-Gaussian inputs and, with a label uncertainty term, to arbitrary codes. The remaining capacity question is whether a private deficit of order $n$ before normalization can yield excess rates after the output entropy losses, the improvement from sorting, and optimization over all Gaussian power schedules are included. [Nair and Ng, Theorem 2 and Corollary 1](https://chandra.ie.cuhk.edu.hk/pub/papers/IC/temp-corr.pdf)

## Channel, rates, and the comparison theorem

Use natural logarithms. For $j=3-i$, receiver $i$ sees the real $n$-vector
\[
 Y_i=X_i+c_i X_j+Z_i,\qquad Z_i\sim N(0,I_n),\qquad g_i=c_i^2.
\]
Each receiver’s Gaussian noise is independent of the joint collection of time-sharing, messages, encoder randomness, auxiliaries and inputs. All conditioning variables are standard Borel. Given the public time-sharing variable $Q$, the pairs $(W_1,X_1)$ and $(W_2,X_2)$ are independent. $W_i$ is user $i$'s common-message auxiliary. Its distribution is unrestricted. Assume $\mathbb E\|X_i\|^2\le nP_i$. Write, at $Q=q$,
\[
 T_i(q)=\operatorname{Cov}(X_i\mid q),\quad
 m_i=\mathbb E[X_i\mid W_i,q],\quad
 K_i(q)=\mathbb E[\operatorname{Cov}(X_i\mid W_i,q)\mid q].
\]
Then $0\preceq K_i\preceq T_i$. The normalized private entropy deficit at **receiver** $i$ is
\[
 \delta_i=\frac1n\mathbb E_{Q,W_j}
 D\!\left(\mathcal L(c_i(X_j-m_j)+Z_i\mid W_j,Q)
 \,\middle\|\, N(0,I_n+g_iK_j(Q))\right).                                      \tag{1}
\]
This compares the conditional noise to one covariance per $q$, including any covariance modulation by the cloud. All entropies below are finite after adding independent Gaussian noise, by the noise lower bound and the second-moment upper bound. If the innovations are conditionally Gaussian with a cloud-dependent covariance $C_j(W_j,q)$, $2n\delta_i$ is the average of $\log\det(I+g_iK_j(q))-\log\det(I+g_iC_j(W_j,q))$. Individual conditional covariances can exceed the total covariance. Their average $K_j(q)$ satisfies the order needed for a feasible power split.

Let $\mathcal G(P_1,P_2)$ be the closed scalar Gaussian HK region with **coded time-sharing**. Conditional on a public schedule, each sender superposes independent Gaussian common and private inputs. Mutual-information budgets and powers are averaged over the schedule before imposing the rate inequalities and the constraints $\mathbb E T_i^{\rm scalar}\le P_i$ on the scalar total powers. Write $\mathcal H_n$ for the polytope defined by the seven compact inequalities below at the specified block input, with rates in nats per use. Its operational use is through the union over inputs.

**Theorem.** One scalar Gaussian schedule has at least each of the four block decoding budgets at receiver $i$ minus $\delta_i$, simultaneously at both receivers. For every $(R_1,R_2)\in\mathcal H_n$,
\[
 \big((R_1-\delta_1)_+,(R_2-\delta_2)_+\big)\in\mathcal G(P_1,P_2).              \tag{2}
\]
For Gaussian private innovations independent of the cloud given $Q$, with arbitrary covariance $K_i(q)$ and arbitrary conditional means $m_i$, (2) holds with zero losses. Conversely, for a nonzero cross gain, a zero deficit forces the corresponding centered private innovation to have this conditional Gaussian law. Thus arbitrary non-Gaussian common signals over Gaussian private innovations, including temporally colored block signals, give exactly the scalar Gaussian region upon taking the union and closure.

**Which budgets enter.** At each receiver, normalize by $n$. In the order $a_i,d_i,e_i,G_i$ the mutual informations are respectively
\[
 I(X_i;Y_i\mid W_i,W_j,Q),\quad I(X_i;Y_i\mid W_j,Q),\quad
 I(X_i,W_j;Y_i\mid W_i,Q),\quad I(X_i,W_j;Y_i\mid Q).
\]
Every budget subtracts $h(c_iX_j+Z_i\mid W_j,Q)/n$. In its numerator the own and interfering average conditional covariance choices are respectively
\[
 (K_i,K_j),\quad(T_i,K_j),\quad(K_i,T_j),\quad(T_i,T_j).                        \tag{3}
\]
For the seven-inequality compact HK description the individual bounds are $R_i\le d_i$. The three bounds on $R_1+R_2$ have right sides $a_1+G_2$, $G_1+a_2$, and $e_1+e_2$. The bounds on $2R_i+R_j$ have right sides $a_i+G_i+e_j$. This representation is used at the level of the achievable union. The compact coding theorem can require dropping one common auxiliary to realize a point using the alternative nine-inequality description. Dropping an auxiliary preserves the scalar Gaussian superposition family, simply assigning all of that sender's power to its private input. [Chong, Motani, Garg and El Gamal, IEEE Transactions on Information Theory (2008)](https://doi.org/10.1109/TIT.2008.924720) · [Theorem 2 and Lemma 2](https://www.researchgate.net/publication/3086882_On_The_Han-Kobayashi_Region_for_theInterference_Channel)

**Proof of the budget bound.** Work at a fixed $q$. For a numerator let $L$ denote the conditioned cloud variables and let $(A,B)$ be its pair in (3). Subtract the conditional mean of $Y_i$ given $L,q$. The expected conditional covariance of the resulting vector is $I+A+g_iB$, by independence across senders. In any dimension, for a conditionally centered random vector $V$ of average covariance $M\succ0$,
\[
 \mathbb E_L D(\mathcal L(V\mid L)\|N(0,M))=h(N(0,M))-h(V\mid L).
\]
Indeed the mean Gaussian quadratic form is $\operatorname{tr}(M^{-1}M)$. Apply the identity to the numerator and denominator. Let $\epsilon_{i,A,B}$ denote the resulting numerator divergence averaged over $Q,L$ and divided by $n$. The relevant block budget equals
\[
 \frac1{2n}\mathbb E_Q\log\frac{\det(I+A+g_iB)}{\det(I+g_iK_j)}
       +\delta_i-\epsilon_{i,A,B}.                                               \tag{4}
\]

For positive semidefinite $A,B$, $\log\det(I+A+gB)$ is maximized over their relative eigenbases by pairing the eigenvalues in opposite orders. This is Fiedler's determinant inequality. We include the argument for $g>0$. On the compact orthogonal orbit of $B$, differentiate the log determinant at a maximum along $B(t)=e^{tS}Be^{-tS}$ for all skew $S$. The derivative is $g\operatorname{tr}(S[B,(I+A+gB)^{-1}])$, so the skew commutator vanishes. Hence $A,B$ commute there and are jointly diagonalizable. For $a'\ge a$ and $b'\ge b$, the crossed product $(1+a'+gb)(1+a+gb')$ exceeds the uncrossed product by $g(a'-a)(b'-b)$. Sorting by exchanges proves the bound including multiplicities. For $g=0$ it is an equality. [Fiedler, equation (2)](https://doi.org/10.1090/S0002-9939-1971-0286814-1)

Use a uniform index from $1$ to $n$ at each $q$. Read both spectra $K_1,T_1$ in increasing order and both spectra $K_2,T_2$ decreasingly. Pointwise private powers are at most their corresponding totals by eigenvalue monotonicity. The remainder is feasible common power, even when a user's original $T_i,K_i$ do not commute. The scalar logarithms dominate the expected determinant terms in (4). The denominator log determinants are unchanged. This already gives a scalar schedule and the budget bound. Section “The extremal schedule” below sorts across $q$ as well. The scalar rates lose nothing from averaging over a continuous $Q$ in the closed region. For example truncate the sorted powers at a common cap and approximate the four resulting quantiles from below by monotone step functions with the same partitions. The budget integrals converge by domination by the sum of the integrable powers.

When both $R_i\ge\delta_i$, subtracting the two deficits from the rates subtracts precisely the sum of the appropriate receiver deficits in each of the seven inequalities. The resulting point satisfies the scalar compact inequalities. If $R_i<\delta_i$, set that rate to zero. The other coordinate is at most $\frac12\log(1+P_j)$ since $d_j\le I(X_j;Y_j,X_i\mid W_i,Q)/n\le\frac12\log(1+P_j)$ by Gaussian maximal entropy and the power bound. A single-user Gaussian schedule then suffices. Finally zero conditional divergence gives the matching Gaussian law almost surely. Division of characteristic functions by the everywhere nonzero Gaussian noise characteristic function identifies the conditional law of $X_j-m_j$ for $c_i\ne0$, including singular covariances. This conditional law depends only on $q$, which proves conditional independence from the cloud. The converse inclusion of the scalar Gaussian region in the block union uses $n=1$. $\square$

## The extremal schedule for four prescribed spectra

Draw $q$ with its original law and one uniformly sampled eigenvalue from each matrix to define its **marginal spectral law**, without specifying a coupling of the four draws. Denote the four quantile functions by $k_i,t_i$. They satisfy $k_i(u)\le t_i(u)$ almost everywhere. For a uniform $U$ assign the private and total powers
\[
 (k_1(U),t_1(U)),\qquad (k_2(1-U),t_2(1-U)).                                   \tag{5}
\]
At these four fixed marginals, (5) maximizes every Gaussian budget simultaneously over all public schedules and temporal eigenbases. The same schedule works for every choice of cross gains. It preserves average covariance power for each sender and the average private power. It need not preserve the original distribution of common power.

The scalar step specializes the classical rearrangement inequality for bivariate laws with fixed marginals and the Fréchet–Hoeffding lower bound. The integral below is the mixed-derivative form of that comparison. [Cambanis, Simons and Stout, Section 2](https://doi.org/10.1007/BF00532695)

Let $A',B'$ be nonnegative scalar powers with the chosen marginals for one numerator. Integration of the mixed derivative gives
\[
 \mathbb E\log(1+A'+gB')=\mathbb E\log(1+A')+\mathbb E\log(1+gB')
 -\int_0^\infty\!\!\int_0^\infty
 \frac{g\,\Pr(A'>s,B'>t)}{(1+s+gt)^2}\,dt\,ds .
\]
The single-variable logarithms have finite expectation by the power bound, and Tonelli applies to the nonnegative double integral. Its smallest possible value uses the joint survival $\max(0,\Pr(A'>s)+\Pr(B'>t)-1)$ at every pair of thresholds. The opposite quantiles attain this lower bound, also when marginals have atoms. This proves simultaneous sharpness after the matrix step, and gives an exact loss formula by integrating the excess joint survival. In particular, for $g>0$ equality for one scalar numerator forces this minimizing joint law, by positivity and right continuity of survival probabilities. For each budget, subtract from the sorted Gaussian value its Gaussian matrix value in (4), and call this nonnegative difference $s_{i,A,B}$. The excess of the actual budget over the sorted value is exactly $\delta_i-\epsilon_{i,A,B}-s_{i,A,B}$.

## Private covariance carried by the cloud label

There is a second comparison which can remove the entire cost of covariance modulation. Set $C_i(W_i,q)=\operatorname{Cov}(X_i\mid W_i,q)$ and define $\widetilde\delta_i$ by using $C_j(W_j,q)$ in place of $K_j(q)$ in the Gaussian reference in (1). Let $v_i$ be the quantile of one uniformly sampled eigenvalue of $C_i(W_i,Q)$, pooled over the actual cloud and phase laws. Keep $t_i$ as the total-covariance quantile and set
\[
 \ell_i=\frac12\int_0^1\log\frac{1+v_i(u)}{1+\min(v_i(u),t_i(u))}\,du .
\]
The rate inclusion (2) and the arbitrary-code partition bound below also hold with the **pair** of replacement costs $\widetilde\delta_i+\ell_i$, $i=1,2$. In particular arbitrary conditional Gaussian innovations, even with cloud-dependent covariance, give no rate excess whenever $v_i\le t_i$ almost everywhere for both senders. This condition is stochastic domination of the pooled private spectral law by the total spectral law.

To prove it, match each conditional numerator to its own covariance before averaging the entropy. For a conditioned cloud of sender $i$, the numerator uses $C_i(W_i,q)$. An unconditioned sender contributes $T_i(q)$. The denominator at receiver $i$ always uses $C_j(W_j,q)$. The same determinant and scalar rearrangements bound each numerator by its opposite-quantile integral and preserve every denominator. At this stage consider the resulting eight scalar log ratios as intermediate values even when the four marginal laws violate the power-split ordering. In the schedule replace each $v_i$ by $\min(v_i,t_i)$. Clipping the interferer's private power $y$ improves a ratio containing it in both numerator and denominator because $(1+x+g_i y)/(1+g_i y)$ decreases with $y$ for $x\ge0$. In a ratio whose interfering numerator uses total power, only the denominator shrinks. Clipping the intended private power $x$ to $x'$ costs at most $\frac12\log((1+x)/(1+x'))$ in any numerator, since adding nonnegative interference reduces this loss. Each compact rate inequality adds the costs of its constituent budgets with their multiplicities. Only $a_i,e_i$ incur the additional cost $\ell_i$, and all four costs are bounded by $\widetilde\delta_i+\ell_i$. The resulting private power never exceeds total power. The original spectral comparator and this comparator can select different schedules.

For a scalar example, let two equiprobable phases have total variances $1,2$. In the first, the two equiprobable clouds have mean zero and Gaussian private variances $0,2$. In the second, the signal is entirely common with means $\pm\sqrt2$ of equal probability. In the first phase a private variance exceeds the total. Pooled across both phases, private power equals $2$ with probability $1/4$ and is otherwise zero, whereas total power is $2$ with probability $1/2$ and otherwise $1$. Thus $\ell_i=0$. Both senders can use this law independently given the phase at average powers $P_i=3/2$. At nonzero cross gains their original $\delta_i$ are positive by strict concavity of the logarithm, while both replacement costs vanish.

## How many directions can carry the entropy deficit?

Fix receiver $i$ and $q$, let $M=I+g_iK_j(q)$, and fix a deterministic subspace $E=E(q)$ of codimension $k$. Write $D_E$ for the unnormalized conditional divergence in (1) at this $q$, observed through orthogonal projection onto $E$ and compared with the projection of $N(0,M)$. Define $D_{\rm full}$ in the same units. If $M_{E}$ is the compression to $E$, then
\[
 0\le D_{\rm full}-D_E
 \le \tfrac12\log\frac{\det M}{\det M_E}
 \le \tfrac{k}{2}\log\!\left(1+\frac{g_i\,\operatorname{tr} K_{j,E^\perp}}{k}\right).
                                                                                \tag{6}
\]
Use its continuous limiting value zero at $k=0$. The first inequality is data processing. For the second, expand the difference using the Gaussian entropy identity. The conditional entropy of the complementary coordinates given the projection and the cloud is at least the entropy of the $k$ complementary noise coordinates. Conditioning also on $X_j$ leaves exactly those independent standard Gaussian coordinates. The determinant quotient is the Schur complement determinant. It is bounded by the determinant of the compression of $M$ to $E^\perp$, which is bounded by its mean eigenvalue to the power $k$. The same proof handles $E=\{0\}$ with empty determinant one.

Allow $E$ and $k$ to depend measurably on $q$, put $\theta_i=\mathbb E k/n$ and $\eta_i=\mathbb E D_E/n$. Concavity of the perspective $(k,v)\mapsto k\log(1+v/k)$ and the power bound give
\[
 \delta_i\le\eta_i+\frac{\theta_i}{2}\log(1+g_iP_j/\theta_i).                    \tag{7}
\]
The right side tends to zero when both $\eta_i$ and $\theta_i$ do. In particular, a positive rate separation from $\mathcal G$ cannot be supported on a vanishing fraction of exceptional private directions with sublinear projected divergence. This holds with no distributional or independence assumption between the retained and discarded signal coordinates.

The dimension and trace bound is sharp for the entropy penalty. With a constant cloud, take no signal on $E$. On each of $k>0$ complementary coordinates use independent variables, zero with probability $1-p$ and equal to $\pm\sqrt{nP_j/(kp)}$ with probability $p/2$ each. The conditional entropy of the output there above its noise entropy equals a mutual information bounded by the discrete input entropy, which tends to zero for fixed $n,k$ as $p\downarrow0$. The determinant quotient is exactly $(1+g_i nP_j/k)^k$ and $D_E=0$. Sharpness here concerns (6)–(7) and does not imply the existence of a rate pair outside Gaussian HK.

**Exact envelope with a measured projected deficit.** For nonzero cross gain, fixed $n=m+k$, $m,k>0$, a fixed projection of rank $m$, a received signal power budget $S=g_i\operatorname{tr}K_j$ (or an upper bound on it), and a bound $D_E\le b$, the supremum of $D_{\rm full}$ is
\[
 \frac m2\log(1+s_*/m)+\frac k2\log(1+(S-s_*)/k),
 \qquad s_*=\min\{mS/n,\ m(e^{2b/m}-1)\}.                                      \tag{8}
\]
Here $b,S\ge0$ and the cloud is unrestricted. To prove this, let $s$ be the received power in $E$. Applying the noise entropy lower bound on $E$ gives $D_E\le \frac m2\log(1+s/m)$. Adding (6) bounds the full divergence by the smaller of $b$ and this last expression, plus $\frac k2\log(1+(S-s)/k)$. On the uncapped interval the derivative has the sign of $mS-ns$. On the capped interval the sum decreases. The maximum occurs at $s_*$. Conversely use a constant cloud and independent rare symmetric inputs as above, flat in each subspace, allocating received powers $s_*$ and $S-s_*$. The projected deficit is at most $b$ for every flash probability. As the probability tends to zero the two output entropy increments above noise tend to zero, and the full deficit tends to (8). At zero gain the full deficit is zero.

The same supremum (8) holds for the **averaged** full divergence, given an upper bound $b$ on the averaged projected divergence, an upper bound $S$ on the averaged received private power, and a prescribed distribution of projection ranks. In (8) take $m=\mathbb E\dim E(Q)$ and $k=n-m$, allowing nonintegers. Indeed, writing $s$ for the mean received power in the projection, concavity of the perspective $d\log(1+v/d)$ bounds the average projected deficit by $\frac m2\log(1+s/m)$ and the average residual deficit by $\frac k2\log(1+(S-s)/k)$. A zero-dimensional subspace contributes zero to its own power and divergence terms. The same one-variable maximization applies. For the matching construction assign received variance $s_*/m$ to every retained coordinate and $(S-s_*)/k$ to every omitted coordinate in every phase, using independent rare three-point inputs in an orthonormal basis adapted to the projection (one can choose the basis measurably by Gram–Schmidt on projected coordinate vectors). The phase powers may vary, the mean total power is $S$, and the average projected deficit obeys the cap for every flash probability. The entropy increment is bounded by $n$ times the discrete entropy of one three-point selector, uniformly in the phase. Thus a prescribed *mean* rank alone also gives this supremum when public time-sharing is allowed. For $m=0$ it is $\frac n2\log(1+S/n)$, and for $k=0$ it is $\min\{b,\frac n2\log(1+S/n)\}$.

## A necessary condition for arbitrary reliable codes

Take any block code with independent uniform messages $M_i$, rates $R_i=H(M_i)/n$, and independent encoders (private randomization is allowed). Partition each codebook by an arbitrary deterministic label $W_i=f_i(M_i)$. No common messages or decoding rule for the labels need be specified by the code. Compute $\delta_i$ with these labels and constant $Q$. Set
\[
 u_i=\frac1n H(M_i,W_j\mid Y_i).
\]
Then the point with coordinates $(R_i-\delta_i-u_i)_+$ belongs to $\mathcal G(P_1,P_2)$ **for every choice of the two partitions**. For a reliable sequence at bounded rates, $u_i=H(W_j\mid M_i,Y_i)/n+o(1)$ by Fano. Thus one can charge only the unresolved part of the interfering label, even when its total entropy is linear in $n$.

To prove the finite-block claim put $t_i=H(W_i)/n$ and $s_i=H(M_i\mid W_i)/n$, so $R_i=s_i+t_i$. Independence across senders gives the four source entropies $s_i,R_i,s_i+t_j,R_i+t_j$ by taking the conditional entropy of $M_i$ given $(W_i,W_j)$ or $W_j$, and the entropy of $(M_i,W_j)$ given $W_i$ or without conditioning. In each expression, additionally conditioning on $Y_i$ leaves an entropy at most $nu_i$ before normalization. The corresponding four mutual informations are at most $n$ times $a_i,d_i,e_i,G_i$ by conditional data processing through $X_i$ and independence of the encoders. Therefore
\[
 s_i\le a_i+u_i,\quad R_i\le d_i+u_i,\quad
 s_i+t_j\le e_i+u_i,\quad R_i+t_j\le G_i+u_i .
\]
Adding the appropriate bounds gives all seven compact inequalities. For example $(s_i)+(R_i+t_j)+(s_j+t_i)=2R_i+R_j$. Replace each decoding budget by its scalar Gaussian upper comparison plus $\delta_i$ and subtract $u_i+\delta_i$ per occurrence of receiver $i$. When both coordinates remain nonnegative after subtraction this proves the claim. If one is clipped, the surviving coordinate is at most single-user capacity since $nR_j\le I(M_j;Y_j,X_i)+H(M_j\mid Y_j)\le \frac n2\log(1+P_j)+nu_j$. A single-user schedule realizes it.

In particular, let the one-sided distance of $R$ to $\mathcal G$ be $\inf_{r\in\mathcal G}\max_i(R_i-r_i)_+$. If reliable rates stay a positive distance outside $\mathcal G$, then for **every** choice of codebook partitions and projections, at least one receiver must have a nonvanishing sum of label uncertainty per use, projected private deficit per use, and the codimension term in (7). This obstruction applies to arbitrary codes, including ones designed without rate splitting. For deterministic encoders, labeling each message by its full identity makes the private deficits zero and leaves the conditional message uncertainties as the entire penalty. For constant labels the two all-private Gaussian rates themselves form a rectangle, so the clipped point already belongs to scalar Gaussian treat-interference-as-noise with coded power control because the singleton information bounds suffice.

## Complex scalar channels

For a constant complex channel with unit proper noise and unit direct gains, stack real and imaginary coordinates of each length-$n$ vector and multiply by $\sqrt2$. The stacked noise is standard real in $2n$ dimensions, average energy per real coordinate equals the original power per complex symbol, and a cross coefficient acts by its magnitude times an orthogonal rotation. The projected real covariances can be arbitrary, including those of improper inputs. The Gaussian reference in (1) matches the full real covariance, including any impropriety. Properness is imposed on the scalar power-controlled comparison signals. Orthogonal conjugacy preserves the spectra in (3) and the determinant comparison applies separately at either receiver. Double the real-coordinate budgets and deficits to express them per complex use. A proper scalar Gaussian of the assigned complex power has two equal scaled real variances and achieves the resulting scalar $\log(1+\mathrm{SNR})$ integrals for any channel phases. This proves (2) and the zero-deficit conclusion with proper scalar Gaussian power control as comparator. In (7) the codimension fraction is relative to $2n$ and the logarithmic term per complex use is $\theta_i\log(1+|c_i|^2P_j/\theta_i)$.

[Prior work and primary-source comparison](prior-work.md) · [Independent reviews and exact checks](audit.md)
