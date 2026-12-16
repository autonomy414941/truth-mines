# A Markov input and a lower bound for binary deletion capacity

Write $C(d)$ for capacity in bits per input bit of the channel that independently deletes each bit with probability $d$. We obtain

$$
\boxed{\displaystyle \lim_{d\uparrow 1}\frac{C(d)}{1-d}
 = \inf_{0\le d<1}\frac{C(d)}{1-d} > 0.13067.}
$$

The equality is [Dalai, Theorem 2](https://marco-dalai.unibs.it/pub/D_ISIT_2011.pdf). For comparison, [Rubinstein–Con](https://arxiv.org/abs/2305.07156) give $0.1221$, [Papailiopoulos, §9 and Table 8](https://arxiv.org/html/2609.19412v1#S9) gives $0.125150570101$, [Correia](https://doi.org/10.5281/zenodo.25166245) reports a three-piece alignment bound above $0.12640863$, and the [hidden-boundary certificate](../deletion-channel-hidden-run-boundaries/) gives $0.126898827318$. The limiting coefficient remains unknown.

The closest comparison is [*Binary Deletion Channel Capacity: Sharp All-Rate Bounds, High-Deletion Limits, and Infinite Memory of Optimal Inputs*, Theorem 2 and §§4.3–4.5](https://github.com/anadim/information-theory/blob/58f8126baba668a02b5b0f0b219582420eab58aa/deletion-channel/paper/paper.pdf). It reports $0.130110267728$ as a lower bound. That work already uses a Markov run source, conditions on the state before the preceding output run, and rounds a likelihood recursion to adjacent grid points. Its equation (38) recovers conditional mutual information between endpoint counts on traces with two excess input runs.

Here we split the posterior of the number of skipped opposite runs in **one output group**. We partition the competing explanations by moving one skip to a later group. The comparison works when the first group already has multiple skips and when the group that receives the skip already has skips of its own. For example, $(2,0,2)$ and $(1,0,3)$ both use eleven input runs for three output runs. Increasing the horizon in the two-excess-position calculation does not admit this comparison. The cost of the new recursion grows linearly with the number of output groups searched. The marked contribution for the seven-state source here is only about $0.11548$. The ambiguity term supplies over $0.01519$.

[verify.py](verify.py) certifies the finite inequalities from the source parameters alone, using integers and fractions. The information-theoretic reduction below is a mathematical proof outside the Lean kernel.

## The source viewed from an output run

Use the Poisson-repeat channel of intensity $\lambda=21/200$. Each bit emits independently a Poisson number of copies. Let the input alternate in runs of lengths $L_i$ from **LENGTH**, with transition matrix $P$ given by **P** divided by $100000$ in the verifier. Set $\mu_i=\lambda L_i$, $z_i=e^{-\mu_i}$, $Z=\operatorname{diag}(z)$, and let $\pi$ be the stationary row of $P$. Write

$$
 M=\pi\mu,\qquad v=\pi-uZ,\qquad u=vP,\qquad
 b=P(\mathbf 1-z),\qquad B=PZP,\qquad
 \alpha=vb=u(\mathbf 1-z).
$$

The map $u\mapsto(\pi-uZ)P$ preserves $[0,\pi]$ and contracts in $\ell^1$ by at most $\max z_i<1$. In particular these equations specify positive weights.

Start an output run at a positive input run, meaning one with nonzero count. Its **group** consists of this run and all input runs up to but excluding the first positive opposite-bit run. Thus its type $T$ has the form

$$
 (x,y_1,r_1,\ldots,y_I,r_I).
$$

Call $I$ the skip count. The $I$ opposite runs $y_j$ are silent. The $r_j$ emit freely, possibly zero. The group ends at input state $l$, equal to $r_I$ or to $x$ if $I=0$. Let $Q$ be its positive output length. Use $\beta_a(q)=e^{-\lambda a}(\lambda a)^q/q!$ and

$$
 R_x(h,q)=\beta_{L_x+h}(q)-z_x\beta_h(q),\qquad
 w_T(q)=R_x\Big(\sum_j L_{r_j},q\Big)\prod_j z_{y_j}
 \quad(q\ge1).
$$

Here $R_x$ enforces positivity of the first count and has mass $1-z_x$. Write $P_i(T)$ for the product of transitions from $i$ through $T$. Conditional on a group boundary with preceding state $i$, the joint group kernel is

$$
 K_i(T,q)=P_i(T)\, w_T(q)\, b_l/b_i. \tag{1}
$$

In fact the boundary conditions the next run to be positive, of probability $b_i$. The new boundary requires the run after $l$ to be positive, of probability $b_l$. The past then has no further effect given $l$. The chance of continuing through another silent opposite run is at most $\max z_i$.

Start with preceding state $S_0$ of law $v_i b_i/\alpha$. Given each value $i$, sample the next state and count conditionally on a positive count, so the first state is $x$ with probability $P_{ix}(1-z_x)/b_i$. Generate a Markov sequence of input states and independent counts given those states, subject only to that initial condition. Each successive group end $S_j$ has the same law as $S_0$. Indeed $v=u(\mathrm{Id}-Z)+vB$ by the equations above. Summing (1) over one group gives, before the final factor $b_l/\alpha$, the row

$$
 u(\mathrm{Id}-Z)\sum_{j\ge0}B^j=v.
$$

In the rest of the proof we often multiply group probabilities by $\alpha$. In these units the weight of $T,q$ is $u_x P_x(T_{\rm rest})w_T(q)b_l$, where the subscript “rest” drops $x$. The occupancies of the first and all later same-bit slots together are $v$, by the same series. Those of the silent opposite slots are $vPZ=uZ$. The sum is $\pi$. Consequently the mean raw input size of a group is $M/(\lambda\alpha)$ and its mean output size is $M/\alpha$. For the latter, the first slot contributes $u\mu/\alpha$ by positivity conditioning, and the later same-bit slots contribute $vB\mu/\alpha$, with $u+vB=\pi$.

## Entropy decomposition and transfer

Use base-two logs. For nonnegative masses define
$\mathcal H(a)=(\sum_i a_i)\log_2(\sum_i a_i)-\sum_i a_i\log_2 a_i$,
with zero terms interpreted by continuity. Write $h(A,B)=\mathcal H((A,B))$. These functions are homogeneous, superadditive by entropy concavity, and increasing in each coordinate.

Let $X$ be the entire input state sequence starting at the first positive run, with fixed initial bit zero. Subscripts on $Q,I,T$ now index successive groups. For fixed $X$, the probability of a specified $(I^N,Q^N)$ is the product of the $w_{T_j}(Q_j)$ times the ratio of final to initial positivity probabilities $1-z_x$ at the two cuts. The types are determined by $X,I^N$. This follows by independence of counts and cancellation of the intermediate positivity conditions. The endpoint log correction is bounded uniformly in $N$. Therefore

$$
 \frac{\alpha}{N}H(I^N,Q^N\mid X)
 = \alpha\,\mathbb E[-\log_2 w_T(Q)]+O(1/N)
 = D+F+O(1/N),
$$

where

$$
 D=\sum_i u_i h(z_i,1-z_i),\qquad F=\alpha H(Q\mid T).
$$

Indeed $Q$ given $T$ has law $R_x/(1-z_x)$ and the first positive slot and silent opposite slots have respective weights $u_i(1-z_i)$ and $u_i z_i$. For the output, conditioning additionally on the state at the boundary before the preceding group gives

$$
 H(Q_j\mid Q^{j-1})\ge H(Q_j\mid Q^{j-1}, S_{j-2})=H(Q_2\mid Q_1,S_0)
 \quad(j\ge2).
$$

Set $G=\alpha H(Q_2\mid Q_1,S_0)$. For any $A$ satisfying
$A\le\liminf_N(\alpha/N)H(I^N\mid X,Q^N)$,
the chain rule now gives

$$
 \liminf_N \frac{\alpha}{NM}\,\mathrm{I}(X;Q^N)\ \ge\ (G-F-D+A)/M. \tag{2}
$$

To see the capacity implication without assuming fixed block lengths, put $n=\lfloor NM/(\lambda\alpha)\rfloor$. Compare the first $N$ complete output runs with the ordinary Poisson trace of the first $n$ raw input bits. Couple all run counts except the first, which costs a bounded expected number of bits to replace since the support of $L$ is finite. After this correction both words are prefixes of the same stream. The ordinary trace length is Poisson with mean $\lambda n$. The sum of the $N$ group outputs has variance $O(N)$ since the finite boundary chain has strictly positive transition matrix and the group rewards have finite second moments. More explicitly, conditioning on the end state of one group gives the conditional mean of a reward $k$ groups later by $k-1$ powers of the transition matrix applied to the vector of next-reward means. Its difference from the stationary mean decays geometrically, so the covariances are summable.

The expected length difference is thus $O(\sqrt N)$. Converting the ordinary trace to $Q^N$ needs only the initial correction, suffix edit lengths and any missing suffix bits. Their entropy is $o(N)$ by the geometric entropy bound at fixed mean. No cut positions inside the trace are needed.

For $d<1$, independently send a Poisson number of copies of each of those $n$ input bits with mean $\lambda/(1-d)$ before deletion. Thinning gives the ordinary Poisson trace just used. Pad or crop the encoded word to $\lceil n\lambda/(1-d)\rceil$ bits **before** the channel. The expected number changed is $O_d(\sqrt n)$ and the traces again differ by a suffix with $o(n)$ description entropy. By data processing and the finite-block mutual-information characterization of deletion capacity ([Dalai, §II](https://marco-dalai.unibs.it/pub/D_ISIT_2011.pdf)), (2) lower-bounds $C(d)/(1-d)$. This argument uses no boundary information at the decoder.

## Recovering ambiguity by moving a skip

Expand $H(I^N\mid X,Q^N)$ from left to right. In a summand for group $j$ the earlier skip counts are known. Condition further on the input index just after the next $m+1$ groups starting at $j$, with $m=22$. Discard the last $m$ summands. Given the two cuts, the local likelihood of an allocation of skips is proportional to the product of its $w_T(q)$ factors. All earlier and later factors, including endpoint positivity probabilities, are common. Averaging the resulting conditional entropy uses the stationary distribution of this window. In units multiplied by $\alpha$, its joint weights are

$$
 u_x\left(\prod_{\text{all consecutive input states in the window}}P_{ik}\right)
 b_l\prod_{\text{groups}}w_T(q), \tag{3}
$$

where $x,l$ are the very first and last states. This follows by telescoping (1). The extra conditioning is local to each summand, so overlapping windows cause no loss of validity.

Fix the input states, the observed counts and both cuts. Write $p_i$ for the total mass in (3) of paths with first skip count $i$. Repeated binary splitting gives

$$
 \mathcal H(p)=\sum_{a\ge1}h\Big(\sum_{i\ge a}p_i,p_{a-1}\Big)
 \ \ge\ \sum_{a=1}^4 h(p_a,p_{a-1}).
$$

For a fixed $a$, use a path starting with $a$ skips as a reference. A rival starts with $a-1$ and adds one skip to a later group. Allow the addition at any of the subsequent zero-skip groups up to the first positive skip count, **including** that first positive group. If all later counts are zero, any later group is allowed. For example, the reference $(a,0,0,2,1)$ has rivals $(a-1,1,0,2,1)$, $(a-1,0,1,2,1)$ and $(a-1,0,0,3,1)$.

Every rival has a unique reference, recovered by subtracting one from its first positive skip count after the initial group and incrementing the initial skip count. Paths starting at $a-1$ with no later skips have no reference and can be dropped. The input span is unchanged. Superadditivity of $h$ therefore allows a separate binary entropy for each reference versus the sum of its rivals. This partition is made anew for each $a$ in the binary splitting identity.

### A recursion with only two pending lengths

A pair $(A,B')$ holds the weight of the reference and the sum of weights of rivals. All formulae below are sums **of entropy contributions**, so distinct observations stay separate. We drop nonnegative terms as detailed below.

In the first group $x$ is the starting state, $h_0$ is the sum of the lengths of its first $a-1$ extra same-bit runs, and $y,l$ are the final two states in the reference. For observed count $q$ take the pair

$$
 \big(z_y R_x(h_0+L_l,q),\ R_x(h_0,q)\big). \tag{4}
$$

Give it the common multiplier $u_x$, the transitions through this entire group and the silence probabilities of the first $a-1$ opposite runs. The rival has yet to consume $y,l$. The multiplier includes the transitions into these two runs because the **whole** input sequence is the same. In the verifier **first_pairs** sums out each common silent run and the transition to the following state using $B$.

For pending states $x,y$, let the suffix pairs be $(U,V)$. Here $U$ is the mass of a particular reference suffix, and $V$ is the total mass for adding one skip at an allowed position in it, starting two runs earlier. The score for (4) and this suffix is $h(AU,B'V)$. With no groups left take $(b_y,0)$. For a positive remaining horizon, let $l$ be the next reference input state. Include transition $P_{yl}$ in both coordinates.

* **No skip in this reference group.** For each child pair $(U,V)$ with pending states $y,l$ and horizon reduced by one, return

$$
 P_{yl}\big(R_l(0,q)U,\ z_y R_x(L_l,q)U + R_x(0,q)V\big). \tag{5}
$$

The first rival term catches up now and uses the ordinary reference continuation. The second emits from $x$ alone, leaving the two-run displacement. Both explanations have exactly the same observation.

* **Positive skip count.** The rival must catch up here. The rest of the window has identical law on both sides, so it sums out by homogeneity. For exactly one skip and next same-bit state $r$ return

$$
 P_{yl} B_{lr} b_r \big(R_l(L_r,q),\ z_y R_x(L_l+L_r,q)\big). \tag{6}
$$

For at least two skips, let $r,s$ be the first two extra same-bit states. Disclose all counts contributed after $s$ within this group. Use (6) with $L_r$ replaced in both $R$ terms by $L_r+L_s$ and $b_r$ replaced by $B_{rs}$. Now $q$ is the count through $s$. Indeed the remaining same-bit counts enter both likelihoods by the same convolution, including for rivals that have already caught up. Splitting the convolution according to the disclosed counts lowers the score by superadditivity. For a fixed prefix the weights of the extensions sum to one since $\sum_{k\ge0}B^k b=\mathbf 1$. This accounts for the absence of a terminal $b_s$ in this case.

In (4)–(6) keep $1\le q\le176$. The transfer (5) is a positive linear map. Terminal splitting and summing out identical continuations therefore remain valid under any number of preceding transfers. This construction scores a subset of the conditional entropy of **one** group. There is no division by the horizon, since each summand in the chain uses its own window. The loss of $m$ final summands vanishes as $N$ grows.

### Finite representation of pairs

Each pair is split into multiples of $(1,r)$ with $r$ in **GRID** divided by $2^{24}$. For a pair $(a,b')$ with positive $a$, bracket $b'/a$ by consecutive grid slopes and interpolate linearly. **split** rounds the mass on the higher slope down and assigns the remainder to the lower. It clips ratios above the grid to the maximum and discards pairs with $a=0$. Thus the sum is coordinatewise dominated by the original pair. The resulting score is a lower bound by monotonicity and superadditivity of $h$ and positivity of (5). This applies separately to the first-group pair and the suffix pair, since coordinatewise multiplication by a fixed nonnegative pair is linear. Identical rays can be collected without changing the score by homogeneity. At the end two unit rays with slopes $r,s$ score $h(1,rs)$. The resulting lower bound is $A$ in (2).

## Verification of the other terms and rounding

For $G$ use $W_{ij}(q)=b_i\sum_{T\,\mathrm{ending\ at}\,j}K_i(T,q)$ and $g_i(q)=\sum_j W_{ij}(q)/b_i$. Then

$$
 G=\sum_{i,q}v_i\,\mathcal H\left(\left(\sum_j W_{ij}(q)g_j(r)\right)_{r\ge1}\right).
$$

All entries inside this entropy are bounded below. For $D$ both masses inside $h$ are bounded above. In **group_rows** retain $I\le6$ and $1\le Q\le208$. Paths with the same first state, extra length and end state have the same count law, so can be collected using $B$. Round path weights and $R$ down. This gives a submeasure of $(T,Q)$ in units of mass $\alpha$, since any downward rounding on aggregated paths can be apportioned proportionally. Its conditional entropy contribution to $F$ is the sum of the homogeneous row entropies with their retained path weights, rounded **up**.

If missing mass is $\delta$, the extra cost is at most the entropy of the missing/kept flag and the missing count entropy. The flag costs at most $\delta\log_2(4/\delta)$ since $\alpha\le1$. The missing counts have mean at most $M/\delta$, so comparison with a geometric distribution gives cost at most $\delta\log_2(4(1+M/\delta))$. With $M\le7$ and the verified $\delta\le2^{-t}$ their sum is at most $(7+2t)2^{-t}$ by monotonicity. The bound includes all rounding losses in the submeasure.

The verifier solves for $\pi$ over the rationals, checks it by multiplication and encloses $u$ by interval iteration. It uses scale $2^{96}$ for probabilities, with $2^{1152}$ internally for Poisson rows. The alternating exponential series at $\lambda$ and directed binary powering enclose each zero-count probability. The other entries follow by the Poisson recurrence. Logarithms use a table on $[1,2]$, the positive series for $2\operatorname{atanh}((x-1)/(x+1))$ with geometric tail, and $s/(1+s)\le\ln(1+s)\le s$ for the remainder between nodes.

The replay gives $(G-F-D)/M\ge0.115477412273$ and $A/M\ge0.015195539301$. Together they give the displayed inequality. The negative control asks the same computation to certify $0.131$ and must fail.
