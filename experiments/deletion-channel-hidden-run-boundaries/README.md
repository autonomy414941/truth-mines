# Hidden run boundaries improve high-deletion capacity bounds

Let $C(d)$ denote the capacity of the binary i.i.d. deletion channel in bits per input bit. For every $0\le d<1$,

$$
 C(d)> 0.126898827318(1-d).
$$

In particular this raises the certified lower bound on the high-deletion coefficient $\lim_{d\uparrow1} C(d)/(1-d)$ from $0.125150570101$. Two finite-parameter consequences are $C(0.90)>0.013302194575$ and $C(0.95)>0.006496826659$. Replacing the lower endpoint on just two cells of the published continuum enclosure gives a midpoint estimate with **uniformly weighted mean absolute error at most $0.006492125777$** bits per input bit. Its published predecessor had certified mean radius at most $0.006521572012$. The exact capacity, its limiting coefficient and a sharper worst-case error guarantee remain open. [Published enclosure, §9 and §11](https://arxiv.org/html/2609.19412v1) · [Mean radius data](https://github.com/anadim/binary-deletion-channel-capacity/blob/f1ed8bcfb7219f45b4b56768794c537b46a4bdec/data/AVERAGE_ERROR.json)

## Reusable core & next barrier

Revealing where the trace of one input block ends gives away information about which input runs start output runs. Expand the entropy of the start marks in **reverse block order**. For each summand one can hide the output count of the preceding block's last run, even when its count is used elsewhere in the chain. The increase over the split-block calculation is a conditional mutual information. Two mutually exclusive explanations of a pooled trace already certify a gain of more than $0.00174825$ in normalized rate for the published source. For longer blocks, the suffix marks locate the end of the prefix from the right. This permits the same calculation on arbitrarily long blocks. The estimate discards the information in those suffix marks themselves and in all but two prefix observables. Keeping more alternatives requires a joint posterior conditioned on the same pooled observation.

## Source, units and inherited estimate

In the Poisson repeat channel, each input bit independently emits $\operatorname{Pois}(\lambda)$ copies. Use independent alternating binary runs with length law $P$, initial phase chosen fairly, and the stationary origin in raw input time. Write $I_P$ for its mutual information rate per raw bit, $\bar L=\mathbb E L$, $M=\lambda\bar L$, and $\lambda=19/100$. The law below and the partition immediately following it are those of Papailiopoulos.

| Length | 12 | 36 | 71 | 120 | 187 | 277 | 397 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $2^{28}P_\ell$ | 137637854 | 68537725 | 38773509 | 16606658 | 5499720 | 1215838 | 164152 |

Put $s=12,\ p=P_s,\ \mathcal A=\operatorname{supp}(P)\setminus\{s\}$, $p_A=1-p$. End a block just after each run with length in $\mathcal A$. Each block is $s,\dots,s,\ell$ for $\ell\in\mathcal A$. A run is *marked* if it emits at least one bit and its bit differs from the preceding emitted bit. Let $S_i$ be the vector of marks in block $i$. Let $a_P$ be their conditional entropy per raw input bit given the input and concatenated trace. The jigsaw identity is $I_P=J_P+a_P$, where $J_P=H(P)/\bar L-\nu H(T\mid Q)$, $T$ is the input run-length list grouped into one output run, $Q$ is its output count and $\nu$ is the number of such groups per raw bit in the renewal limit. For a fresh block of given lengths, write $h$ for the conditional entropy of its marks given its trace and preceding output bit, averaged over its trace. Average $h$ over a typical block and its actual preceding bit. The three published component estimates imply

$$
 R_{\rm split}:=\frac{J_P}{\lambda}+\frac{p_A}{M}\mathbb E h
 \ \ge\ 0.125150570101. \tag{1}
$$

Indeed, the first component bounds $J_P/\lambda$ below. The other two bound disjoint parts of the displayed split entropy (blocks of 3–8 and 9–16 runs). The average uses the input-defined block law, including the bias of the preceding anchor. The distinction between (1) and a lower bound on total capacity is essential for adding new information. [Papailiopoulos, Proposition 9.2, Lemma 9.7 and Corollary 9.8](https://arxiv.org/html/2609.19412v1#S9) · [Exact component values](https://github.com/anadim/binary-deletion-channel-capacity/blob/f1ed8bcfb7219f45b4b56768794c537b46a4bdec/manuscript/data/poisson_component_replay.json)

## Recovering information across input block boundaries

Consider $r$ consecutive complete blocks starting at an input block boundary. Condition on their lengths and initial phase, collectively $X$, their joint trace $Y$, and the preceding output bit $c_0$ from the past. Expand $H(S_1,\ldots,S_r\mid X,Y,c_0)$ by the reverse chain rule. In summand $i\ge2$, disclose the repeat counts of every run outside the preceding block's last run (the *guard*) and block $i$. Also disclose whether the guard count $K$ is positive. These disclosures can only lower the summand.

The disclosed counts strip a known prefix and suffix from $Y$, leaving a pooled word $W$ for the guard and current block. The earlier counts and $c_0$ determine the bit immediately before the guard. From those data and $W$ one knows the bit immediately after the block, even if $W$ is empty. All later marks are therefore determined by the disclosed data and $W$. Independence of the counts given $X$ leaves just the posterior for the guard and current block given this local observation, denoted by $Z$ (including lengths, the preceding bit and guard positivity).

If $K$ is also disclosed, the current block's trace and preceding bit are known. The conditional entropy of $S_i$ then averages to exactly the split entropy in (1). This follows from count independence: for each given $K$ the current trace is the suffix of $W$ after $K$ bits, and earlier information has no effect once its preceding bit is specified. Thus the extra contribution per typical block is at least

$$
 I(S_i;K\mid Z).
$$

For $K=0$ the increment vanishes. The reverse chain scores each block once. Disclosures for distinct summands may differ, since each bounds a separate conditional entropy.

For the rate conversion, complete blocks are i.i.d. in their length lists. Their raw lengths have mean $\bar L/p_A$ by summing over the event that each successive run is reached, and finite variance by the geometric run count. The guard length has law $P_h/p_A$ on $\mathcal A$, independently of the fresh lengths. The incoming bit can be taken from a two-sided run sequence conditioned on an anchor just before the first block. This is stationary under block shifts relative to the current phase. Omitting the first summand costs at most the mean number of runs in one block.

For clarity, passing from these blocks to a deterministic stationary raw window changes the entropy by $o(r)$. Couple the concatenation with its extension to $\lfloor r\bar L/p_A\rfloor$ raw bits. The expected differing suffix length is $O(\sqrt r)$ by Cauchy–Schwarz. Its expected output length is $\lambda$ times this length because cropping depends only on input. The marked and unmarked words can be converted in both directions by specifying the lengths and the differing binary strings (at most one mark per raw position). The length fields cost $O(\log r)$ bits by the geometric entropy bound at fixed mean. Subtract the two joint entropies to compare the conditional mark entropies. Starting at a stationary raw position can be coupled to a fresh block origin by removing the initial residual block up to the next anchor. Its length-biased law has finite mean residual length, since the blocks have finite second moment. The associated prefix and matching far-end correction have bounded expected lengths. The relative incoming-bit convention affects at most the first positive run, whose index costs $O(\log r)$ bits. These errors vanish after division by the mean raw length. The normalized block density is therefore $p_A/M$.

## A local posterior with three occupied cells

Use complement symmetry to set the current block's first bit to 0, so that the guard emits ones. Write $z_n=e^{-\lambda n}$, $\beta_n(k)=z_n(\lambda n)^k/k!$, and $D_0=\sum_nP_nz_n$. First take a block of exactly three runs, with lengths $s,s,\ell$. On positive guard and trace $W=1^u0^v$, $u,v\ge1$, the events

$$
 E=\{\text{first current run is marked}\},\qquad F=\{K<u\}
$$

are disjoint. If the first current run emits, the middle run must vanish. If $K<u$, the middle run emits into the initial ones, so the first current run must vanish and the last run emits all $v$ zeros. If neither happens, both short runs vanish. The three **unconditional** masses for these fixed lengths, already including guard positivity, are

$$
\begin{aligned}
 a&=z_s\beta_h(u)\,[\beta_{s+\ell}(v)-z_s\beta_\ell(v)],\\
 b&=z_s[\beta_{h+s}(u)-z_h\beta_s(u)-z_s\beta_h(u)]\beta_\ell(v),\\
 c&=z_s^2\beta_h(u)\beta_\ell(v).
\end{aligned} \tag{2}
$$

The convolution in $a$ requires a positive first run. The two subtractions in $b$ require both the guard and middle run to emit. Since $u>0$, the subtracted events there are disjoint.

With $g(x)=x\log_2 x$, $g(0)=0$, the mass-weighted mutual information between these event indicators is

$$
 \Psi(a,b,c)=g(a+b+c)+g(c)-g(a+c)-g(b+c).
$$

This follows by taking the two marginal entropies minus the joint entropy of the normalized three-cell table and multiplying by its total mass. Equivalently $\Psi=(\ln 2)^{-1}\int_0^a\int_0^b(c+x+y)^{-1}\,dy\,dx$. It is homogeneous of degree one, nonnegative, increasing in $a,b$ and decreasing in $c$. Data processing gives the sum $B(h,\ell)=\sum_{u,v\ge1}\Psi(a,b,c)$ as a lower bound on the extra information for these lengths.

For a block of at least four runs, its first three lengths all equal $s$. Write $T$ for the suffix of its mark vector starting with the fourth run. By the chain rule $I(S_i;K\mid Z)\ge I(E;K\mid Z,T)$, using the first mark for $E$. Keep observations with positive guard and fourth mark set. The marks in $T$ correspond to the last $\sum T$ visible output runs of $W$. In particular, the fourth input run starts the first of these, so $W$ and $T$ identify the prefix cut exactly. Keep the prefixes $1^u0^v$, define $F$ there as before, and apply conditional data processing. For each suffix observation (suffix word and marks) the three masses in (2) with $\ell=s$ are multiplied by the same factor: the independent suffix counts see preceding bit 0, and the fourth run must emit. Conversely every such prefix and suffix concatenate to the stated observation, with the cut recoverable. Summing over suffix observations uses homogeneity and gives the factor $1-z_{\ell_4}$, regardless of later lengths. Averaging over the fourth run and continuation of the input block yields $1-D_0$, since its fourth length is drawn afresh whether or not it ends the block.

Using the normalized block density, guard law and probabilities of the two classes yields

$$
 \frac{I_P}{\lambda}\ \ge\ R_{\rm split}
 +\frac{p^2}{M}\sum_{h\in\mathcal A}P_h
 \left[\sum_{\ell\in\mathcal A}P_\ell B(h,\ell)
       +p(1-D_0)B(h,s)\right]. \tag{3}
$$

In particular no additional factor for guard survival belongs in (3). Truncating each sum to $1\le u,v\le112$ gives gains of at least $0.000988221466$ and $0.000760035750$ in the respective block classes. The checker adds their exact lower endpoints before rounding the total down. Thus $C_{\rm PRC}(\lambda)/\lambda\ge I_P/\lambda>0.126898827318$.

## Transfer and mean error

Write $r_*$ for the verified lower endpoint in (3). The Poisson simulation inequality gives $C(d)/(1-d)\ge r_*$ for $d<1$. For each integer $m\ge1$ and $d\le e^{-\lambda/m}$, Aghajan–Duman's Corollary 4 gives the stronger bound

$$
 \frac{C(d)}{1-d}\ \ge\ r_*\,\frac{\lambda}{m(1-e^{-\lambda/m})}. \tag{4}
$$

Indeed, set $q=1-e^{-\lambda/m}$. At the encoder make $m$ independent attempts to send each bit, each with probability $q/(1-d)$. After the encoder decision and deletion, each attempt survives with probability $q$. Independently replace each survivor by a Poisson$(\lambda/m)$ count conditioned on positivity. Each attempt then contributes an ordinary Poisson$(\lambda/m)$ count, giving the desired Poisson channel in aggregate. The simulation costs $mq/(1-d)$ raw bits per input bit on average. The fixed-budget conversion is the repetition comparison of the cited corollary. Letting $m\to\infty$ also gives the linear bound. Taking $m=2$ at $d=0.90$ and $m=4$ at $d=0.95$ gives the stated pointwise results. [Aghajan–Duman, Corollaries 4 and 6](https://arxiv.org/html/2611.36585v1)

To construct the midpoint estimate, retain the published upper endpoint everywhere. On $[209/250,9/10]$ and $[9/10,1]$ take the better of the published lower endpoint and the new lower bound. Elsewhere use the published enclosure. The respective old lower ratios $L(d)/(1-d)$ inside these last two cells are $12928926057/10^{11}$ and $125150570101/10^{12}$. For a reproducible choice in (4), starting at $0.836$, the successive right endpoints in thousandths are $900,909,938,953,962,968,973,976,979,981,1000$. Use respectively $m=2,2,3,4,5,6,7,8,9,10$ and the linear bound on the final piece. At shared endpoints take the best applicable lower bound. The verifier proves every eligibility inequality and every strict improvement in the cell interiors. [Published cells, last two rows](https://github.com/anadim/binary-deletion-channel-capacity/blob/f1ed8bcfb7219f45b4b56768794c537b46a4bdec/data/cells.csv)

If the normalized lower endpoint rises by $b$ on $[x,y]$, the integral of the half-width decreases by $b(y-x)(2-x-y)/4$. Subtracting the eleven gains from the published upper endpoint $0.006521572012$ for the old mean radius gives $0.006492125777$ as an upper bound for the new mean radius. Integrating the pointwise inequality between absolute midpoint error and half-width gives the error guarantee. This certificate uses Lebesgue probability on $d$. As a control, make the same eleven transfers with the old normalized coefficient and retain the better of those and the original lower endpoints. Even against that improved comparison, the hidden-boundary coefficient reduces the integrated radius by more than $0.0000122398$.

## Verification and comparison

Run **`python3 -E -B -O verify_boundary_entropy.py`** from this directory. The new calculation needs only Python's standard library. Poisson probabilities are enclosed on the $2^{-224}$ grid. The odd and even Taylor sums enclose $e^{-19/100}$. Positive multiplication, integer powers by repeated multiplication and the Poisson count recurrence are directed at each step. In (2) the checker uses lower $a,b$ and upper $c$, and homogeneity allows it to compute $g$ on their integer numerators. A 1,024-entry logarithm grid uses 20 terms of the positive series for $2\operatorname{atanh}t$ together with the geometric tail. Within a grid cell it uses $t/(1+t)\le\ln(1+t)\le t$. It takes lower endpoints of positive log terms and upper endpoints of subtracted terms. Every omitted $u,v$ contributes nonnegatively. Controls enumerate raw counts, reject the formula that admits a vanished guard, recover prefix cuts from suffix marks by independent enumeration, test degenerate and fair-bit tables, and reject an inflated numerical endpoint.

The upstream numerical premise (1) can be replayed separately. At the pinned revision below the three checker scripts take a JSON object with field `run_probabilities` mapping the seven lengths above to their exact rational probabilities as strings. With that object in `source.json`, run these commands from the upstream tree with NumPy and python-flint installed.

```sh
python3 reference/parent/kernels/prc/JIGSAW_CHECKER.py --source source.json --bits 224 --out jigsaw.json
python3 reference/parent/kernels/prc/ANCHOR_CHECKER.py --source source.json --out anchor.json
python3 reference/parent/kernels/prc/HISTOGRAM_CHECKER.py --source source.json --bits 256 --max-k 16 --out histogram.json
```

All three were rerun for this result. The resulting exact fractions for the jigsaw coefficient and the two alignment coefficients matched the published component fractions. Their respective floors in units of $10^{-15}$ are $121723746703900,\ 3042070979003,\ 384752418263$. Only the jigsaw field of the first computation enters (1). The mean-error corollary additionally uses the published continuum enclosure and its mean radius. [Upstream checkers at the pinned revision](https://github.com/anadim/binary-deletion-channel-capacity/tree/f1ed8bcfb7219f45b4b56768794c537b46a4bdec/reference/parent/kernels/prc) · [Original component receipts](https://github.com/anadim/binary-deletion-channel-capacity/tree/f1ed8bcfb7219f45b4b56768794c537b46a4bdec/examples/prc_replay_20260915)

Chen's endpoint-window hierarchy takes consecutive *output* types and expresses successive increments as conditional mutual informations. Here the partition is given by *input* lengths, the disclosed variable is the preceding anchor's repeat count, and (3) can be added to the already-certified input-partition bound. Khodaiemehr–Feng–Duman give stronger finite-parameter comparisons than the September enclosure at some high deletion probabilities, with Table IV reporting $0.01322$ and $0.00634$ rounded down at $0.90$ and $0.95$. The published November transfer uses normalized Poisson coefficients $0.1221$ and $0.1185$ in its numerical illustrations. The converse of Soysal and the Capacity Atlas converse entry concern upper bounds. [Chen, Theorem 11 and Lemma 13](https://zenodo.org/records/21780666) · [Khodaiemehr–Feng–Duman, Tables II and IV](https://arxiv.org/html/2609.24908v2) · [Aghajan–Duman, Figure 3](https://arxiv.org/html/2611.36585v1) · [Soysal](https://arxiv.org/abs/2609.13351v2) · [Capacity Atlas](https://capacityatlas.org/problems/binary-deletion-channel/)
