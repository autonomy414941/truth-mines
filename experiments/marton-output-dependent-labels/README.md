# Exact removal of output-marginal constraints in Marton's sum rate

A broadcast channel with **210 inputs and receiver alphabets of 16 and 30 symbols** has
$M(S^{\otimes 2})-2M(S)>2.82\times10^{-6}$ nats, where $M$ is the private-message Marton sum rate. All channel probabilities are rational. Thus its operational sum capacity exceeds its single-letter Marton sum rate by more than $1.41\times10^{-6}$ nats per use. Huang, Liu and Liu (HLL) established the first unconstrained counterexample and gave an explicit channel with $3\cdot2^{2{,}000{,}000}$ inputs. A December 3 computational note, marked unverified by its authors, reports a reduction to $2^{56127}+1$ inputs within their construction. We use their ternary seed and their certified one-letter dual bound. The alphabet reduction comes from a different way of removing the input constraint. [HLL, §§III.B–D and Appendix A](https://arxiv.org/abs/2608.19869v1) · [December 3 note, claim 2](https://github.com/gokhanmergen/agentic-information-theory/blob/a6213ebdaad731c7161bf9cdcd6ef2672a04f2c6/attempts/broadcast-channel/2026-12-03-codex-attack-bc.md)

**Reusable core & next barrier.** Give each receiver a private label whose probability of delivery depends on its own original output. At every blocklength and every prescribed base input law, this adds exactly a linear functional of the two output marginals. At fixed base input law, the entire private-message region gains an explicit rectangle. Theorem 2 identifies the supremal gain over all such channels with the largest gain at fixed output marginals. The open small-alphabet question is whether an unconstrained separation already occurs on a binary-input channel, in particular the binary skew-symmetric broadcast channel. When distinct input laws induce the same two output marginals, the operation must optimize over that entire set of input laws.

## 1. The private-label identity

All alphabets are finite. Logs are natural. Write $T_Y,T_Z$ for the stochastic matrices of a two-receiver broadcast channel, with inputs indexing the rows. The messages are independent and private. For a prescribed law $q$ of $X^k$ write $M_k(q)$ for the supremum, over finite auxiliaries $(W,U,V)\to X^k\to(Y^k,Z^k)$, of
\[
 \min\{I(W;Y^k),I(W;Z^k)\} + I(U;Y^k\mid W)+I(V;Z^k\mid W)-I(U;V\mid W). \tag{1}
\]
The unconditional one-shot sum is $M(T^{\otimes k})=\sup_q M_k(q)$. The individual caps $I(W,U;Y^k)$ and $I(W,V;Z^k)$ have sum at least (1). If the private contribution in (1) is negative, taking $U,V$ constant preserves $q,W$ and strictly improves the sum. Thus any nonnegative value of (1) is achievable on the super-channel. Constant auxiliaries give zero. Finite-auxiliary cardinality bounds are known, although suprema suffice below. [Marton's region in HLL, Theorem 1](https://arxiv.org/html/2608.19869v1) · [Gohari and Anantharam](https://arxiv.org/abs/0904.4541v3)

For an integer $K\ge1$ attach an input label $I\in[K]$ intended for receiver $Y$. Given the original output $y$, reveal $I$ with probability $a_y\in[0,1]$, otherwise output an erasure $\bot$ distinct from every label. Independently use a label $J\in[L]$ and a probability $b_z$ at receiver $Z$. Denote the channel by $S$. More explicitly, its inputs are $(x,i,j)$, its outputs are $(y,d),(z,e)$ and
\[
 S(y,d,z,e\mid x,i,j)=T(y,z\mid x)
 \big(a_y{\bf1}_{d=i}+(1-a_y){\bf1}_{d=\bot}\big)
 \big(b_z{\bf1}_{e=j}+(1-b_z){\bf1}_{e=\bot}\big).
\]
Put $r=(\log K)T_Ya+(\log L)T_Zb$. Let $\bar p=k^{-1}\sum_{h=1}^k q_{X_h}$ be the mean row input law of $q$.

**Theorem 1.** At fixed law $q$ for the base coordinates $X^k$, optimizing freely over the label inputs and all auxiliaries gives
\[
                 M_k^{S}[q]=M_k(q)+k\bar p\, r. \tag{2}
\]
In particular (2) also applies to correlated inputs across uses.

**Upper bound.** Project any extended law onto $(W,U,V,X^k,Y^k,Z^k)$. It is an admissible base law since the base output kernel ignores both labels. Write $D^k$ for the first receiver's label-or-erasure vector, $E^k$ for the second's. Adding them increases the two common mutual informations by $s=I(W;D^k\mid Y^k)$ and $t=I(W;E^k\mid Z^k)$ respectively. For $s,t\ge0$ the common minimum increases by at most $s+t$. Grouping $s$ with the first private increment and $t$ with the second bounds the entire increase by
\[
 I(W,U;D^k\mid Y^k)+I(W,V;E^k\mid Z^k).
\]
The binning penalty has the same value in both laws. Given $Y^k$, the delivery flags of $D^k$ are independent of the auxiliaries. Conditional on those flags and $Y^k$, the delivered symbols have entropy at most the number of deliveries times $\log K$. The first term is therefore at most $\sum_h \mathbb E a_{Y_h}\log K$. The bound for $Z$ gives the rest of $k\bar p r$. Conditioning on the flags matters here because an erasure symbol itself can have positive entropy.

**Attainment of the increment.** Start from any base law. Choose $I^k,J^k$ independently and uniformly, independent of the base experiment, and use private auxiliaries $(U,I^k),(V,J^k)$ with the original $W$. The label observations, given their own base output, carry no information about the old auxiliaries. The additional first private information is exactly the expected number of first-label deliveries times $\log K$, by the entropy of the independent uniform symbols at the delivered positions. The second private information increases by the analogous amount and the binning penalty stays fixed. Taking the supremum proves (2).

**Full private rate region.** The same construction has an exact two-dimensional form. Let $\mathcal M_k(T;q)$ be the closed private-message Marton region at law $q$, in rates per block, and write $\mathcal M_k^S[q]$ for the lift with that projected law. Put $d_Y=k\bar p T_Ya\log K$, $d_Z=k\bar p T_Zb\log L$. For each auxiliary law the rate pair is nonnegative, the two individual rates are at most $I(W,U;Y^k)$ and $I(W,V;Z^k)$ respectively, and their sum is at most (1). Take the closure of the union over these laws. Then
\[
 \mathcal M_k^S[q]=\mathcal M_k(T;q)+[0,d_Y]\times[0,d_Z]. \tag{3}
\]
Both regions are convex and downward closed in the nonnegative quadrant. For convexity include the time-sharing flag in $W$. Each of the two individual rate caps and each common branch of the sum cap dominates its average. For the inclusion from right to left the uniform-label construction increases the individual caps by $d_Y,d_Z$ and the sum cap by $d_Y+d_Z$.

For the reverse inclusion denote the projected auxiliary law's individual caps by $A=I(W,U;Y^k)$ and $B=I(W,V;Z^k)$, and its sum expression (1) by $C$. One always has $C\le A+B$. The enlarged law's caps are at most $A+d_Y,B+d_Z,C+d_Y+d_Z$, by the upper-bound proof. For a nonnegative normal $h\ge j$, the support in direction $(h,j)$ is thus bounded, for that law, by
\[
 (h-j)A+jC+h d_Y+j d_Z .
\]
The base region has support at least $(h-j)A+jC$. If $C\ge A$, its point $(A,C-A)$ attains this value. If $C<A$, choose $U=X^k$ and $W,V$ constant at the same input law. This supplies $(I(X^k;Y^k),0)$, of support at least $hA$. Interchange receivers for $j\ge h$. Closed downward convex regions in the nonnegative quadrant are determined by their nonnegative supporting normals, proving (3). The change of auxiliaries in the $C<A$ case is essential when a single auxiliary law has a redundant individual cap.

In particular the operational private-message capacity region of $S$, for independent messages and average decoding error, is exactly
\[
 \mathcal C(S)=\overline{\bigcup_{k\ge1,\,q}
 \left(k^{-1}\mathcal M_k(T;q)+[0,\bar p_q T_Ya\log K]\times[0,\bar p_q T_Zb\log L]\right)} .
\]
Here $\bar p_q$ is the mean input law of the particular block distribution $q$ in the union. This uses the standard multiletter characterization of private-message capacity. Equation (3) expresses each super-channel term using the base channel and its two separate delivery rewards. [Geng, Gohari, Nair and Yu](https://arxiv.org/html/1105.5438v2)

Indeed Marton coding on each super-channel achieves the forward construction. Conversely, in any reliable code use the two independent messages as $U,V$ and a constant $W$. Fano's inequality places both message rates, up to vanishing errors, below their respective normalized mutual informations. With these auxiliaries the sum cap is their sum. Equation (3) applies to the code-induced law of the base input, giving the reverse inclusion.

## 2. Which gaps can these channels expose?

Write $A(p)=(pT_Y,pT_Z)$ for the **pair of marginal laws**, and $\mathcal D=A(\Delta_{\mathcal X})$. Define the output-constrained profiles per use by
\[
 F_k(y)=\max_{q:\,A(\bar p)=y} M_k(q)/k,\qquad y\in\mathcal D.
\]

**Theorem 2.** For fixed $T$ and $k$, finite private-label alphabets and delivery probabilities satisfying $M(S^{\otimes k})>kM(S)$ exist if and only if $F_k(y)>F_1(y)$ for some $y\in\mathcal D$. For an injective $A$, a strict gain at one prescribed mean input law suffices. More precisely,
\[
 \sup_{S}\big[M(S^{\otimes k})/k-M(S)\big]
 =\sup_{y\in\mathcal D}\big[F_k(y)-F_1(y)\big], \tag{4}
\]
where the supremum on the left runs over these private-label extensions of $T$. Restricting the flags to rational probabilities leaves this supremum unchanged.

**Regularity of the profiles.** $M_k(q)$ is continuous in $q$. Couple inputs with laws $q,q'$ to coincide except on an event of probability $\delta=\|q-q'\|_{\rm TV}$. For an auxiliary law at $q$ retain the auxiliaries, sample the second input conditionally on the first, and use the same channel output when the inputs coincide and the correct channel kernel otherwise. Both projected Markov conditions hold and the binning penalty is unchanged. For outputs $B,B'$ on a fixed finite set coupled in this way, $|H(B\mid D)-H(B'\mid D)|\le h_2(\delta)+\delta\log|\mathcal B|$ for small $\delta$, for any common conditioning variable $D$. This follows by revealing the mismatch indicator and then specifying the mismatched output. Apply the bound to the entropy differences in (1), uniformly in the auxiliaries, then reverse $q,q'$. Compactness now gives the displayed maxima and upper semicontinuity of $F_k$. Furthermore $F_1$ is concave. Mix two nearly maximizing laws with a flag included in $W$. Both common branches are at least their corresponding averages, and all private terms average exactly.

**Separation.** Write $c=((\log K)a,(\log L)b)$. By (2) the normalized unconstrained optimum of the lift is $\max_y(F_k(y)+c\cdot y)$ at blocklength $k$, and the same expression with $F_1$ at blocklength one. Every coefficient vector $c'$ gives such a functional up to a constant on $\mathcal D$. Subtract the minimum separately in each output alphabet, take $\log K,\log L$ large enough to dominate the resulting nonnegative ranges, and normalize to obtain the flags (one may take $K,L\ge2$). These constant shifts cancel in the comparison.

At a maximizer of $F_k+c\cdot y$, the lifted gap is at most $F_k(y)-F_1(y)$, giving one inequality in (4). Conversely, fix any $y$ and $\epsilon>0$. The point $(y,F_1(y)+\epsilon)$ lies strictly above the closed convex hypograph of $F_1$. A strictly separating linear functional $(v,s)$ has $s\ge0$ by downward closure, and $s>0$ because the hypograph contains $(y,F_1(y))$. With $c'=v/s$, strict separation gives
\[
 \sup_{y'}(F_1(y')+c'\cdot y') < F_1(y)+\epsilon+c'\cdot y .
\]
The lifted gap therefore exceeds $F_k(y)-F_1(y)-\epsilon$. Taking both suprema proves (4), including at boundary points of $\mathcal D$. Rationally approximating the flags alters either normalized extremum by at most the uniform change in the reward, by (2).

## 3. An explicit rational counterexample

Take the ternary HLL channel, choosing its two receiver outputs conditionally independent given $x$. Only their marginal kernels enter (1). Multiplying the two matrices by $10^{12}$ gives
\[
 10^{12} T_Y= \begin{pmatrix}385361043864&358548005177&256090950959\\
 790302113033&91025394735&118672492232\\113168779849&520687239901&366143980250\end{pmatrix},
 \quad 10^{12} T_Z= \begin{pmatrix}390396602690&207292393713&402311003597\\
 293627666338&40944965497&665427368165\\396880111705&507497881167&95622007128\end{pmatrix}.
\]
Set $p_*=(704504835923,172563088231,122932075846)/10^{12}$. Choose
\[
 K=5,\quad L=14,\quad
 a=(0.006663085856,1,1),\qquad b=(1,0,0.917979256310). \tag{5}
\]
The input cardinality is $3\cdot5\cdot14$. At receiver $Y$ the three possible base outputs allow $6,5,5$ distinct label-or-erasure symbols. At $Z$ they allow $14,1,15$. Every listed symbol is reachable. Removing outputs of identically zero probability preserves all mutual informations.

**Imported dual bound.** Set $\alpha=0.546388044486$ and $d=(0,-0.393210549796,-0.149290191142)$. HLL bound the supremum of
\[
 -\alpha H(Y)-(1-\alpha)H(Z)+I(U;Y)+I(V;Z)-I(U;V)+p\,d
\]
over all input and auxiliary laws by a rational scalar $B$. In natural-log units its exact value is the negative of the following ratio, copied from the pinned certificate's `target_B`:

```text
208853476610994925624511174414902728354161532356683476920205095012619157959321963013876574107
/
196159429230833773869868419475239575503198607639501078528000000000000000000000000000000000000
```

We compared both matrices, $p_*$, $d$, $\alpha$ and $B$ to their entries in the bundle using exact fractions. Its SHA-256 digest is `0756b37c836a565016260245fa468ef38401051fbf9298d073ccb42351360bc8`. HLL §III.B defines $B_T(\alpha,\{a_x\})$ by maximizing over the entire joint law $q(u,v,x)$, with $a_x=d_x$. The Anantharam–Gohari–Nair reduction used in HLL §I gives $|U|+|V|\le |X|+1$. With three inputs, the certificate covers all $3^4=81$ deterministic maps from two binary auxiliaries, together with $U=X$ and constant $V$, or $V=X$ and constant $U$. The same $(\alpha,d,B)$ bounds all these branches. [Exact certificate bundle](https://github.com/yanxiaoliu-mike/Suboptimality_Marton/blob/cc33e854cb1c5e99cb18fe500f60a529fce136f8/data/certificates/fixed_input/cc_certificate_bundle.json)

Averaging this inequality conditional on $W$ and bounding the common minimum by $\alpha I(W;Y)+(1-\alpha)I(W;Z)$ gives
\[
 M_1(p)\le f(p)=\alpha H(pT_Y)+(1-\alpha)H(pT_Z)+B-p\,d.
\]
The global optimization in this step is HLL's imported computer-assisted result. Their saved-bundle verifier checks its component hashes, 81 deterministic maps and both one-sided branches, and recomputes the seed bounds with directed MPFR arithmetic. We ran the saved-bundle verifier. The separate from-scratch procedure regenerates the interval subdivision. A November 27 independent computation also reports replaying all 83 transcript digests and reproducing the dual bound with a distinct subdivision. [Fixed-input bound, §III.B](https://arxiv.org/html/2608.19869v1) · [Pinned certificate and reproduction code](https://github.com/yanxiaoliu-mike/Suboptimality_Marton/tree/cc33e854cb1c5e99cb18fe500f60a529fce136f8) · [Independent replay and interval proof](https://github.com/gokhanmergen/agentic-information-theory/blob/a6213ebdaad731c7161bf9cdcd6ef2672a04f2c6/attempts/marton-inner-bound-tightness/2026-11-27-claude-opus-5-5-independent-certificate.md)

**Putting the tangent and the achievable law together.** The gradient used below is the ordinary gradient of the displayed entropy expression, extending $-s\log s$ to positive coordinates. All output coordinates at $p_*$ are positive. Let $g=\nabla f(p_*)$ and let $\omega=\max_x(g_x+r_x)-\min_x(g_x+r_x)$. Concavity, (2), and the fact that two probability-weighted averages of a vector differ by at most its range give
\[
 M(S)\le f(p_*)+p_*r+\omega.
\]
For two uses take the two component laws supplied in HLL Appendix A, each with a binary common auxiliary and two four-valued private auxiliaries. Mix the first with rational probability $0.28950946$ and include the mixing flag in $W$. Both input coordinates have law $p_*$ in each component. For each of the two common branches, average that branch's information expression across the two components. In component order, the two branch values $(Y,Z)$ lie in the following intervals. Each table entry is the lower endpoint of an interval of width $10^{-12}$.

| Component | $Y$ branch | $Z$ branch |
| --- | ---: | ---: |
| First | 0.183313856336 | 0.183296001454 |
| Second | 0.183300820250 | 0.183308095727 |

The supplementary table gives the exact 51 masses. Dropping the nonnegative mutual informations $I(Q;Y^2)$ and $I(Q;Z^2)$ of the mixing flag $Q$ and then taking the minimum gives an achievable lower bound $v$ for (1). [Exact component laws](seed.txt) · [Interval verifier](verify.py)

Applying (2) gives
\[
 M(S^{\otimes2})\ge v+2p_*r.
\]
Directed enclosures from the rational channel and the sparse component laws give
\[
 f(p_*)<0.09165088339136,\qquad
 v>0.18330459432,\qquad \omega<10^{-11}.
\]
Consequently $M(S^{\otimes2})-2M(S)>2.82\times10^{-6}$, and applying Marton coding to independent pairs of channel uses gives the operational claim. Formula (5) makes the reward nearly cancel the tangent in the two independent input directions. No rounding of the communication channel is implicit in this calculation.

**Size needed for exact tangent cancellation.** Within this construction, for this channel and this particular dual majorant, $70$ is the smallest product $KL$ that permits $g+r$ to be constant. This allows arbitrary real gates. To check it, quotient by constant vectors using $w\mapsto(w_1-w_0,w_2-w_0)$. Each column of $T_Y,T_Z$ projects to a planar generator $v_i$. The attainable projected rewards form the Minkowski sum of the segments $[0,v_i\log K]$ and $[0,v_i\log L]$ for the respective receivers. For a normal $u$ the support of that polygon is the sum of the positive parts of the scaled dot products. Every edge of a two-dimensional sum of segments is parallel to at least one generator, since a supporting face is the sum of the exposed faces of its segments. The verifier tests both perpendiculars to all six generators against the projected negative gradient. All 304 ordered pairs $KL<70$ violate at least one support inequality. At $KL=70$ only $(5,14)$ satisfies them, strictly, and two generators there are linearly independent. The rational gates in (5) approximate exact cancellation. This minimum concerns the specified tangent and label construction. A smaller channel could still have a positive Marton gap.

## Reproduction and scope

Run both verifiers from this directory.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
```

`verify.py` evaluates the entropies of the 51 nonzero entries of the two HLL component laws in `seed.txt` using rational interval arithmetic and correctly rounded decimal logarithms. It recomputes the dual majorant, its gradient, and the unrestricted lifted gap. It checks the channel and input laws exactly and includes negative controls for constant gates and the reversed reward. The numerical separation for the channel with unrestricted inputs uses the HLL computer-assisted global dual bound. The general identities (2)–(4) have independent analytic proofs. The second verifier encloses natural logarithms by a rational series for the inverse hyperbolic tangent. It independently checks the entropy gradient, the lift using the published fixed-input surplus, the 312 ordered label-size pairs with $KL\le70$, and an input-dependent delivery flag which would convey an extra bit. [Audit scope](audit.md)

HLL's published example gives a strict two-use gain $M(\widetilde T^{\otimes2})-2M(\widetilde T)>1.8821\times10^{-6}$ nats with a receiver-revealed mixture that occasionally replaces the original channel. The present identity keeps every use of the original channel and accounts separately for the two delivered private labels. The general two-receiver capacity region and the binary-input case remain open. The three raw prior-art reports record the broad and construction-specific searches. [HLL, §§II and III.D](https://arxiv.org/abs/2608.19869v1) · [Broad search](prior-work.md) · [Private-label search](prior-labels.md) · [Private-region search](prior-region.md)
