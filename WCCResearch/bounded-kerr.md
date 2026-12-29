# A bounded critical input in the near-Kerr exterior estimates

**Research argument for audit, 29 December 2026.** This note proposes a change to the hypotheses of the *exterior* bootstrap in [QK, Quantitative Near-Kerr Evolution and Generic C² Future Inextendibility, 23 September 2026](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Quantitative-Near-Kerr-Evolution-and-Generic-C2-Future-Inextendibility-September-23-2026/paper.pdf). Numbering refers to that preprint. We take its underlying linear, compact and far estimates with the hypotheses used in their proofs as external inputs. The change below needs separate review. The preprint's stated Proposition 6.4 assumes a **small** $p_{10}$ difference. It does not itself give the bounded-$p_{10}$ extension below, and its strong censorship theorem is not being used to infer weak censorship.

## 1. Intended consequence

Keep a fixed strictly subextremal rotating Kerr bridge, its coordinates, gauges, computing cylinders, delayed slice and fixed subextremality margins as in QK. All data satisfy the constraints, have smooth positive complete metric and have finite original seminorms of all orders on both ends. In (1.1) of QK denote by $p_{m,1-\alpha}$ the norm with both radial weights multiplied by $\rho^{-\alpha}$. All these norms are on differences from the same fixed Kerr datum. For definiteness take
$$
 0<\eta_*\le10^{-8}\ \text{as in QK},\qquad
               \alpha=\eta_*/10000.
$$
The weight loss here is very small. The choice does not require an effective estimate of the necessary matching radius.

**Proposed exterior extension, conditional on the QK inputs above.** Fix $B\ge1$. For sufficiently small $\epsilon(B)$ the two bounds
$$
          p_{10,1}\le B,\qquad p_{10,1-\alpha}<\epsilon(B)              \tag{1}
$$
suffice for the global exterior conclusions of QK Proposition 6.4, with the same powers in its (6.11)–(6.12), and the bounded-time Cauchy join of its Lemma 8.1. In particular the modulation speed can be kept below any fixed small constant and the lab end of the comparison construction can be used as in §3.3–3.4 of *Preserving arbitrary compact vacuum data inside stable one-ended black hole exteriors* (universal-shielding.md). For the join with the future wedge one uses QK §7 and Proposition 8.2 with the low exterior controls of Proposition 6.4. No decay or genericity assertion about extensions beyond the wedge is needed.

Equivalently for an application, a sequence of these data converging through the base orders on every compact set to the fixed Kerr data with $p_{10,1}\le B$ eventually meets (1). Split at a large **fixed** radius $D$. The cost of $r>D$ in the weaker norm is at most $C B D^{-\alpha}$ and the remaining region uses compact convergence. No rate in the compact exhaustion is needed.

The proof below uses two different estimates on the same auxiliary spacelike exterior. The small estimate allows a loss $Q^\alpha$ at distance $Q$ from the light cone. The bounded estimate forbids that loss and instead allows constants depending on $B$. It is needed when a coefficient is required to be $O(1/r)$ near the cone. Replacing *all* occurrences of $Q^{-1/2}$ by $Q^{-1/2+\alpha}$ would not suffice.

## 2. Where the initial norms enter

Use the exact notation of QK §§5–6 and Appendices A–B. To avoid confusing the bound $B$ with its background tensor, call the latter $B_{\rm lab}$. Write $\varepsilon=p_{10,1-\alpha}$. Constants $C_B$ below can depend on $B$ and the fixed pre-bootstrap choices, but are independent of the two large matching radii $R_0,R$ and the lifespan. Constants $C_{\rm fix}$ may depend on the subsequent radii. As in QK, $N$ in a low point estimate may include fixed multiples of the small input and low bootstrap norms. When a term is **linear** in the far norms or in the acceleration $S_a$, track its constant before choosing the matching radii.

On each fixed spatial region, including the bending of the initial bridge and every prescribed time interval used for startup, (1) supplies small base input. The finite propagation argument of Lemma 8.1 uses ordinary local $H^{10}\times H^9$ controls there. Outside the bending region the initial slice is the original end. On the infinite part of the bounded-time join, uniform closeness for the spacelike signs and speeds follows from the unweighted smallness in (1) by local wave estimates on uniformly sized charts, or on scaled balls. Finite-time symbol bounds of all higher orders remain finite by the scaled argument in QK §4.5. They need no small constant. On fixed reaches $p_{10,1}$ is bounded by the weaker seminorm times a constant of that reach. Thus the compact and startup input terms in §5, including in (5.7), (5.16), (5.17), (5.23) and (5.31), can use $C_{\rm fix}\varepsilon$ and the indicated positive mixed powers. The shell transfer out of those fixed regions uses the far norms, not the initial supremum norm on all large annuli. The radius-uniform coefficients in this transfer are unchanged.

For clarity on the far inputs, put $U_0=U_H=h$, $U_P=\psi=Dh$, $d_0=d_H=0$, $d_P=1$. On startup the histories are zero. Background initial lapse and shift, the normal gauge solve and the reduced equations as in Lemma 6.2 give for $j+|\beta|$ through the required orders
$$
   |\partial_z^\beta T_l^j U_i(0,z)|
   \le C_B r^{-1-d_i-j-|\beta|}\min\{B,\varepsilon r^\alpha\}.           \tag{2}
$$
One can increase the constant uniformly over fixed changes of radial label. The data difference vanishes for the background. Each differentiated coefficient is an algebraic composition of bounded inverse metrics with initial spatial derivatives and normal jets. Each lab derivative costs one decay power by the initial gauge and wave recursion. In a product keep the displayed minimum on one difference factor and use the fixed bound on all others. There is no constant-velocity term at startup. This explains the additional derivative for $\psi$. The highest differentiated input here is the metric at order ten or the normal jet at order nine. No large-$B$ term is charged to the undifferentiated small bootstrap on a fixed compact region.

In the notation of (A.1), $\chi=Z^I(rT_l^j U_i)$. Initially $Z$ costs no radial power and $B_1\chi,G_1\chi,\chi/r$ are bounded by $C_B\varepsilon r^{-1-d_i-j+\alpha}$. The squared incoming time-slice weights satisfy $w_{i,j}\lesssim W_i$ by (B.3), and $W_i\asymp r^{p_i}$ there. The cost for each initial squared norm is bounded by a constant times
$$
          \varepsilon^2\int_{R_0/2}^\infty
                           r^{p_i-2-2d_i-2j+2\alpha}\,dr .             \tag{3}
$$
For $(p_0,p_H,p_P)=(0.64,1-\eta_*/6,1.62)$ the margins $1+2d_i-p_i-2\alpha$ are all positive. The similar time-zero current costs in (A.17) and Claim 6 of Proposition B.1 have at least this convergence. In fact (B.8) corrections contain a coefficient of order $r^{-1}$ multiplying a lower first jet with the same time count or the corresponding extra powers on the coefficient. Smooth acceleration corrections vanish at time zero. In the strong quadratic correction (6.21), $F_m=r\Pi T_l^{m+1}h$ already has the additional $r^{-1}$, so the product divided by $r$ is smaller than required in the strong energy. At bounded times the integrations by truncation at spatial infinity in Claim 4 of Proposition A.6 use finiteness of the original symbol seminorms. The compact starting overlaps may use their own $C(R_0)K_R+C_{\rm fix}(\varepsilon+N^2)$ as in (6.10). The linear pure acceleration forcing is still estimated separately by (B.14)–(B.15).

## 3. Two estimates on the negative-$q$ bands

Here $Q$ is the positive size of $-q$ on a spacelike band, unrelated to ADM charge. As in Lemma A.1 take $r\asymp R_f$, $Q\gtrsim R_f^\theta$, $\theta=.45$, $0\le t\lesssim R_f$. The auxiliary exterior starts at radius $cQ$. Write $\mathcal E_Q$ for the square root of the ordinary unweighted spatial first-derivative energy summed over the Minkowski commutations through nine in that lemma. The claim replacing (A.7) is
$$
 \begin{split}
   \mathcal E_Q(t)&\le C_B\,b_Q Q^{-1/2},\\
   \|Z^I(r T_l^j h)\|_{L^2_\omega}&\le C_B\,b_Q(r/Q)^{1/2},
      \qquad |I|+j\le9,\\
   b_Q&=\min\{B,\varepsilon Q^\alpha\}+S_a .
 \end{split}                                                       \tag{4}
$$
At zero the integral of the squared leading first jet outside $cQ$ is bounded separately by $C_B B^2 Q^{-1}$ and $C_B\varepsilon^2 Q^{-1+2\alpha}$. This uses both bounds in (2) including the growing coefficients of the boosts and dilation. The pure defect commutations in this spacelike domain have the same $L^1_tL^2_z$ cost $C S_a Q^{-1/2}$ as in the original lemma. Histories in the auxiliary estimate are fixed, with zero emitter center for negative $q$.

Here are the uniformity details for the energy argument. Bootstrap a fixed multiple of the right hand side of (4) and assume $S_a\le1$. Use the bounded branch $b_Q\le B+1$ on the **coefficients**. The radial integral to infinity controls a commuted field by $C_B b_Q(Q|z|)^{-1/2}$ on a sphere, in the same angular placements as in Lemma A.1. The speed correction in (6.16) can use $C_1(B)$ chosen once, since $|z|\gtrsim t+Q$ in this region. Its accumulated displacement divided by $Q$ is at most $C_B R_f^{1/2}Q^{-3/2}\lesssim C_B R_f^{-.175}$. For large $R_0$ the band remains above the moving boundary. In the commuted energy errors the derivative conversion costs at most $C/Q$ on this exterior. A coefficient of the type $C/(t+Q)+C_B/\sqrt{Q(t+Q)}$ thus contributes at most
$$
   C_B\left(\frac{\log(1+C R_f/Q)}Q+
                     \frac{\sqrt{R_f}}{Q^{3/2}}\right)=o_{R_0}(1)
$$
in time. The linear $O((t+Q)^{-2})$ error costs $O(1/Q)$. High sphere factors may be put in $L^2_\omega$ with two spare rotations on the low factor as in that proof. In these estimates one keeps one factor of the actual commuted energy, using $B+1$ only for the other bootstrap factor. Thus the density of the source and the energy inequality improve the bootstrap on **the same $b_Q$**, without inserting an additive $B Q^{-1/2}$ on its small branch. Radial integration then gives the field estimate in (4). The choices of $C_1(B)$, the auxiliary bootstrap factor and the minimal far radius are in the order of the original moving-boundary argument, with $B$ now fixed first.

## 4. Radial integration, the double projection and the news

First use the **small** estimate in (4). For $t\lesssim r$ the anchor of Lemma A.2 has $r'\asymp Q\asymp r$ with $r'$ a sufficiently large fixed multiple of $r$. Its field cost is $C_B(\varepsilon r^\alpha+S_a)$. This is allowed both in $N r^{2\eta_*}$ through eight and in $N r^{.52}$ through nine. In the former estimate the integral of $w_H^{-1}$ costs $O(r^{e+\delta A_H+1-A_H})$, whose square root also fits. For $t\gg r$ the compact anchor is unchanged. The unit traces for the bad derivatives still have the same next-order derivative norms, and lower fields that enter multiplied by $r^{-1}$ satisfy the same bounds. This recovers (A.8), hence (A.9) and (A.10) with the original powers. In particular the gain in the projected $T$ derivative is obtained from the gauge, after estimating the good derivatives by (A.8). It does not use a pointwise small $p_{10,1}$ at the initial time. The stationary background offset $O(r^{-2})$ in this derivative is retained.

Now use the **bounded** estimate in (4). With $\ell=d t-n\cdot dz$ in lab components, write $H_{\ell\ell}$ for the twice-contracted inverse perturbation of QK. Put $b=1+\min(|q|,r)$. The conclusion needed from Lemma A.4 is
$$
\begin{aligned}
 r\|Z^I H_{\ell\ell}\|_{L^2_\omega}
       &\le C_B && (|I|\le8,\ |q|\le10 r^\theta),\\
 r\|Z^I(T_l^j H)_{\ell\ell}\|_{L^2_\omega}
       &\le C_B r^{-.46} &&(j\ge1,\ |I|+j\le9),\\
 r\|Z^9 H_{\ell\ell}\|_{L^2_\omega}
       &\le C_B(\log r+b^{1/2}r^{-p_0/2}+b r^{-1+8\eta_*}).
\end{aligned}                                                       \tag{5}
$$
Here and below the nonlinear small factors with fixed compact or bootstrap multipliers can be made at most one **after** the radii are fixed. The second line follows from the differentiated gauge proof with the order-nine $r^{.52}$ field bound. The inverse quadratic errors in the other two estimates have an additional $r^{-1}$ after using one field at order nine and one at a low order, and so fit $O(r^{-.46})$.

For the undifferentiated projection at $t\asymp r$, start with $-q\asymp r$. This initial value at fixed $t$ is bounded by $C_B$ by (4). The gauge gives the constrained radial integral of Lemma A.4, for the covariant $h_{LL}$, with its fixed-time change of derivative. On successive dyadic bands $-q\asymp Q\gtrsim r^\theta$ the terms with one flat good derivative or one field over $r$ have integral at most
$$
     C_B Q r^{-1}(r/Q)^{1/2}= C_B (Q/r)^{1/2}
$$
through order eight, using one spare commutation. This sum is bounded. Terms with a bad derivative carry an extra background factor $O(r^{-1})$ or a full undivided metric field of sphere size $O_B((Qr)^{-1/2})$. Using a spare Minkowski commutation divided by $Q$ on the differentiated factor gives band cost $O_B(Q^{-1})$. In products with several factors use the two spare rotations on the low factor. At nine a highest first derivative has unweighted energy bounded by $C_B Q^{-1/2}$. The radial integration of a derivative of $r h$ thus costs $C_B Q^{1/2}Q^{-1/2}=C_B$ per band for that term, yielding the logarithm. Products with a high undifferentiated field still use (4), putting the loss $1/Q$ on a low factor. The pure acceleration term is controlled by the same averaging bound as for the background in (6.6).

For $|q|\lesssim r^\theta$ the remaining good derivative integral is bounded by $C N r^{(\theta-p_i)/2}$ for $i=H,0$. At nine the field over $r$ uses the good derivative energy at eight. In products of a highest bad derivative with a low field the cost is at most $C N r^{.011+\theta/2-1+2\eta_*}$ after smallness. For the longer intervals use Cauchy–Schwarz with length $b$ for the good derivatives and the $O(r^{-1+8\eta_*})$ lower terms per unit length, as in the last part of Lemma A.4. For $t\gg r$ the starting average in that proof uses good derivatives at order eight. For $t\ll r$ use (4) at $Q\asymp r$. These give exactly (5). The constants in the first and third lines need not approach their background values as $\varepsilon\to0$.

For the news (A.12), keep the operator in (A.13) intact, including $H_{\ell\ell}\partial_q$. In particular a nonsmall $C_B/r$ term there is part of transport. The split into $|q|\le 10r^\theta$ and its complement gives $r|a(q)H_{\ell\ell}|\le C_B N$ by (5), (A.10) and the decay of $a$. The low point estimates already recovered and the unchanged polarization then give the integrable $C_B N r^{-2+.04}$ in (A.14). The time-zero terms in $Y_j$ are bounded by $C_B\varepsilon r^{-1+\alpha}$ or better by (2). Integrating along the same backward curves, with lab time strictly decreasing, recovers (A.12). Integrating an absolute $C_B/r$ times the unknown as a source would lose this conclusion.

## 5. Where the constants can enter the energy inequalities

Use $\delta=\eta_*/100$, $\nu=10\delta$, $e=.1\delta$, $d_*=200\eta_*$, $\theta=.45$ and the weights in Appendix A. The weight $\delta$ is distinct from the input loss $\alpha$.

*True caps.* The comparison of $X$ to the flat outgoing vector gives $|Xq|\le C d_g$, $d_g=|H_{\ell\ell}|+|H|^2$. On $|q|\le2r^\theta$ we have $d_g\le C_B/r$ by (5). On larger $|q|$ use $C_B r^{-1+2\eta_*}$. In the first region the $r^{-1+\delta}$ derivative of the cap correction dominates $C_B/r$ at sufficiently large $R_0$. In the second, the active $r^{-1+20\eta_*}$ derivative dominates. Thus $Xu>0$, the incoming derivative stays positive, and $r^\delta+|u|$ stays comparable to $r^\delta+|q|$. In the same split, the adverse contribution of $rXq$ to $rX\log w$ is at most
$$
 C_B r^{-\delta}+C_B r^{2\eta_*-\theta}.
$$
The fixed-$q$ derivative still gives the strict margin of Claim 2 of Proposition A.6, since $9d_*\nu\ll e$. Taking $R_0$ sufficiently large gives $rX\log w<-e/2$. Conversion to flat good derivatives costs at most $C_B r^{-.3+4\eta_*}$ in the squared norms. The comparisons involving $K$ of §A.7 use $M Xq=o(1)$, immediate from $M\lesssim r^{.72}$. None of these choices needs smallness of the constant in (5).

*Exceptional weak energy error.* This is a separate use of **smallness**, independent of the estimate of $Xq$. In Claim 2 of Proposition A.6 at $r\asymp R_f$, integrate from $q=-R_f^\theta$ to $q\le R_f^{.3}$ for the undivided $Z\chi$ of total order at most nine. Use (4) at the initial sphere and the top time slice norm on that segment. The resulting squared bound is
$$
 \|Z\chi\|_{L^2_\omega}^2\ \le\
 C_B \left[(\varepsilon^2 R_f^{2\alpha\theta}+ S_a^2)
                       R_f^{1-\theta}+F^2 R_f^{\theta+.021}\right].
$$
The exceptional integral on the shell thus costs at most
$$
 C_B(\varepsilon^2+S_a^2+F^2)
 R_f^{-1+.3+\max(1-\theta+2\alpha\theta,\,\theta+.021)} .
$$
The exponent is less than $-.149$. The bound sums with a gain at the starting radius. In particular it leaves no linear coefficient growing with $R_0$ on $S_a$. Inserting $B$ alone at this initial sphere would insert a term independent of the small input.

*Sources and corrections.* In Claim 1 of Proposition B.1 put $L_h=r|C_h|$ with the sphere placements of that claim. By (5) the undifferentiated-in-time coefficients through order eight have $L_h\le C_B$ at $|q|\le10r^\theta$, and satisfy the old $O(1+N r^{2\eta_*})$ away from that region. In particular $L_h|a(q)|\le C_B N$. Coefficients with a lab time have the old improvement (A.10) or the second line of (5). This gives the same bounds for (B.9).

For (B.8) with no time on the coefficient, the raw multiplier entries $L_h m_{\rm cone}^{-d_*/2}$ and $L_h (w_H/w_{P,j})^{1/2}$ remain at most $C_B$ through order eight. Indeed the weights supply a gain exceeding $r^{-3\eta_*}$ outside $|q|\lesssim r^\theta$. These linear entries use **prior** blocks. At order nine the only target is level 0. The same weight quotients against $w_{0,j}$ absorb the logarithm and the $b^{1/2}r^{-p_0/2}$ term exactly as in Claim 1, now up to $C_B$. A current correction differentiates $C_h$ in the bad derivative and uses (A.10), so its small radius gains are unchanged. For the mixed outgoing budget with six through eight derivatives on the coefficient, (B.10) now reads
$$
 \int l_{R_f}^2\,du\le C_B R_f^{.013\eta_*},\qquad
 e+\delta A_H+\nu(1-A_H)=.011\eta_*+.09\eta_*^2
                         <.013\eta_*<1-p_H.
$$
At nine the powers in the split at $|u|=R_f^\nu$ are unaltered by (5). The two powers for the extra term of $L_h^2$ paired with $w_P^{-1}$ are below $-1/4$. Those for the acceleration term are negative with a fixed margin. Thus the mixed costs still sum with a radius gain.

Claims 2–5 use the same time-differentiated estimates, low field and news bounds, weights, and cap and background estimates as before. In particular the acceleration-only estimates (B.14)–(B.15) do not use an initial metric smallness hypothesis. The extra component of (B.11) carries an acceleration factor. The leading strong quadratic correction (B.20) uses the news, which again has a small factor. The contributions of these claims are unchanged up to the stated constants. Claim 6 uses (3) and fixed starting annuli. In these comparisons one must distinguish $C_B$ in a linear estimate from the fixed possibly much larger coefficient in $N$ in a nonlinear estimate.

## 6. Absorption and the scope of this change

In Claim 5 of Proposition A.6 the hierarchy becomes
$$
 E_k^2\le o_{R_0;B}(1)\sum_\ell E_\ell^2
       + C_B\sum_{\ell<k}E_\ell^2+\mathcal B^2
$$
after retaining tunably small bootstrap errors separately, where $\mathcal B$ denotes the nonhierarchical budget. The order of these finitely many blocks is the same. Choose $a_k=(2+4C_B)^{-k}$, so $C_B\sum_{k>\ell}a_k\le a_\ell/4$, then choose the radius so the first coefficient times $\sum a_k$ is at most $\min a_k/4$. This gives (B.7) with the same small linear dependencies. The three remaining inequalities of (B.22) have the form
$$
 K_R\le \epsilon_R (K_R+F)+E,\quad
 F\le\epsilon_0(F+S_a)+B_0 K_R+E,\quad
 S_a\le D_0 K_R+C_* F+E .
$$
Here $C_*$ is bounded independently of $R_0$ by Lemma B.2. The argument for it uses an adjoint pairing of the actual small far norms, with the same $p_P-A=.26$ margin. The static tail cut is chosen as there before $R_0$. The constant $C_*$ may depend on the preset $B$. First choose the small $\epsilon_0$ with $\epsilon_0(1+C_*)<1/4$ by increasing $R_0$ past all the previous lower bounds. Then $F\le 2(B_0+\epsilon_0D_0)K_R+ 2(1+\epsilon_0)E$. Now take $R$ and the plateau choices as in §6.5 so $\epsilon_R(1+2B_0+2\epsilon_0D_0)<1/2$. This bounds all three quantities by a fixed multiple of $E$. The low and static estimates and (6.31) apply with input $\varepsilon$, including the positive mixed powers. Choose the bootstrap cap first, and finally take $\varepsilon$ small. Higher estimates use finite higher seminorms as before.

This verifies the proposed modification of the input estimates conditional on the unchanged parts of the QK proof. For the comparison construction one further needs the finite join, §7 and the causal identification in §8 of QK, all with the same low estimates, smooth upper bounds and small compact initial perturbation. The application below the level of exterior estimates should be read with those dependencies. No verification of QK's separate inextendibility argument or density theorem is claimed. The accompanying arithmetic tests only check margins, the two-branch estimate and the order of absorption. They cannot verify an energy estimate for the Einstein equations.
