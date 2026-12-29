# A single fixed Schwarzschild exterior for local genericity tests and finite affine experiments

**Paper argument for audit, 29 December 2026.** There are two conclusions. The compact-trace trapped-surface conjecture [Christodoulou, A34](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf#page=13) is generically true in the full constraint space if and only if it is generically true in any one timelike leading-tail class. In fact one can test it in a single Polish space with a **fixed stationary exterior** and test only compact regions inside one fixed ball. For [A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf#page=5) we give an exact version of the strong closure test for **finite** experiments, using a countable set in that same space. We have no proof that the required closures exhaust the relevant open patches for unbounded lengths.

The inputs are [annular-restriction.md](annular-restriction.md), [finite-locality.md](finite-locality.md), the positive mass theorem with rigidity, the common compact connector of universal-shielding.md §1 and [Mao–Oh–Tao (MOT), Theorem 1.7 and Remark 1.9](https://arxiv.org/abs/2308.13031). No nonlinear black hole stability is used. The global affine assertion is denoted by $W$ and the compact-trace conjecture for one datum by $\mathcal P$. Use any of the consistent versions of $\mathcal P$ in finite-locality.md §5.

## 1. The space

Use $r_R:\mathcal D\to Y_R$ for restriction of the marked data to the closed ball of radius $R$. Use the open set $\mathcal G_R$ of the annular note, defined by existence of a supported right inverse of the **full** linearized constraints on $A_R=\{R<|x|<2R\}$ at base order four, with the smooth and first commutator bounds at the higher orders. The definition uses only the fields on $\overline A_R$. It is invariant under linear changes of scale of the marked ball, with no assertion that the inverse norms are invariant. In particular put
$$
 \begin{split}
   \mathsf C_L d&=(L^2 g(L\,\cdot),L^2 k(L\,\cdot)),\\
   \mathsf D_L z&=(L^{-2} g_z(\cdot/L),L^{-2} k_z(\cdot/L)).
 \end{split}                                                        \tag{1}
$$
These are mutually inverse coordinate pullbacks between $B_{2L}$ and $B_2$, with the **same** factor on both covariant tensors. They do not multiply proper time or affine length. The equations transform by scalar and covector pullback, so the linear right inverse transports by conjugation, with fixed norm factors for fixed $L$. One derivative commutes through these linear label changes up to constant factors.

Fix the following pair on $r\ge3$ in the test coordinates:
$$
              b_S=\left((1+4/r)^4 e,\,0\right).
$$
It is the round time-symmetric Schwarzschild bridge of mass $8$, including the throat at $r=4$ and part of the other side. Let
$$
        Z=\{z\in\mathcal D:z=b_S\text{ on }r\ge3\}\cap\mathcal G_1,
       \qquad V=r_1(Z)\subset Y_1 .                                  \tag{2}
$$
The fixed-exterior set is closed in a single leading-tail class, hence Polish, using e.g. [TailClass.lean](TailClass.lean) for the data topology. It is enough equivalently to take smooth data on the closed ball with all prescribed boundary jets. Thus $Z$ is Polish. The maps in the annular note have support through radius two. Hence $r_1:Z\to Y_1$ is open and continuous, and $V$ is open and Polish. A construction below proves nonemptiness.

**Every datum in $Z$ satisfies $W$ and contains a strictly future trapped surface in its development.** Here one can use an exact argument with the Schwarzschild exterior. In the Kruskal development all past footprints of the future right exterior down to the bridge are on that right side. For example use increasing null coordinates $U,V_K$ with $U<0<V_K$ on the right and $U+V_K=0$ on the bridge. A past path from this exterior down to the bridge stays at $U<0$, $V_K>0$. The domain identification in finite-locality.md §2 puts this exterior in the one-ended development with the same complete past comparison to the initial surface. A full spacetime neighborhood of the bifurcation sphere is present too. The round spheres just inside the future black hole block have both future null derivatives of areal radius negative, hence give the claimed trapped surface.

Write $\varrho>16$ for areal radius, $f=1-16/\varrho$ and $d\varrho_*/d\varrho=f^{-1}$. The future radial null normals of unit initial energy starting at areal radius $s$ obey
$$
  \frac{d\varrho}{d\lambda}=\pm\sqrt{f(s)},\qquad
             T_K=\pm(\varrho_*(\varrho)-\varrho_*(s)).
$$
These follow from the conserved Killing energy and the radial null equation. The sign is outward or inward. The rays are on the actual lateral boundaries in the right exterior by the inequality $|d\varrho_*|\le dT_K$ for causal paths and past containment. The end of the exterior at fixed radius is on the original marked slice, so the bounded sides of the spheres include the whole compact filling. Fix $s_b>16$ and let the larger initial areal radius $s$ go to infinity. The meeting satisfies
$$
             2\varrho_*(\varrho_{\rm meet})=\varrho_*(s_b)+\varrho_*(s).
$$
The outward rays have infinite affine length. Inward rays after meeting still generate down to $s_b$, an additional affine interval $(\varrho_{\rm meet}-s_b)/\sqrt{f(s)}$ tending to infinity. This proves $W$ with precisely the required normalization. This argument concerns the actual exterior of the test data. Finite experiments in their **interior** below will be separate.

## 2. Realizing arbitrary compact data

The following two constraint facts are useful.

1. Given $a\in\mathcal D$ and $L>0$ there is a complete smooth one-ended datum equal to $\mathsf C_L a$ on a neighborhood of $\overline B_2$, and equal to $b_S$ on $r\ge3$. If $a\in\mathcal G_L$ it belongs to $Z$.
2. Given $a\in\mathcal D$, a compact marked set and a prescribed exact vacuum end $b$ with timelike ADM vector, there is a member of $\mathcal D$ agreeing with $a$ near that compact set and $b$ near infinity.

For the first use the two-pole compact construction of universal-shielding.md §1. We recall how much it requires. Use on $S^3$ Berger metrics $h_j$ with Hopf length parameter $\lambda_j\uparrow2$, scalar curvature $q_j=8-2\lambda_j^2$ tending to zero and a smooth nonsingular limit. Take two fixed poles. The positive conformal factor solving $(-8\Delta_{h_j}+q_j)G_j=32\pi\sum\delta_{o_i}$ gives scalar-flat $G_j^4h_j$ off the poles. Its constant part is $A_j=64\pi/(q_j\operatorname{Vol} h_j)$ and, in pole distance $r$, the remainder is $1/r+O(1)$ uniformly. This follows by subtracting cutoff poles with bounded $L^2$ remainders of the equation (the error is $O(1/r)$), then using the uniform inverse on mean-zero functions, the $H^2$ estimate and Sobolev embedding. In pole normal coordinates $x=c y/A_j$ the metric multiplied by $(c A_j)^{-2}$ converges on fixed annuli to $(1+1/(c|y|))^4 e$. Indeed the constant coefficient after both scalings is one, and the ratio of the pole term to $A_j$ is $1/(c|y|)$. Scaled elliptic regularity gives smooth convergence away from the center. Use second form zero on this connector.

On the inner side of the two annuli take far scaled data of $a$ and of the **left** end of the Schwarzschild bridge. Use a common large scale $D$ in the constraint scaling $(g(Dy),Dk(Dy))$, so both tend to flat. In the two pole charts increasing radius goes from the retained pieces toward the joining region. The outer-minus-inner energy jumps in the MOT annular units approach $16\pi/c+O(c^{-2})$, the other nine jumps approach zero and the squared norm costs are $O(c^{-2})$. Thus for large fixed $c$, then sufficiently large $D,j$, the two positive jump gluings apply. Undoing the common scaling restores the retained pieces exactly. The ball of $a$ to be retained may be chosen larger than $2L$, and the bridge kept through the right side and beyond $r=3$ down the left side. There is a product collar between the marked inner ball and this side of the bridge, since it is obtained from punctured $S^3$ between two coordinate balls with adjoining collars. Match the labels $x=L y$ on the retained inner neighborhood and the stipulated Schwarzschild labels on $r\ge3$, extending across the intervening annulus by smooth collar reparametrization and isotopy of sphere maps of the same orientation. This relabeling can have large derivatives. There is no uniform bound on the metric in $2<r<3$. It does not affect (1) on the tested ball. This proves 1.

For 2 use the same construction with a right Schwarzschild mass $M_0$ satisfying $0<M_0<E_b-|P_b|$, and the original marking on the chosen compact set. On the right end use one more positive jump gluing at large radius $R$ to $b$. In the scaled annuli the translation jump is $8\pi(E_b-M_0,P_b)/R+O(R^{-2})$ in MOT units, the six other jumps are $O((1+\log R)/R^2)$ and the squared norm costs are $O(R^{-2})$. These estimates follow by integrating the $O(r^{-4})$ nonlinear constraint errors against constant and linear tests. Choose a fixed admissible boost ratio allowing this strict timelike jump, then $R$ large. This proves 2. No comparison theorem for the development of the new end is being used.

We will also use that $\mathcal D_+$ is open dense in $\mathcal D$. For the zero-charge issue see [charge-closure.md](charge-closure.md) §8. Alternatively, rigidity puts a non-timelike datum in flat spacetime. On a distant scaled annulus add a small compactly supported flat TT first-form packet of size $t/R$, retaining the interior. The free exterior inverse of finite-locality.md §1 corrects the constraint defect, which is $O_s(t/R^2)$ since the linear term at flat vanishes, with the same bound in the supported pair norm. The scaled Gauss tensor is nonzero at some point for large $R$. Indeed the linearized Ricci tensor of the TT metric packet $h$ is $-\Delta h/2$, not identically zero for $h\ne0$ compactly supported, and the other changes in the Gauss equation are $O(t/R^2)$ since the unperturbed Gauss tensor is zero. The same proof of the inverse applies with the added packet as the modified background. We have changed the original datum by $O_m(t)$ and violated flat rigidity. The positive mass theorem with rigidity gives a timelike datum. Openness follows from the continuous translation fluxes.

## 3. The compact-trace conjecture in one Polish space

Say that $z$ passes $\mathcal P_1$ if the assertion for TIPs and their neighborhoods holds with the neighborhood compactly contained in $B_1$. Equivalently test every rational pair $K\subset U$ in finite-locality.md (7) with $\overline U\subset B_1$. In particular a TIP of the local open-ball development used here must have trace **compactly inside** the ball. A curve escaping at the artificial edge has no bearing on this test. The test is intrinsic by the compactness characterization and domain identification. Define the same test on $V$ using local data.

**Theorem 1.** The following are equivalent.

1. $\mathcal P$ is residual in $\mathcal D$.
2. $\mathcal P$ is residual in every timelike leading-tail class.
3. $\mathcal P$ is residual in some timelike leading-tail class.
4. $\mathcal P_1$ is residual in $Z$.
5. $\mathcal P_1$ is residual in $V$.

The statements concern residuality in the specified spaces, each with its genuine smooth topology. In particular the condition on $Z$ is only on that open part of the space with a fixed exterior. The assertion is not about the set of all data agreeing eventually with a specified end in its possibly meagre relative topology.

**Proof.** First compare the full space with each fixed timelike class. If 1 fails, finite-locality.md Theorem 4 gives one pair and an open set of local data at a finite radius, realized by some $a\in\mathcal D$, all failing for this pair. By §2(2) that entire compact restriction of $a$ can be realized with any chosen timelike exact end. The inverse image of the open local failure set in each corresponding tail class is therefore nonempty and relatively open. In the other direction, failure of residuality in any such class gives a relatively open failure for a fixed pair by (7) there and Baire. Produce a good arbitrarily large annulus within this patch by the annular note, keeping the exact exterior of its center. The restriction to a ball containing the pair has open local image at that new center. Failure is intrinsic to the smaller neighborhoods and therefore holds on that open local image. Its inverse image in $\mathcal D$ is nonempty and open. This proves the equivalence of 1–3.

Suppose 1 fails. Take a nonempty global open failure patch for a pair $K,U$ and choose a timelike center in it. Produce a new center $d\in\mathcal G_L$ in the patch with the same exact end, $L$ arbitrarily large and $\overline U\subset B_L$. An open neighborhood of $r_Ld$ in $Y_L$ consists entirely of failures for this pair by the local section. By (1) it gives an open local failure neighborhood in $Y_1$ for $K/L,U/L$. By §2(1) its center belongs to $V$. The scaled pair can also be taken rational by using integer $L$. This rules out 5 and 4 by Baire.

Conversely, if 4 fails, the countable open tests in (7) there give one pair and a relatively open nonempty patch in $Z$ failing for it. Its restriction to $Y_1$ is open by (2). Pull back this failure by restriction from $\mathcal D$. The inverse image is nonempty (it contains the patch itself), open and all its members fail for the pair. This rules out 1. The equivalence of 4 and 5 follows also directly from the continuous open surjection $Z\to V$ and the countable open tests. This proves the theorem.

Combining with Proposition 5 in finite-locality.md gives the same equivalences for residual validity simultaneously on every spacelike Cauchy surface in the full space or in the timelike tail classes. It is enough to test just the marked unit ball for 4 and 5. Every element of $Z$ already has complete null infinity by §1. This explains why a criterion for **all local** trapped-surface tests could be substantially harder to derive from a theorem about the observed end alone.

## 4. The finite affine question on the same test space

A restriction of $z\in Z$ to $B_1$ need not itself have any complete outgoing wavefront. The following uses only its finite experiments. Fix any countable dense family $z_i$ of $Z$, $i\in\mathbb N$. Let $b,n$ be a fixed coordinate reference radius and positive integer length. Write $F_{b,n}$ and $F^L_{b,n}$ for the strict tests of finite-locality.md §3. Put
$$
   \mathcal I_{b,n}(L)=\{i:r_1 z_i\in F^1_{b/L,n}\},
       \qquad L\in\mathbb N,\ L>b .
$$
The label $L$ is spatial. **Do not divide the length by $L$.** The pullback (1) carries the unit-normalized geodesics to the corresponding unit-normalized geodesics with the same affine parameters.

**Theorem 2.** For each $a\in\mathcal D$,
$$
 a\in\overline{F_{b,n}}^{\ \mathcal D}
 \ \Longleftrightarrow\
 \forall m,\quad\lim_{L\to\infty}
    \inf_{i\in\mathcal I_{b,n}(L)}
       p_{m;B_L}(\mathsf D_L z_i-r_L a)=0 .                          \tag{3}
$$
One may replace the limit by a lower limit or pass to any fixed sequence of growing integer radii. The infimum over an empty set is infinite. Only the **local** test in $B_1$ occurs on the right. The analogous assertion holds with any fixed smooth reference shape and its transported image. In this formula $\mathsf D_L z_i$ is the tensor pair restricted to the tested ball.

The right side suffices by (1) and finite-locality.md Theorem 2. For necessity, given $m$ and a tolerance, choose $d$ in $F_{b,n}$ within half the tolerance of $a$ in $p_m$. By (2) of the locality note there is a fixed large ball $B_D$ on which $d$ has the local success, and this success persists on an open neighborhood there. For **each** sufficiently large $L>D$ produce a good annulus at $L$ while staying within the tolerance and retaining the success on $B_D$. Indeed one may first approximate by a timelike datum by openness of the success and §2, then choose the small change parameter of the annular note to fit all fixed finite orders and margins. The annular construction works for all large $L$ with those choices. With the new center $d_L$, apply §2(1) to realize $\mathsf C_L d_L$ on $B_2$ by a member $z\in Z$. It has the strict local success on $B_1$ by the compact-footprint property and (1). Both this success and the strict tolerance after undoing (1) persist on a relatively open neighborhood of $z$ in $Z$ for this fixed $L$. Take an element of the dense list in that neighborhood. This proves (3).

One consequence is that the **strong** closure in (3) is a $G_\delta$ for smooth convergence on compact sets, relative to $\mathcal D$. In fact
$$
 \overline{F_{b,n}}^{\ \mathcal D}
  =\bigcap_{m,k,N\ge1}\
    \bigcup_{\substack{L\ge N,\ L>b\\ i\in\mathcal I_{b,n}(L)}}
       \{a:p_{m;B_L}(\mathsf D_L z_i-r_L a)<1/k\}.                    \tag{4}
$$
This does not say that the two closures agree. Nor does it permit taking a Baire intersection on the full smooth class in the compact-open topology.

## 5. Finite families at fixed resolution

Let $\mathcal K$ be any compact subset of $\mathcal D$ for smooth convergence on compact sets. For example, for a constant $\mu>0$ and numbers $M_j<\infty$, take **all** data with $g\ge\mu e$ and $p_j(g-e,k)\le M_j$ for all $j$. The latter set is compact by local derivative bounds, diagonal Arzelà–Ascoli and passage to the limit in the constraints and weighted inequalities. Every individual datum belongs to such a class for some choices. The index $\{M_j\}$ is a whole sequence and is not asserted to range over a countable cofinal list.

For fixed $b,n$, $\mathcal K\subset\overline{F_{b,n}}^{\,\mathcal D}$ is equivalent to the following statement. For each $m,k,N\ge1$ there is a **finite** list of pairs $(L_j,i_j)$, $L_j>b$, $L_j\ge N$, $i_j\in\mathcal I_{b,n}(L_j)$ such that for every $a\in\mathcal K$ at least one entry satisfies
$$
            p_{m;B_{L_j}}(\mathsf D_{L_j}z_{i_j}-r_{L_j}a)<1/k.       \tag{5}
$$
This is the finite subcover property applied to (4), and its converse. In particular it is possible to require only finitely many witnesses at a time, all from one countable pool of **actual fixed-exterior vacuum data**. This statement gives no computable bound for the list size or radii.

For the example classes with common bounds at every order there is also a uniform radius consequence. Suppose the inclusion holds. Given finite $m$ and tolerance $\epsilon$, take the order $j$, threshold and estimate of the free-charge lifting lemma for output order $m$, using the common bounds. In (5) ask for that $j$, a large enough $N$ and a tolerance smaller than $\min(1,\epsilon/(2C_M))$. For each $a$ lift an appropriate entry at its listed radius, obtaining a global success within $\epsilon/2$ in $p_m$ whose observation fits in that radius. Thus the necessary observation radius at this resolution is uniformly bounded by the maximum of the finite list. For any larger radius the lifted global data restricted to that larger ball are still a local success within $\epsilon/2$. This argument would not follow from a compact-open limit of the original successful data without (1) of the locality note.

## 6. The missing dynamical step

For example take common initial norm patches $p_8(g-e,k)<A$ with $A$ positive integral and large fixed reference radii $b_A$ as allowed by the initial exterior construction. If one could produce the families (5) at all orders and resolutions on every bounded compact class inside the patch for every $n$, with **that same** $b_A$, then the strict test $F_{b_A,n}$ would be open dense on each patch. Intersection over the lengths and localization to the countable cover give the original residual conclusion. A proof has to supply actual regular post-crossing segments for these tests. The known exact Schwarzschild rays are on the wrong side of the compact insertion to supply them.

In particular Theorem 1 does not replace the problem of satisfying (5) by the already verified $W$ on $Z$. A failure at a fixed length for all enclosing domains is a statement about an unbounded family of compact experiments. The condition that **one** such experiment fails or succeeds within a prescribed ball is local, and this is all that the fixed-exterior construction transfers directly.
