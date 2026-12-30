# Conditional replicas with one homogeneous coupling

30 December 2026 · w-4e1a · Consequences of [surface order](homogeneous.md)

## 1. What is frozen

Use a periodic SU(2) Wilson torus of spatial side $L$ in $x,y,w$ and temporal extent $T$ in $z$. The normal coordinate called $t$ in the surface-order proof is now $w$. Every plaquette has the same strength $b$. Keep **all** plaquettes, including those whose links will be fixed. In particular this is the integral with a prescribed set of links and normalized Haar on all other links.

Let $H=2^{96}$, $\lambda=2^{-1024}$, $B=b\lambda^2/16=b/2^{2052}$. Assume
\[
 b\ge2^{32768},\qquad 5\cdot2^{2100}\mid L,\quad L>0,
 \qquad L=s d,\qquad d\ \text{even},\quad d\ge 2(H+1)+4 .
\]
At $w=0,d,\ldots,(s-1)d$ fix the three tangential directions $x,y,z$ by the pattern (21) of the surface-order proof. Shift the old coordinate $z$ so that the new time zero has old phase 3. In particular the last layer has phase 2 whenever $5\mid T$. For clarity the full prescription is
\[
 \begin{split}
  u_x(x,y,w,z)&=(-1)^y \exp\!\big(\lambda(-1)^{x+y} q_{z+3}\big),\\
  u_y(x,y,w,z)&=\exp\!\big(-\lambda(-1)^{x+y} q_{z+3}\big),\qquad u_z=1,\\
  (q_0,q_1,q_2,q_3,q_4)&=(-2\mathbf j,\ \mathbf i+\mathbf j/2,\
  -\mathbf i+\mathbf j/2,\ -\mathbf i+\mathbf j/2,\ \mathbf i+\mathbf j/2).
 \end{split} \tag{39}
\]
The list is repeated with period 5. The $w$ links are all integrated. These constraints fix a fraction $3s/(4L)$ of the links. For $s=1$ the torus cut open in $w$ has a single slab with the same fixed links on both boundary copies. For general $s$ there are $s$ independently integrated slabs. The wall action is counted just once per wall.

Write $Z$ for this integral. Write $Z_{\rm av}$ for its literal eight-twist average. For $g=(g_x,g_y,g_w)\in\{0,1\}^3$ the twist changes $1-s(U_p)$ to $1-(-1)^{g_i}s(U_p)$ on the $iz$ faces at coordinate $i=L-1$ and $z=T-1$. Here $s(U_p)$ denotes normalized real trace, with the argument distinguishing it from the number $s$ of walls. Write $Z_+$ for the average with just $g_w$ varied. We shall prove positivity for the full average with the stated seam and distinguish it from the surviving normal center projection. The fixed links need not be invariant under the tangential center flips.

**Theorem 7.** If $T$ is $L$ times a nonnegative integer power of two and $T\le\exp(BL^2/32)$, put $r_b=2-4e^{-B/16}$. Then
\[
 \begin{split}
 Z(T/2)^2/Z(T)&\ge r_b^s,\\
 Z_+(T/2)^2/Z_+(T)&\ge r_b^s,\\
 Z_{\rm av}(T/2)^2/Z_{\rm av}(T)
     &\ge \frac{r_b^s}{4(1+6e^{-2bsL})}.
 \end{split}\tag{40}
\]
The shorter integral uses exactly the same fixed profile. In particular the ordinary excess at $T=L$ exceeds $0.34$ already with **one wall**. With four walls the ordinary excess at $T=L$ and the eight-twist excess at $T=4L$ both exceed $0.68$. More generally one can make both excesses unbounded while freezing a vanishing fraction of links, for example $L=5\cdot 2^{2j}$ and $s=2^j$.

A single wall also gives a slow mode for the transfer along $z$ in the sector even under the normal center flip. In units of one lattice step the spectral gap there is at most
\[
       400 b L^3 \exp(-B L^2/32). \tag{41}
\]
The operator here advances five time steps. The factor $1/5$ converting its log spectral gap to lattice units is included in (41).

**Scope.** The obstruction is to a seed, a trace contraction estimate or a transfer gap **uniform over prescribed walls**. It uses the original homogeneous action. It does not give a lower bound on the partition-function ratio after the fixed links have been integrated. Section 6 quantifies how rare the exhibited boundary is under the ordinary unconditioned law.

## 2. Agreement along an exponentially long time direction

Drop the purely fixed costs first and consider one slab. The spatial-tile terminology in [§6.2 of the surface-order proof](homogeneous.md) now refers to the $x,y,z$ directions. The tile counts are $L,L,T/5$ and the middle length in $w$ is $d-2(H+1)$. Thus (36) applies to any set of designated bad tiles at the lower wall. Each costs a factor at most $e^{-B}$ in the intersection probability, even for a time direction much longer than $L$. All three tangential lengths are multiples of $2^{2100}$. The shift in (39) is undone for this ordinary probability argument by a time translation.

We spell out the change in the count of open-grid cuts. A fixed pair of tile signs can differ only if some separating disagreement component occurs. As before, for a fixed component of $m$ edges its probability is at most $4^m e^{-Bm/6}$, and a fixed initial edge has at most $324^{m-1}$ traversals to consider. Its coordinate box has widths at most $m$. There are at most
\[
       4096 m^4+3L^2T\,\mathbf 1_{\{m\ge L^2\}} \tag{42}
\]
choices for the initial edge in this count.

Indeed, if no projection fills a side then the connected exterior of the box gives the previous bound. Otherwise $L\le5(m+1)$ since $T\ge L$. If at least one prescribed time coordinate lies in the time projection, all the component edges are within $m$ time units of that coordinate, giving at most $6(2m+1)L^2\le4096 m^4$ choices. If both are outside the projection on the same side they cannot be separated. If they are on opposite sides, every line parallel to time must cross the cut, because the two exterior cross sections are connected internally. This requires $m\ge L^2$. The total number of edges is at most $3L^2 T$. These cases prove (42), including a component with a very long time projection.

The resulting disagreement bound is at most
\[
 \frac{4096\cdot4e^{-B/6}}{1-16\cdot324\cdot4e^{-B/6}}
  +6L^2T e^{-BL^2/7} .
\]
In the first term use $m^4\le16^{m-1}$. For the second, $1296e^{-B/6}\le e^{-B/7}$ since $B>512$. Adding the two prescribed tile failure probabilities still gives less than $e^{-B/16}$, by $T\le e^{BL^2/32}$.

At $x=y=0$ on the first wall take the sign $f$ of the sum of the two signed horizontal readings in (22), those based at that point and extending one step inward in $w$. This is a function of the spatial links on a **single** time slice. It agrees with the tile sign on a good tile. A tie has probability zero, by the Haar density on either of the horizontal links one step in from the wall. The exchange and gauge symmetry sends $f$ to $-f$. It commutes with the normal center transformation. In the ordinary slab the signs at any two prescribed times disagree with probability below $e^{-B/16}$.

## 3. Ordinary and normal-center traces

For a single slab take the Hilbert space of the integrated spatial links of a time slice with product Haar probability. Drop only the purely fixed terms. Time links at the endpoints in $w$ are identity. Time links elsewhere are integrated. Slabs compose by multiplication if half the spatial action is used at each end.

Use first the old time origin with phase 0. The time profile is symmetric about that site plane and every translate by five. A transfer over $T/2$ has a positive pointwise kernel $R$ and is positive semidefinite and trace class by reflection at its midpoint, since $5\mid T/4$. It repeats exactly. For the ordinary law a cyclic time translation does not change the trace. For the normal twist this is also true since the normal center flip $C_w$ negates all $w$ links of a transverse section and preserves every spatial weight. Each spatial plaquette uses zero or two of those links. This unitary commutes with every time step and with $f$. A twist on the last normal seam is precisely its insertion in the trace.

Take $P=I$ or $P=(I+C_w)/2$ in this slab and $A=PR$. The two-cut laws on invariant tests are represented by the squared kernel $A(X,Y)^2$ normalized by $\operatorname{Tr}A^2$, since one can insert a second commuting projection. In the projected case the kernel is the average of two nonnegative terms, and $\|A\|_{HS}^2\ge\|R\|_{HS}^2/2$ by keeping the two diagonal squares. Jensen gives a projected probability at most twice the ordinary probability for any invariant event at the two cuts. Both signs still have zero mean by the exchange symmetry. In either law their correlation is at least $1-4e^{-B/16}$.

If $F_\pm$ are multiplication by the two sign indicators and $c$ is this correlation, then
\[
 \operatorname{Tr}\big[(F_\pm A F_\pm)^2\big]
  =\tfrac14(1+c)\operatorname{Tr}A^2 .
\]
Each positive compression has trace at least the square root of the displayed quantity. Addition yields $(\operatorname{Tr}A)^2/\operatorname{Tr}A^2\ge1+c\ge r_b$.

For $s$ slabs the ordinary ratio factors into $s$ ordinary ratios. For the normal projection only the last slab carries the normal twist at $w=L-1$. The ratio factors into $s-1$ ordinary ratios and one normal projected ratio. The purely fixed action restores a common exponential linear in time and cancels. This proves the first two lines of (40).


## 4. The full eight-twist average

Now use the time origin in (39), with the seam going from phase 2 to phase 3. This change matters for tangential twists. Let $V$ be the kinetic kernel on all **free** spatial links of a slice. It incorporates integration of the free time links and omits the purely fixed plaquettes. Before that integration it is, up to the time-link gauge change on one argument, a product of
\[
   \exp[-b(1-\langle X_e,Y_e\rangle)] .
\]
This is a positive semidefinite kernel by the exponential series of tensor powers. Averaging the time-link gauge changes gives the orthogonal gauge projection for interior vertices, commuting with the product kernel by simultaneous invariance. Thus $V$ is positive semidefinite and bounded. In particular the fixed time links must be identity for this description, as they are in (39).

Let $C_g$ negate just the **free** spatial seam links in the chosen directions. It commutes with $V$ by simultaneous invariance and centrality. It need not commute with spatial multiplication. Let $M_j$ be multiplication by the spatial Wilson factor at phase $j$, still omitting purely fixed terms. In a five-step period $M_3=M_2$ and $M_4=M_1$. The operator with cuts through the kinetic bonds at the two ends of the period is
\[
 D=V^{1/2}M_3 V M_4 V M_0 V M_1 V M_2 V^{1/2}.
\]
It is positive by the palindromic product, and trace class since $V$ is Hilbert–Schmidt. The trace with twist $g$, apart from the purely fixed terms, is exactly $\operatorname{Tr}(C_g D^{T/5})$. Indeed multiplication by $C_g$ on one argument of the seam kinetic kernel changes precisely the signs of the free spatial-link temporal plaquettes. It commutes through the half kinetic factor. No commutation through $M_j$ is used. All these trace identities also follow by first grouping at least two full kinetic steps into Hilbert–Schmidt kernels and using trace cyclicity.

The twisted integral on the free links is positive. Its absolute value is at most $\operatorname{Tr}(D^{T/5})$ by the spectral resolution of the positive operator and unitarity of $C_g$. At the seam, purely fixed $xz$ and $yz$ plaquettes have holonomy one, since $q_2=q_3$ and fixed time links are identity. Each tangential twist reverses exactly $sL$ of these plaquettes. There are no purely fixed $wz$ plaquettes. Restoring the fixed terms, an individual twisted integral is at most
\[
       e^{-2bsL(g_x+g_y)} Z(T).
\]
The same reasoning works at time $T/2$. On the other hand $Z_+(T)\ge Z(T)/2$ by the positive integral of the normal twist. Keeping the two terms with $g_x=g_y=0$ and estimating the six others gives
\[
 \tfrac14 Z_+(T)\le Z_{\rm av}(T)
      \le\tfrac14 (1+6e^{-2bsL})Z_+(T). \tag{43}
\]
This proves the last line of (40). In particular the factor $1/4$ in the ratio cannot simply be dropped by calling all the seam operations commuting projections. The multiplicity of independently integrated slabs compensates for it.

## 5. A slow normal-even mode

For one wall take the five-step operator $D$ of §4 without purely fixed constants. It commutes with $C_w$. Its largest eigenvalue $\rho_0$ is present in the normal-even sector. For instance $Z_+(5p)\ge Z(5p)/2$ for every integer $p\ge1$, and taking $p$-th roots of the two trace sums proves equality of the spectral radii. Equivalently, use the strictly positive continuous kernel of the corresponding transfer with site cuts. Write $\rho_1$ for the next even eigenvalue counting multiplicity. Define $\gamma_+=\tfrac15\log(\rho_0/\rho_1)$.

Choose the largest $T=L\,2^j$ with $T\le e^{B L^2/32}$. The set is nonempty and $T>e^{B L^2/32}/2$. Put $p=T/10$. From the second line of (40),
\[
 \sum_{i\ge1}(\rho_i/\rho_0)^p\ge \sqrt{r_b}-1>1/4
\]
in the normal-even sector, using $\sum_{i\ge0}(\rho_i/\rho_0)^{2p}\ge1$. The left side is at most $(\rho_1/\rho_0)^{p-1}\operatorname{Tr}D/\rho_0$.

For precision, $\operatorname{Tr}D\le1$ by the integral of nonnegative weights bounded by one. Over $5a$ time steps the action on the torus before removing purely fixed costs is at most $60 b a L^3$, since there are six unoriented faces per site and defect at most two. Thus $\operatorname{Tr}D^a\ge e^{-60 b a L^3}$, and taking roots gives $\rho_0\ge e^{-60 b L^3}$. Consequently
\[
 \gamma_+\le\frac{60 b L^3+\log4}{T/2-5}
     \le\frac{200 b L^3}{T}\le400 b L^3 e^{-B L^2/32},
\]
as stated. The nonzero eigenvalues are on the spatial gauge-invariant subspace since the kinetic gauge projection commutes with spatial factors for transformations trivial at the walls.

## 6. Stability of the example and its probability cost

There is an open set of common boundary data for the finite replica comparisons. Prescribe a field on the fixed walls over a first period $L/2$ and repeat it in the longer integrals. If every prescribed link is within chord distance $\delta$ of (39), the log of any fixed-twist integral of length $T$ changes by at most $18bsL^2 T\delta$, by the six plaquettes per link. The same holds for the log of a positive average. Up to $T=4L$ each half-log ratio changes by at most $72bsL^3\delta$. Thus $\delta=1/(2^{16}bsL^3)$ still leaves the one-wall ordinary excess and the four-wall eight-twist excess above $0.34$, with the corresponding number of walls in each choice of $\delta$.

Such walls are exceptionally costly in the ordinary **unconditioned** periodic measure. Every prescribed $xy$ plaquette has holonomy $-\exp(\pm4\lambda q_{z+3})$ up to conjugation. In the indicated neighborhood all such defects exceed $3/2$. Consider the events at the $L/2$ even $w$ slices that all $L^2 T$ such defects exceed $3/2$. Their simultaneous probability is at most
\[
  \exp\{-3b L^3T/4+128L^3T\log b\}\le e^{-b L^3T/2}
\]
by the all-link cap estimate of [§6.1](homogeneous.md). Tile in $w$ by intervals of length two centered on these even slices. Reflections through the odd site planes give the same dissemination argument as [§6.2](homogeneous.md), since $L/2$ is even. The probability for the $s$ specified slices is therefore at most $e^{-b s L^2 T}$. This bound does not require exact agreement on a Haar-null set.

Finally, $a=r_*/L$ and $b/\log(a^{-1})\to11/(3\pi^2)$ eventually place the indicated sizes in the range of (40). In particular, using the homogeneous coupling or allowing only a vanishing density of conditioned links does not rescue a **worst-boundary** replica comparison. A proof of the periodic seed may instead exploit how such data are weighted, or special properties of a more restricted set of boundary values. Neither the conditional lower bound nor the rarity bound computes the unconditioned ratio.

**Checks.** The [wall checker](verify_walls.py) uses the [cell signs](verify_homogeneous.py). It counts fixed and free seam faces on three small tori, tests all eight insertions on exact positive finite matrices, includes a non-reflected negative control, checks dissemination on non-dyadic even sides and verifies the rational margins. The matrix calculation tests trace algebra only. The compact-group estimates are arguments above.
