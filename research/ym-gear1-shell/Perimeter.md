# The signed replica estimate XXXI. A uniform weak-coupling perimeter estimate through lengths of order b and a string tension upper bound of order b to the minus two

Consider 4D SU(2) with the ordinary isotropic Wilson weight \(\exp(b\sum\operatorname{Re}U_p)\), Re equal to half trace. The result and proof apply also to 4D U(1) and 5D SU(2). No weak-field event is imposed. No smallness assumption on any thermal defect is needed.

On arbitrary rectangular periodic tori take a coordinate rectangle of side lengths \(u,v>0\) with \(n=\max(u,v)\) at most half of the **smallest** period. Let W be its holonomy. Then
\[
          \boxed{\quad \mathbf E |1-W|^2 \le 2^{34}\, n/b .\quad}               \tag{1}
\]
In particular the bound is uniform in the torus and has **no logarithmic loss**. The very large constant is just to make the estimates explicit. Moreover for \(b\ge2^{35}\),
\[
     \boxed{0\le -\log \mathbf E\operatorname{Re}W
                     \le 2^{34} n/b+2^{70}uv/b^2.}                           \tag{2}
\]
The same holds for any periodic thermodynamic limit. Thus the limsup of the negative logarithm divided by area, as both sides go to infinity, is at most \(2^{70}/b^2\). There is no positive string tension conclusion.

The new ingredients relative to XXVII and XXIX are a polynomial two-plane inequality with every derivative included, and a contraction on all three transverse axes together. Smoothing in only one direction at a time and paying an approximation error separately at each end would introduce a multiplicative loss in the recursion.

## 1. Every order of the ambient derivative

For adjacent normal hyperplanes gauge the intervening normal links to one. With vectors of tangent links X,Y in the direct sum of their ambient real spaces the law is proportional to
\[
                B(X,Y)e^{-b|X-Y|^2/2}\,dX\,dY
\]
where B is a continuous, nonnegative, positive semidefinite kernel. Indeed by XXVII §2 it is the gauge-projected positive transfer raised to the complementary length, with a positive spatial multiplier on each side. For a real polynomial F (or a vector of them) we have the **exact inequality**
\[
 \mathbf E |F(X)-F(Y)|^2\le
 \sum_{\alpha\ne0}\frac{\mathbf E\big[\partial^\alpha F(X)\cdot
                      \partial^\alpha F(Y)\big]}{b^{|\alpha|}\alpha!}.         \tag{3}
\]
All derivatives are of the chosen extension, with no differentiation of the measure.

For a scalar F, in the kernel \(\exp(b x\cdot y)\) take, at the left index X, the linear functional in x
\[
                  f\longmapsto [F(\partial_x/b) f](X)-F(X)f(X)
\]
and at the right index Y its copy in y. This still gives a positive semidefinite kernel, by finite differences or the absolutely converging power series including its derivatives on compact sets. After the first application the result is \((F(y)-F(X))\exp(b X\cdot y)\). By the product rule the second application, after division by \(\exp(b X\cdot Y)\), gives precisely the nonconstant derivative sum in (3) minus the squared difference. Multiply the undivided kernel by B and the two separated Gaussian factors and integrate. This proves (3), then sum over components.

Take F to be a deterministic probability average of transports along paths with fixed ends in one plane. Each path uses each unoriented edge at most once. Inverses are represented by conjugation, so this is multilinear. Write \(d_0=4\) for SU(2), 2 for U(1). For two independent paths with the averaging law let H count their common unoriented edges. Let \(p_e\) be the probability a path uses e. If path lengths are at most L, (3) gives
\[
 \mathbf E |\Delta F|^2
   \le \mathbf E_{\rm paths}\big[(1+d_0/b)^H-1\big]
   \le \frac{d_0}b e^{d_0 L/b}\sum_e p_e^2 .                                 \tag{4}
\]
Indeed the same derivative on two paths selects a subset of the overlap, with \(d_0\) choices per edge, replacing factors by signed unit basis elements. Both products have norm one. A fixed contractive linear map of the output, in particular taking a real part, is allowed. Comparisons incorporate both endpoint connections before the normal gauge choice.

## 2. Repeated shifts at no loss in the second moment

Let F be any bounded covariant open transport observable using just tangent links on one plane, between two specified sites. Write \(T_j\) for translation by one positive step j normal to that plane with the two endpoints brought back by the intervening links. In any period H along j and for \(1\le h\le H\),
\[
         \|(T_j^h-I)F\|_2^2\le h\|(T_j-I)F\|_2^2 .                            \tag{5}
\]
Here the norm uses the original thermal law. We give the spectral argument also for odd h.

Write L for the unprojected one-step transfer (with both spatial half factors), T for its gauge projection, and K for the transfer carrying the real endpoint representation \(\rho(g)q=g_a q\bar g_b\). Explicitly its kernel integrates \(L(X,gY)\rho(g)\) over plane gauge transformations g, in the convention \(Y_{xy}\mapsto g_xY_{xy}\bar g_y\). On vector functions this is \(L\otimes I\) times the orthogonal projection by averaging \(f(X)\mapsto\rho(g)f(g^{-1}X)\). These operators commute by simultaneous gauge invariance. Thus **K is positive semidefinite**, just like T. This is special to the straight normal connections. Arbitrary reflected slab decorations need not be positive operators. All kernels used at one step are trace class, e.g. by the Gaussian expansion on a compact set followed by bounded multipliers and projection.

For \(Jf(X)=F(X)f(X)\) the correlation is
\[
       \langle F,T_j^hF\rangle=
       \frac{\operatorname{Tr}(T^{H-h}J^* K^h J)}{\operatorname{Tr}T^H}.       \tag{6}
\]
This follows by multiplying kernels with the two normal Wilson lines. For an open charge or complex phase take real inner products. If t and k denote nonnegative eigenvalues of T and K, the scalar inequality \(t^{H-h}k^h\ge h t^{H-1}k-(h-1)t^H\) after multiplication by \(|J_{kt}|^2\) and summation proves (5) by translation invariance. Zero eigenvalues are included. Negative shifts obey the same bound by isometry.

In particular rectangles of sides r,s cost
\[
                     \|1-W_{r,s}\|_2\le2\sqrt{rs/b}.                          \tag{7}
\]
Use (3) on a single link for the elementary square, then (5) in each of the two directions. This also proves the small-base estimates for (1).

## 3. A simultaneous transverse contraction

Write P for a straight length n path in the first direction. We can assume \(64\le n\le b\), by (7) for small n and \(|1-W|\le2\) for \(n>b\). Use three distinct transverse directions \(1,2,3\), including the one in the rectangle. In this section \(T_i\) acts on fields based at all sites x with the endpoints of \(P(x)\). Concretely
\[
 T_i G(x)=U_i(x)G(x+e_i)\overline{U_i(x+n e_{\rm axial})}.
\]
Use the Hilbert norm with the thermal law and uniform x. These are isometries with inverses, even for observables depending on links in all directions. We use (5) only when G depends on just one tangent plane.

For integral \(w\ge1\) set
\[
 A_i(w)=w^{-2}\sum_{a,c=0}^{w-1}T_i^{a-c},
 \qquad M_w=A_1(w)A_2(w)A_3(w)A_2(w)A_1(w).
\]
Each A is a contraction of the form \(B^*B\), and M is a positive contraction too. Crucially \(\|I-M_w\|\le1\), without requiring commutativity. Let
\[
                   E(w)=\sqrt{b/n}\,\|(I-M_w)P\|_2 .
\]
For \(2\le w\le\sqrt n\), put \(R=\lfloor w^{2/3}\rfloor\). We claim
\[
                     E(w)\le E(R)+2950 w^{-1/6}.                              \tag{8}
\]

For any of the three indices i, reorder the five factors in \(M_R P\) to put i first, with identical factors collected. Each adjacent swap of distinct axes costs at most \(4R/\sqrt b\) in norm, by (7) on the two endpoint rectangles. Indeed, inside any realization of the translation choices the remaining transport has norm at most one. The swapped terms agree in their final translated argument. Average the bound. There are at most ten swaps. Thus \(M_RP\) is within \(40R/\sqrt b\) of
\[
                   A_i(R)^\nu F,\qquad F=A_j(R)^\lambda A_k(R)^\mu P
\]
with \(\{i,j,k\}=\{1,2,3\}\) and multiplicities 1 or 2. F belongs to one plane normal to i. It is a mixture of paths with a straight central segment at two independent offsets Y,Z. Each offset is a sum of one or two differences of independent uniforms on \(\{0,\ldots,R-1\}\). Thus their individual point probabilities are at most \(1/R\), and their magnitudes are below \(2R\). Combine consecutive translations in the same direction by canceling retracings **before** choosing the polynomial in (3).

The other steps are the two sets of endpoint connectors. These paths are simple, of length \(\le n+8R\le2n\), and
\(\sum p_e^2\le8R+n/R^2\) by counting connector steps and the maximum offset probability. No distinct offsets are identified by periodicity. Equations (4)–(5) yield
\[
 \|(I-A_i(w))F\|_2\le110\sqrt{w(8R+n/R^2)/b},
\]
using \(2e^4<110\). The same applies after \(A_i(R)^\nu\), since translations in direction i commute with one another. The reordering cost is charged only once because \(\|I-A_i(w)\|\le1\). Multiplying by \(\sqrt{b/n}\), the bound for \((I-A_i(w))M_RP\) is at most \(590 w^{-1/6}\), by \(w^2\le n,\ w^{2/3}/2\le R\le w^{2/3}\).

Now split \(P=(I-M_R)P+M_RP\). On the first summand use \(\|I-M_w\|\le1\) **once for the whole product**. On the second use the five-term telescoping expansion with prefix contractions. This proves (8). Since \(E(1)=0\) and each nonfinal logarithm increases by a factor at least \(3/2\) on reading the recursion backwards, the sum of the \(w^{-1/6}\) is bounded by \(\sum_{j\ge0}2^{-(3/2)^j/6}<18\). Hence
\[
                              E(w)\le53100\qquad (w\le\sqrt n).
\]

## 4. One last change of paths

For the final shift by \(v\le n\), take R to be the largest power of two at most \(\sqrt n\). Reorder \(M_RP\) as in §3 for the normal i of the intended shift. We replace the two long connectors of F by dispersed leads, **only for this last use**. The goal is to reduce the squared load from \(8R+n/R^2\) to at most 150. We keep exactly the same offset distribution. This construction is a variant of XXIX's fan with signed offsets.

Use axial coordinates from 0 to n. In \([0,R]\), advance first to 1. For \(s=1,2,4,\ldots,R/2\), keep transverse positions at level s equal to
\[
   (Y_s,Z_s)=(\operatorname{trunc}(Ys/R),\operatorname{trunc}(Zs/R))
\]
with truncation towards zero and with \(Y_1=Z_1=0\) as an override. Turn at a uniform integer in \([s,2s-1]\) independent of the offsets. Namely go axially to the turn, move along the two transverse axes successively to the positions at \(2s\), and go axially to \(2s\). Run straight at offset \((Y,Z)\) from R to \(n-R\), then use the reflected reverse lead. Denote the new mixture by H. The paths stay in the tangent plane and have distinct edges within each path. Each transverse coordinate moves monotonically on the outgoing lead. The lengths are at most \(n+8R\le2n\).

* Each marginal at level s has point probabilities \(\le2/s\), including the initial level. At any specified axial step condition on the turn. Independence of Y and Z bounds each axial edge probability by \(4/s^2\). A transverse edge requires the specified turn (probability \(1/s\)) and one specified **other** transverse coordinate, before or after its update. Each stage has at most \(9s\) steps since each transverse change is at most \(4s\). Therefore a lead has squared load at most \(1+\sum_s36/s\le73\). The middle segment contributes at most \(n/R^2\le4\). This proves the promised 150.
* Sorting the runs of one lead into transverse connectors followed by R axial steps costs at most \(256 R/\sqrt b\) in \(L^2\). Indeed a swap of two runs of lengths l,m costs at most \(2\sqrt{lm/b}\) by (7). For a fixed label the unchanged factors preserve lengths. Runs on the same axis need no interchange. A stable sort crosses each pair at most once. The sum of square roots of the lengths of runs is at most
\(1+\sum_s6\sqrt s\le16\sqrt R\) by the two axial pieces and the two transverse ones. Square the sum. The same estimate at the other end gives \(\|F-H\|_2\le512 R/\sqrt b\).

Combining §3, reordering, and sorting gives
\[
 \|P-A_i(R)^\nu H\|_2\le (53100+40+512)\sqrt{n/b}.
\]
Now (4) and (5) give
\(\|(T_i^v-I)H\|_2\le110\sqrt{150 n/b}\). This bound is unchanged after applying \(A_i(R)^\nu\). Since \(T_i^v\) is an isometry, the two endpoint errors plus this last estimate give
\[
                           \|(T_i^v-I)P\|_2\le2^{17}\sqrt{n/b}.
\]
This is (1) since the transports are unit. The restriction on the periods ensures the distinct edges and offset counts above. In particular a displacement of magnitude strictly below \(2R\) on either transverse axis cannot wrap onto another such offset.

## 5. Ordinary rectangles at all lengths

For a unit transport F in (6), the correlation \(c_h\) there is a moment on \([0,\infty)\). For positive t in an eigenbasis of T use the weights \(t^H|J_{kt}|^2/\operatorname{Tr}T^H\) on \(k/t\), summing to one. For \(h<H\) this gives \(c_h\) exactly, and at H possible zero t terms only add. Thus
\[
                        c_h\ge c_l^{\,h/l}\qquad(1\le l\le h\le H).             \tag{9}
\]
For an arbitrary rectangle cut each side at \(m=\lfloor b/2^{35}\rfloor\), writing \(u_0=\min(u,m),v_0=\min(v,m)\). The small rectangle has
\(\mathbf E\operatorname{Re} W\ge1-2^{33}\max(u_0,v_0)/b\ge3/4\) by (1). Its negative logarithm is at most \(2^{34}\max(u_0,v_0)/b\). Use (9) in each direction, with the straight transport along the other side. Multiply the logarithm bound by \(uv/(u_0v_0)\). If at least one side is at most m the result is at most \(2^{34}n/b\). Otherwise use \(m\ge b/2^{36}\) to obtain the second term in (2). No limiting ratio or area law hypothesis is used.

The upper scale in the string tension estimate is polynomial in b. It does not give exponential scaling, confinement or a mass gap. The same argument works in the massless controls. The three transverse axes in §3 require dimension at least four.

## 6. Reproduction and numerical controls

Run `python3 -E -B -O -W error perimcheck.py`. It checks the all-orders derivative identity on rational polynomials, the explicit constants and four exact fan enumerations. With \(R=8\) and both multiplicities two the squared load at length 255 is \(527238661510197/140737488355328\). The proof for general length is §4.

Run `python3 perts.py` with `perim.cpp` for finite-volume checks. This runs 4D U(1), then 5D SU(2), then 4D SU(2). For each group and side \(N=6,8\) and each \(b=4,16,64\) it uses a cold start, 36 warmup and 72 measurement sweeps, each a heatbath followed by two overrelaxations. The first three numeric results after the sample count are the mean real deficits on \(1\times1,(N/2)\times1,(N/2)^2\) contours. The remaining entries concern straight spatial winding observables used in the electric-sector argument. The following examples use N=8.

|system|b|elementary|4 by 1|4 by 4|
|---|---:|---:|---:|---:|
|U(1) 4D|16|.015771|.047562|.095665|
|U(1) 4D|64|.003908|.012136|.024783|
|SU(2) 5D|16|.037980|.107711|.198709|
|SU(2) 5D|64|.009334|.027247|.051910|
|SU(2) 4D|16|.047602|.140188|.274536|
|SU(2) 4D|64|.011783|.035899|.074496|

These short runs are descriptive checks of the normalizations. They provide neither an equilibration certificate nor asymptotic separation. The estimates above are for the full, unconditioned periodic measure.
