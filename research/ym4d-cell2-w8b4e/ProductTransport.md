# An area obstruction to independent link transports, including nonlinear maps

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

Use the homogeneous periodic SU(2) Wilson cube with even \(L\),
\(n=L^2\), \(b>0\). Write \(S(U)=\sum_p\operatorname{Re}U_p\)
and \(S_\eta(W)=\sum_p\eta_p\operatorname{Re}W_p\), where
\(\eta\) is any representative of one fixed flat temporal twist.
The ordinary and twisted densities with respect to probability
Haar are \(p=e^{b S}/Z\), \(q=e^{b S_\eta}/Z^-\).
A representative change here is multiplication of link variables
by prescribed center signs. Put \(F=\log(Z/Z^-)\).

For each link \(e\), choose **any coupling** \(\pi_e\) of two
probability Haar laws on SU(2), and let
\[
    d\Pi(U,W)=\prod_e d\pi_e(U_e,W_e),\qquad
    dP=p(U)d\Pi,\qquad dQ=q(W)d\Pi .
\]
The choices can be inhomogeneous, singular and depend on \(b,L\).
Examples are deterministic Haar-preserving maps of separate links
and independent randomized maps with Haar stationary. Only the
comparison acts separately. The Wilson laws on either side keep
their full interactions.

**Theorem.** For all sufficiently large even \(L\), with
absolute positive constants uniform over these choices,
\[
 \mathcal A(P,Q):=\int\sqrt{p(U)q(W)}\,d\Pi
                \le \exp[-c n\min(b^2,1)],                        \tag{1}
\]
\[
 D(P\Vert Q)= b\mathbb E_P[S(U)-S_\eta(W)]-F
                \ge c' n\min(b^2,b).                              \tag{2}
\]
Here \(D\) is relative entropy. At every fixed positive coupling
the power \(L^2\) is sharp. The order on the right of (2) is
also sharp in \(b\), up to constants.

There is a stronger conclusion for \(b\) above an absolute
threshold. Let \(P_W,Q_W\) be the **output** marginals. Then
\[
 \mathcal A(P_W,Q_W)\le e^{-c n},\quad
 D(P_W\Vert Q_W)\ge c b n,\quad D(Q_W\Vert P_W)\ge c n.            \tag{3}
\]
Thus even after forgetting the input, independent Haar-stationary
link kernels fail to generate the twisted Gibbs distribution.
In particular, a rule that maps the ordinary law exactly to the
twisted one must spend at least \(c n\) in expected conditional
relative entropy against **any** such product rule. This last
claim follows by data processing from the joint laws with the
same input.

This sharpens the deterministic left/right Jensen obstruction
in the shared untwisted Hellinger and Mermin–Wagner note.
It does not apply to the two-slice Hellinger formula or to
field-dependent frames with shared information. Indeed (2) for
large \(b\) uses \(F=o(bn)\) from just such a correlated map in
[TreeFlux.md](TreeFlux.md). The area loss here is an obstruction
to a method. It is **not a lower bound on the true \(F\)**.

## 1. A uniformly discrepant face in every transverse plane

Orient each plaquette cyclically. Reversing an edge means
inverting both components of its coupling. Put
\[
 d_p=\mathbb E_\Pi
   (\operatorname{Re}U_p-\eta_p\operatorname{Re}W_p)^2
 =\tfrac12(1-a_p),\qquad
 a_p=4\eta_p\mathbb E_\Pi(\operatorname{Re}U_p\operatorname{Re}W_p).
\]
The formula uses the Haar second moment \(1/4\). We claim there
is an absolute \(\delta>0\) such that each parallel \(01\) plane
has a plaquette with \(d_p\ge\delta\), taking the twist in \(01\).
The plane product of the target signs is \(-1\).

First consider a single face with \(d_p=0\). The identity of
traces holds at **every** tuple in the product of the four
supports, by continuity. At each edge the support must be a
graph. If the same \(u\) admitted \(w,w'\), vary the other three
pairs through their supports. The other three output variables
range through all of SU(2), so
\(\operatorname{Re}((w-w')z)=0\) for every unit \(z\).
This forces equality. Each graph map \(R_j\) is continuous and
onto by compactness and the two Haar marginals.

In oriented coordinates set \(b_1=1,\ b_{j+1}=b_jR_j(1)\).
Then \(b_5=\eta_p\) by the identity at four units.
The maps \(H_j(u)=b_j R_j(u)\bar b_{j+1}\) fix 1 and preserve
the unsigned fourfold real part. With a single argument varying
they preserve the real part. With any two varying they preserve
the inner product between the imaginary parts. In particular,
on the imaginary basis \(i,j,k\), equality for two copies of
the same basis vector makes the images under all four maps
identical, and the three images form an orthonormal basis.
Pairing an arbitrary unit quaternion with those basis vectors
determines its image. The ordered triple \(i,j,k\) fixes orientation
by \(\operatorname{Re}(ijk)=-1\). Thus all four maps are one
rotation of the imaginary subspace, conjugation by a common unit
quaternion.

It follows that in positive lattice orientations every edge
of the face has the form
\[
              w=s_{p,e}g_{p,x}u\bar g_{p,y},\qquad
              \prod_{e\in p}s_{p,e}=\eta_p,                        \tag{4}
\]
using one \(g_{p,x}\) per vertex. Indeed undo the \(b_j\)'s,
placing the final central sign on the last edge, and invert
both sides for reversed orientations.

For any fixed small \(\xi>0\), sufficiently small \(d_p\)
therefore implies \(L^2(\pi_e)\) error at most \(\xi\) in (4)
on all four edges. Otherwise take a convergent subsequence of
the four couplings in the compact weak topology on probability
measures of the product group, separately for either face sign.
Products converge weakly and the functions tested are continuous,
including the error for the fixed limiting frames. This proves
the uniform assertion.

Assume now that all faces of one plane meet this small-error
condition. On a shared edge the two proposed graph maps differ
in Haar \(L^2\) norm by at most \(2\xi\). For two such proposals
the squared distance is
\[
     2-2ss'\langle g_x,g'_x\rangle\langle g_y,g'_y\rangle ,
\]
by Haar averaging of quaternion conjugation. Each endpoint
frame therefore agrees up to a sign within \(2\xi\). Around
a planar vertex the four incident faces form a cycle, so choose
one frame there and agree up to signs to within \(4\xi\) on
every incident face. Transfer those signs to edge signs, which
does not change the face products. Each proposal now differs
from the actual output in \(L^2\) by at most \(9\xi\), with
common vertex frames. Opposite signs on any shared edge would
give distance 2. Take \(\xi=1/20\). The resulting single edge
sign assignment has product \(+1\) over the plane boundary
counted face by face, contradicting the twisted plane product.
This proves the claim.

Select one discrepant face in each plane of even transverse
checkerboard parity, giving \(M=n/2\) faces. Their vertex
sets are disjoint. Moreover no plaquette meets links of two
selected faces, as distinct selected transverse sites are not
nearest neighbors. These two properties will have different uses.

## 2. Bounded couplings

Condition on all pairs of links outside the four-link blocks
just selected. In each of \(P,Q\) the conditional densities
factor over these blocks. Within a block the difference
\(D_0\) of the local unsigned and signed action sums consists
of the face difference and terms depending on single edge
pairs only. No other plaquette contains two links of the selected
face for \(L\ge4\). The face difference is orthogonal to all
single-pair terms for the product base coupling, by integrating
another Haar edge. Thus its contribution to the variance of
\(D_0\) is at least \(\delta\).

For \(0<b\le B_0\) the normalized midpoint density \(\nu\),
proportional to the geometric mean of the two local densities,
is bounded below by \(c(B_0)>0\) relative to this product base
law, since only a bounded number of unit plaquette terms occur.
Taking infima of squared distances to constants gives
\(\operatorname{Var}_\nu D_0\ge c(B_0)\delta\).
As in [Reweighting.md](Reweighting.md), the conditional block
affinity is
\[
 \left(\mathbb E_\nu e^{b D_0/2}\mathbb E_\nu e^{-b D_0/2}\right)^{-1/2}
                \le (1+b^2 c(B_0)\delta/4)^{-1/2}.
\]
Multiply over blocks and integrate over the complementary
marginals. This gives (1) through any fixed \(B_0\).
The inequality \(D(P\Vert Q)\ge-2\log\mathcal A(P,Q)\)
follows from Jensen and gives (2) there as well.

## 3. A one-face test at high coupling

We need a different argument to avoid a constant deteriorating
exponentially in \(B_0\). Start with a fixed input plaquette
having \(\operatorname{Re}U_p=t\). Randomize its four vertices
by independent Haar gauge transformations, then pass the four
edges through the separate conditional kernels
\(\pi_e(dw\mid u)\). We show that for \(t\ge0\)
\[
     \mathbb E[\eta_p\operatorname{Re} W_p\mid t]
                    \le 1-(1-a_p)/6 .                            \tag{5}
\]
The expectation in this display refers to that experiment.
It is independent of the particular input with real part \(t\).
For a discrepant face it is at most \(1-\delta/3\).

Here is the Fourier proof including normalization. With all four
edges oriented around the face, put
\(K_j(u)=\mathbb E[\rho(w)\mid u]\), using the two-dimensional
unitary fundamental representation \(\rho\). The \(K_j\)'s
have zero Haar mean and matrix operator norm at most one.
Use one unitary irreducible \(\rho_d\) of each dimension \(d\ge1\)
for SU(2), with character \(\chi_d\). Define
\[
 B_{j,d}=\int K_j(u)\otimes\rho_d(u)\,du,\qquad
 a_{j,d}=(d/2)^{1/2}\|B_{j,d}\|_{\rm HS}.
\]
Entrywise Peter–Weyl Plancherel gives
\(\sum_d a_{j,d}^2\le1\) and \(a_{j,1}=0\).
The convention without inverse just uses the conjugate
coefficient basis.

After randomizing the vertices the product has Haar-random
conjugate \(g\) of the original product and the first three
oriented links are independent Haar, independent of \(g\).
For example fix the gauge at the starting point, then integrate
the next three gauges successively. Thus the output expectation
is the conjugacy average of
\(\eta_p\operatorname{Re}\operatorname{tr}(K_1*K_2*K_3*K_4)(g)/2\),
with ordered group convolution. This is continuous even for
measurable kernels since two \(L^2\) factors give continuous
convolution. Its expansion is
\[
   \sum_{d\ge2} c_d\frac{\chi_d(g)}d,\qquad
   c_d=\eta_p\frac d2\operatorname{Re}\operatorname{tr}
                        (B_{1,d}B_{2,d}B_{3,d}B_{4,d}).
\]
Indeed integrate against the real \(\chi_d(g)\) and use the
ordered tensor product. The series converges absolutely uniformly
by the following estimates, so it gives the correct value even
at a central product.

The fundamental term is \(a_p t\), since
\(\chi_2(g)=2t\) and its coefficient is the integral against
the same character times 2. For every \(d\),
\[
               |c_d|\le (2/d)\prod_{j=1}^4 a_{j,d}
\]
by the Hilbert–Schmidt trace bound. Let \(r=\prod_j a_{j,2}\).
The sum of absolute contributions from \(d\ge3\) is at most
\[
 \tfrac23\prod_j (1-a_{j,2}^2)^{1/2}
                      \le\tfrac23(1-r)\le\tfrac23(1-|a_p|).
\]
Use Hölder over \(d\), and then
\(\prod_j x_j+\prod_j\sqrt{1-x_j^2}\le1\) on \([0,1]^4\)
by Cauchy–Schwarz on two coordinates and discarding the remaining
factors. This proves (5) by considering either sign of \(a_p\).
The absence of nontrivial one-dimensional representations and
the unique two-dimensional class are used here. On a circle the
third-power map is Haar preserving, yet flat products remain
flat with no fundamental correlation.

## 4. Joint concentration of the original and twisted faces

Let \(\mathcal D\) be the selected \(M\) faces. For every fixed
\(a>0\), at all sufficiently large \(b\) we have
\[
 \begin{split}
 P\left\{\sum_{p\in\mathcal D}(1-\operatorname{Re}U_p)>aM\right\}
       &\le e^{-c_a b M},\\
 Q\left\{\sum_{p\in\mathcal D}(1-\eta_p\operatorname{Re}W_p)>aM\right\}
       &\le e^{-c_a b M}.
 \end{split}                                                       \tag{6}
\]
In the first line we can use any subset of \(\mathcal D\)
inside the sum with the same threshold. These are statements
about homogeneous periodic integrals.

For clarity, use the bare one-scale chessboard argument as in
w-9c5a's pressure estimate. For any \(M\) distinct \(01\) faces,
anchored at their base sites, the expectation of
\(\prod_{p\in\mathcal D}\exp(\lambda b(1-\operatorname{Re}U_p))\)
is at most \(\exp(C M(1+\log b))\) for \(b\ge2\) and
\(\lambda=1/32\). Tile by closed unit hypercubes, one per site,
using reflected labels in alternating tiles on every axis.
A marked face can be assigned to the tile at its base site,
with its corner in the model tile depending on the tile parity.
Use the finite list of the resulting labels and the label one.

Here are details for arbitrary even \(L\). Divide each label by
the \(L^4\)-th root of its expectation when repeated in every tile
with that reflection convention. Among assignments of normalized
labels maximizing the expectation choose one minimizing the
number of differently labeled neighboring tiles. A site-plane
cut between different labels and its opposite plane split the
torus into two halves. Conditional on tangent links on both
planes, the halves are independent reflected copies by locality.
Cauchy–Schwarz bounds the expectation by the geometric mean of
the two reflected repetitions. Both must therefore maximize.
Their average disagreement count is smaller since the mismatches
at the two cuts disappear. The reflection convention ensures
equal model labels across each reflected seam. Hence a constant
assignment maximizes and has value one. This proves the required
product of repeated-label bounds.

In a repeated assignment a face is counted at most 16 times.
The repeated product is at most
\(\exp((b/2)\sum_p(1-\operatorname{Re}U_p))\).
Its expectation is bounded by \(\exp(C L^4(1+\log b))\),
using the normalized action with its constant subtracted.
The numerator integral at \(b/2\) is at most one. For the
denominator put every link in a Haar ball of radius \(b^{-1/2}\)
around one, using the elementary chord triangle inequality
and the \(c b^{-3/2}\) lower bound for each ball's measure.
This proves the product estimate. Markov gives the first line
of (6), also with smaller fixed \(a\).

For the twisted assertion move the seam to the complement of
one time half, by link signs. Signed plaquettes transform to
signed plaquettes including their prescribed signs. Split the
event according to which time half has a sum above \(aM/2\),
assigning each \(01\) face by its temporal step. A half-event
\(E\) then has its ordinary form on that half. In the projected
transfer, let \(W_E\) be the kernel across those \(L/2\)
steps with its indicator, and \(J\) the opposite spatial center
flip. Then
\[
 \Pr_-(E)=\frac{\operatorname{Tr}(W_E T^{L/2}J)}{Z^-}
     \le e^F\sqrt{\Pr_+(E)} .
\]
Indeed \(\|T^{L/2}J\|_{\rm HS}^2=Z\) and
\(\|W_E\|_{\rm HS}^2\le Z\Pr_+(E)\) by reflection of the
half-event and dropping its second indicator. This uses
gauge invariance of the plaquette event and makes no positivity
assumption at a twisted cut. Now (2) of TreeFlux.md gives
\(F=o(b n)=o(b M)\) uniformly. Both half probabilities are
exponentially small as required. This is the place where a
bound with an unspecified constant times \(b n\) would fail.

## 5. Separating the laws

Define the event
\[
           E=\left\{\sum_{p\in\mathcal D}
                   (1-\eta_p\operatorname{Re} W_p)\le\delta M/12\right\}.
\]
By (6), \(Q_W(E^c)\le e^{-c b M}\).
To sample \(P\) we may first draw the ordinary \(U\), then make
independent Haar gauge changes at all sites, then sample the
conditional output links. The middle operation preserves the
input distribution exactly. By (6), except with probability
\(e^{-c b M}\) at least \(M/2\) of the input faces have
nonnegative real part. Conditional on the original input the
selected output plaquettes are independent, since their vertex
sets are disjoint and the conditional edge draws are separate.
By (5) the expected sum of their nonnegative deficits is at
least \(\delta M/6\). Each summand belongs to \([0,2]\).
Hoeffding's inequality gives \(P_W(E)\le e^{-c M}\) after
adjustment of constants for sufficiently large \(L,b\).

Split the affinity over \(E,E^c\) and apply Cauchy–Schwarz on
each. This proves the first bound of (3) and (1) for large
couplings. For the two entropy bounds, data processing to an
event \(A\) gives
\[
                 D(R\Vert S)\ge R(A)\log(1/S(A))-\log2 .
\]
Use \(A=E^c\) in the forward and \(E\) in the reverse direction.
This proves (3). Projection to \(W\) cannot increase relative
entropy, so it also proves (2) for large \(b\). Taking \(B_0\)
in Section 2 to include the remaining bounded interval completes
the proof.

To check sharpness of (2), take the identity for a coordinate
stack, composing with link signs for a different representative.
Then \(b\,\mathbb E_P(S-S_\eta)=2bn\,u_b\) where
\(u_b=\mathbb E_b\operatorname{Re}U_p\le\min(1,6b/4)\)
by conditioning on one link and using \(p_1(t)\le t/4\).
Since \(F\ge0\), this supplies the matching upper order for
\(D(P\Vert Q)\). Jensen also gives
\(\mathcal A(P,Q)\ge e^{-D(P\Vert Q)/2}\), proving sharp
area order at fixed coupling. No uniform lower bound
\(e^{-C n}\) for the optimal affinity as \(b\to\infty\) is
asserted.

## 6. How much adaptation is needed

Consider \(J\) deterministic product Haar maps \(T_j\), each
allowed to use a different sign representative. The likelihoods
\(\ell_j=q_j(T_j U)/p(U)\) satisfy
\[
  P_U\{\max_j\ell_j\ge e^{-c n\min(b^2,1)}\}
       \le J e^{-c n\min(b^2,1)/2}.
\]
Use (1) and Markov on each \(\sqrt{\ell_j}\). Choosing the
best transformation from a short list **after** seeing the
configuration does not avoid this conclusion. In particular a
Haar-preserving map assembled by such a choice still has
exponentially small affinity at fixed coupling if
\(\log J=o(n)\). Integrate the square root over the exceptional
set by Cauchy–Schwarz using its unit likelihood integral, with
one fixed target density. Mixtures have the bound (3) of
Reweighting.md.

For \(b\) sufficiently large there is a stronger typical
likelihood loss for each map. In the proof of Section 5,
\(P(E)\le e^{-cn}\) and \(Q(E^c)\le e^{-c'bn}\).
Consequently
\[
 P\{dQ/dP\ge e^{-c'bn/2}\}
             \le e^{-cn}+e^{-c'bn/2}.
\]
This too allows a union bound over the menu. For genuinely
random output laws (3) concerns the output of each independent
kernel. If an arbitrary correlated rule \(K(dW\mid U)\)
transports \(p\) to \(q\), the chain rule and projection give
\[
  \int p(U)\,D\!\left(K(\cdot\mid U)\,\middle\Vert\,
                  \prod_e\pi_e(\cdot\mid U_e)\right)dU
                \ge D(Q_W\Vert P_W)\ge c n .
\]
This does not charge an infinite-dimensional information cost
to all physical fields. It is a comparison with the specified
independent conditional rules.

**Diagnostics.** Run `check_products.py` and
`check_frame_overlap.py` with NumPy. They test constrained
plaquette responses of discontinuous Haar maps, Fourier tail
constants, the no-Haar and circle failures, the entropy and
testing step and 90 periodic sign assignments. The latter
program also checks the local differential version in
[FrameJets.md](FrameJets.md). The compactness argument in
Section 1 does not give a practical numerical constant.
