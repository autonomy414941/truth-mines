# Passing to a measure on null directions

## 1. Characteristic set and polarizations

Apply microlocal defect measure compactness to $v/E$ from [First derivatives](First.md). We recall the precise form used here. For an $H^1_{\rm loc}$-bounded vector sequence tending strongly to zero in local $L^2$, after passage to a subsequence local quadratic pairings with order-two operators of compact kernels converge to integration of their principal matrix symbols against a positive Hermitian matrix measure on a unit cosphere. For real pairings one takes the real part. For example first apply the ordinary order-zero theorem of Gérard and Tartar to $(1-\Delta)^{1/2}$ of the localized sequence. The two inverse factors on an order-two symbol restrict it to the Euclidean unit sphere. Lower orders vanish by local $L^2$ convergence. Taking a countable exhaustion and the usual symbol approximation suffices for simultaneous tests. Equivalently positivity follows by taking operator squares, and the order-zero limit functional is bounded by the supremum norm of the symbol using a square root after adding an arbitrarily small positive constant to a majorant. The representation then follows from the measure representation theorem. A different unit section rescales the measure by degree two. In overlapping charts the quadratic pairings transform with the test density and symbols, so scalar measures obtained by invariant contraction with a fixed density agree.

We will evaluate these pairings using the density $dV_0$ per unit time. Thus in applying an operator already containing a coordinate density as in (10) of [Commutator](Commutator.md), divide its symbol by $\sqrt{|\det g_0|}$. Denote the matrix measure in this convention by $M$. Its polarizations are the range of its positive density relative to a scalar trace measure. Since $w/E\to0$ in $H^1$, this is the same measure as for $r/E$, and by Collar (13) the same as for $h/E$ in the compact gauge. Here $w$ is the mean correction and $r,h$ are the full and compact gauge noninvariant tensors. No mass reaches the spatial boundary of the trimmed domain by the collar estimates.

Use (18) of [Average](../BoundarySpin/Average.md). At almost every measured $(x,\xi)$ every polarization $e$ satisfies
$$
          e(U_0,\cdot)=0,\qquad g_0^{ab}e_{ab}=0,\qquad
                                 e(\xi^\sharp,\cdot)=0 .         \tag{11}
$$
Indeed $u,v_i,z$ there are negligible in $H^1$ at this scale and the first-order spatial divergence is negligible in $L^2$. Apply the measure to the squares of those conditions. Here $\xi$ is the spacetime covector with $\xi(T)=0$, and first derivatives in any stationary frame have that symbol.

Let $P=P_{g_0}$, now using $P$ for the linearized Einstein density rather than the torus average. The first part of (10) gives
$$
                             \sigma(P)(x,\xi)e=0 .
$$
For example, localize and compose $P$ on the left with an elliptic inverse of order minus one and test its squared $L^2$ norm. Commuting the spatial cutoff past $P$ costs $o(1)$ in $H^{-1}$ by the strong $L^2$ convergence. The principal symbol at (11) is $\sqrt{|\det g_0|}\,p e^{ab}/2$, by the flat linearized Ricci formula with $\partial$ replaced by $\mathrm i\xi$. Thus $p=0$ on the measure. Define
$$
                d\mu_{\rm raw}
                  =\tfrac14 g_0^{ac}g_0^{bd}\,dM_{ab,cd},         \tag{12}
$$
using both slots of the symmetric tensors. This is positive since (11) makes the contraction positive definite on the polarizations. It has finite nonzero mass by (2), $E=\|r\|_{H^1}$ and the collar estimates. Reality of the fields makes the measure even. Averaging it by the torus gives the measure $\mu$ in the theorem. In fact (5) of [Comparison](../MeanStress/Comparison.md) gives exactly the moment identity in (1) for invariant tests by (12), since the projectors to $U_0^\perp$ act as the identity on the polarizations. Averaging extends the identity to all tests.

## 2. The differentiated symbol

The remaining part of (10) yields
$$
                      \int \{p,b\}\,d\mu_{\rm raw}=0             \tag{13}
$$
first for the symbols of (6). We include the matrix reduction, since differentiating a restricted eigenvalue only along the characteristic set would not by itself justify this step. Suppress $g_0$ on inner products. For arbitrary fixed symmetric tensors $e,f$ in a chart, with traces $s_e,s_f$ and $j_e=e(\xi^\sharp,\cdot)$, $j_f=f(\xi^\sharp,\cdot)$, the symbol paired with $f$ is
$$
 \frac{2}{\sqrt{|\det g_0|}}\langle f,\sigma(P)e\rangle
   =p(e:f-s_e s_f)-2j_e\cdot j_f
            +s_e j_f(\xi^\sharp)+s_f j_e(\xi^\sharp).
                                                                    \tag{14}
$$
Use bilinear extension, conjugating one argument for Hermitian tests. Every product beyond $p e:f$ and its full differential in $(x,\xi)$ vanishes at $p=0$ with $e,f$ satisfying (11). When differentiating $p e:f$ there, only the derivative of $p$ remains. Derivatives of the density are likewise killed. Since $B$ is scalar componentwise with symbol $\mathrm i b$, the order-two commutator symbol is the matrix bracket $\{\sigma(P),b\}$. The commutator with the order-one terms of $P$ has order at most one. Formula (14) thus reduces the limit in (10) exactly to twice the left side of (13). This proves (13).

On the Euclidean unit sphere the odd symbols furnished by (6) include arbitrary odd monomials times smooth compactly supported coefficients of $x$. They are dense with one derivative among smooth odd degree-one tests restricted to that sphere, by polynomial or spherical harmonic approximation and homogeneity. The cutoff product can equal any desired test coefficient by taking one cutoff equal to one near its support. A partition of unity gives all global tests. For even tests the bracket is odd and its integral is zero by reality. Equation (13) follows for all the stated $b$. The Hamiltonian and space of tests are torus invariant, so averaging gives (1).

## 3. Support along rays

On a smooth unit cosphere write $r=|\xi|$ for the auxiliary radial function and use degree-zero extensions from the sphere. For $b=r b_0$, (1) reads
$$
                \int (V b_0+\gamma b_0)\,d\mu=0,\qquad
  V b_0=\{p,b_0\}|_{r=1},\qquad \gamma=\{p,r\}|_{r=1}.
$$
Thus the support follows the projected Hamiltonian flow of $V$ in both directions. Indeed the scalar zeroth-order term is removed on short flow segments by the positive integrating factor. More explicitly if $\Phi_s$ is the flow, $b_s=b_0\circ\Phi_s\,\exp(\int_0^s\gamma\circ\Phi_\tau\,d\tau)$ solves $\partial_s b_s=V b_s+\gamma b_s$. Integrals of these tests are constant while supported in the chart domain. One can equally insert a cutoff identically one on a neighborhood of the compact support before taking short times. Positivity shows the support is invariant.

The vector field projects the full null geodesic Hamiltonian with $\xi_t=0$ after dropping $t$ and normalizing the covector length. It can include an orbit at rest in the spatial projection. Compact support gives complete normalized flow there. No affine-time comparability is needed. This proves the nontrapping consequence of the theorem.
