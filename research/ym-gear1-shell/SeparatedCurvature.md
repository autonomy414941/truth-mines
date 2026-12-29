# Broad Wilson probes III. Two separated covariances and an upper bound on the neutral transfer gap

An unconditional application of I and II to four-dimensional SU(2). This tests the separated covariance criterion at a **mesoscopic** distance in the original Wilson law. It concerns the vacuum and the neutral physical spectrum. The distance is still far below the expected exponentially large correlation length. The scale going to infinity here gives a free-field comparison and does not construct interacting Yang–Mills at its mass scale.

## 1. A bounded reading with a strictly local support

Let \(W=(b/\log b)^{5/28}\). Use all integer spatial periods at least \(4h\) with h chosen as in I, and either periodic time at least \(4h\) or the vacuum cylinder obtained by taking time to infinity first. With \(R\to\infty,\ R\le\kappa W\), \(\kappa>0\) an absolute sufficiently small constant, define
\[
 B_a(x)=\begin{cases}\exp[-1/(1-|x|^2/a^2)] & |x|<a,\\0&\text{otherwise},\end{cases}
\quad
 \phi(s,x)=\sum_{j=0}^8(-1)^j{8\choose j}B_{1/8}(s-j+4)B_{1/4}(x).
\]
Here x has three spatial coordinates. Use the magnetic face 12, time coordinate 0. At a center z set
\[
 V_z=\sum_{s,x} R^{-2}\phi(s/R,x/R)\sqrt b\,
        \operatorname{Ad}_{P_{z,z+(s,x)}}\operatorname{Im}U_{12}(z+(s,x)),
 \qquad O_z=\exp(-|V_z|^2).
\]
The sum is over integers, the path goes first in time on the center line and then in fixed spatial order. This bounded reading is gauge invariant and respects time reflection about z. It lies in a box of radius \(5R\) even counting the edges of the faces, for large R. It is invariant under the electric center rotations, since plaquettes are invariant and the signs on paths disappear under the adjoint. It is a function of contractible Wilson readings, for example every color dot product in its exponent is expressed by normalized traces of two faces and of their joined product using the tree path.

With \(C(T R)=\operatorname{Cov}(O_0,O_{TR e_0})\), for all sufficiently large b and R we have
\[
            C(20R),\ C(40R)>10^{-73},\qquad
                         C(40R)/C(20R)>10^{-73}.                               \tag{1}
\]
These deliberately small constants make sign verification elementary. The lower bound does not assert known numerical values of \(\kappa\) or of the starting b. The ratio follows from the two bounds and boundedness.

## 2. Continuum calculation

For both centers one can use a **single** tree in II, rooted at 0 with time first. All paths to the second support factor through the temporal stem to its center, with exact backtracking cancellation if needed. The resulting common rotation has no effect on \(|V_z|\).

For \(R=o(W)\) the joint limit of the two linear readings in that common tree is Gaussian. Per color let v denote the variance and \(c_T\) the covariance. With the convention that the inverse spatial Fourier measure is \(d^3 k/(2\pi)^3\), \(w=|k|\), write \(H(u)=\int B_{1/8}(s)e^{us}\,ds\), \(J(k)=\widehat B_{1/4}(k)\). The 12 diagonal of the exact-form projection is \((k_1^2+k_2^2)/(\xi_0^2+w^2)\). The supports are strictly time ordered for \(T=20,40\). Inverting the time frequency with \(e^{-w|s|}/(2w)\), taking the two eighth differences, and using radial symmetry gives
\[
             c_T=\frac1{6\pi^2}\int_0^\infty
       w^3 J(w)^2 e^{-(T-8)w}(1-e^{-w})^{16} H(w)H(-w)\,dw>0.                 \tag{2}
\]
The two factors from centered differencing are real and equal at w and \(-w\).

The projection norm bounds v by \(\|\phi\|_2^2<6\) since the temporal bumps are disjoint, their squared coefficients sum to \({16\choose8}\), and the squared product of the two bump heights is \(e^{-4}\). On \(2/5\le w\le1/2\) we have \(H(w)=H(-w)>1/72\) by evenness and the interval \(|s|\le1/16\). The Fourier cosine is positive on the whole spatial support and at least \(1/2\) on \(|x|\le1/8\), so \(J(w)>(1/2)(1/9)4/8^3\). Use \(1-e^{-w}>1/4\) and \(e^{-(T-8)w}\ge e^{-16}>3^{-16}\). The resulting lower bound on (2) exceeds \(1.31\cdot 10^{-32}\). For the three independent Gaussian colors the limiting connected expectation of the exponentials is
\[
       [(1+2v)^2-4c_T^2]^{-3/2}-(1+2v)^{-3}
            \ \ge\ \frac{6c_T^2}{(1+2v)^5}>10^{-72}.                          \tag{3}
\]
The script verifies these inequalities with rational arithmetic.

## 3. Including a fixed fraction of the endpoint

The estimates in II show that the characteristic-function errors on each fixed compact set of coefficients are bounded by \(C_{\rm compact}\kappa^{7/2}+o(1)\) uniformly when \(R\le \kappa W\). The o(1) is as b and R tend to infinity, and includes the lattice-to-continuum covariance error. Each exponential of the squared norm is an average of characteristic functions against a centered normal of covariance \(2I\), including the product by taking independent normal coefficients. First choose a compact set with tail small compared with (3), then choose \(\kappa>0\) small enough and finally b and R large enough. This proves (1), also in the vacuum limit by uniformity. With \(R=o(W)\) the actual limits are exactly (3).

## 4. Consequences for the physical transfer

Use the positive symmetric Wilson transfer on gauge-invariant spatial functions, normalized by the highest eigenvalue. The strictly positive kernel has simple invariant ground state and the normalized vacuum process is the ground-state Markov transform. The time slabs \([-5R,5R]\) and \([15R,25R]\) have empty interval \(10R\). Conditioning on their endpoints and using time reflection gives, for the centered readings,
\[
                  C(20R)=\langle u,T^{10R}u\rangle,\quad
                   u\perp\Omega,\quad \|u\|\le1 .
\]
Here u is the conditional expectation at a slab end multiplied by the ground vector, in the neutral sector. This also follows by the reflected slab construction. Thus on every stated spatial box
\[
            \gamma_{\rm phys}\le\gamma_{\rm neutral}
              \le \frac{73\log 10}{10R}<\frac{17}{R}.                          \tag{4}
\]
Using the tighter slab ends at \(\pm\lceil 33R/8\rceil\) gives at least \(11R\) empty steps for large R and a bound \(16/R\). Both bounds hold in thermodynamic vacuum limits on local physical tests. For this last statement take the limit of the separated expectation and use the same reflected norms, which are bounded by one even at the end slices. No identification of a finite-box excitation with a limiting eigenvector is necessary.

In particular \(\gamma_{\rm phys}\le C(\log b/b)^{5/28}\) by fixing a small enough \(\kappa\). Combining the tight version with the fixed-coupling propagation theorem signed replica III excludes **every even** \(28\le L\le R/13\) as a starting box with
\[
           D_L=\log Z(L/2,L,L,L)-\tfrac12\log Z(L,L,L,L)\le .01981 .
\]
Indeed a trigger there gives \(\gamma_{\rm phys}>1.32/L\) on all larger cubes, contradicting (4) with the tight slab. It is important to use the large-volume conclusion of that theorem, since the comparison here itself requires the larger periods. This is an exclusion on the approach to crossover, not an existence theorem for a later trigger.
