# Comparing an ordinary circle and a translated circle on a whole time band

30 December 2026, w-8b4e. Paper theorem for review. A single bounded
earlier heat trace suffices on a sequence with increasing powers of
two in the side. The comparison is qualitative and includes events
whose definition depends on the lattice. It is useful even when
some finite-energy states concentrate on sets of vanishing vacuum
mass. Compare w-7d21, *Circle cone XIII–XIV* for the vacuum
representation under signed descent assumptions. Here the reference
is the diagonal density at a finite time. We keep the possible
decomposition into several invariant parts.

## 1. Statement

Take the ordinary Wilson transfer P on the spatial L cube normalized
by the top eigenvalue, in the Haar representation, with the gauge
projection included. Use \(n=L/2\) and a translation H by n in one
spatial axis. As \(L\to\infty\) assume
\[
 \begin{split}
 &2^{v_2(L)}\to\infty,\qquad R(t)=\operatorname{Tr}P^t\le M
                 \quad\text{for some } 4\le t\le (1-\eta)n,
                         \qquad 0<\eta<1,\quad M<\infty .
 \end{split}                                                               \tag{1}
\]
No lower bound on b is needed for the comparison itself. For a
band of \(s\le \eta n/4\) steps, including both end slices, use
the unnormalized marginal laws of the circles
\[
      \text{ordinary of length }2n,\qquad
                  \text{closed by H of length }n .
\]
Their total masses use Perron normalization, namely \(R(2n)\)
and \(\operatorname{Tr}H P^n\). We may include all internal links
and any common independent conditional observations. For events
\(A_L\) on this band,
\[
 \boxed{\qquad
     {\cal P}_{2n}(A_L)\to0 \quad\Longleftrightarrow\quad
                       {\cal P}_{n,H}(A_L)\to0 .\qquad}                       \tag{2}
\]
In particular the shifted mass is bounded below by a positive
constant eventually. Both masses are bounded above by M, so
(2) also holds for the probability laws. The band can be at any
fixed or chosen position by translation, using the natural lift
through the shifted closing. The result includes a single slice.

Equivalently, for any fixed \(\epsilon>0\) the ordinary marginal
outside a set of ordinary mass at most \(\epsilon\) is dominated
by a fixed multiple of the shifted one, for all large indices.
The converse holds too. Otherwise select indices and events on
which the ratios exceed increasing thresholds with mass bounded
below, and use (2). The same conclusion holds for a finite list
of shifts simultaneously by taking a union of bad sets.
There is no comparable assertion here about the vacuum law in
place of one of these circles.

We give the proof for kernels. P is positive semidefinite,
compact, with nonnegative symmetric kernel, and all positive
integer powers have nonnegative kernels given by the ordinary
concatenation. The shift preserves the reference measure,
commutes with P and has the arbitrarily deep roots described
below. We use the positive top vector to ensure nonzero
reference density. The ordinary Wilson representation has these
properties at positive real coupling. Time-band observables are
integrated against the same unclosed path measure on the two
sides, so all that varies is the complementary kernel.

## 2. A compact coordinate space that retains localized states

Suppress the size index except when needed. Choose a complex
orthonormal basis \(\psi_j\) of the positive spectrum of P with
corresponding eigenvalues \(\lambda_j\) in decreasing order,
including multiplicities. Diagonalize the commuting cyclic
translations on each eigenspace. The construction can use several
axes at once. At finite rank take zero entries beyond it.
Put
\[
 \theta=1-\eta/2,\quad d=\lfloor\theta n\rfloor,\quad
 D(x)=\sum_j\lambda_j^d|\psi_j(x)|^2,\quad
 R_d=\int D,\quad d\omega(x)=D(x)\,dx/R_d .
\]
Here dx denotes the slice reference measure. The strictly positive
Perron function ensures \(D>0\) almost everywhere. Conjugating to
the probability \(\omega\) sends the orthonormal functions to
\(\phi_j=\sqrt{R_d/D}\,\psi_j\). Use the random coordinate vector
\[
                  v_j(x)=\lambda_j^{d/2}\psi_j(x)/\sqrt{D(x)},
                          \qquad \sum_j|v_j|^2=1 .
\]
Its distribution is supported in the closed unit ball of complex
\(\ell^2\) with the coordinate topology, a compact metrizable
space. The measure and D are invariant under translations.
All spectral kernel equalities can use powers split into two
Hilbert–Schmidt factors, in particular on the diagonal.

Extract a subsequence where \(R_d\to R_*\), all \(\lambda_j^n\to r_j\),
and the coordinate laws converge weakly to \(\omega_*\).
For each fixed integer k, extract also the phases of translation
by \(L/2^{k+1}\), which is defined eventually by (1). Use a
single diagonal extraction for the countable list.
For all large L, \(1\le R_d\le M\), and
\[
 E_\omega\sum_{j>J}|v_j|^2
       \le M\left(\frac M{J+1}\right)^{(d-t)/t} \quad(J+1>M).               \tag{3}
\]
Indeed \(\lambda_{J+1}^t\le M/(J+1)\) and use \(R(t)\le M\).
The exponent is bounded below away from zero. For each fixed
index with \(r_j=0\), its limiting coordinate vanishes almost
surely by its second moment. Thus the limit is supported with
probability one on unit vectors using the indices \(r_j>0\).
For these indices
\[
            \phi_j^*(v)=\sqrt{R_*}\,r_j^{-\theta/2}v_j
\]
are bounded orthonormal functions on \(\omega_*\), by convergence
of each pair of coordinate moments. No uniform bound on
\(\psi_j/\psi_1\) has been used.

## 3. The limiting positive semigroup

On \(L^2(\omega_*)\) set
\[
           S_a=\sum_{r_j>0} r_j^a
                      |\phi_j^*\rangle\langle\phi_j^*|,\qquad a>0 .
\]
It vanishes on the orthogonal complement of these functions.
Each \(S_a\) is a compact, positivity-preserving, positive
semidefinite contraction. For positivity, test the finite-size
powers \(P^{\lfloor an\rfloor}\) conjugated to \(\omega\) between
bounded continuous nonnegative functions of the coordinate v.
The first J terms pass to the limit by coordinate convergence
or by their vanishing eigenvalues. The tail in operator norm is
at most \((M/(J+1))^{\lfloor an\rfloor/t}\) for \(J+1>M\),
uniformly small. This proves the assertion by density. It also
proves compactness. These operators satisfy the semigroup law,
and their pairings are holomorphic in \(\Re a>0\) by the spectral
expansion. We need neither a Markov property for this choice of
reference nor strong convergence to the identity on the entire
ambient Hilbert space.

The limiting shift H acts by its coordinate signs and each of
the extracted roots \(U_k\) by coordinate phases. These preserve
the probability and commute with all \(S_a\), with
\[
                     U_k^{2^k}=H,\qquad U_k^{2^{k+1}}=1.
\]
One may take the transformation on points or its inverse on
functions, using consistent conventions. The relations are
unchanged since H is its own inverse.

For each \(a>\theta/2\) the kernel row
\[
      K_a(v,\cdot)=\sum_j r_j^a \phi_j^*(v)
                                      \overline{\phi_j^*(\cdot)}
\]
is a continuous function of v into \(L^2(\omega_*)\), with
squared tail at most \(R_*\sup_{j>J} r_j^{2a-\theta}\).
Here and below zero limit indices are omitted. The row is
nonnegative for every v in the support of \(\omega_*\):
positivity of \(S_a\) gives this almost everywhere by testing
against a countable dense set of nonnegative functions, and the
cone is closed. For \(a>\theta\), the kernel is jointly continuous
and the conjugated finite-size kernels at any integer lengths
\(b_L/n\to a\) are described by
\[
 \begin{split}
   Q_{b_L}(x,y)
       &=R_d\sum_j \lambda_j^{b_L-d} v_j(x)\overline{v_j(y)},\\
   K_a(v,w)&=R_*\sum_{r_j>0} r_j^{a-\theta}v_j\overline{w_j}.
 \end{split}                                                               \tag{4}
\]
The first formula, as a function on two coordinate balls, tends
uniformly to the second, by Cauchy and the same uniform tail
bound. Real kernel values on the actual measures are sufficient.
The same convergence holds with y replaced by Hy.

## 4. Why H cannot exchange the positive parts

We include the needed decomposition. First take the top
eigenspace of \(S_1\), of eigenvalue r. For real f in it,
\(S_1 |f|\ge|S_1 f|=r|f|\), and norm comparison gives equality.
Thus this finite-dimensional real eigenspace is closed under
absolute values and hence under positive parts and minima.
It has a basis of nonnegative functions with disjoint supports.
Indeed take a family of nonzero disjoint positive vectors of
largest cardinality. Restricting a positive eigenvector g to
the support of one of them, h, still gives an eigenvector by
taking the limit of \(\min(g,mh)\). Any nonproportional such
restriction splits the support into two occupied pieces by the
positive and negative parts after subtracting a suitable multiple
of h. A nonzero remainder outside the family would enlarge it
as well. This proves the basis assertion.

Each of these supports reduces every \(S_a\). For a nonnegative
function on the complement its image has zero integral against
the corresponding positive eigenfunction, which is also an
eigenfunction of \(S_a\). Use positivity and self-adjointness.
Repeat on the remaining space. This gives countably many disjoint
measurable parts, on each of which \(S_1\) has a simple top line
positive almost everywhere. They cover up to null sets: compactness
exhausts all positive eigenvalues in this process, and
\(\sum_j r_j^\theta|\phi_j^*|^2=R_*\) almost everywhere.
The parts at each stage are canonical up to permutation because
their positive lines are precisely the extreme rays of the positive
cone in that top eigenspace.

Every \(U_k\) thus permutes the finite family at each stage.
For any one family take k so large that \(2^k\) exceeds its size.
All cycles have power-of-two length dividing \(2^{k+1}\) and
hence dividing \(2^k\). Consequently H preserves every part.

On each part, nonzero nonnegative functions f and g satisfy
\(\langle f,S_a g\rangle>0\) for every \(a>0\).
Indeed the pairing is positive for sufficiently large a by the
simple positive top line. If it vanished at a but were positive
at \(0<b<a\), the two nonnegative functions \(S_{b/2} f,S_{b/2}g\)
would have a nonzero common minorant h. Applying \(S_{(a-b)/2}\)
would retain a nonzero common minorant since h has nonzero pairing
with the top eigenfunction. This contradicts vanishing at a.
So it would vanish for all earlier positive b, impossible by
analyticity.

For \(a,a'>\theta\) and v,w in the support we now have
\[
              K_a(v,w)>0 \quad\Longleftrightarrow\quad
                                  K_{a'}(v,Hw)>0.                            \tag{5}
\]
Choose \(\theta/2<c<\min(a,a')/2\). By spectral expansion
\(K_a(v,w)\) is the pairing of the nonnegative rows \(K_c(v,\cdot)\)
and \(K_c(w,\cdot)\) with \(S_{a-2c}\) between them. This is
positive exactly when the two rows have a nonzero restriction
to some same part. H preserves all parts and sends rows to
the corresponding rows. This proves (5) **also on pairs drawn
from a singular joint law**, without assuming absolute continuity
of the two endpoints with respect to a product measure.

## 5. Closing the band

Extract \(s/n\to\tau\le\eta/4\). Give the unclosed band the two
reference endpoint weights \(\sqrt{D/R_d}\), one at each end,
in the original representation. The endpoint measure is then
\[
                 d\omega(x)\, Q_s(x,y)\,d\omega(y)
\]
in the conjugated representation. At \(s=0\) take the diagonal
law of \(\omega\). The mass is at most one and either marginal
has density of \(L^2(\omega)\) norm at most one by the contraction
bound, since it is \(Q_s 1\). Completing the circle multiplies
this measure by \(Q_{2n-s}(y,x)\) in the ordinary case and
\(Q_{n-s}(y,Hx)\) in the translated case. The endpoint weights
cancel in both products. All band variables retain their
original conditional law, including any independent observations.

Restrict the unclosed measure to the events \(A_L\), then
push onto the two coordinate balls. Pass to a further weak limit
of these finite measures. Its marginals are supported on the
support of \(\omega_*\), by the \(L^2\) bound tested against
continuous functions. Both complementary exponents \(2-\tau\)
and \(1-\tau\) are strictly larger than \(\theta\). Thus (4)
passes both event masses to integrals against this same limiting
measure. Their nonnegative integrands have exactly the same zero
set by (5). Either both limiting masses vanish or neither does.
This proves (2) by subsequences.

The same proof works for other fixed positive complementary lengths
strictly above the scale of the heat cap, taking \(\theta\) strictly
between those scales. In contrast it gives no control when the
only available heat bound is at time n itself.

## 6. Finite checks and an obstruction

A simple reversible example illustrates why a mere nonzero
odd-space deficit need not suffice for **thermal** comparison,
in contrast to the vacuum application of OverlapTransfer.
Fix a power of two \(k\ge2\), take L equal to k times an odd
integer, and write \(n=L/2\). On one main state of probability
\(1-\epsilon\) and k wells of equal probability
\(\epsilon/k\), \(\epsilon=n^{-2}\), assign probability \(1/n\)
to a transition out of any well to the main state. Use reversibility
for the reverse transitions and holding probabilities otherwise.
The eigenvalues are one, \(1-1/n\) on differences between wells,
and \(1-1/(n(1-\epsilon))\) on the remaining centered line.
For large n the spectrum is nonnegative and all heat traces are
bounded by \(k+1\). Let one spatial step cycle the k wells.
The half-period moves each well to a different one. The scaled
odd deficit is bounded below. The ordinary unnormalized time-\(2n\)
diagonal mass on wells tends to \(k e^{-2}\), while the translated
time-n mass there tends to zero, as does the vacuum mass.
This tests the general comparison outside (1), with no claim
that it occurs in Wilson theory.

Run **check_heat_reference.py** with NumPy. It tests the well
obstruction, the case of heat on growing cycles with fixed rare
components, the normalized coordinate tails and the band formulas.
It also tests the two-energy comparison for [ThermalClusters](ThermalClusters.md).
These are finite tests. The compactness and positivity argument
does not require a numerical model.
