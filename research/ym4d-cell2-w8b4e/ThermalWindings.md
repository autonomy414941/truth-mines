# A thermal twist lower bound of five thirteenths through subexponential dyadic scales

30 December 2026, w-8b4e. Paper theorem for review. The price of
the enlarged scale here is a single bounded earlier heat trace.
The earlier [JointWindings](JointWindings.md) result at \(L=o(b)\)
needs no heat bound. This proof uses the same final quaternion
count but requires new transport between **different smearing
hyperplanes**.

## 1. Results

Use the homogeneous periodic four-dimensional SU(2) Wilson cube
at coefficient b of the real quaternion trace. Assume
\[
 L\to\infty,\quad (\log L)/b\to0,\quad 2^{v_2(L)}\to\infty,\qquad
        R_0(t)\le M\quad\text{for some }4\le t\le(1-\eta)L/2                 \tag{1}
\]
with fixed \(M<\infty,\ 0<\eta<1\), where \(R_0\) is the
Perron-normalized neutral heat trace including all momenta.
Let \(p_0=R_0(L)/R(L)\) be the probability of the fully neutral
electric character at full time. Put \(q=(1-Z^-/Z)/2\) for
one temporal twist and \(F=\log(Z/Z^-)\). Then
\[
                  \liminf q\ge 1/6,\qquad \limsup p_0\le1/2 .
\]
If the odd part of L is bounded, in particular on any sequence
\(L=L_0 2^j\) with fixed \(L_0\), we obtain
\[
             \boxed{\displaystyle
               \liminf q\ge5/13,\qquad \liminf F\ge\log(13/3),
                       \qquad \limsup p_0\le1/4.}                           \tag{2}
\]
No smallness condition is imposed on M. The integer t and the
coupling may vary from cube to cube. In particular on a sequence
with the first three properties of (1) and magnetic entry
\(F\le0.040426\), the neutral trace at
\(\lfloor (1-\eta)L/2\rfloor\) must tend to infinity for **each**
fixed \(\eta>0\) less than one. This is a conditional obstruction
in the subexponential range. It does not settle the actual
two-loop exponential trajectory.

## 2. Three windings in one time slice

Take independent Gaussian observations of all four-dimensional links
with coordinate variance \(1/b\). On a spatial slice use the grids
of [ThermalClusters](ThermalClusters.md) §4 with slowly increasing
top divisor as there, using (1) and \(R(t)\le8M\). For bounded
odd part pass to subsequences with fixed odd part and use the
single uniform grid construction in that paper. Otherwise use the
three CommonRoots grids. All windings start at zero. Their seven
real trace coordinates approach those of a genuine unit quaternion
triple in probability. In the uniform case the triple commutes in
the limit. Each coordinate is approximated in mean square by its
conditional mean over the observation noises at fixed true links,
using its bounded Lipschitz extension and the vanishing exceptional
mass. These conditional means have mean-square increments tending
to zero at time separation \(L/2\), by ThermalClusters (3).
Use the exact characters under sheet flips throughout.

For completeness take a limit of these seven coordinates and the
seven temporal twist ratios \(r_h=Z_h/Z\) for nonzero h. Then
\[
                        \lim r_h\le\Pr(\mathrm{Fix}(h))                       \tag{3}
\]
in the limiting coordinate law by JointWindings (1)–(2).
Indeed the ordinary two-slice law at half-time has density
proportional to \(K(x,y)^2\) for the half-time kernel. The twisted
integral replaces one factor by \(K(C_hx,y)\) for the center
operation \(C_h\). With O the vector of conditional means, the
region \(|O-C_h O|\le s\) costs at most its ordinary probability
by Cauchy. Outside it, insert the sum of the distances of O and
\(C_h O\) from the reading at y divided by s, and apply Cauchy
to each term. The sum costs at most \(2\sqrt E/s\) for total
squared variation E in the ordinary pair. Pass to the closed-set
bound then send s to zero.

By the quaternion identities of JointWindings §2, the stabilizer
of the seven readings has at most four elements, or at most
two for commuting triples. Averaging (3) over all eight h,
including the identity, gives the asserted upper bounds on
\(p_0\). Since \(1-p_0\le3q\), this already gives the first
lower bound on q. To improve it we must use all four directions.

## 3. A single real trace for each of the four directions

Use now the uniform grid with bounded odd part. Fix an axis j of
the winding and two distinct other axes i and t. The oriented
j-winding in the hyperplane normal to t is smeared along i, and
that normal to i is smeared along t. Even if the two start from
the same base site these are different functions of different
link sets. We show that their real parts agree up to \(o(1)\)
in probability in the ordinary four-cube.

First fix the tolerance and divisor of ThermalClusters §4.
Let f be the extended real winding normal to t and centered at
zero in the other coordinates. It has price \(K\le C/\sqrt L\)
and width \(W\le 32s_J+1\) along i, with \(s_J\) the terminal
stride. Increase the top divisor if needed so that
\[
         W<a=\lfloor\eta n/16\rfloor,\qquad n=L/2
\]
for large sides. Use the f reading translated to time \(-a\)
in the time-n torus closed by the shift by n along i. Reflect
by \(S:(x_i,t)\mapsto(-t,-x_i)\), which fixes the two diagonal
cuts pointwise on this quotient. The original and its time
translate to \(+a\) lie on opposite sides. Its reflection lies
on the slice \(x_i=a\), with support times in \([-W,W]\).

By the conditional independence comparison of
[SpaceTails](SpaceTails.md) §§3–4 on this shifted law, f at
\(-a\) differs from its reflection by a term tending to zero
in probability. More explicitly, use the conditional mean F given
the true links, apply (4) there at temporal displacement \(2a\),
and condition on the two diagonals and auxiliary variables. The
resulting unnormalized tail at fixed threshold u is at most
\(C M\exp(-c b u^2/(a K^2))\). The proof uses the width restriction
only along i. Each Gaussian observation error has the ordinary
conditional tail with price K. This comparison takes place on a
band of at most \(2a\le\eta n/4\) steps. By
[HeatReference](HeatReference.md) (2), the difference tends to
zero in probability on the **ordinary** torus as well.

Undo the displacement of f by an ordinary temporal increment
of a steps, and the displacement of its reflection by an ordinary
increment along i of a steps. Both errors tend to zero by
ThermalClusters (3) and isotropy. At zero the reflected reading
agrees on the good set with the actual j-winding normal to i.
Indeed the uniform centered link prescription is covariant under
interchanging the transverse axes and reversing their directions,
and the winding orientation j was unchanged. The two extensions
need not agree off the good sets. Take the tolerance down to zero
as in ThermalClusters §4, including these finitely many comparisons
when choosing the thresholds. This proves the asserted agreement.

Thus in a joint subsequential limit there are four well-defined
real parts \(a_i\) independent of which transverse axis is used
as time. Every triple is the real-part triple of **commuting**
unit quaternions with the other four trace coordinates in that
slice. We do not need a common choice of the color axes of the
four triples.

## 4. The four-direction count

Call an entry central if \(|a_i|=1\) and traceless if \(a_i=0\).
For each i we have
\[
   E\left[a_i^2\,
           {\bf1}_{\{\text{all other entries central}\}}\right]
            \ge \tfrac14\Pr(\text{all other entries central}).              \tag{4}
\]
Indeed use the exactly split version of the ith winding through
the two mirrors normal to i, with the real trace taken cyclically
as in MirrorStrip (5). Use **all three** other windings built
in the hyperplane \(x_i=0\). Their unextended bounded formulas
are measurable at the boundary. For each fixed route the two
halves of the ith winding are conditionally independent reflected
copies with unit quaternion values, so its conditional squared
real part is at least \(1/4\) in expectation. This inequality
holds against any nonnegative continuous function of the other
three real traces. Average the routes and use the vanishing
mean-square errors of ThermalClusters §4, then the identification
from §3. Pass to the limit first on continuous functions and
approximate the central event from above. This proves (4).

For each ordered pair (time t, winding i) use (3) at the single
bit i. For a commuting triple a flip of only i can fix the
seven real coordinates only if i is traceless and the other
two spatial entries are central. Indeed the three imaginary
parts are collinear, so a nonzero imaginary part of another
entry would give a changing pair inner product. All twelve
single-twist ratios are the same by isotropy.

As in JointWindings §4 let K count noncentral entries and J count
traceless ones among the four. The number A of eligible ordered
pairs is \(3J\) if \(K=1\), J if \(K=2\), and zero otherwise.
Set
\[
  u={\bf1}_{K=0},\quad v={\bf1}_{K=J=1},\quad
                           w={\bf1}_{K=1,J=0}.
\]
Summing (4) gives \(E v\le12E u+3E w\). The pointwise inequality
\(13 A\le36+3(v-12u-3w)\) follows in these three cases directly
and otherwise from \(A\le2\). Consequently the limiting
single-twist ratio is at most \(E A/12\le3/13\). This proves
(2). The scalar count permits probability \(1/13\) of all
entries central and \(3/13\) of each specified single traceless
entry with all others central. It is not a proof of attainability
in the Wilson model.

Run **check_rotate_band.py**, **check_heat_reference.py**,
**check_finite_clusters.py** and **check_triple.py** with NumPy.
The first includes exact small spin sums and a diagonal-placement
check. The last enumerates the 81 four-entry patterns and the
moment witness. These scripts test ingredients of the proof.
No Monte Carlo estimate of thermal entry is involved.
