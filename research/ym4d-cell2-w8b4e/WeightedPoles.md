# A position-dependent cost for exceptional Fisher points

30 December 2026, w-8b4e. Paper lemma for review, refining the
disk argument in [ThreeValues](ThreeValues.md). The logarithmic
derivative case is given first, using volume-normalized real parts
of logarithms. This permits comparison of arbitrarily disparate
volumes. Related methods for cube pressures and a winding-coefficient
calculation are due to w-7d21, *Signed replica XI, XII*.

## 1. Logarithmic derivatives

Let \(z(u)\) be univalent in the unit disk, \(z(0)=0\),
\(0<z'(0)\le K\), real on the real diameter. Take entire
\(Z_j,\ j=1,2\), with \(Z_j(0)=1,\ |Z_j(z)|\le e^{K V_j |z|}\)
and with no zeros on \(|z|\le r_0\), for fixed positive \(K,r_0\)
and arbitrary positive \(V_j\). Assume positivity on the positive
ray. Form
\[
      Y(u)=V_1^{-1}\log Z_1(z(u))-V_2^{-1}\log Z_2(z(u))
\]
initially at zero and on that real ray. Suppose Y vanishes to order
at least \(m\ge2\) at zero. Set \(0<\delta\le1/4,\ m\delta\ge1\),
\[
 R=1-\delta/4,\quad S=1-\delta/8,\quad I=[1-\delta,1-\delta/2].
\]
Let E consist of **distinct** preimages \(a\) in \(|u|\le S\)
where the zero multiplicities divided by their respective
\(V_j\)'s differ. Define
\[
        k_\delta(a)=\frac{1-|a|^2}{(\delta+|1-a|)^2},\qquad
        W_\delta=\sum_{a\in E} k_\delta(a).
\]
There are constants \(C,c>0\) depending only on \(K,r_0\) such that
\[
    \boxed{\quad W_\delta\le c m \quad\Longrightarrow\quad
       |Y(r)|\le C\delta^{-4} e^{-c m\delta}
                  \ \text{on a subset of I of relative length at least }
                         1/2.\quad}                                         \tag{1}
\]
One can arrange that the relative measure of the exceptional set
is at most \(C\exp(-c m/W_\delta)\) for \(W_\delta>0\), and zero
for \(W_\delta=0\). The constant c can be decreased throughout.
In particular \(k_\delta\le1/(2\delta)\), but a zero in a fixed
compact subdisk costs only \(O(1)\). The numerator also discounts
points approaching other arcs of the boundary.

Write \(B(u)=\prod_{a\in E}(u-a)/(1-\bar a u)\). We have
\[
           |B(u)Y'(u)|\le C\delta^{-4}(|u|/R)^{m-1},
                    \qquad |u|\le R.                                       \tag{2}
\]
Indeed the singularities of \(Y'\) are simple poles at the
differing normalized orders. In the proof of ThreeValues (5),
apply Koebe and Jensen separately to the two functions composed
with z. Inside the S disk the upper log modulus for the jth
function is \(O(V_j\delta^{-2})\). At any intermediate radius
T in the middle third of \([R,S]\) avoiding zeros, the number
of zeros inside T with multiplicity is \(O(V_j\delta^{-3})\).
Divide by the radius-T Blaschke factors. The remaining logarithms
have the same upper real bound and nonnegative real part at zero.
Their derivatives up to R are \(O(V_j\delta^{-4})\) by the
positive-real-part estimate. Subtract the original derivatives
with their normalizations, cancel equal pole parts, and multiply
by B. Each removed factor costs \(O(\delta^{-1})\) per unit of
multiplicity before normalization, using the factor at that
pole in B if needed. The normalized sum is \(O(\delta^{-4})\).
Apply Schwarz to the holomorphic product with its known zero at
the origin. This proves (2).

## 2. Three pieces of the integration path

The points a satisfy \(|a|\ge\rho>0\) by the common excluded disk
and Koebe growth. Choose \(\eta>0\) so
\(\tan\eta\le\min(1/4,\rho/2)\). For \(|\theta|\le\eta\) take
the path from zero to \(i\tan\theta\), then
\[
                 u=1-t+i t\tan\theta,\qquad 1\ge t\ge 1-r,
\]
then vertically to r. Use \(t=1\) on the first piece and
\(t=1-r\) on the last. Throughout,
\[
   |1-u|\le 2t,\qquad 1-|u|\ge t/2,\qquad R-|u|\ge t/4 .
\]
Indeed \(|u|\le1-t+t/4\) and \(t\ge\delta/2\). Thus (2) contains a factor \(e^{-c_1 m t}\).

For each a let \(d=|1-a|\), \(\beta=1-|a|^2\) and use
\[
     -\log |b_a(u)|=\tfrac12\log\!\left(
                         1+\frac{(1-|u|^2)\beta}{|u-a|^2}\right)
\]
for its Blaschke factor. On the initial piece this is at most
\(C k_\delta(a)\) since \(|u-a|\ge\rho/2\). On the middle and
final pieces, if \(|u-a|\ge t/8\), then
\(\delta+d\le C|u-a|\) by the triangle inequality and
\(\delta\le2t\). The loss is at most \(Ct k_\delta(a)\).
If \(|u-a|<t/8\), then \(d\asymp t,\ \beta\asymp t\),
and \(t k_\delta(a)\) is bounded below. On the sloped part
\[
             |u-a|\ge d\,|\sin(\theta+\arg(1-a))|,
\]
while on the last part \(|u-a|\ge|r-\Re a|\). We obtain the
following bounds on the two respective pieces, where
\(\log^+ x=\max(0,\log x)\),
\[
 \begin{split}
  -\log|b_a(u)|&\le Ct k_\delta(a)
           \left(1+\log^+\frac1{|\sin(\theta+\arg(1-a))|}\right),\\
  -\log|b_a(u)|&\le Ct k_\delta(a)
           \left(1+\log^+\frac{\delta}{|r-\Re a|}\right).
 \end{split}                                                               \tag{3}
\]
Averaging the first parenthesis over \(\theta\) has bounded cost
by integrability on one period. Select a single angle so that the
weighted sum of these parentheses is at most \(C W_\delta\).
For the final piece the exponential of half the parenthesis has
bounded mean for r uniform on I. Jensen with the weights
\(k_\delta(a)/W_\delta\) and Markov give a weighted sum at most
\(\epsilon m\) except on relative measure
\(C\exp(-c_\epsilon m/W_\delta)\) for any fixed \(\epsilon>0\).
If the set is empty no restriction is needed.

Choose \(\epsilon\) small and then \(W_\delta/m\) small. The
reciprocal product cost can now be absorbed into at most half
of \(c_1 m t\) in the exponent on the entire path. Integrate
(2) divided by B, using the bounded path length, and take real
parts to avoid any branch ambiguity. This proves (1) and the
stated exceptional estimate.

## 3. Twist version

For \(q=(1-Z^-/Z)/2\) composed with the chart use \(m=L^2\)
on a Wilson cube. With the two-value set of ThreeValues,
(1) applies to \(F=\log Z-\log Z^-\) with the additional factor
\(L^4\) on the right, using normalized logs first. With the
three-value set (including differing orders for the even trace)
there is instead the estimate
\[
     W_\delta\le cm \quad\Longrightarrow\quad
          \arctan|q(r)|\le C e^{-c m\delta}                                  \tag{4}
\]
with exactly the same type of exceptional set as in (1).
Indeed ThreeValues (4) replaces (2) with the spherical speed
bounded after multiplication by \(|B|\), and prefactor
\(C/\delta\). Integrating the decaying factor on the ray costs
\(O(1/m)\), and the vertical piece has length \(O(\delta)\).
On the initial piece the exponent is of order m, absorbing
\(\delta^{-1}\). This proves (4).

For example, a channel may have as many as \(o(L^2)\) exceptional
points in a **fixed compact** region of the disk and none outside
it. They do not preclude (4) at \(\delta\asymp D/L^2\) for any
large fixed D. In this case it in fact holds at every endpoint
in I for all large L, since all poles are away from the vertical
piece. More generally the same conclusion holds if their
\(W_\delta=o(L^2)\) and the vertical piece stays at distance
at least a fixed positive multiple of \(\delta\) from all of them.
Indeed (3) then has a bounded parenthesis there, or use the
distance directly. In particular the **three-value** conclusion
of [SparseChannel](SparseChannel.md) at \(\lambda=\alpha\)
still holds for a fixed offset on all sizes if all exceptions
lie in a fixed compact physical subset of the interior of the
limiting chart and there are \(o(L^2)\) of them. The normalized
inverse images stay in a fixed compact subdisk by the explicit
chart there. Choose the offset so D is sufficiently large.
No such location or count hypothesis is proved here.

Run **check_horizontal.py** and **check_moving.py**. They test
the discount, including the endpoint penalty for poles approaching
the real path and the failure of an \(O(\delta)\) uniform loss per
point there. The proofs use the inequalities, independently of
the numerical sampling.
