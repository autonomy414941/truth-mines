# Quarter resonance: final physical-fibre proof candidate

**Claim.** There is \(\epsilon_0>0\) such that the following rational
positive six-body masses have finitely many physical planar central
configurations up to orientation-preserving similarity:
\[
 m=(1,1,1/4,m_4,m_5,m_6),\qquad p=7\ \text{or}\ 31,
\]
where \(\operatorname{ord}_p(m_4,m_5,m_6)=(1,12,144)\), and, for
some \(0<\epsilon<\epsilon_0\),
\[
 m_4/\epsilon\in[1,1.1],\quad
 m_5/\epsilon\in[2,2.1],\quad
 m_6/\epsilon\in[3,3.1].
\]
No reflection symmetry is required in this claim. The stated small
mass threshold is existential, not evaluated. For a concrete
infinite sequence in the specified arithmetic boxes, let
\((k_4,k_5,k_6)=(1,2,3)\) and \((d_4,d_5,d_6)=(1,12,144)\),
and take
\[
 \epsilon=1/n,\qquad
 m_j=\frac{k_j\,11p^{d_j}}{n(11p^{d_j}-1)}
 \quad(j=4,5,6),\qquad p\nmid n.
\]
Its members for all sufficiently large \(n\) satisfy the claim.
The proof
assembles the independently documented smaller exclusions and the
double-attachment calculation given below. **Research draft;
not formalized in Lean and does not settle arbitrary positive masses.**

## Exact relation to the nearest generic theorems

The whole displayed slice is outside the sufficient condition
\(F\ne0\) of [Tomar, §7.3, Proposition 7.11 and §8](https://hexagonmath.org/pdf/2611.00377v1#page=27).
For \(\mu=(1,1,1/4,d)\), take \(s=4,t=-4\),
\(\xi=(1,-1,0,0)\), \(P_{12}=1\), \(P_{13}=P_{23}=-2\),
\(P_{14}=P_{24}=P_{34}=0\), and drift zero. All eleven
equations of that paper's projective \(Z(\mu)\) vanish
identically in \(d\). This is a projective boundary point,
not an open \(C_4\) solution. It nonetheless makes Tomar's
\(h_C\) vanish and, by the permutation product, \(F=0\) on
our mass vectors. The substitution and the separate No. 7
mass relation of Chang--Chen / Chen--Tong Part I are
documented and checked exactly in literature-crosscheck.md
and verify-quarter-prior-art.py. Existing hyperplane-generic
or two-fixed-mass results do not imply all individual fibres
on this smaller fixed-triple slice.

## Reductions and earlier exclusions used here

Normalize \(\lambda=1\) and centre zero. Use the rotation slice of
corrected-proof.tex. The complexification
at rational masses is defined over \(\overline{\mathbb Q}\); if
there are infinitely many physical points, one irreducible component
has positive dimension and contains physical points. On this component
\(U=I\) is constant since \(\mathrm dU=-\tfrac12\mathrm dI\) by the
force equations. Choose an algebraic curve on this component over
\(\overline{\mathbb Q}\). Fixing all distances gives only finitely
many normalized points, so some distance on this curve is nonconstant.
It need not itself contain a physical point: the constant belongs to
the parent component, which does. On actual physical configurations
Jensen gives
\(U\ge A/M^{1/3}\), tending in these light boxes to
\(1.5/(2.25)^{1/3}>1.1\).

The same physical potential values are uniformly bounded above for
these varying masses: if real positions normalized by \(\lambda=1\)
had largest norm \(R\to\infty\), take a nonzero limiting cluster of
the positions divided by \(R\). Adding the force equations weighted
by masses over the cluster cancels internal forces; the external
force is \(O(M_C/R^2)\), but the position sum divided by \(M_C R\)
tends to a nonzero vector. Positivity of masses makes this division
valid even for light-only clusters. Thus \(R\), and hence \(I\), is
bounded. Neither Jensen nor that boundedness argument is imposed
on arbitrary complex configurations.

Use the repaired depth-tree certificate in corrected-proof.tex at
every curve place, extending the p-adic mass valuation of the
constant field. In the quarter triple the fixed-triangle arithmetic
can survive, but all mixed cells and auxiliary-only cells are
excluded: the fixed mass ratios are squares in both prime fields
and \(-1\) is not, as required by the two-leaf test. Thus whenever
any distance has a zero or any \(z_iw_i\) a pole, all three fixed
distances have zeros of equal primary order. A nonconstant distance
has a zero, so \(r_{12}\) is nonconstant. Choose a pole of \(r_{12}\).
At this place no distance has a zero and no \(z_iw_i\) a pole.
See resonant-quarter-obstruction.md.

After a complex rotation balancing the two coordinate minima,
let \(Z,W\) be their attaining sets at primary order \(-g<0\).
Each has size at least two by weighted centring, they are disjoint
because \(z_iw_i\) is regular, and their cross distances have poles.
A label outside the two sets can attach by finite distances to \(Z\)
only if its w-order is at least \(g\), in which case it attaches to
every label of \(Z\); similarly for \(W\). No side can have two
attached middle labels (their mutual distance would vanish).
The two mass-one labels cannot lie in one finite-distance block.

The following cover all cases except a double attachment at a
\(3+2+1\) pole:

1. **\(3+3\)**: each side gives an honest signed normalized
   three-body limit. The complex energy estimates in
   resonant-quarter-obstruction.md and quarter-four-side-bounded.md
   give strictly less than the physical lower bound.
2. **\(2+2+2\)**: the exact middle bond classifications in
   quarter-middle-balances.md, together with the two-extreme+tail
   energy formula below, give at most \(2(1/4)^{2/3}<1.1\)
   in limiting modulus. Two distinct attached middle bodies
   cannot have a finite mutual bond; the other cases there
   include both types of finite middle bond.
3. **\(2+4\)**: both sides are honest signed normalized blocks.
   The signed four-body estimates in quarter-four-side-bounded.md,
   quarter-four-side-unbounded.md and quarter-four-side-completion.md
   cover collinear and noncollinear light limits with one or two
   fixed heavies. Recap: one fixed heavy gives zero limit; two
   give binary limit, or the explicitly bounded nonbinary
   corner value \(<11/10\). The latter can occur only with
   \(a,b=1,1/4\) and the complementary binary energy tends to zero.
   If the two fixed heavies lie on the binary side its energy
   tends to at most \((1/4)/(5/4)^{1/3}<1.1\).
4. **\(3+2+1\), no attachment on the three-side**: the
   three-side is an honest signed 3-body limit; the other
   has two extremes and at most one tail, giving the same energy
   gap. **Single attachment on the three-side**: set the middle
   primary z-order \(a_K<g\). Its incoming w-force from the two
   opposite extremes has order \((g-3a_K)/2\) and nonzero
   leading coefficient. Indeed cancellation would equate
   \(m_j^2/Y_j=m_k^2/Y_k\), inconsistent with
   \(m_jY_j+m_kY_k=0\) for positive masses. If \(a_K>-g/3\) this
   force is uniquely earliest. If \(a_K<-g/3\) the force is
   later than the tail's normal leading w-equation, so the
   four-side is honest and case 3's estimates apply. At
   \(a_K=-g/3\), sum the torques over the three-side plus the
   tail, weighting by masses. Internal torques cancel and the
   total is zero. The outgoing torques from the three extreme
   labels have order at least \(g\); the middle contributes
   \(z_K F_w\) in order \(2g/3\) with nonzero coefficient, while
   its opposite product \(w_KF_z\) has order at least \(8g/3\).
   This is impossible. No tail's missing w-equation is silently
   filled.

For these energy comparisons, the two-extreme side with a tail
has the exact partial block energy formula: if its masses are
\(a,b,c\) (tail \(c\)), then with signed distances
\(D,\theta D,QD\), \(\theta^3=1\),
\[
 Q^2=(a+b)(a+b\theta^2)/(ab),\quad
 D^3=c+(a+b)/Q^3,\quad
 U_\mathrm{side}=(a+b\theta^2)D^2.
\]
See quarter-middle-balances.md for the force derivation (no tail
equation in the other coordinate is assumed). In particular
\[
 |U_\mathrm{side}|\le (a+b)c^{2/3}+ab/(a+b)^{1/3}.
\]
The limits quoted in cases 1--4 follow from this estimate
and the binary or honest-three formulas. In using the honest
four-body tests, their \(U=I\) stays bounded because the full
physical \(U\) is uniformly bounded as above and the opposite
binary or two+tail energy is bounded.

## The double attachment: a torque identity and the light x orders

Only a \(3+2+1\) pole with its middle label \(K\) attached to both
sides is left. The three extreme labels are \(Z\), the two opposite
extremes \(W\). The two fixed unit masses are separated between
\(Z,W\): \(K\) cannot be either unit mass because its distances to
all extremes are finite and the fixed unit-unit distance poles.
The other fixed mass \(1/4\) is on one side or is \(K\).

At the pole the torque of \(Z\cup\{K\}\) is zero. The \(K\)-to-\(W\)
contributions to both force components have order at least \(g\):
this is immediate for z, and follows for w by subtracting the
\(Z\) contributions (of order at least \(g\)) from the exact
\(w_K\)-equation. Both coordinates of \(K\) have order at least
\(g\), so its external torque is of order at least \(2g\).
Let \(X_i,Y_j\) denote the nonzero primary leading coefficients
of \(z_i\) for \(i\in Z\) and \(w_j\) for \(j\in W\),
both at order \(-g\). The leading cross-square is
\(r_{ij}^2\sim -X_iY_j s^{-2g}\). The leading torque numerator
\(w_i z_j-z_i w_j\) has exactly the same leading value.
Thus at order \(g\) the reciprocal signed cross terms must sum
to zero. If \(j=1,2\) label the \(W\) pair locally with masses
\(M_1,M_2\), their weighted w-centre is zero,
\(Y_2=-(M_1/M_2)Y_1\). Factoring one root per coordinate gives
\[
 \sum_{i\in Z}\frac{m_i}{\sqrt{X_i}}
       (\sigma_i+\mathrm i (M_2/M_1)^{3/2}\tau_i)=0,
 \qquad \sigma_i,\tau_i\in\{1,-1\}.                 \tag{T}
\]
The available choices include all possible signed roots.
The complex square-root factor per \(X_i\) can be chosen
arbitrarily, with signs absorbed in \(\sigma_i,\tau_i\).

In the 4-label partial block, scale the z-leading coordinate
of its unit extreme to \(x_H=1\) by complex rotation; all
signed distances and energy are unchanged. Its other
coordinates at that leading depth are \(x_i=X_i/X_H\) and
\(x_K=0\). Use Puiseux order in the real light parameter
\(\epsilon\), **distinct from** the place-order \(g\)
and the constant-field p-adic order. To justify the use of
orders, if counterexamples persist for arbitrarily small
\(\epsilon\), the finite algebraic conditions on these
blocks, including (T) with its signed auxiliary roots and
the original energy lower/upper bounds, transfer to a
real closed Puiseux extension. Equivalently apply semialgebraic
curve selection. The p-adic conditions were used before
extracting the blocks and are not required in this auxiliary
real transfer. Normalize the order of \(\epsilon\) to one.

Each parenthesis in (T) is a unit in this valuation (it has
nonzero residue; \(M_2/M_1\) is a positive finite ratio or
tends to zero on numbering the heavier first). Together with
\(\sum_{Z}m_i x_i=0\) it gives the following exact alternatives.

* If only one extreme has fixed mass 1, at least one light
  coordinate must have order \(\le-1\) by centring. If both
  were that large, their torque terms would vanish and the
  heavy term would be alone. Hence the other light is small
  enough to balance the heavy torque. Its order must be exactly
  \(2\): order greater would dominate uniquely, smaller could
  not balance. The large one's order is exactly \(-1\) by
  centring. Label these lights \(B,C\), in that order.
* If two extremes have fixed masses 1 and \(1/4\), label
  them \(H,Q\); the third extreme is light \(L\), and the
  tail itself is light. The other side has one fixed unit
  and one light, so the imaginary parts in the parentheses
  tend to zero. The coordinate \(x_Q\) has order zero:
  if it were large, centring would make the light even
  larger and the H torque uniquely dominant; if it were
  small, centring would make the light large and the Q
  torque uniquely dominant. The light torque term cannot
  dominate, so \(\nu(x_L)\le 2\). If \(\nu(x_L)<2\), the
  heavy terms in (T) must cancel with just real signs
  at leading order, yielding \(x_Q\to(1/4)^2=1/16\);
  centring then gives \(\nu(x_L)=-1\). If \(\nu(x_L)=2\),
  centring gives \(x_Q\to -4\).

## Exact final four-label calculation

Write \(y_K=0\) by translation in w (differences and energy are
unchanged). The extreme w-equations are used only in **differences**,
so this translation adds no equation and assumes no tail
w-force. All extreme z-equations and the tail z-equation hold
at the leading place depth. For a pair of x- and y-order
\((s,t)\) and other mass order \(d\), its force valuations
in those two columns are \(d-s/2-3t/2\) and \(d-3s/2-t/2\).
Signed coefficients are nonzero. The following statements use
only valuations of those equations and, when a single pair
balances a left-hand term, the exact leading cube relation.

### One fixed extreme, tail fixed or light

Write \(h,b,c'\) for the y-orders of \(H,B,C\), and \(u,v,w\)
for the orders of their differences \(HB,HC,BC\).
Use \(k=0\) if the tail mass is fixed \(1/4\) and \(k=1\)
if light. In the following table the maximum in each row
must be attained at least twice. It lists the z-force equations
after multiplication of every valuation by \(-2/3\);
the first entry in each extreme row is its left-hand term:
\[
\begin{array}{c|l}
K & h,\ b-1,\ c'\\
H & 0,\ h-2k/3,\ u-1,\ v-2/3\\
B \text{ (shifted)} & 0,\ u-1,\ b-1-2k/3,\ w-5/3\\
C & -4/3,\ v,\ w-1,\ c'+2/3-2k/3 .
\end{array}
\]
The exact inertia identity is
\(I=x_H m_H(y_H-y_B)+x_C m_C(y_C-y_B)\), so the two orders
are \(u\) and \(3+w\). If \(w\le-3\), bounded nonzero energy
requires \(u>w\), hence \(v=w\) by ultrametricity. If
\(c'\le-3\) then C has unique maximum \(-4/3\), impossible.
Otherwise \(b=h=w\le-3\) and K has unique maximum \(c'\).
Thus \(w>-3\), and bounded nonzero energy forces \(u=0\).
If \(h=b<0\), H forces \(v=2/3\), hence \(c'=h\) and \(w=0\).
Then B has a unique maximum 0. Consequently \(h,b\ge0\).

If \(k=0\) and \(b<1\), B forces \(w=5/3\), so \(c'=b,\ v=0\),
H forces \(h=0\) and K forces \(b=c'=0\).
Then \(r_{KC}\) has order 1, \(r_{BC}\) has order \(1/3\),
\(r_{HC},r_{HK}\) have order zero and \(r_{BK},r_{BH}\)
have order \(-1/2\). In the \(C-B\) w-equation the CK term has
unique least order \(-3\), contradicting the equation.
If \(b>1\), B forces \(w=b+2/3\), hence \(c'=b\), and K
has unique maximum \(b\). If \(b=1\), K permits \(c'\le0\)
and \(h=0\). When \(c'=0\), C forces \(v=2/3\); the CK
term again has unique least order \(-3\) in the \(C-H\)
w-equation (the HC term from the heavy in C's equation has
order \(-1/3\)). When \(c'<0\), C forces \(c'=-2\).
All energy terms but HK then vanish (KC is finite and
C is light). In H's z-equation only the position and
HK force lead, so \(r_{HK}^3\to m_K=1/4\).
The energy modulus is \((1/4)^{2/3}\).

If \(k=1\) and \(b<5/3\), B forces \(w=5/3\), hence \(c'=b, v=0\);
H forces \(h=2/3\) and \(u=0\) then forces \(b=0\).
K has a unique maximum \(h\), impossible.
If \(b>5/3\), B forces \(w=b\), hence \(c'\ge b\);
K again has unique maximum \(c'\).
If \(b=5/3\), \(h=0\), K forces \(c'=2/3\).
Then \(v=0\), and H has unique maximum 0.
Thus nonzero limiting energy from this partial side is
impossible with a light tail.

### Two fixed extremes, light tail

Let \(u,v,w\) be the y-difference orders of \(HQ,HL,QL\);
write \(h,j,l\) for their individual y-orders. Start with
the small light, \(x_L\) of order 2.
The K,H,Q,L row maxima are respectively
\[
 (h,j,l),\quad (0,u,v-2/3,h-2/3),\quad
 (0,u,w-2/3,j-2/3),\quad(-4/3,v,w,l).
\]
The inertia orders are \(u,3+w\), by writing it relative
to \(y_Q\). As above \(w\le-3\) is impossible: \(v=w\)
then the L maximum is unique if \(l\le-3\), while the
K maximum is unique if \(l>-3\). Thus \(u=0\).
If \(v,w\le0\), the extreme rows force \(h,j\le2/3\);
a positive one, say \(h\), would require \(j=0,\ l=h\)
by K, contradicting \(v\le0\). Thus both are nonpositive
and the heavy pair forces balance as a binary.
If \(v>0\) then \(w=0\); the L row forces \(h=l=v>0\),
so \(j=0\), and the Q row gives the binary cube
\(r_{HQ}^3=5/4\). The case \(w>0\) is symmetric.
The energy limit is the binary value, with modulus
\((1/4)/(5/4)^{1/3}\).

For the large light, \(x_L\) of order \(-1\), the z row maxima are
\[
 (h,j,l-1),\quad(0,u,v-1,h-2/3),\quad
 (0,u,w-1,j-2/3),\quad(0,v-1,w-1,l-5/3).
\]
Now \(I=A(y_H-y_L)+B(y_Q-y_L)\) with positive leading
\(A=1,B=1/64\). If \(v=w<0\), boundedness would require \(u=v=w\),
since otherwise the two y-differences lead equally and
the coefficients have positive sum. Then H,Q require
\(h=j=2/3\), contradicting \(u<0\). Other negative
values are unique in the inertia. Thus \(v,w\ge0\) and
at least one is zero. If both are zero, L requires
\(l=5/3\), so \(h=j=0\) and K's maximum is unique.
If \(v>0,w=0\), then \(u=0\). The L and K rows jointly
give the following:

- \(v<1\) forces \(l=5/3,\ h=v,\ j=0\), then \(v=2/3\)
  by K;
- \(v=1\) allows \(l\le5/3\), but \(l>0\) gives a
  uniquely dominant \(h=\min(l,1)\) (or \(h\ge1\) at
  the tie \(l=1\)) in K. If \(l=0\), K also requires
  \(j=0\); if \(l<0\), \(j=h=l\).
- \(v>1\) forces \(l=v+2/3,\ h=v,\ j=0\), impossible in K.
In all retained cells the Q force has only the heavy-H
term balancing \(x_Q\). Hence \(r_{HQ}^3=-15\); the
limiting inertia is \(-r_{HQ}^2/60\), of modulus
\(\tfrac14 15^{-1/3}\). If \(w>0,v=0\), swap the **y**
case analysis; the surviving H equation instead gives
\(r_{HQ}^3=15/64\) and inertia of modulus
\(15^{-1/3}\). No label interchange of the unequal
x values is assumed in these two cube formulas.

## End of the candidate proof

For double attachment the above limits are all too small:
if the tail is fixed, the two sides together have modulus
at most \(2(1/4)^{2/3}\); if the tail is light, the other
side has at most its surviving fixed binary contribution.
The two-fixed partial-side case has the quarter mass on
that side, so the opposite side contributes zero in the
small-light limit. Each is strictly below the physical
lower bound. Thus no sequence of arbitrarily small light
boxes can have an infinite physical fibre, proving the
existence of a small threshold as stated, subject to
independent audit of the reductions used here.



## Separate consequence in real parameter space

Conditional only on the theorem above, physical finiteness holds
on an open dense semialgebraic subset of the open real region
\(\mathcal B\) obtained by taking the interiors of the three
ratio boxes, for \(0<\epsilon<\epsilon_0\). This consequence
does not impose rationality or a p-adic condition at those generic
real masses. In the fixed-triple family \((1,1,1/4,\cdot,\cdot,\cdot)\),
the normalized equations in real coordinates and positive signed
distances are polynomial equalities and inequalities. The set of
parameters whose physical fibre has positive semialgebraic
dimension is semialgebraic, by real quantifier elimination and the
fibre-dimension theorem for semialgebraic sets. Positive dimension
is equivalent to infinitude for these fibres. Every open parameter
box contains rationals of the prescribed fixed p-adic orders:
for order \(d\), use numbers \(p^d u/v\), with arbitrarily large
positive \(v\) prime to \(p\), and \(u\) in a fixed nonzero residue
class mod \(p\); the spacing is \(p^{d+1}/v\). Thus the bad set
has empty interior in \(\mathcal B\), and its closure there has
dimension less than three. The complement of that closure is the
claimed region. This is not an open-dense statement on the
entire fixed-triple space, and does not say that every real
mass triple in \(\mathcal B\) works.

## Exact reproducibility of the double-attachment check

The displayed hand calculation is supplemented by
double-attachment-vertex-check.cpp and emit-double-models.py.
The generator uses all 26 rooted (possibly nonbinary)
cluster hierarchies of four y labels. It emits the exact linear
term orders of the x forces, pair differences of the three
available y forces, and the necessary inertia and potential
order constraints for bounded nonzero energy, in four mass/x
regimes. The checker uses integer determinants of vertices cut
out by the term equalities, inequalities, and ordering
constraints (all coefficients rational with recorded integer
scaling). A rational strict chamber can be homogenized with
\(y=\lambda h\), bounded \(y,\lambda\), and a common slack
\(k>0\) with \(k\le\lambda\le1\). Hadamard's determinant bound
in dimension at most five gives \(\lambda,k\ge1/D\) at a
positive-slack vertex for \(D=10^8\); hence it suffices to test
\(|h_i|\le D\) and shifted inequalities of slack \(1/D\).
The compact sliced chamber has a vertex. All comparisons
used to identify a covered hand case are included in the
arrangement. The four exact output rows (model, vertices
searched, compatible vertices, uncovered vertices) are:

| Model | Vertices searched | Compatible | Uncovered |
|---|---:|---:|---:|
| One fixed extreme, fixed tail | 10,100,576 | 41 | 0 |
| One fixed extreme, light tail | 9,664,656 | 0 | 0 |
| Two fixed extremes, large light | 7,119,785 | 0 | 0 |
| Two fixed extremes, small light | 4,763,961 | 98 | 0 |

The stronger checked constraints in the third row in fact
leave no chamber there; the hand cubic energy estimates
retain some extra cases and suffice independently.
The tally counts tested vertices with repetitions, not
different signed complex configurations.
