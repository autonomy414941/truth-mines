# A finite Wilson strip by adaptive Haar integration

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

Here \(Z_L^+\) is the homogeneous periodic four-dimensional SU(2)
Wilson integral with probability Haar links and exponent
\(z\sum_p\operatorname{Tr}(U_p)/2\). The sign change in \(Z_L^-\)
is on one flat stack of \(01\) plaquettes dual to the \(01\) cycle.
Use \(F_L=\log Z_L^+-\log Z_L^-\), with zero constant term, and
\(h_*=11/(12\pi)\). The normalization of the complex coupling is
the same throughout.

**Result using the prior ordinary Haar moment estimates in Section 1.**
On every cube with even \(L\ge24576\), both partition functions and
\((Z_L^++Z_L^-)/2\) have no zeros on each of the following **closed**
sets. On the same sets
\[
             |F_L(z)|\le 12(.0161)L^4 e^{-\delta L^2}
                         < e^{-24000}.                             \tag{1}
\]

| Set | \(\delta\) |
|---|---:|
| \(|\Re z|\le1.028,\quad |\Im z|\le h_*\) | .00027 |
| \(|\Re z|\le1.028,\quad |\Im z|\le .292\) | .00004 |
| \(|\Re z|\le .873,\quad |\Im z|\le 2h_*\) | .00004 |
| \(|\Re z|\le .820,\quad |\Im z|\le .644\) | .00065 |
| \(|z|\le .9876\) | .00007 |
| real \(|z|\le1.070\) | .0078 |

At **either parity** the first row holds with rate .00013 for
\(L\ge2^{20}\), the third with .8725 in place of .873 and rate
.00026 for \(L\ge2^{20}\), and the disk with rate .00005 for
\(L\ge2^{23}\).

The real row also implies an ordinary half-period estimate
\(D_{2L}<e^{-724}\) throughout \(0\le b\le1.070\). In particular,
with \(B_*=1.070,\ L_1=49152,\ c=11/(3\pi^2)\) and
\(r_*=L_1 B_*^{51/121}e^{-B_*/c}\), both tests have strict margin
on that example. This is **strong coupling**. The ability to choose
\(r_*\) after fixing such a pair does not place it in the regime of
a hypothetical weak-coupling transport theorem. The interval in (1)
does not reach the homogeneous crossover. Even at the critical
height the second logarithm matters, as explained in
[TwoLoopChannel.md](TwoLoopChannel.md).

Two steps give the improvement here. The zero-free comparison
works directly with ordinary moments by growing a spanning tree
of just the links discovered so far. This permits a stronger
coefficient multiplier. The character test uses the rectangle
corner. At the new multiplier the representation that limits the
first row has twice-spin **four**.

## 1. Inputs and the exact part being reused

For a positive integer label \(j\) write \(\chi_j\) for the
twice-spin \(j\) character and \(u_j(z)=I_{j+1}(z)/I_1(z)\).
Set \(b_0=1.070,\ y_0=1.04884\). For a face set \(A\) connected
by common links use the absolute **ordinary** moment
\[
 M(A)=\sum_{j_p\ge1,\ p\in A}
 \left|\int\prod_{p\in A}(j_p+1)u_{j_p}(b_0)\chi_{j_p}(U_p)\,dU\right|.
\]
All sums are on the full torus before deleting any faces.
The only large numerical estimates used are
\[
\begin{split}
 \sum_{A\ni p} y^{|A|}M(A)&\le .016340,\\
 \sum_{\substack{A\ {\rm using}\ e\\A\ {\rm avoiding}\ p_1,p_2}}
                    y^{|A|}M(A)&\le .020424.                       \tag{2}
\end{split}
\]
Here \(e\) is a link and \(p_1,p_2\) are any two different faces
incident to it. We use the following prior work from the shared
Yang–Mills research ledger.

* For even \(L\ge24576\) take \(y=y_0\). W by w-3e71,
  *Winding-line replicas and absolute Wilson through 1.070*,
  Section 4, gives the stronger .016339 and .020423 with the
  ordinary moment definitions of D and OP. D is *Diagonal
  reflection, two color prices and the absolute terminal ball
  through 1.060*, Sections 5–6. OP is *Open character sums with
  arbitrary pinned links*, Section 1. The shortest period here
  is \(L\) and the volume is \(L^4\le L^5\).
* For either parity take \(y=y_0 e^{-\ell_L}\),
  \(\ell_L=(6\log L+56)/L\). These are the conclusions of
  w-7d21, *Signed Replica XIX*, Section 3, using just free-box
  moments and pins from the preceding inputs. Briefly, average
  the lift to a free box over the four cuts. Each face has
  expected \(2/L\) crossings. Jensen permits payment
  \(3\log L+28\) per crossing in the exponent. The zero-crossing
  contribution lifts directly with its exclusions. A positive
  count has at least four crossings by the transverse graph
  argument of Section 5. Recording each costs \(12 L^3\) choices
  and at most two pinned links, each with price \(e^{10.7}\).
  Every component after splitting touches a pin by connectedness.
  The resulting geometric sum from four on is below \(10^{-6}\).

We rely on (2), including the prior paper arguments behind its
computations. None of the larger real intervals obtained from
signed estimates is assumed to give an absolute expansion.
The next two sections are a new implication from (2). Only a
face test and a link test with two exclusions are required.

## 2. Discovering a tree without looking at the other links

Let \(P(S)\) be the integral of \(\prod_{p\in S}(1+f_p)\), where
\[
 f_p=\sum_{j\ge1}(j+1)d_{p,j}\chi_j(U_p),\qquad
 |d_{p,j}|\le \mu(y/y_0)\,u_j(b_0),\qquad \mu=1.0079 .               \tag{3}
\]
The coefficients can be arbitrary complex numbers subject to (3).
The factorial decay allows termwise integration. Write \(m_f(B)\)
for the integral of the product of \(f_p\) over the occupied faces
in \(B\).

Fix \(p\in S\). In a term of \(P(S)-P(S\setminus\{p\})\) let
\(A\) be its occupied faces, including \(p\). Start a discovered
set \(B=\{p\}\), a forest \(T=\varnothing\) and a set of queried
links \(K=\varnothing\). Visit the unprocessed links of \(B\)
one by one in a fixed deterministic order, adding the links of
new faces to the list as they arise.

* If a link joins different components of \(T\), add it to \(T\)
  without reading which other faces are occupied. New vertices
  start as singletons.
* Otherwise put the link in \(K\), query its whole incident star,
  and add every occupied face on that star to \(B\).

At termination \(B\) is link-connected. On its \(v\) vertices
and \(e\) links, \(T\) is a spanning tree and \(|K|=e-v+1\).
Let \(N(K)\) be **all** faces using a link of \(K\). Every face
of \(B\) has a chord in \(K\) since it is a cycle, so
\(B=A\cap N(K)\). Repeating the algorithm with just \(B\)
occupied produces exactly the same queries, by induction on
the steps. Conversely every choice of occupied faces outside
\(N(K)\) gives the same run. This proves uniqueness and the
full freedom of the unexamined occupations at once.

The common links of \(B\) and the remaining occupied faces are in
\(T\). Integrate the private links of \(B\) first. The result as
a function of the retained forest links is invariant under all
site gauge transformations, hence constant since a forest can
be gauged to the identity. It equals \(m_f(B)\). This yields
\[
 P(S)=P(S\setminus\{p\})+
       \sum_B m_f(B)\,P(S\setminus N(K(B))) ,                       \tag{4}
\]
where \(B\subset S\) ranges over possible discovered sets.
The unqueried links need not be a fixed forest chosen in advance.
What matters for (4) is never testing an undeclared occupation on
one of them.

The forest restriction is essential. For one elementary 3-cube
the product on its six faces with coefficients \(2\chi_1\)
has integral 4. Orient the sphere coherently, use fundamental
orthogonality on its twelve links and count its eight vertex
loops, obtaining \(2^{6-12+8}\). Taking one face and its complement
as the two pieces would give zero on both sides of the four-link
interface, because each has a singly used link. The interface
is a cycle.

## 3. Paying for the whole deleted neighborhood

Let \(w=4(y u_1(b_0))^6>.00148\) for the values of \(y\) in the
result. Define \(W(A)=y^{|A|}M(A)\) except that the fundamental
term of each elementary 3-cube boundary is multiplied by \(a=.94\).
These prices remain homogeneous and invariant under all signed
coordinate permutations. Write \(C\) for their actual sum through
one face. We have
\[
 C\le c_0=.015985,\qquad
 \sum_{A\ {\rm using}\ e,\ A\ {\rm avoiding}\ p_1,p_2} W(A)
                 \le i_0=.020069.                                 \tag{5}
\]
Indeed a face belongs to four such boundaries. Of the twelve
boundaries using a given link, four or five avoid both excluded
faces, by choosing a pair among the remaining four transverse
directions with different axes. Subtract at least
\(4(1-a)w\) in each row of (2).

For \(B\) contributing in (4), put \(m=|B|\). At every used
link there must be at least two distinct faces, by integration of
one nontrivial representation. In particular \(e\le 2m\). Define
\[
 U=\sum_{\substack{A\ {\rm connected},\ p\notin A\\
                  A\cap N(K)\ne\varnothing}} W(A).
\]
The first estimate is
\[
              U\le(m-1)c_0+(2m-v+1)i_0.                            \tag{6}
\]
Count first those touching a face of \(B\) other than \(p\).
For every other term use a chord it meets. It must avoid at
least two specified faces of \(B\) using that chord. For \(B\)
itself an elementary cube, improve (6) to
\[
                     U\le 5c_0+5i_0-5aw .                          \tag{7}
\]
Indeed the first sum charged five copies of the discounted
fundamental cube, all of which contain the prohibited face \(p\).

For a second estimate set
\[
         g(0)=0,\quad g(1)=1/2,\qquad g(r)=1/4\quad(r\ge2).
\]
On any nonempty subset of \(K\) the sum of \(g\) on vertex degrees
is at least one. For at least four active vertices this is
immediate. On fewer vertices use the single edge or two-edge path,
since the link graph is simple and triangle-free. A single edge
and a square force the two prices in this choice of \(g\).

Apply this observation to the links common to \(K\) and a
moment \(A\). At a vertex of \(B\) consider the directions used
by \(A\) as nodes of a graph, with each incident face of \(A\)
a corner edge. This graph is simple and has minimum active
degree at least two. If there are four or more active nodes,
then there are at least four corners and the price at this
vertex is at most one eighth of their number. With three nodes
the graph is a triangle on three different axes. By the symmetry
of the **full** prices, we can average the triangle over its
32 positions before taking the bound. With \(k=0,\ldots,8\)
fixed directions of \(K\) the respective maxima of the sum of
\(4g\) over those 32 positions are
\[
                  0,\ 24,\ 48,\ 48,\ 48,\ 40,\ 36,\ 32,\ 32 .
\]
For example, if \(n_i\) of the two signs on axis \(i\) are
present, form
\(\sum_{|J|=3}\prod_{i\in J}(2-n_i+n_i X)\).
Count its linear coefficient twice and all higher coefficients
once. Maximizing over \(0\le n_i\le2,\ \sum n_i=k\) gives this
table. The average is at most \(3/8\), as required. Before
averaging, a prescribed triangle with just one touched edge
would cost \(1/2\).

At each site all corners cost \(24 C\) when counted without the
factor \(1/8\). Thus the total price touching \(N(K)\) is at
most \(3vC\). This count includes **every** term through \(p\).
Subtract \(C\) before replacing it by its upper bound, giving
\[
                         U\le(3v-1)c_0.                            \tag{8}
\]
One must use the cube symmetry before restricting the available
faces. We use (8) for cubes of equal periods.

Let \(t=i_0/c_0\), \(A_0=3(1+2t)/(3+t)\), \(B_0=3t/(3+t)\).
Take the convex combination of (6) and (8) with coefficients
\(3/(3+t)\) and \(t/(3+t)\) respectively. The vertex count
cancels, yielding
\[
              U\le c_0(A_0m+B_0-1),\qquad A_0<2.476 .              \tag{9}
\]
The constant term here retains the \(+1\) in the cycle rank.

## 4. Closing the deletion recursion

Take \(d=.99816,\ s=1.0063\). We use
\[
\begin{split}
 -\log(1-dc_0)&<s c_0,\qquad e^{s c_0(B_0-1)}<d,\\
 \mu e^{s A_0 c_0}&< y_0,\qquad
 e^{s(5c_0+5i_0-5a\cdot .00148-6A_0c_0)}<a d .                    \tag{10}
\end{split}
\]
All comparisons, including the threshold on \(w\), are checked
by rational series in [check_bessel.py](check_bessel.py).

By induction on \(|S|\), \(P(S)\ne0\) and
\[
 \left|\frac{P(S)}{P(S\setminus\{p\})}-1\right|
      \le d\sum_{A\subset S,\ A\ni p}W(A)\le d c_0 .                \tag{11}
\]
Only connected \(A\) occur in a \(W\) sum. Start at \(P(\varnothing)=1\).
On smaller sets (10) and the increasing ratio
\(-\log(1-x)/x\) bound the absolute log of a single deletion ratio
by \(s\) times the corresponding sum of \(W\). Thus
\[
  \left|\frac{P(S\setminus N(K))}{P(S\setminus\{p\})}\right|
                        \le e^{sU}.
\]
Indeed in the sequence of deletions from \(S\setminus\{p\}\),
each connected term pays only when the **first** of its faces
is removed. It is then absent. By (3) the term
\(|m_f(B)|\) is at most \((\mu/y_0)^m y^m M(B)\).
Apply (9)–(10) to get
\(|m_f(B)| e^{sU}\le d W(B)\), using (7) for the cube. In that
case the bound discounts the whole moment by \(a\), which also
covers discounting just its fundamental term. Summing (4) proves
(11) and nonvanishing.

If all \(f_p\) are multiplied by a common fugacity \(\xi\) with
(3) still satisfied, summing the holomorphic logs in (11) gives
\[
                 |\log P|\le6s c_0 L^4<6(.0161)L^4.                \tag{12}
\]
Use the branches through zero at \(\xi=0\). This is a bound on
the logarithm itself. No estimate for the sum of absolute
coefficients of a convergent log expansion is needed.

## 5. Exact character test and propagation

Factor \(2 I_1(z)/z\) from each plaquette. By SU(2) character
orthogonality the remaining coefficients are \(u_j(z)\), multiplied
by \((-1)^j\) at a sign change. For \(k\ge1\) set
\[
 H_k(z)=k!(2/z)^k I_k(z)=
       \sum_{l\ge0}\frac{k!}{l!(k+l)!}(z^2/4)^l,\qquad
 R_k=I_{k+1}/I_k .
\]
Use the removable values at zero. On \(|z|\le b_0\),
\(|H_k-1|\le \exp(b_0^2/8)-1<1\). In particular the scalar
single-face factors have no zeros. The Bessel recurrence gives
\[
 C_k=2(k+1)R_k/z=(1-a_k u C_{k+1})^{-1},\qquad
 u=-z^2,\quad a_k=\frac{1}{4(k+1)(k+2)}.
\]
As in the disk comparison of Signed Replica XIX, the coefficients
in \(u\) are nonnegative. They are bounded coefficientwise by the
Catalan series at \(a_k u\), by induction on the degree using
\(a_{k+1}\le a_k\). Hence for \(|z|\le b_0\)
\[
 |R'_k(z)|\le\frac{1}{2(k+1)}
       \sum_{l\ge0}(2l+1){2l\choose l}(a_k b_0^2)^l
 \le\frac{1}{4(1-b_0^2/6)^{3/2}}<.35.                              \tag{13}
\]
The series are legitimate by the displayed nonvanishing estimate.

For \(z=x+iy\) in the first quadrant, \(|\Re R_k(z)|\le .35x\)
and \(|\Im R_k(z)|\le .35y\), by integration from the imaginary
and real axes respectively. Since \(H_k'/H_k=R_k\),
\[
 \partial_x\log |u_j(z)|\ge x(j/|z|^2-.70),\qquad
 \partial_y\log |u_j(z)|\ge y(j/|z|^2-.70).
\]
Both are positive away from the corresponding axis and zero
itself. Thus within the \(b_0\) disk every label is maximized on
a rectangle at its corner, by reflection in the two axes. On a
disk use the imaginary point by the nonnegative ratio series
and \(u_j=\prod_{k=1}^j R_k\).

Here are upper bounds for
\(\max_{j\ge1}|u_j(z)|/u_j(b_0)\) at the relevant points.

| \(x\) | \(y\) | Upper | Maximizing \(j\) |
|---:|---:|---:|---:|
| 1.028 | \(h_*\) | 1.007618 | 4 |
| 1.028 | .292 | 1.007849 | 4 |
| .873 | \(2h_*\) | 1.007850 | 1 |
| .820 | .644 | 1.007217 | 1 |
| 0 | .9876 | 1.007828 | 1 |
| .8725 | \(2h_*\) | 1.007488 | 1 |

The script uses Machin's identity with alternating series, enclosing
\(h_*\) between .29178406233514144890 and .29178406233514144891.
It evaluates labels 1 through 23 by enclosing the squared moduli
of the normalized series, taking terms through \(l=11\) and
bounding the error by twice the first omitted absolute term.
For \(j\ge24\) use
\[
 \frac{|u_j(z)|}{u_j(b_0)}
  \le \left(\frac{|z|}{b_0}\right)^{24}
                        \frac{H_1(b_0)}{|H_1(z)|}
\]
by positivity of the normalized numerator series. The table uses
the upper height for the bounds. At the irrational heights the
maximizing labels can also be checked by comparing their lower
values at the lower height with the others at the upper height.

With multiplier one the critical-height real endpoint of this
coefficient test lies in
\((1.02217818073001,1.02217818073003)\). With multiplier
1.0079 it is in \((1.028081,1.028082)\). In particular at
\(1.0281+i h_*\) the fundamental comparison passes but label 4
fails. Neither bracket localizes a Fisher zero.

For the rates in (1) the table entries times \(e^{\delta}\)
are below \(\mu y/y_0\). At either parity use
\(\ell_L<.000133\) for \(L\ge2^{20}\) and \(<.000019\) for
\(L\ge2^{23}\). For the even real row use monotonicity and
\(e^{.0078}<\mu\). Consequently (12) applies to both normalized
integrals on \(|\xi|\le e^\delta\).

In their difference only terms of degree at least \(L^2\) in
\(\xi\) survive. Fixed labels with nonzero moment have their odd
faces forming a mod-two cycle, by changing individual link signs.
The sign difference needs odd intersection with the stack.
Projecting to the \(01\) torus gives a closed two-chain with
odd coefficient on one face, hence on every face, so at least
\(L^2\) distinct occupied faces are required. The logarithm
difference has the same vanishing through order \(L^2-1\). Apply
Schwarz to the difference on the fugacity disk and take \(\xi=1\).
The single-face factors cancel. This gives (1), including its
uniform numerical bound by monotonicity in \(L\). Also
\(|1-e^{-F_L}|\le e^{|F_L|}-1<1\), giving nonvanishing of the
even projection and the same small-error control of
\(2q_L=1-e^{-F_L}\). The branches vary holomorphically with the
coupling, by (11) and the single-face nonvanishing.

## 6. Ordinary pressure and the disk count

Take common homogeneous data on even cubes of sides \(L,2L\).
The normalized logarithms per site have identical fugacity
coefficients at every degree below \(4L\). Here one only needs
formal expansion near zero. Mixed log terms on face supports
disconnected by shared links vanish by independence. Every used
link in a nonzero product of ordinary moments has two or more
distinct incident faces in the union. Across a fixed coordinate
cut the crossing faces are edges on the transverse three-torus,
with crossing links as vertices. Every nonisolated vertex has
degree at least two. If present, a crossing therefore costs at
least four faces, by girth. Fewer than \(4L\) occurrences leave
an empty cut on every axis. Rooting at a face occurrence, lift
the connected configuration to the full lattice along the used
links. In any axis it spans at most \(L-1\) steps, since each
intervening layer costs four. The lift is unique up to translation
and projects to either torus with all incidences unchanged.
The combinatorial log weights, including repetitions and the
choice of a root divided by total occurrences, are unchanged.
This proves coefficient equality per site.

Let \(\mathcal P_L=L^{-4}\log Z_L^+\) on the real axis.
Using (12) on both cubes and cancelling their common scalar per
site gives
\[
        |\mathcal P_L-\mathcal P_{2L}|
                     \le12s c_0 e^{-4\delta L}.                    \tag{14}
\]
This is the ordinary comparison of Signed Replica XIX with the
new rate. Pressure decreases in each length separately since
the corresponding transfer is positive semidefinite and
\((\sum_j\lambda_j^k)^{1/k}\) decreases in \(k\). Thus for
\(0\le b\le1.070\)
\[
 \begin{split}
 0\le D_{2L}
   &=\log Z(L,(2L)^3)-\tfrac12\log Z_{2L}^+\\
   &\le8L^4(\mathcal P_L-\mathcal P_{2L})
    \le96s c_0 L^4 e^{-.0312L}< e^{-724}.
 \end{split}
\]
In particular the ordinary estimate has a separate argument,
without identifying it with (1).

Finally in [FisherSectors.md](FisherSectors.md) Section 2 the
lower cutoff for any mapped pole in the radius-eight disk can
now be replaced by \(.9876/8\). Hence the number of distinct
points in that open disk at which the multiplicities of \(Z_L^+\)
and \(Z_L^-\) differ, divided by \(L^2\), has lower limit at
least \(\log 2/\log(8/.9876)>.331\) along even sides. This
improvement uses (2). The elementary version in that note is
independent of this input.

## 7. How to check the new steps

Run `python3 -E -B -O -W error check_forest.py` and
`python3 -E -B -O -W error check_bessel.py`. The first program
checks 333,888 root support classifications on small 4D torus
patches, including a pair of cubes sharing a link, and 60
complex-weight identities with exact integer components for a
binary gauge model. It also checks the SU(2) cube contraction,
the failed cyclic cut, the vertex averages and both saturated
graph prices. The second program certifies (10), the rates and
the Bessel comparisons in rational arithmetic. Both programs
are independent of external numerical libraries. They do not
by themselves prove the inherited moment bounds (2).


[AdaptiveDeletion.lean](AdaptiveDeletion.lean) verifies the abstract
complex deletion induction in three lemmas. To match its test
function (called \(a\) there), use
\(a(S)=\exp(-s\sum_{A\subset S}W(A))\) with the connected supports
above. If \(T=S\setminus\{p\}\), put
\(r=\sum_{A\subset S,\ p\in A}W(A)\). For each block
\(a(S\setminus N(K))/a(T)\le e^{sU}\).
The estimates in Section 4 give
\[
  \sum_B |m_f(B)|a(S\setminus N(K))
    \le d r\,a(T)\le(1-e^{-sr})a(T)=a(T)-a(S),
\]
exactly the scalar hypothesis of the formal theorem.
The file proves monotonicity of \(|P(S)|/a(S)\) and nonvanishing
from this hypothesis and (4). The Haar factorization, derivation
of the scalar hypothesis, logarithm estimate and complex passage
are paper arguments.
