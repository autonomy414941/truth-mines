# Two transverse translation estimates extend the Wilson exclusion window

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

For the homogeneous periodic 4D SU(2) Wilson model with weight
\(\exp(b\sum\operatorname{Re}U_p)\) and even side \(L\ge28\), set
\[
  q_L=(1-Z^-/Z)/2,\quad F_L=-\log(1-2q_L),\quad
  D_L=\log Z(L/2,L^3)-\tfrac12\log Z(L,L^3).
\]
Here \(Z^-\) is one flat temporal twist, \(\operatorname{Re}\)
is half the fundamental trace, and \(Z(t,L^3)\) has time \(t\)
and three spatial sides \(L\). Let \(\lambda_j\) be the eigenvalues
of the spatial-cube transfer in decreasing order with multiplicity,
divided by its largest eigenvalue.

**Theorem.** As \(b\to\infty\), for
\[
                L=o\!\left(\frac{b^2}{(\log b)^2}\right)
\]
we have
\[
 \boxed{\quad
 \liminf q_L\ge\tfrac18,\qquad \liminf F_L\ge \log(4/3),
 \qquad \lambda_8^L\longrightarrow1,\qquad
 \liminf D_L\ge\tfrac12\log8 .\quad}                               \tag{1}
\]
In particular \(F_L\le.040426\) or \(D_L\le .01981\) requires
\(L\ge c b^2/(\log b)^2\) at large \(b\), for an absolute
\(c>0\). The assertion follows by taking a contradicting sequence
with the ratio tending to zero. The constants here are asymptotic.

The improved **range** comes from using only one transverse
coordinate in a matched winding line. This frees two normal
directions in spacetime. Each one-step estimate holds also for
averages along the other normal. Fourier localization then costs
just one logarithm in the displacement, instead of paying for a
long sequence of unit steps. This does not replace the better
bounds on \(q_L\) in the shorter ranges of
[JointWindings.md](JointWindings.md), nor the all-volume
area bound of [BroadLine.md](BroadLine.md). The requested physical
matching length is still exponentially larger.

## 1. A two-direction inequality on a finite torus

Let \(f\) be a scalar field in a Hilbert space with commuting
unitary translations \(U,V\), periodic in both directions.
Use \(\|\cdot\|\) for its Hilbert norm. For
\(B_r(U)=r^{-1}\sum_{l=0}^{r-1}U^l\), suppose for all dyadic
\(1\le r\le R\), including \(R\),
\[
 \begin{split}
 \|(U^r-I)B_r(V)f\|^2&\le A,\\
 \|(V^r-I)B_r(U)f\|^2&\le A .
 \end{split}                                                       \tag{2}
\]
Then for \(1\le h\le R\),
\[
           \|(U^h-I)f\|^2\le 32\pi^2(1+\log_2 R) A.                \tag{3}
\]
The same bound holds with \(V\) in place of \(U\).

By the simultaneous finite Fourier decomposition, each squared
norm is the integral of the squared corresponding multiplier
against the same positive spectral measure. Let \(p,q\in[-\pi,\pi]\)
denote the angles, \(D_r(p)=r^{-1}\sum_{l<r} e^{ilp}\).
At \(\max(|p|,|q|)\ge1/2\), the sum of the two squared
multipliers in (2) for \(r=1\) is at least \(1/(4\pi^2)\).
For \(1/(2r)\le\max(|p|,|q|)\le1/r\) the larger angle gives
\(|e^{ir p}-1|\ge1/\pi\) or its counterpart. The smaller
one gives \(|D_r|\ge\cos(1)\ge1/2\) by real parts. Thus the
same bound holds on each successive shell. These cover down to
\(1/(2R)\). At smaller angles, compare directly with the
\(R\) multiplier using
\(|e^{ihp}-1|\le |hp|\), \(|e^{iRp}-1|\ge2|Rp|/\pi\)
and \(|D_R(q)|\ge1/2\). In all cases \(|e^{ihp}-1|^2\)
is bounded by \(16\pi^2\) times the sum of the two squared
multipliers over all scales. Integration gives (3). No time
Fourier density or infinite-volume spectral assumption is used.

## 2. The logarithm is real for this input

Here are two obstructions to strengthening the abstract step.

* Take a random plane wave with \(p=2\pi/L\), uniform \(q\) on the
  other frequency circle and an independent uniform phase. Then
  for any \(h\le L\) and coefficients \(d_j\) on that circle,
  \(\|(U^h-I)\sum_j d_j V^j f\|^2
    \le (4\pi/L) h\sum_j|d_j|^2\), by the root-of-unity sum
  and \(|e^{ihp}-1|^2\le 2|hp|\). Yet the half-period squared
  variation is 4. Using only one orientation is insufficient.
* On the two equal even frequency circles give \((p,q)\) probability
  \(\rho_{pq}/M\), where
  \[
   \rho_{pq}=\frac{1}{1+L^2(|e^{ip}-1|^2+|e^{iq}-1|^2)},\qquad
   M=\sum_{p,q}\rho_{pq}.
  \]
  Use the corresponding plane wave of modulus one with an independent
  uniform phase. Both directions satisfy the preceding inequality
  with \(1/M\) in place of \(4\pi/L\). Indeed at fixed \(q\),
  \(\sum_p\rho_{pq}|e^{ihp}-1|^2\le h/L\) by bounding the
  quotient by \(L^{-2}|\sum_{k<h}e^{ikp}|^2\), then use
  Parseval in \(q\). This gives (2) with \(A=1/M\).
  At the half period the ratio of squared variation to \(A\)
  is at least
  \[
       4\sum_{\substack{1\le j\le L/4\\j\ \mathrm{odd}}}
                \frac{j+1}{1+8\pi^2 j^2}\ \gtrsim\ \log L .
  \]
  Use \(p=2\pi j/L,\ q=2\pi k/L,\ 0\le k\le j\).
  Taking a real part only changes the common normalization.
  Thus even bounded signals with both full repeated-shift bounds
  can need a logarithm. This is a sharpness example for (2),
  without asserting such a law for a Wilson observable.

## 3. Matched lines using one transverse coordinate

Take
\[
   m=\min(\lfloor L/4\rfloor,\lfloor\delta b/\log b\rfloor),
   \qquad p=\lceil40\log b\rceil,\qquad M=\lfloor L/(2m)\rfloor
\]
for a sufficiently small fixed \(\delta>0\). Work for
\(L\le m^2\), which holds eventually in (1). If the width
is capped by \(L\), use \(L\ge28\). The same estimates are valid
on a torus with a longer time period \(H\ge L\). Pick spatial
axes \(i,j,k\) in cyclic order. In the \(ij\) plane take the
closed reflected winding of [BroadLine.md](BroadLine.md)
Sections 2–4, replacing each square by a row of \(m\) sites in
direction \(j\). Concretely, the \(m\)-by-\(m\) raw matrix in
a slab of length \(\ell\in[m,2m)\) has entry \(1/m\) times the
mean path from site \(a\) to \(d\), turning from \(a\) to \(d\)
at uniform axial position \(1,\ldots,\ell-1\). Use the reference
columns of normalized transports to the end of the row, and
the matched projectors and normalized polar factors of that note.
Reflect both choices on the opposite half. Call the bounded
real trace \(f_i\), and put it equal to zero on failure.
It is gauge invariant, odd only in \(i\), and uses just this
plane. By choosing the supporting coordinates zero, \(f_j\),
which is in the \(jk\) plane, lives on the first \(i\)-normal
boundary of the reflection defining \(f_i\).

We detail the changes to the energy estimate. The paths are
simple, have length at most \(3m\), use disjoint sets in
different slabs, and with independent uniform endpoints have
peak load at most \(2/m\). With tied uniform endpoints they
are straight with load \(1/m\) on the axial edges at a
specified height. A fixed turning position would give a
transverse overlap \(2(m^4-1)/(15m^3)\) at \(\ell=m\),
whereas randomization divides it by \(m-1\).
For any sufficiently small fixed tolerance \(\eta\), choose
\(\delta\) so that failure on the line has probability
\(O(b^{-30})\), by the same bounded number of rectangle
interchanges and [Rectangle.md](Rectangle.md). This applies
uniformly to the \(H\)-period laws.

Let \(\tilde f_i\) be the ambient polynomial of BroadLine (10)
truncated at \(p\) in each matched factor, with no indicator.
On success we have
\[
 |\tilde f_i-f_i|\le C M 2^{-p},\qquad
                    {\cal N}_b(\tilde f_i;X)^2\le C M/b.           \tag{4}
\]
Here \({\cal N}_b\) is the factorial-weighted nonconstant Taylor
norm of BroadLine (3). For clarity, the scaled matrix bounds
there use \(J_{ac}=1/m\) here with \(J^2=J,\ \operatorname{tr}J=1\).
The rank-one spectral calculation, degree \(20p+10\) per raw
matrix and constant per mark in the weighted word expansion
are unchanged. For \(d\) marks in a slab the double-copy overlap
is bounded by \(4md^2\) with mean at most \(8d^2\). This uses
the new marginal bound \(2/m\) and independence **between**
copies. In (14)–(17) there, the exponential tail costs
\((C d m/b)^d\) times the overlap fraction, so each separated
cluster retains a factor \(2/m\) in squared norm. Indeed three
inactive slabs still separate the index sums by an undifferentiated
run bounded by \(CJ\). For \(a\) active slabs in \(k\ge1\)
clusters this gives at most
\[
                (C m/b)^a m^{-k}
\]
per support after the triangle sum over mark counts. There are
at most \(C^a(2M)^k\) supports. Summing the resulting geometric
factors \((C M/b)^k(C m/b)^{a-k}\) proves (4), since
\(M\le m\). This is the one-coordinate version of the repeated
derivative calculation, including powers on shared links.


## 4. Two normal directions of the same scalar observable

Use translations \(U,V\) along time and \(k\), respectively, on
the Hilbert space of the ordinary thermal law. For
\(1\le r\le L/2\), all the \(V^l f_i,\ 0\le l<r\), use disjoint
sets of links in one time slice. Thus on joint success
\[
 {\cal N}_b(B_r(V)\tilde f_i;X)^2
   = r^{-2}\sum_{l<r}{\cal N}_b(V^l\tilde f_i;X)^2\le C M/(rb).
\]
The equality holds because the nonconstant monomials have
different supports. Apply the two-plane inequality of BroadLine
(4) with the same joint-success event on each of the two
successive slices. The complementary event costs at most
\(C r b^{-30}\) for the bounded true average. The squared
approximation error is at most \(C M^2 2^{-2p}\). Both are
absorbed by \(C M/(rb)\) since \(r\le L\le m^2\). Consequently
\[
       \|(U-I)B_r(V)f_i\|^2\le C M/(rb).                            \tag{5}
\]
The same proof with the axes exchanged gives (5) for
\((V-I)B_r(U)\). In particular, temporal averaging in the
second case is within a **single** \(k\)-normal slice. These
arguments require two genuine empty normal directions.

By the nonnegative transfer spectrum on the corresponding normal,
the squared variation under \(r\) translations is at most \(r\)
times the one-step variation. The averaged signals are real
multipliers on that normal slice, as required for this fact.
Thus (2) holds with \(A=C M/b\). Choose the largest dyadic
\(R\le L/2\). For \(h=L/2\), if \(h>R\), split \(h=R+(h-R)\)
and use the triangle inequality and isometry. We conclude
uniformly for \(H\ge L\)
\[
       \mathbb E|f_i(0)-f_i(L/2)|^2
              \le C\,\frac{L(1+\log L)}{m b} =: E_* .             \tag{6}
\]
In the window (1) this tends to zero. When \(m=\lfloor L/4\rfloor\)
use \(C(1+\log L)/b\), and otherwise use
\(m\ge\delta b/(2\log b)\).

As in the two-halves reflection argument of BroadLine (8),
\(\liminf\mathbb E f_i^2\ge1/4\). To remove the tolerance error
one may either take a success tolerance arbitrarily small before
the limit or use the terminal-block second moment estimate in
JointWindings Section 3. For \(H=L\) the midpoint spectral
inequality (20) of BroadLine gives the first two conclusions
of (1). More explicitly, \(C(L/2)\ge V-E_*/2\), \(V=\mathbb E f_i^2\),
and \(q_L\ge(V-\sqrt{V^2-C(L/2)^2})/2\).
The finite spectral calculation and its extension through
convergent partial sums are checked in
[ThermalOccupation.lean](ThermalOccupation.lean).

## 5. Why there are at least eight low levels

First fix \(b,L\) and send \(H\) to infinity. Use the normalized
transfer \(T\) and its positive unit ground function \(\psi\)
as in JointWindings Section 5. The half-time energy of each
\(f_i\psi\) for \(I-T^{L/2}\) is at most \(E_*/2\) by (6).
We also need a lower bound on pair products. Condition at finite
\(H\) on all tangent links of the two opposite \(i\)-normal
boundary planes. The two halves \(Y_+,Y_-\) defining \(f_i\)
are conditionally independent copies. The entire observable
\(f_j\) with \(j=i+1\) cyclically is measurable in the first
boundary plane. If \(s\) is the conditional success probability
of one half, projection of its second moment onto the common
four-real-dimensional subspace of the endpoint columns gives
\[
       \mathbb E(f_i^2\mid\partial)\ge
                  \tfrac14(1-C\eta)^2 s^2 .
\]
Indeed the projected squared norm of a successful half is at
least \(1-C\eta\). Multiply by \(f_j^2\) before taking the
expectation. Since \(0\le f_j^2\le1\) and
\(\mathbb E(1-s)=O(b^{-30})\), we get
\[
      \mathbb E f_i^2 f_j^2\ge
       \tfrac14(1-C\eta)^2(\mathbb E f_j^2-O(b^{-30})).
\]
The same inequalities hold in the vacuum limit for the full
signals. With \(\eta\) fixed small and \(b\) large there is
therefore a common \(c_*>0\) bounding below all three single
and all three pair second moments. The conditioning is essential.
For independent uniform real basis vectors the squared inner
product has mean \(1/4\), yet it vanishes identically on the
event that the vectors differ. A second signal depending on
both halves could select just this event.

Use the seven vectors obtained from \(\psi\) by multiplication
by
\[
          1,\quad f_1,f_2,f_3,\quad f_1f_2,f_2f_3,f_3f_1 .
\]
They are orthogonal by the different center characters. Their
norms are bounded away from zero. Each form for \(I-T^{L/2}\)
is at most \(C E_*\) by telescoping bounded products in (6).

There is always an eighth vector. Write \(\mathbb E_0\) for
the one-slice vacuum law.

* If \(\mathbb E_0(f_1f_2f_3)^2\ge c_*^2/2\), use the triple
  product. It has the last character.
* Otherwise put \(g=f_1^2 f_2^2\). Its covariance with \(f_3^2\)
  is at most \(-c_*^2/2\) since
  \(\mathbb E_0 g,\mathbb E_0 f_3^2\ge c_*\).
  Thus \(\operatorname{Var}_0 g\ge c_*^4/4\) by Cauchy–Schwarz.
  Use \((g-\mathbb E_0g)\psi\), a second neutral vector orthogonal
  to the first seven.

In both cases the added vector also has form at most \(C E_*\).
Cauchy–Schwarz for the positive form on this eight-dimensional
span and the variational principle imply
\[
                       1-\lambda_8^{L/2}\le C' E_* .               \tag{7}
\]
This argument counts levels. It does not require a low state in
every charge sector. Since \(e^{2D_L}\ge\sum_j\lambda_j^L\),
(7) completes (1).

## 6. Verification record

Run `OPENBLAS_NUM_THREADS=1 python3 -E -B -O -W error check_planar.py`
with NumPy, as well as the repeated-mark and thermal checks of
BroadLine. The planar program enumerates axial and transverse
loads, exhibits the fixed-turn loss, checks 480,864 two-direction
frequency cases and the bounded-wave counterexamples, and checks
the cyclic orbits and conditional-variance caveat. On the second
wave example the ratio of half-period variation to
\(A\log L\) runs from 0.386 at \(L=8\) to 0.339 at \(L=1024\).
The units are those of the explicit comparison signal.
