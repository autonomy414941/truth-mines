# What is possible at critical width with finitely many fixed local modes?

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

Let \(c=11/(3\pi^2),\ \alpha=51/121,\ \kappa=2/c,\ h_*=\pi/(2\kappa)\),
\(n=L^2,\ X_L=c\log L+\alpha c\log\log L\).
The critical-strip counterexample in
[CriticalSheet.md](CriticalSheet.md) uses size-dependent branch
weights. Here is an obstruction to replacing it by a fixed finite
list of local transfer weights with a simple vacuum, including
weights with **different powers of the logarithmic scale**.

Consider normalized sheet traces
\[
  P_L(z)=1+\sum_j d_j u_j(z)^n,\qquad
  O_L(z)=\sum_{j\ {\rm odd}}d_j u_j(z)^n,\qquad q_L=O_L/P_L .       \tag{1}
\]
The finite list, functions and positive integer multiplicities
are independent of \(L\). The terminology odd labels any chosen
subset of the modes. Common scalar factors in the two traces have
been cancelled. The vacuum contributes exactly one to \(P_L\)
and zero to \(O_L\). For large positive real \(z\) assume
\(0\le u_j(z)<1\). On the open half-strip \(\Re z>B,\ |\Im z|<h_*\)
take holomorphic \(u_j\) with one of the following behaviors as
\(x=\Re z\to\infty\), uniform up to the edges.

* \(|u_j|\le\rho_j<1\) eventually.
* For constants \(a_j>0,\ k_j>0,\ p_j\in\mathbb R\),
  \[
   -\log u_j(z)=a_j z^{p_j}e^{-k_j z}(1+O(1/x)),                   \tag{2}
  \]
  with the logarithm near one. If \(k_j=\kappa\), take \(p_j\ge0\).

**Theorem.** Suppose for an unbounded sequence of \(L\) and a
fixed \(C_1\), \(P_L\) has no zeros and \(|q_L|\le M\) uniformly on
\[
                 B<\Re z<X_L-C_1,\qquad |\Im z|<h_* .              \tag{3}
\]
Then the list has no mode with \(k_j>\kappa\) and **no odd mode**
with \(k_j=\kappa,\ p_j\le 2\alpha\). Consequently
\[
                q_L(X_L-C)\longrightarrow0                         \tag{4}
\]
for every fixed real \(C\), even beyond the cap, along the whole
family (1). In particular the real \(F=-\log(1-2q_L)\) eventually
has strict margin below .040426 at every fixed offset.

For this class we need only ordinary zero-freeness and the
bounded probability. The twist need not be assumed zero-free.
The result is a statement about the mechanism (1). The
four-dimensional homogeneous SU(2) Wilson trace has not been
reduced to a fixed list (1).

### Examples covered and limits of the hypotheses

For a periodic two-dimensional abelian gauge sheet with finitely
many characters, a homogeneous character expansion gives (1) by
integrating each link, forcing one common label throughout the
sheet. When local eigenvalues are ratios of fixed finite real
exponential sums and tend to one from below, (2) holds with
\(p_j=0\) by taking the first unequal exponent. A fixed finite
list with a gapped limiting ratio is also allowed.

If an individual approaching mode is contractive,
\(|u_j|<1\) on the initial half-strip extending to infinity,
the restriction on \(p_j\) at the critical exponent is automatic.
In the variable \(w=e^{-\kappa z}\) a right half-disk about zero
is available. Apply Harnack to \(1-\Re u_j\) in a disk with
center \(r>0\) and radius \(r\) contained in this half-disk.
At \(0<w<r\) the lower bound is a positive constant times
\(w/(2r-w)\). Thus \(1-u_j(x)\gtrsim e^{-\kappa x}\) along the
ray. The theorem allows noncontractive behavior elsewhere on
the strip.

A fixed two-level model with \(u(z)=\tanh(z/c)\) has bounded \(q_L\)
on **each strictly smaller** strip, yet \(q_L(X_L-C)\to1/2\).
For detail, put \(v=e^{-\kappa z}\), so
\(u=(1-v)/(1+v)\). On a smaller strip and sufficiently far right,
\(-\log u=2v+O(v^3)\) lies in a fixed sector of half-angle
strictly below \(\pi/2\). Apply the two-level bound of
[IntegerTraces.md](IntegerTraces.md) to \(n(-\log u)\).
Any remaining compact part with \(\Re z\ge0\) has \(|u|\)
uniformly below one. This is the usual subcritical sheet
obstruction. At exact height a degenerate constant term, e.g.
\(P_L=3+2u^n+u^{2n},\ O_L=2u^n+u^{2n}\), also allows the same
failure even with a bounded ratio on the open strip. The
simple vacuum and fixed multiplicities in (1) matter.

## 1. Excluding faster exponentials

Assume the largest exponent \(k>\kappa\). Among modes at \(k\)
let \(p\) be the **largest** power. Choose the large real \(t\)
solving
\[
                    n t^p e^{-kt}=1,\qquad
 t=k^{-1}(\log n+p\log\log n-p\log k)+o(1).
\]
Use \(z=t-(\log w)/k\) with principal log. The choice of
largest power makes every other mode with that same exponential
tend to one even beyond the imaginary axis in \(w\).

There is some \(\pi/2<\theta<\min(kh_*,\pi)\) with
\(\theta k_j/k<\pi/2\) for every slower exponent \(k_j<k\).
Every compact subset of \(|\arg w|<\theta,\ w\ne0\) maps inside
(3) for large \(L\), since \(t\) is earlier by order \(\log n\).
All slower modes vanish there locally uniformly. Indeed the
real part of \(w^{k_j/k}\) is positive and the exponential
scale dominates every power. At the largest exponent, lower
powers tend to one. Thus \(P_L\) tends to
\[
                 G+\sum_{k_j=k,\ p_j=p} d_j e^{-a_j w},
        \qquad G=1+\sum_{k_j=k,\ p_j<p}d_j .                       \tag{5}
\]
This nonconstant exponential polynomial must have a zero in the
plane, by the entire-log argument of IntegerTraces Section 3.
The zero repeats arbitrarily closely after large imaginary
translations, by simultaneous phase recurrence and Rouché on
a small circle, as in Section 1 there. Some such zeros lie in
the indicated sector because \(\theta>\pi/2\). Hurwitz now
contradicts ordinary zero-freeness. This excludes \(k>\kappa\).

## 2. At the critical exponential

If there are no critical modes with power at most \(2\alpha\),
the conclusion follows directly. Otherwise let \(p\) be the
**smallest** power at \(k=\kappa\) and take
\(n t^p e^{-\kappa t}=1\), \(z=t-(\log w)/\kappa\). Here
\(p\le 2\alpha=102/121<1\), and
\[
  t=c\log L+\tfrac12 p c\log\log L+\tfrac12 p c\log c+o(1).
\]
All compact subsets of
\(U_R=\{\Re w>0,\ |w|>R\}\) for a fixed sufficiently large
\(R\) therefore map inside (3). On these compact sets
\[
 P_L\longrightarrow P(w)=1+\sum_{p_j=p,\ k_j=\kappa}d_j e^{-a_j w}.
\]
The corresponding numerator limit retains just the odd terms
of this sum. All higher powers at the same exponential vanish
on compact subsets, as do the slower exponentials.
The limiting \(P\) has no zeros on \(U_R\) by Hurwitz.
Thus the ratio of these finite spectral sums is bounded there.
If any of the first group were odd, its limiting value at
\(0+\) after taking the quotient would lie strictly between
zero and one. IntegerTraces Section 1 excludes this. Every mode
in the first group is neutral.

Absence of zeros of \(P\) also extends to the whole open
right half-plane by imaginary translation and Hurwitz.
By the leading-coefficient test of IntegerTraces Section 2
the **last** coefficient of \(P\), after merging equal
frequencies, is exactly one. Thus for any given large \(R'>R\)
there exists \(y>R'\) with
\[
                         0<|P(iy)|<1 .                            \tag{6}
\]
This small complex value, unavailable on the real ray, rules
out hiding the next group behind a neutral degeneracy.

## 3. A boundary layer between the two powers

Suppose another critical power at most \(2\alpha\) occurs.
Take the smallest power \(p+d\) above \(p\). Then
\(0<d<1\). Use \(y\) from (6) and set
\[
                      w=iy+t^{-d}s,\qquad \Re s>0.                \tag{7}
\]
Every fixed compact subset of this \(s\) half-plane maps into
(3) for all sufficiently large \(L\). Indeed \(|w|>R\),
\(\Re w>0\), and the excess of \(\Re z\) over the lower cutoff
tends to infinity. For each critical mode of power \(p+e\) the
negative logarithm in the \(n\)-th power is
\[
     a_j t^e\left(iy+t^{-d}s+O(1/t)\right) .                        \tag{8}
\]
The error is uniform on these compact sets. The first group gives
\(P(iy)\) with the constant term included. For \(e=d\),
extract a subsequence on which the finitely many phases
\(e^{-i a_j y t^d}\) converge to \(\xi_j\). Equal frequencies
have equal phases and \(t^{d-1}\to0\). For \(e>d\) the real
part in (8) tends uniformly to positive infinity, since
\(t^{-d}\Re s\) dominates the error \(O(1/t)\). Slower
exponentials still vanish because
\(\cos(\pi k_j/(2\kappa))>0\). Thus the new limit is
\[
              P(iy)+\sum_{k_j=\kappa,\ p_j=p+d}
                                d_j\xi_j e^{-a_j s}.
\]
Its last coefficient has absolute value at least one after
merging equal frequencies. Its nonzero constant term has
magnitude below one. By (4) of IntegerTraces it has a zero in
the open right half-plane. This again contradicts Hurwitz.

This proves the asserted obstruction. In fact there cannot be
any next power strictly less than \(p+1\), by exactly the same
boundary argument. Finally at \(z=X_L-C\) a critical term has
\(n z^{p_j} e^{-\kappa z}\sim c^{p_j}e^{\kappa C}
(\log L)^{p_j-2\alpha}\). All odd terms go to zero, and
\(P_L\ge1\) on the real ray. This proves (4).

## 4. Checks and scope

Run `python3 -E -B -O -W error check_boundary.py` with mpmath.
In the model \(1+e^{-w}+\exp(-z^d w)\),
\(w=n e^{-\kappa z}\), set \(y=\pi-.35\).
The program finds the predicted near-edge ordinary zeros for
\(d=.25,.5,.7,102/121\) at each of four large lengths.
At \(d=102/121\), \(\log_2 L=10^{20}\), the displayed distance
to the strip edge is approximately \(3.04\cdot10^{-18}\). The
calculation uses a local logarithmic chart and never forms that
lattice. At \(d=1,\ y=\pi-.8\) dropping the order-one change
in modulus predicts the **wrong side** of the boundary. This
checks why (8) uses \(d<1\). The threshold on the difference of
powers is a restriction of this argument.

The conclusion applies to a fixed number of modes with genuine
multiplicities and the uniform large-coupling asymptotics above.
It is compatible with the counterexample with size-dependent
weights, with a varying number of low levels, and with a
nonlinear limiting spectrum. It provides no bound on the number
or rates of the Wilson low levels across homogeneous crossover.
