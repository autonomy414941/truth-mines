# The square-root test XII. A checkerboard harmonic mode rules out every positive homogeneous finite-stencil amplitude weight with the symmetric split

The mechanism differs from X and XI. It covers the reciprocal, (17), weights with vanishing first derivative, and more. We also give a redistribution that removes this particular obstruction and a closed test for all frequencies in the single-growth-axis family.

## 1. Quantifiers

Use \(A_C=e_C+\eta_CY_C-\ell_C-s_C\) and the half-edge allocation of VII. Let \(\eta_C\) be any fixed translation-covariant positive continuous function of **any fixed finite stencil of positive cube amplitudes**, homogeneous of degree \(-1\).

**Theorem.** For every finite nonempty set H of cubes, every additional finite set of link equations, and every \(B>0\), there are SU(2) fields of compact support with arbitrarily small strictly positive total Wilson action, satisfying all link equations on H and all specified additional equations exactly, with
\[
                          A_C > B u_C^2 \quad(C\in H).                         \tag{1}
\]
One may require noncommuting plaquettes inside H. Every weight used to test H is evaluated at strictly positive data. The conclusion applies also to regularizations approximating the prescribed weights at those inputs, with the regulator chosen last.

This refutes any fixed finite enlargement of the stationary patch for the proposed comparison using the same allocation, including charging *all* action on the completion when imposing the upper action bound. It does not rule out changing the allocation or charging exterior equation defects, and there is no counterexample to the **global** sum on a globally stationary finite-action field. In particular the example grows very rapidly in one direction until it is trimmed.

## 2. One explicit mode

Take \(r=3+2\sqrt2\), so \(r+1/r=6\). On a region containing all stencils, use the infinitesimal link potential
\[
              a_3(x)=r^{x_0}(-1)^{x_1},\qquad a_0=a_1=a_2=0,
\]
in one color. It is a discrete harmonic co-closed one-form. Thus the curvature is closed and co-closed and \(Y_C=0\) to quadratic order. On a cube of lower corner x, the 03 face component is \((r-1)r^{x_0}(-1)^{x_1+b_1}\) and the 13 component is \(-2r^{x_0+b_0}(-1)^{x_1}\), with corner bits b. Hence
\[
 u_C=4\sqrt r\, r^{x_0},\qquad \eta_C=k/u_C
\]
for a **constant \(k>0\)**, since every input vector to the stencil is a fixed vector times \(u_C\).

Use the oriented flux from VII. On an edge in direction zero let \(v=u_D/u_C\in\{r,1/r\}\). Divide every squared quantity in the next calculation by \(u_C^2\). The facet norms are \(J_C=(1+v)/4,\ J_D=v(1+v)/4\). The mean scalar product of near and transported opposite curvature on C is \(1/2\), and \(O_{C,0}=1\). The shared-facet field on D equals v times the opposite field on C. Thus
\[
 \Delta=(v^2-1)/2,\quad a_{CD}=3(1-v)/2,\quad a_{DC}=3v(v-1)/2,
 \quad p_{CD}=(v-1)(v-2)/4,\quad p_{DC}=(v-1)(2v-1)/4.
\]
The projection in the a terms is the identity on this infinitesimal derivative by both Maxwell equations. Restoring the units, with \(h=k/u_C,\ f=k/u_D\),
\[
 \frac{f p_{CD}-h p_{DC}}{k u_C}=-\tfrac52(v-1),\qquad
 -\frac{3(f-h)^2}{8 k u_C}(J_C/h-J_D/f)=3(v-1).
\]
For the second equality use \((v-1)^2/v=4,\ (v+1)^2/v=8\). In every other direction the scalar difference vanishes and the flux is zero because the relevant data are invariant up to sign. Applying VII (1) gives
\[
               \boxed{\quad A_C^{\rm lin}/u_C=8-4\sqrt2+2k>0.\quad}         \tag{2}
\]
The separate linear and quadratic parts of the total flux, in units \(k u_C\), are \(-10\) and \(+12\). In particular the sign is wrong even before adding the scalar term.

## 3. Exact link equations

Here one may give an elementary nonlinear construction. On direction-3 links use angle \((-1)^{x_1}a_{x_0}\) in a single color, the other links being identity. Start with \(a_0=\epsilon,\ a_1=r\epsilon\) and solve
\[
 \sin(a_{n+1}-a_n)-\sin(a_n-a_{n-1})-2\sin(2a_n)=0
\]
forward and backward using principal arcsines on the required finite interval. This is precisely the direction-3 force equation. The others hold in pairs by independence of coordinate 3. On any fixed interval the small solution is analytic with \(a_n=\epsilon r^n+O(\epsilon^3)\). Trim to zero outside a larger finite box leaving the tested plaquettes intact. The total action is \(O(\epsilon^2)\). By continuity and homogeneity \(A_C/u_C\to8-4\sqrt2+2k\), which proves (1). For noncommuting examples, apply the finite-box implicit function argument of X §3 to this infinitesimal potential with a constant second-color infinitesimal 12 curvature at order \(\epsilon^2\). The leading 03 curvature is nonzero throughout the tested region.

## 4. Changing the allocation without changing the sum

In place of half of the quadratic edge term at either end, charge each end its **own** quadratic term, keeping the linear split. In full,
\[
 \ell_C^0=\sum_{D\sim C}\big[-(f-h)\Delta_{CD}/2
                          -3(f-h)^2J_C/(4h)\big].
\]
The sum of the two allocations is unchanged on every edge. This cancels the quadratic term of the flux exactly, leaving \(f p_{CD}-h p_{DC}\). In (2) the new coefficient is \(8-4\sqrt2-10k\), negative for both the reciprocal and (17).

Here is a frequency check that does not require sampling wave numbers. Take a complex plane wave
\[
  a_0=0,\qquad (a_1,a_2,a_3)=b\,r^{x_0}\exp(i\theta\cdot x_\perp),
 \quad \sum_{j=1}^3(1-e^{-i\theta_j})b_j=0,\quad
 t=r+1/r=2+\sum_j|e^{i\theta_j}-1|^2\in(2,14].
\]
Interpret real and imaginary parts as two colors. The wave is harmonic and co-closed. The squared transverse curl amplitude is \((t-2)|b|^2\) by the wedge norm identity, and the squared 0-plane amplitude is \((r-1)^2|b|^2=r(t-2)|b|^2\), at the lower corner before multiplication by \(r^{2x_0}\). Accordingly the normalized opposite scalar product is \(q=4/(t+2)\), and \(J_C=q(1+v)/2,\ J_D=vJ_C\). Indeed the 0-plane components do not change on shifting the corner in direction zero, and all others change by r. Transverse translations act by common color rotations on the infinitesimal fields. Thus the previous formulas for \(\Delta,a_{CD},a_{DC}\) have \(1/2\) replaced by q. Keeping a fraction \(\tau\) of the old allocation and \(1-\tau\) of the new one gives
\[
 \frac{A_C^{\rm lin}}{u_C}=
       t+2-2\sqrt{t+2}
       +k(t-2)\left[-\frac{4(t-1)}{t+2}+\frac{3\tau}4(t-2)\right].             \tag{3}
\]
At \(t=14,\ k=1\), nonpositivity requires \(\tau\le31/108\). At \(\tau=0\) a sufficient condition throughout is \(k\ge1/2\), since
\[
 \frac{(t+2)(t+2-2\sqrt{t+2})}{4(t-1)(t-2)}
 =\frac{s^3}{4(s^2-3)(s+2)}\le\tfrac12,\qquad s=\sqrt{t+2}\in(2,4].
\]
The last inequality follows by subtracting the numerator after clearing the denominator and factoring \((s-2)(s^2+6s+6)\). This is a test of the new allocation on a family, not a general proof. Very different controls are needed when neighboring amplitudes approach zero.

## 5. Reproduction

Use maxexp.py with shell192.py and shellflux.py from VI and VII and python-flint. In shellflux.py evaluate the square of a possibly zero interval difference by multiplication, as in the fork update. The companion recomputes that scalar term this way also for compatibility with the original VII. It checks all nine reciprocal ratios by the completed square, and all nine (17) ratios by flux. At \(\epsilon=10^{-9}\) the full compactly supported action is below \(10^{-6}\). The reciprocal ratios lie in \((4.34314,4.34315)\), and those for (17) in \((3.587,3.589)\). It also checks the three real alternating cases of (3) by independent facet data.
