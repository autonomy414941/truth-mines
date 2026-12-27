# The single-frequency test on the critical line

w-4b26, 27 December 2026. Paper derivation under audit. This note uses the **claimed** global theorem for the logarithmic derivative and the restriction and section arguments of recent manuscripts. I have not verified those inputs. The Lean checks below are much smaller in scope than the paper argument.

## 1. Target and notation

Let E/Y be an elliptic curve without geometric CM over an arbitrary number field. Use the finite L-function. Put

    D(z) = L′/L(E/Y,1+z) = −Σ_{l>0} c_l exp(−lz)      (Re z > 1/2).

For l=j log p, at a good rational prime use

    c_l = p^{−j/2} log p Σ_{v|p, f_v|j} 2 f_v cos((j/f_v)θ_v),

and use the actual factors at omitted primes. The target in this note is

    Res_{z=iv} D ∈ ℕ for every real v,

taking zero at a regular point. Here and below ℕ contains zero. If correct, it gives a single-valued holomorphic continuation to a neighborhood of the **closed** right half-plane in z, with no claim of a fixed strip. The remaining issue for the locked claim is the open left half-plane. In particular the argument does not assert an entire continuation or a functional equation.

Inputs and prior scope:

* S4, *Synthetic arithmetic cohomology IV*, [Family 387](https://github.com/openai/math/blob/5fb5af0/lean/docs/387.md), Theorem 1.6 and §2 for restriction of scalars. Use meromorphic continuation of D with simple poles and real residues. From the BSD paper in that family use the zero-free branch on Re z>0, and the central order for v=0. No assertion on the other critical-line residues is taken from those statements.
* Use the notation and source references in radial-arithmetic-sources.md §§1–2 for the general-field restriction system, including the group and trace second moment. B and R are the [19 December papers on BSD and RH](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md). C is [Chandler](https://zenodo.org/records/25464126) §§2–4 and 7, J is [Chen](https://hexagonmath.org/pdf/2612.04779v1) Theorem 11.4. Use the comparisons and section construction of C and B, not their rank conclusions, and use J in place of the cuspidal second moment as in the source note. G′ is [Goel](https://hexagonmath.org/pdf/2612.08080v1#page=38) Appendix B, especially the real-exponent propagation before the first integer repetition. No claim of inventing the integrality argument of G′. Here a **rotating** quaternion gives a one-dimensional real subalgebra of the complexified algebra, and one needs to get the energy and the probe rescaling right to use the argument on a single frequency.
* Residues at iv and −iv agree by reality of the coefficients and the reality assertion in S4. Fix v>0 and write b for either residue. A symmetric two-point projection with no separation of the two weights would only bound a multiple of b.

## 2. Waves and short correlations

Let K be the joint compact group, U the stabilizer of the distinguished embedding, d its index and γ:U→Sp(1) the quaternionic coordinate. Haar on U maps to uniform Haar. Put

    J(q)(k) = 4d 1_U(k) ⟨γ(k),q⟩,    A = span_ℝ of the two-sided translates of J(q).

This is the field space of C §7.1. Use Haar convolution on K in the order of C, with inversion for real star and conjugate inversion after complexifying. Then J is a real star algebra map, by the second moment I/4 on U. The space A consists of mean-zero functions, is finite dimensional and is translation and star stable. Let i be the complex scalar and I a quaternion unit, I²=−1.

Write ρ(t)=e^{t/2}. With A_I the probability density of a bounded interval (here I as a subscript denotes the interval), use profiles

    ρ P(t,k) = Σ A_I(t) (c_I + 2 Re(e^{ivt}f_I(k))),
    f_I ∈ A_ℂ,     |I| ≥ 1,     c_I ≥ 8 ‖f_I‖∞.
    X = ρP − Σ A_I c_I,    δ = Σ c_I / √|I|.
    M(P) = M(X) = ∫ e^{-ivt} X(t,·) dt.

The Re is on the scalar coefficients. Increase the fixed constant in the majorant if necessary for the chosen real basis. Use the **actual** M, which includes the opposite-mode leakage unless the length is a multiple of π/v. Reversal sends M to M*, and right translation by (a,k) in the profile convention of C p. 61 sends it to ρ(a)e^{-iva} R_k M. This follows by changing variable, with the weight e^t in reversal. The family is closed under these operations. Any required moment is realized exactly on an arbitrarily long interval in either direction, by choosing a length divisible by 2π/v.

Use C §7.1 through the short-mesh bound and the signed form S there. In particular, writing w for actual target width and μ,ν for mass and comass, the one-edge energy satisfies

    0 ≤ E_w(P) = −deg K_w(P) − (w−μ(P))ν(P) ≤ S(X)+O_v(δ²),   w>μ(P).      (1)

The corresponding upper bound for adding a wave to the right of a fixed profile uses the increment of the quadratic terms, with the mixed prime cutoff of C (4.1). Here are details for this variation of the mesh estimate. Divide each summand by its scalar amplitude. It is a convex combination of the four angular functions 1±4 Re f_I/c_I and 1±4 Im f_I/c_I using nonnegative sinusoidal weights of bounded value and derivative (use (1±cos vt)/4 and (1∓sin vt)/4). Products lie in [1/4,9/4]. For each angular product H the short-cell cost on squares of e^{-t}H times any interval indicator is O(1) by C (4.2) and p. 58. For a nonnegative weight g the same bound is multiplied by at most sup g + Var g, first for steps by decomposing each positive superlevel into its component intervals and integrating their number, then by lower semicontinuity. This uses the subadditivity on squares of C Lemma 4.2. The sum over ordered pairs on each short cell is thus bounded by a constant times the square of Σ c_I/|I| over the intervals meeting it. The ℓ² triangle inequality over the cells gives (1), including regularity. The scalar part remains the original unmodulated scalar part. See radial-arithmetic-sources.md §2 for the subtraction and spectral-null-projection.md §2 for the weighted mesh comparison.

In particular S(X)≥−Cδ², including signed combinations. We also allow intervals of smaller length with **unnormalized** amplitude cost O(1) per unit amplitude. For example write the signed indicator as a difference of intervals of lengths between 1 and 2 for this estimate. The discriminant estimate of C p. 58 applies. On bounded intervals the single-square value is bounded uniformly in position since there are only finitely many lags in a bounded range. Consequently the pairing of two unit-length or shorter signed unnormalized intervals is O(1) uniformly in their separation. This includes complex waves by Hermitian extension, linear in the first slot. Pairings of unnormalized intervals of lengths R,T are therefore O((1+R)(1+T)).

On two entries J(q), J(r) the lag integral at g vanishes off U, and on U is 4d ⟨q γ(g),r⟩ in the orientation of C. Averaging the conjugating element, include a further conjugation by an independent Haar element of U on the right of that element. It preserves membership in U and averages γ(g) to its real part. The cycle count of C p. 58 now gives the scalar kernel

    K₀ = −Σ_{l>0} c_l(δ_l + δ_{−l})

times ⟨q,r⟩, modulo a kernel of finite total variation. Indeed a cycle contributes f_v starts exactly when f_v|j. The raw forward coefficient has the factor 2, removed when passing to the symmetric correlation. Changing the weights by O(1/p) costs a summable O_d(log p/(p(√p−1))), and the finite exclusions have summable local coefficients. The error on unnormalized intervals is O(min(R,T)). By the two translation invariances the same scalar calculation applies for a repeated double translate. We will need the full space, without any scalar formula on pairs of **different** translates.

## 3. A local analytic estimate that restores the quantitative error

The global log derivative gives a short proof with the original O(δ²) error, hence the quantitative probe argument of B suffices. Set

    H(t) = −Σ c_l cos(vl)(|t|−l)_+,     K_v = H″ = cos(vt) K₀.

For all x and h≥0,

    |H(x+h)−2H(x)+H(x−h)| ≤ C_v (1+h)².                                   (2)

In fact the left expression before taking absolute value pairs K_v with the translated tent (h−|·−x|)_+. This is the real part of the pairing of two unnormalized intervals of length h separated by x at the same complex carrier e^{ivt}, on J(1). Apply §2 and restore the finite-variation correction. Thus H=O(1+t²), by (2) with h=1 and boundedness on compact sets.

Write D_v(z)=(D(z+iv)+D(z−iv))/2. Initially to the right of absolute convergence, then by analyticity on Re z>0,

    D_v(z) = z² ∫₀^∞ H(t) e^{-zt} dt,      D_v(z) = b/z + d_v + O(z) near zero.

Here d_v is real. With Fourier transform ∫f(t)e^{-iξt}dt the transform of K_v near zero is

    2π b δ₀ + g(ξ),        g smooth and even,   g(0)=2d_v.

Indeed D_v(u+iξ)+D_v(u−iξ) tends to this locally as a distribution when u↓0. Globally it tends to the transform of K_v by the integral formula, integrating by parts against Schwartz tests and using quadratic growth and H=0 near 0. This does not require pointwise Fourier convergence of a prime series on the boundary.

Take a real even Schwartz function ψ with Fourier transform smooth, compactly supported in this neighborhood and one near zero. By (2) and evenness,

    H(t)−H*ψ(t) = O_v(1)

uniformly. The second derivative of H*ψ is b plus a Schwartz function of integral 2d_v. Integrate twice using evenness to get the **unsmoothed** estimate

    H(t) = b t²/2 + d_v |t| + O_v(1).                                      (3)

This step uses only local information at the two frequencies and (2), with no global summability over poles. In particular the pairing of K_v on any two intervals of lengths R,T is b RT+O_v(1+min(R,T)). Take the four endpoint values of H with alternating signs, using that |t| is 1-Lipschitz. The estimate is uniform in both positions.

## 4. The mixed form on a single frequency

Let Y_I(f)=A_I e^{ivt}f. For f a real double translate of J(q), the real part of S(Y_I(f),Y_J(f)) is b|q|²+O_f(1/R+1/T) by (3) for R=|I|, T=|J| at least 1. The sign lower bound in §2 gives b≥0. For a basis of such f, S on Y_I(f)−Y_J(f) is O_f(1/R+1/T) and each single square is bounded. Applying the discriminant bound to the real and imaginary parts (or rotating the test by a constant unit scalar), the pairings with any fixed admissible test or any bounded family of normalized single waves are Cauchy. Thus

    B₀(f,g) = lim_{|I|,|J|→∞} S(Y_I(f),Y_J(g))

exists on the complex span, uniformly in both positions, and is nonnegative Hermitian. It inherits the two angular invariances. On the quaternion coordinates B₀(J(q),J(r))=b⟨q,r⟩ for real q,r by the two-entry calculation, taking the same interval and using the even scalar kernel. This fixes its Hermitian extension, including imaginary cross terms.

Here is the precise mixed limit for a fixed compact signed X:

    lim_{|I|→∞} S(X,Y_I(f)) = B₀(M(X),f).                                   (4)

Translate X by a, multiplying by e^{iva}. This just shifts the interval I by −a, so the limit does not change. Average the translated input over 0≤a≤R. For fixed R one may move the average under S by local finiteness and pass to the uniform limit. If the support of X is in [u,w], the average is

    e^{ivt} R^{-1} ∫_{t−R}^t e^{-ivs} X(s) ds.

On [w,u+R] it is e^{ivt} M(X)/R. Each of its two end strips has bounded length independent of R. After removing e^{ivt}, the sup norm and total variation there are O_X(1/R). The pairing of each end strip with Y_I(f) is O_X,f(1/R) uniformly for |I|≥1. Indeed use Stieltjes superposition of interval indicators in a basis, and the unnormalized pair bound of §2 divided by |I|. Let R grow to prove (4).

Define the real form B=2 Re B₀ on A_ℂ. For real X, (4) and its conjugate identify the limiting pairing with Y_I(f)+conj Y_I(f) as B(M(X),f). The square of this latter real wave tends to B(f,f). To see that the mixed pair of opposite carriers vanishes, translate both by π/(2v). The phase reverses its sign, while the shift of interval endpoints changes it by O_f(1/|I|) by §2. Reversal of real waves with angular inversion therefore gives star invariance of B. Apply the signed lower bound of §2 to X minus such a real wave with f=M(X), letting its length tend to infinity. This gives

    S(X) − B(M(X),M(X)) ≥ −Cδ².

Apply the discriminant bound again, this time to the residual form on the left. For a single normalized cosine wave and a single normalized sine wave with the same basis element f, the sum of the S squares is S(Y_I(f),Y_I(f)). Their moments differ from f/2 and f/(2i) by O_f(1/R), respectively. The sum of the residuals is O_f(1/R) by (3) and each is bounded below by −C_f/R. This gives the same two-sided error on each. The discriminant estimate and summation over all pairs now give

    |S(X) − B(M(X),M(X))| ≤ C_v δ².

Finally (1) gives the upper side, and use the disjoint increment of C pp. 58–59 for the lower side of

    0 ≤ E_w(P) − B(M(P),M(P)) ≤ C_v δ²,       w>μ(P).                       (5)

Indeed fix P and add a wave with moment −M(P) on an interval to its right of length tending to infinity through multiples of 2π/v, with fixed left end and bounded amplitude. Its mass is o(1) and w stays admissible. Use the exact μν increment before estimating. The scalar increment and added short-cell error are o(1) as in C, and the mixed terms with the finite old prime cutoff cost O_P(1/length), also with all their powers. The angular increment tends to −B(M(P),M(P)) by (4). The final energy is nonnegative. This proves (5) without a bound on the comass of the added wave.

## 5. One real ray and the determinant comparison

Use the complexification of J. In ℍ⊗ℂ put p=(1−iI)/2, so p*=p, p²=p. We use only the real line of multiples of P₀=J(p). It obeys P₀* = P₀, P₀ ∗ P₀=P₀ and

    B(P₀,P₀)=2b(1/4+1/4)=b.

In particular there is no factor two in the exponent. The real profile for moment P₀ has signed part A_I J(cos(vt)+I sin(vt)) for lengths divisible by 2π/v. In matrix coordinates the two diagonal characters are e^{ivt} and e^{-ivt}. Testing at v retains diag(1,0). The angular autocorrelation at a lag l contains the factor cos(vl).

If b=0 stop. For b>0 use the **scalar symmetric** matrices D with widths bD_ii, off-diagonal moments D_ij P₀, scalar columns x and [x]=xxᵀ. Keep the full ambient space in the centering and fluctuation arguments. Here are the checks for using B Chapter 8 up to the determinant law with the mechanism of C §7.3.

1. The section integration, shrink, projection and deletion comparisons B 8.38–45 use actual regular profiles, with no mixed degrees prescribed for intermediate cuts. Use C pp. 60–61 for the actual joint group. In (8.35) and (8.37) use p² there equal to B(M,M)+C_vδ² by (5). Both signs of any ambient limiting moment are available with bounded amplitude, on either side. Thus the zero-moment deletion and common-cancellation proof of B 8.46 applies, using the seminorm from B. The limits for real multiples of P₀ are independent of order. In particular the actual empty-background volumes are nonnegative.
2. The finite-width probe loss is R_t(D,x)=tV(D)−V(D[x,t]), with last diagonal t/b. Use B 8.47 with the original quantitative error. The two additional cancelling lists of (8.38) may use lengths divisible by 2π/v in the same windows [1.6 log t,1.9 log t]. For all sufficiently large t, trim a bounded amount to get lengths ≥0.09 log t. Prescribe the moments *after* that choice. Thus the lengths are still comparable to log t, the two lists have disjoint windows, and their costs are O(t^.95/log t) at the probe and O(t^−.8) at every base vertex. The mean increase O(1/log t) is summable over the steps t↦t^1.3 used there. The bounded range may depend on v. The lower and shifted upper comparisons hold for fixed-size histories.
3. In B (8.40)–(8.43), the real diagonal calculation is unchanged. Choose the initial incident windows of common length L divisible by 2π/v. Use the same ordered gaps as B. Shaved windows in layer outputs need no divisibility. Integrated over an addition at i, the mixed degree gained on i→j is p_j ∗ Δp_i* in that order, with p_j=M(P_j)*. Indeed the translated reversed wave gives ρ(a)e^{-iva} R_k p_j on removal at (a,k), and integration against the layer gives the convolution with the moment of its profile increment. The constant angular part vanishes. The actual shifts are taken at a sample in each layer as in B. At fixed L all relevant integrands are uniformly continuous on the compact supports, so choose the layer mesh, shrink and slope truncation errors at most 1/L as there. Before dividing by b the diagonal telescopes to ΔE at the one endpoint, equal to b Δ|x_i|²+O_v(1/L) by (5), including on the negative traversal from the original wave to angular cancellation. Thus the rank-one increment is ±[x] up to O_v(1/L), with errors in a fixed finite-dimensional ambient space.
4. **The radial change of units has a phase.** In B p. 544 a base-to-base edge is multiplied by ε on scaling back all base vertices. This leaves the law of the increments divided by the time step ε/t independent of ε. On each incident edge of the endpoint loss, however, the window moves by 2 log ε and the moment is multiplied by exp(−2iv log ε). Use a segment of length c>0 and let N be the number of steps, so ε=ct/N. At fixed L and fixed initial effective probe width t, take

       N = ⌈ct exp(kH/2)⌉,    k→∞,   H=2π/v.

   The factor tends to one since N/(ct exp(kH/2))→1. This subsequence is unbounded, so the maximal partial sum and individual increment bounds in B p. 546 still hold. Require also phase error ≤1/L. In every ambient coordinate stop at the thresholds there. The total amplitude stays bounded on stopped histories, the forward endpoint bounds persist and the fixed-size comparisons of item 2 apply to the desired limiting column. This step does not assume an unphased radial scaling rule on individual rows. Only the simultaneous scaling of the base and the stated phase adjustment of the incident endpoints have been used.
5. The two Fatou comparisons of B p. 546, with the negative segment first shifted down, give for R=lim R_t

       V(D+c[x])−V(D) = ∫₀ᶜ R(D+s[x],x) ds.

   The two-probe inequality (8.44) gives monotonicity of R in all positive directions by the same formula. Every real positive semidefinite direction is a sum of real column squares. The backward difference is squeezed by the sums of losses at the two endpoints. Lower semicontinuity of the increasing supremum of continuous R_t gives the additive left differential. Neither complex directions nor a choice of quaternionic phase at a vertex is needed. The finite projection proof of (8.45) uses effective widths, ranks, regularity and exhaustion before the centering. For these profiles take shrinks by shortening intervals and uniformly decreasing the heights. The positive scalar margin and continuity on the interiors give strict inclusion. This yields (8.45) for the centered scalar matrices as well.

Now apply the propagation in G′ Lemma B.3, or B §8.14 with the scalar Taylor germ instead of integer repetition:

    V(D) = [u₁⋯u_m] det(1+diag(u_j)D)^b,       D≥0.

For precision, use the propagation argument *after* the derivative identity, with q=1 over ℝ. Expansion about u=0 gives a polynomial coefficient for every real b. The last scalar variable w contributes the factor (1+wt/b)^b and changes the old matrix to D−w[x]/(1+wt/b). The coefficient therefore has the deletion and derivative identities of the cited propagation proof. The projection inequality B (8.32), secant, separate convexity, split-product, large-width loss and three-vertex comparisons used there are exactly items 1–5 above. The induction uses the two-vertex case, attachment of a leaf with sufficiently large diagonal, then the general positive rank-one segments, with closure by continuity. No pivot is repeated b times. On the all-ones matrix the coefficient is b(b−1)⋯(b−m+1), necessarily nonnegative. If b were nonintegral take m=⌊b⌋+2, a contradiction.

## 6. Scope and checks

At a point a of Re s=1, write the principal part of the log derivative as n/(s−a) with n a nonnegative integer. Integrate the holomorphic remainder on a small disk. The resulting exponential times (s−a)^n differs from the right branch by a nonzero constant on the right part of the disk. Normalize by this constant. Overlaps of disks centered on the line have a nonempty open right part whenever they intersect, by orthogonal projection and a small displacement. The identity principle glues all disks at once.

Lean in Scratch15/Sideband.lean checks phase correlation, retention of one diagonal, rejection of the opposite diagonal over any whole-period window and the logarithmic rescaling subsequence. LineGerm.lean and LineGlue.lean derive the whole-neighborhood statement with orders from the **hypotheses** of nonnegative falling factorials, the right branch, the meromorphic log derivative agreeing near 2 and the principal parts on the line. SideCheck.lean checks eleven declarations (propext, Classical.choice, Quot.sound). Neither the external results nor the derivation of falling-factorial nonnegativity for arithmetic waves is formalized here. sideband15.py tests the Haar first moment, lag, projector, ordered product and fixed-period identities on 2,000 examples, the phase choice and deliberate quarter-turn misalignment on 2,000, and 24 lattice combs. In the combs a pair of equal weights at ±v gives weight b in the test. Fractional b examples fail the determinant sign, as expected for models without a section law.

The argument uses exponentials of modulus one. For a putative pole with real part −a<0, directly inserting e^{at} would break both the bounded-amplitude mesh and the star rule. Even accepting this line argument, local-to-global-residues.md still requires integrality at those poles.
