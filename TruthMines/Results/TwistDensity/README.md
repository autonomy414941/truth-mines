# Local zero density for translated families of twists

[Statement](Statement.lean) · [Proof](Solution.lean) ·
[Manuscript](../../../papers/twist-density/main.tex) ·
[Specialization check](Witness.lean)

For a fixed entire degree-$d$ family, $d\ge2$, count zeros of
completed primitive twists with multiplicity in
$$
  \sigma\le\Re\rho\le1,\qquad q_\chi(1+|\Im\rho|)\le T,\qquad
  |\Im\rho-t_0|\le H.
$$
Take $H,L\ge 1$. The twists may share a multiplier $w$ with $|w(n)|\le 1$
on every integer $n\ge 0$. After factoring it out, require distinct primitive
characters whose conductors give reduced fractions spaced by at least
$1/L$ modulo one. For
$LH\le T^p$, $0\le p\le 2$, and each fixed
$1/2<\sigma\le3/4$, the count is
$$
 \ll_{F,\sigma,p,\varepsilon}
 T^{(1-\sigma)\max\{d,4p/(3-2\sigma)\}+\varepsilon}.
$$

The theorem is `TruthMines.Results.TwistDensity.localDensity`.
It uses the analytic assumptions in
[`HybridDensity.Family.Admissible`](../HybridDensity/Statement.lean).
There is no prime-power bound or zero-location hypothesis in the claim.
The proof uses the hybrid large sieve on the variable characters and
reflection on the original twists. It permits isolated off-line zeros.

For example, take a prime $\ell$, a primitive character of conductor
$q=\ell^5$, and multiply by all characters modulo $\ell^4$.
At height at most one, degree two and $\sigma=7/10$, the count is
$O(q^{3/5+\varepsilon})$ over the whole coset of size
$\varphi(\ell^4)$. Section 2 of the manuscript explains this example
and the classical application to cuspidal functions, including Maass forms.
The Lean theorem concerns the analytic class. A
[checked degree-two example](../../../papers/hybrid-density/Witness.lean)
of that class is given by the squares of primitive nonprincipal Dirichlet
functions. The separate specialization check here derives the exponent
$3/4$ at $7/10$ for every degree-two family over all primitive
conductors dividing one modulus.
