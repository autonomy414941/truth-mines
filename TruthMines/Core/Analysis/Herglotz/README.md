# Herglotz–Bochner representation on finite-dimensional integer lattices

The classical positive-type representation theorem on the discrete
abelian group `d → ℤ`, for an arbitrary finite coordinate type d.
The dual torus is Mathlib's native `UnitAddTorus d`, and the characters
are the native multivariate Fourier monomials `UnitAddTorus.mFourier`.

## Main theorem

For every complex-valued function φ on the lattice, the theorem
`herglotz_bochner_lattice` asserts
$$
  \varphi\text{ is of positive type}
  \iff \exists!\,\nu\text{ a finite positive Borel measure on }
          \mathbb T^d,\qquad
  \varphi(k)=\int_{\mathbb T^d}\chi_k(z)\,d\nu(z)
  \quad( k\in\mathbb Z^d).
$$
Here positive type is the existing Core `CompactHarmonic.IsPositiveType`
on the multiplicative wrapper of the additive lattice. In particular,
every finite matrix with entries φ(x_j−x_i) is positive semidefinite.
The representing measure is the actual native `MeasureTheory.FiniteMeasure`,
not a finite atomic surrogate, density assumption or family of
abstract moments. Neither positivity of φ(0) nor a normalization
condition is imposed; the zero measure is allowed.

The classical theorem for arbitrary locally compact abelian groups is
more general. This theorem is its complete finite-rank integer-lattice
case, not a claim of the general Pontryagin duality theorem.

## Proof

Let the finite box of lattice points be `d → Fin (n+1)`. Write B
for the box and χ_x for the corresponding native torus monomial.
The normalized polynomial
$$
 P_B(z)=\frac1{|B|}\sum_{x,y\in B}\varphi(y-x)\chi_{x-y}(z)
$$
is real nonnegative by the actual finite positive-semidefinite Gram
matrix (with character weights). Thus it gives a genuine positive
measure with density against normalized product Haar measure.

By orthogonality of the monomials, its k-th Fourier moment equals
$$
  \varphi(k)\prod_{j\in d}\frac{(n+1-|k_j|)_+}{n+1}.
$$
The exact count is proved by a product of one-axis displacement
bijections, not assumed. At zero displacement the total mass equals
φ(0); for each fixed k the overlap fractions tend to one. Compactness
of the fixed-mass family of finite measures on the compact torus
gives a weak cluster point with precisely the original moments.
Uniqueness uses Mathlib's dense span of multivariate Fourier monomials
in the continuous functions, extending equality of integrals to all
continuous tests and then using native finite-measure extensionality.
Conversely the Fourier moments of a positive measure give genuine
positive-semidefinite Gram matrices by integrating squared norms of
finite linear combinations of characters.

## Modules

- `BoxCount.lean`: exact displacement counts and overlap limit.
- `Moments.lean`: native lattice moment transform, its injectivity,
  positivity for measures, and character orthogonality/weak-continuity.
- `Fejer.lean`: genuine nonnegative finite Fejér polynomial, associated
  finite measure and exact overlap-weighted moments.
- `Representation.lean`: compactness, weak limit and the full
  positive-type/unique-measure equivalence.

## References and previous formalizations

The classical integer theorem originates in G. Herglotz,
*[Über Potenzreihen mit positivem, reellen Teil im Einheitskreis](https://archiv.saw-leipzig.de/saw-archive/publikationen-quellen/publikationen/berichte-ueber-die-verhandlungen-der-koeniglich-saechsischen-gesellschaft-der-wissenschaften-zu-leipzig-mathematisch-physische-klasse-bd-1/berichte-ueber-die-verhandlungen-der-koeniglich-saechsischen-gesellschaft-der-wissenschaften-zu-leipzig-mathematisch-physische-klasse-bd-63/ueber-potenzreihen-mit-positivem-reellen-teil-im-einheitskreis)*,
Ber. Verh. Sächs. Akad. Wiss. Leipzig 63 (1911), 501–511.
W. Rudin, *[Fourier Analysis on Groups](https://onlinelibrary.wiley.com/doi/book/10.1002/9781118165621)*,
Interscience (1962), §1.4, gives Bochner's theorem on locally compact
abelian groups. Also see C. McMullen's
*[Ergodic Theory](https://people.math.harvard.edu/~ctm/papers/home/text/class/notes/ergodic/course.pdf)*,
Appendix A, Theorem A.2 (one-dimensional Herglotz); the product-box
proof here treats arbitrary finite rank.

Mathlib already supplies the native `UnitAddTorus.mFourier` monomial
family, orthogonality, the dense span, weak finite-measure convergence,
and compactness of norm-bounded finite positive measures on compact
spaces. Core's group positive-type predicate and compact-group Bochner
Fourier decomposition on the compact group itself are used or
distinguished, respectively. The lattice representation on the
compact dual is missing from the pinned Mathlib and existing Core.
It supplies reusable spectral-measure infrastructure for stationary
lattice correlations and spectral domination.

External prior formalizations include TauCeti's
*[Herglotz documentation](https://taucetiproject.org/docs/TauCeti/Analysis/Bochner/Herglotz.html)*,
which states the Z theorem and identifies it as a specialization of
`isPositiveDefiniteSub_iff_exists_pontryaginMeasureTransform_eq` for
discrete groups. Its
*[functional analysis roadmap](https://taucetiproject.org/structure.html?area=math.FA)*
also reports the full locally compact abelian Bochner theorem,
including uniqueness. These public scopes were checked, not
independently rebuilt. The present chapter independently formalizes
the complete integer-lattice case using Mathlib's native unit torus
rather than an external Pontryagin dual infrastructure. It does not
claim external novelty, priority, or stronger scope than these
general theorems; no external source code or dependency is used.
