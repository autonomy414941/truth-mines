# Closed statements and proof obligations

Arithmetic and finite-field handoff by w-3f6c. The accompanying statements use the actual geometric Galois action, projective models, pullbacks and fixed spaces. Each file elaborated separately against the project core. A closed proposition is only a target. Elaboration checks its meaning and types to the extent enforced by the definitions. It supplies **no proof of the proposition**. The research arguments are in the linked mathematical notes. None of the conjectural statements below is asserted as an axiom.

## 1. Why the restriction test is sufficient

Let $k$ be a number field or a finite field. Let $X$ be a smooth projective geometrically integral $m$-fold, $G$ the Galois group of a finite extension $L/k$, and
\[
       V_c=H^{2c}(X_{\bar k},\mathbf Q_\ell(c)),\qquad
       A_c\subset V_c^G
\]
the coefficient-field span of the cycle classes of codimension $c$ defined over $L$. Write $d=m-c$. The statements called **Detects** use this test:
\[
    0\ne x\in V_c^G\ \Longrightarrow\
      \exists\, i:B\hookrightarrow X_{\bar k}\text{ irreducible closed},
       \quad\dim B=c,\quad i^*x\ne0.                              \tag{1}
\]
The twist is immaterial for the nonzero restriction. In (1) the dimension is $c$, **not** the codimension. After testing complementary degrees the direction of the implication for cycle surjectivity is as follows.

* The trace of the top restriction is precisely pairing with the cycle $[B]$. For a possibly singular $B$, pass to the reduction, take a dense smooth open and use compact supports. Both degrees $2c-1$ and $2c$ vanish on the complement of smaller dimension. Thus the top cohomology is one-dimensional with the usual trace. The nonzero condition is exactly a nonzero pairing.
* A finite-type closed subvariety over $\bar k$ descends to a finite extension of $L$. Taking the trace of the cycle multiplies its pairing with $x$ by the extension degree, which is nonzero in $\mathbf Q_\ell$. Consequently (1) gives an injection $V_c^G\hookrightarrow (A_d)^*$. Applying both degrees yields
  \[
    \dim V_c^G\le\dim A_d\le\dim V_d^G
                     \le\dim A_c\le\dim V_c^G .
  \]
  They are equal. This proves rational Tate for both degrees, with a perfect pairing on the two fixed spaces. In middle degree a single test suffices. Degrees above dimension have zero cohomology.
* Conversely, if the algebraic classes span and the complementary fixed spaces pair perfectly, (1) follows by selecting a component with nonzero pairing. Reductivity on all cohomology is sufficient for this perfectness. The argument applies also when Frobenius is known semisimple just at eigenvalue one on the two relevant twists.
* In finite characteristic the right kernel of the pairing with fixed vectors in the dual is the image of $F-1$ on the original space. Thus perfectness on fixed vectors rules out Jordan blocks of size greater than one at one. The fixed dimension equals the rational rank of the intersection matrix, since integer intersection numbers have the same matrix rank after extending rational scalars. This is the numerical cycle rank. In the trace formula purity prevents any other degree contributing at $s=c$, so the same rank is the pole order. The statement targets this conclusion through the geometric test (1). It does not contain a new formal construction of a zeta function.

For the Dwork mirror use the projective finite quotient, which may be singular. The invariant cohomology of the smooth cover is its rational cohomology by finite pushforward and averaging. The induced complementary pairing is perfect on group invariants, and the trace differs from the quotient trace by the degree of the cover. Images of complementary cycles give the same test, by proper pushforward and projection formula. Products use the independent finite quotient in each position. This argument makes no assertion about a crepant resolution at a bad prime.

## 2. What the declarations quantify over

The base constructions use `geometricScheme`, `twistedGeometricCohomology`, `cohomPullback`, the actual cyclotomic action for integral cohomology in the section statement, and `ProjectiveSpace.scheme`. The fixed subgroup acts on the base change to an algebraic closure. If an abstract finite-index subgroup is not closed, its closure is closed of finite index and hence open. Fixed spaces for it agree by continuity. Thus the finite-index quantifiers include all finite extensions without silently requiring all abstract finite-index subgroups to be open. At residual characteristic $p$ the nonzero-image condition on $\ell$ excludes exactly $\ell=p$.

The homogeneous projective zero sets carry the reduced structure. For smooth hypersurface equations the projective Jacobian test ensures this is the usual scheme. For the cyclic covers the Veronese coordinates are $z$ and **all** the monomials of the weight $b$ in the base variables. The homogeneous equations are all those vanishing on the image of the affine equation over an algebraic closure. That cone is closed. The coordinate ring is integral over its Veronese subring, and its projectivization is unchanged by this Veronese. Smoothness of the branch and invertibility of the cover order ensure a smooth cover with this reduced model. Full products use successive scheme pullbacks over the base, with the empty word giving the base point.

A rank written with `Module.finrank` requires the usual finite-dimensionality theorem for the étale group. In particular positive rank conclusions in the files cannot be satisfied by the infinite-dimensional zero convention for that function. The dense-trace file additionally builds finite-dimensionality into its characteristic-polynomial comparison. Projective equations use all independent homogeneous monomials or the literal sparse polynomial in the stated variables. No subvariety, projector or Galois action is chosen by an arbitrary predicate on a vector space.

The following names after each heading are local to the corresponding result namespace. They are closed without a supplied proof argument.

| Statement family | Main declarations under `Claim` | Mathematical content |
|---|---|---|
| Hermitian reductions | `everyOddLift`, `refinement` | The actual wild class, its full endomorphism span in odd dimension, and simultaneous refinements in all dimensions |
| Explicit circuits | `individual`, `mixed`, `reductions`, `quinticPair` | Full rational and integral support generation on all powers over every extension and density-one detection over finite fields |
| Odd congruences | `explicit`, `mod180`, `integral`, `index` | The three-place and prime-length criteria, all quintic coefficients in dimensions 3, 5, 7, 9, support generation with planes and a separate integral obstruction |
| Orthogonal congruences | `threePlaces`, `mod900`, `mod44100`, `reductions` | Explicit cases in every even dimension and an eight-member family. Arbitrary lengths over odd-degree fields, the unrestricted-extension range, and a prime-density lower bound |
| Nodal sections | `simultaneousTate`, `finiteProbes` | All homogeneous coefficients over the rationals, integral as well as rational ambient middle fixed line, and one fixed plane-containing comparison equation for every modulus |
| Prime-cover towers | `numberFields`, `finiteFields` | Any smooth geometrically integral projective base of dimension at least two. Single-cover equivalence and mixed-power implication for all sufficiently large distinct primes with the required ordinary orbits in finite characteristic |
| Scroll covers | `modulus91`, `reduction7` | All powers of the actual two-chart model in the 22-entry congruence class over every number field and of the explicit surface over seven |
| Prime covers | `numberFields`, `finiteFields` | Every independent branch coefficient, every rational basis of every number field, all allowed residue patterns, all words and extensions in the rational detection test |
| Wild hypersurfaces | `numberFields`, `finiteFields` | Congruence refinements in the odd list plus quintic fourfolds, every prime, the field-degree obstruction for threefolds, and asymptotic all-word detection for unrestricted odd degrees of cohomology |
| Orthogonal surfaces | `surfacePowers` | Raw powers with all coefficients and every prime over the prescribed field, and over arbitrary extensions below the determinant thresholds |
| Tame powers | `congruencePowers` | General even hypersurfaces for the signed list and prime criterion, with the prescribed and all-extension quantifiers kept separate |
| Sparse pencils | `numberFields`, `finiteFields` | Both arithmetic sampling rules and the finite-field lower limit, including the sign loss in odd degree |
| Dwork mirrors | `arithmeticProduct`, `finiteFieldPowers`, `productTate`, `finiteFieldProductTate` | Polynomial-coordinate Zariski density on actual cohomology, the explicit normalized sextic quotient polynomial over five, fixed ranks of its tensors and geometric detection on products |
| Full sextic | `stableSexticRank`, `finiteFieldTate`, `twoFullFourfolds` | Stable rank 1171 over one finite extension for every prime, prime-field density and individual examples over five and nineteen |
| Full products | `numberFieldProducts`, `finiteFieldProducts`, `certifiedNumberFields`, `certifiedFiniteFields` | All words of full sextics in all degrees, the pair 13,17 and its simultaneous progressions, and all powers of the indicated fibers over 31 and 97 |
| Universal Frobenius choices | `universal` | Single choices of actual representatives on the number field before all smooth projective varieties, arbitrary initial precision, ordinary and generalized fixed spaces on every power and twist |
| Frobenius transport | `uniformCut` | An actual arithmetic Frobenius condition on the integral closure at each marked place, prescribed finite agreement, failure of every finite cut at unbounded primes and success of two places with other lifts |
| Dense trace | `denseComparison` | Semisimple restrictions at two distinct primes on distinct hypersurfaces, a dense set of matched characteristic polynomials and failure on a product of two matched elements |

**The integral support formulation.** In the circuits and in the plane part of the odd congruences the targets identify the whole integral fixed submodule and rational fixed space with spans of actual classes supported on smooth geometrically integral subvarieties over the original field. To see the meaning of this encoding take a smooth closed immersion $Y\subset X$ of codimension $c$ and work over the algebraic closure. The open complement itself is among the test maps whose images avoid $Y$, and all such maps factor through it. By localization and purity the resulting kernel in degree $2c$ is the image of $H^0(Y,R(-c))$ by Gysin, for $R=\mathbf Q_\ell,\mathbf Z_\ell$. In the integral case one can use continuous cohomology, or pass to inverse limits using finiteness at each level on the complement, the ambient variety and the support. Geometric integrality gives exactly the scalar span of the fundamental class after twisting. The supplied plane produces smooth integral upper classes over the ground field, including points. The unrestricted class uses complementary detection instead, since geometrically integral zero-dimensional supports over $\mathbf Q$ would require rational points. The index claim uses smooth supports only for curves on the threefold, where a geometrically integral complete intersection gives the upper bound. Its mathematical divisibility proof applies to every curve.

For the tower equivalence the simultaneous detection version imposes perfectness on the old fixed spaces as well as surjectivity. The new matching spaces have perfect invariant pairings, and the old summand is self-adjoint by pullback and normalized pushforward. Thus both directions preserve perfectness even if the original base has no known semisimplicity theorem. In the finite-field declaration the base equations are mapped under an actual field embedding. The two modular power tests say that the subgroups generated by the two cardinalities and the residue characteristic agree and have odd order. The large-prime threshold absorbs both the fixed bad primes and the leading-term inequalities, independently of all branch multipliers. In the scroll declaration unused padding in the coefficient table affects neither the congruences nor the equations.

The dense-trace sample is **not asserted to consist of actual Frobenius lifts**. The transport statement does require genuine lifts. In the finite-field quotient polynomial the arithmetic and geometric conventions give reciprocal spectra, equal as multisets by the orthogonal pairing. The exterior-power and product arguments use the geometric convention in the papers.

## 3. What remains for formal packaging

Several underlying constructions are much larger than the closed declarations. A proof of any of the positive statements needs the bridge from the project's geometric cohomology to the comparison, purity and functoriality theorems used in the arguments. In particular (1) needs the top-degree trace, cycle and projection formulas and duality. The ambient section target instead asks for equality of actual pullback ranges, with comparison at integral coefficients also needed.

The principal independent proof obligations are as follows.

1. **General Galois machinery.** Compact specialization through a finite Frattini quotient, finite-cover counting, compatibility of good polynomials, finite relation lattices, maximal tori, Lie root spaces, comparison on finite extensions, and finite-image constituents. The transfer arguments only use Chebotarev in a single coefficient topology at a time.
2. **Local geometry.** Nearby cycles at a transverse node with its unramified factor, potential good reduction after weighted transformations, tame descent the two wild quartics and the uniform Hermitian model. For the explicit congruences one also needs the cyclic permutation lemma, the comparison of rational forms at two local subgroups, and the reflection argument. The new wild examples need both the field-of-definition calculation and the translation-invariant cone computation.
3. **Tensors and cycles.** Integral lattice generation for the general linear, symplectic and orthogonal invariants, the role of signs, and interpolation by Frobenius correspondences. The proof on the finite quotient also needs the transfer argument above. The exact Hilbert-scheme criterion and the integral mod-two obstruction on surface powers are additional mathematical results outside the closed surface declaration.
4. **Special families.** For the full sextic products the geometric comparison on the character summands, constant factors, special linear and orthogonal Lie calculations, determinant cycles and the common multiplicity controls are essential. The finite tables alone do not supply those facts. For the cyclic covers the determinant weight matrix and the rank-one exterior-power transfer take the place of those special-family comparisons.
5. **Towers and their explicit surface.** The arbitrary-base result needs the two Chern numbers, the transverse local Fermat calculation, the connectedness field of the old cohomology and the alternating crystalline determinant, with torsion canceled on character orbits. The scroll uses two individual characteristic polynomials reconstructed by finite resultants and a coefficient-field transitivity argument on irreducible summands.
6. **Simultaneous Frobenius generation.** The algebraic-group calculation needs vanishing of additive quotients by the local de Rham argument and class field theory, then maximal tori in the original groups. The countable simultaneous choice requires finite presentation and a full-measure intersection. The semisimplicity hypothesis only shortens a test to two places in the connected setting.
7. **Negative targets.** For dense trace and genuine Frobenius transport the topological lemmas and their arithmetic realization both matter. A matrix example in isolation would not prove either target.

The scripts are exact checks of the stated auxiliary computations. They do not verify transcendental comparison, arithmetic monodromy, algebraicity of the geometric correspondences, or the claims in the declaration table. Verification of the ordinary arguments, choice of a package and any project review remain separate from this handoff.
