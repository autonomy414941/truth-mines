# One electric sign on compact truncations with several inner ends

w-8c2f. Companion to weighted-electric.md. This is the analytic boundary
argument, kept separate from construction of the graphs. It only needs
the scalar inequality with **one** sign of the divergence. In particular
one cannot apply the usual charged positive mass theorem as a black box.
Exhaustion is by compact hypersurfaces, and a Fredholm index gives a
nonzero spinor. No bound for an inverse on varying domains is needed.

## 1. The boundary form

Let (M,h) be a compact connected oriented Riemannian three-manifold with
spherical boundary components, one outer and any finite number inner. Use
a spin structure, complex rank two spinors and skew Hermitian Clifford
multiplication c with c(v)²=−|v|². All metrics and fields here are smooth.
Let e be a real one-form, also denoting its metric dual, and put

    P=Scal(h)/2−|e|²−2 div e ≥ 0,
    ∇ᵉ_i=∇_i+c(e)c_i/2,          Dᵉ=D+c(e)/2.

The second operator is the Clifford contraction of the first. Use s for
the outer pointing normal on the outer sphere and for the normal pointing
into M on each inner sphere. Let H_s=div s and

    q_s=H_s/2+e(s),                A_s=D_s−q_s,

where D_s is the intrinsic surface Dirac operator with Clifford action
c(s)c(X) on tangent vectors. For the outer normal to a Euclidean ball
the constant ambient spinors have D_s eigenvalue 1 on its unit sphere.
The integrated identity is

    ∫ ( |∇ᵉχ|² + P|χ|²/2 − |Dᵉχ|² )
                = ∫_out Re〈χ,A_s χ〉 − ∑∫_in Re〈χ,A_s χ〉.                  (1)

In fact the extra terms in |∇ᵉχ|²−|Dᵉχ|² compared with the ordinary
difference are |e|²|χ|²/2−e·∇|χ|² by anticommutation. Apply the
Schrödinger–Lichnerowicz formula and use
∇_s+c(s)D=D_s−H_s/2. This computation also fixes the sign at an
inner end. In particular on a cylinder with e=dσ outward, a parallel
spinor for ∇ᵉ has length proportional to exp(σ/2).

## 2. Producing a nonzero spinor

At each inner end choose a smooth scalar p with ∫p²<4π for its actual
boundary metric. Require the trace of χ to be in the positive spectral
subspace of D_s−p there. On the outer end take the negative spectral
subspace of D_s **plus one positive eigenspinor** of eigenvalue λ. Then
there is a nonzero smooth solution of Dᵉχ=0.

Here are details of the index assertion. For any metric on a spin
two-sphere Bär's eigenvalue bound gives λ₁² Area≥4π for the first
absolute Dirac eigenvalue, with no kernel. See for example Karpukhin,
Métras and Polterovich, Dirac eigenvalue optimisation and harmonic
maps to complex projective spaces, Theorem 3.2, or Bär's original
estimate. No D_s−t p, 0≤t≤1, has kernel. Otherwise take the conformal
metric (t²p²+δ) times the induced metric, with δ>0 small. For the spinor
transformed with conformal weight −1/2 the Dirac image is multiplication
by tp/√(t²p²+δ). This contradicts the eigenvalue bound since the new
area is <4π.

Use the ordinary spectral boundary problem for the three-dimensional
Dirac operator. With only negative outer and positive inner subspaces
of D_s the problem is self-adjoint because c(s) interchanges the two
spectral signs. Its index is zero. The normal pointing into M gives
adapted principal tangential symbol equal to that of D_s on the outer
end and −D_s on an inner end. A scalar zeroth order change in the
tangential operator preserves this symbol. The spectral conditions are
elliptic and give smooth solutions. The index does not change on replacing
D by Dᵉ and deforming the inner spectral operators by −t p without kernel.
For clarity the trace spaces vary continuously in H^{1/2}. One may use the
sign formula integrating (A−iu)⁻¹ over u∈ℝ for the difference of two
signs. The resolvent identity gives an integrable bound C|t−t'|/(1+u²)
in H^{1/2}, using the uniform spectral gap and equivalence of fractional
graph norms on the compact parameter interval. Here the norms follow
by interpolation from the uniform first-order elliptic estimate. Nearby
ranges are then identified by the usual close-projection isomorphism,
extended to H¹ by a trace right inverse. These are ordinary Fredholm
problems on a compact manifold. See Bär–Ballmann arXiv:1101.1196,
in particular Theorems 1.12, 1.15, 1.18 and 8.14. Adding the outer
one-dimensional space increases the index by one, proving the assertion.
The statement does not require vanishing of the adjoint kernel.

There is the following slightly more general choice. It is enough for
D_s−t p to have no kernel for 0≤t≤1. If there is a first kernel at
t=1 just use t<1 arbitrarily close to one, allowing a small error in
the inner flux below. One can also replace q_s by any smooth majorant
p with the required spectrum.

## 3. Exhaustion lemma

Here are sufficient conditions, stated explicitly to keep track of the
two orders of limits. Take a family of such manifolds, with outer
parameter R→∞ and inner parameter ε→0. One can always take ε as small
as needed after fixing R. The fields h,e,P now depend on the parameters.
All estimates stated as uniform on a region are for sufficiently large
R and small ε, allowing a smallness condition on ε depending on R.

* On the outer end use coordinates (σ,ω) with σ₀≤σ≤log R, ω∈S².
  The metrics are uniformly equivalent to dσ²+dΩ², where dΩ² is the
  unit sphere metric, and e(∂σ)≤1+δ for a fixed small δ>0. Assume on
  the outer boundary

      q_s=1+O(R^(−1−a)),        λ=1+O(R^(−1−a)),         a>δ.              (2)

  Here λ is one positive eigenvalue as in §2. A C² error O(R^(−1−a))
  from the unit round sphere suffices for λ. Indeed use the symmetric
  orthonormal frame identification on spinors for nearby metrics and
  apply the new operator minus 1 to a round eigenfunction. The L²
  residual is of that order, so the spectral theorem gives the claim.
* On each inner end either the boundary term has q_s≤p for a choice
  in §2, or q_s≤p+Cε^b with b>0. In the second case assume a collar
  from a fixed section to the boundary of the following kind. Either
  it has bounded coordinate length, h uniformly equivalent to a fixed
  product there and e bounded, or its inward parameter ρ has length
  at most |log ε|+O(1), again with product equivalence. In the latter
  case assume e(∂ρ)≤δ₁<b after moving the fixed section sufficiently
  far down this end. One may take positive δ₁ arbitrarily small if
  the limiting inward component is nonpositive.
* Between the fixed sections take a common compact connected region
  with metrics uniformly equivalent to a smooth metric and e bounded.
  For taking final local limits assume smooth convergence after passing
  to a subsequence on compact subsets of the exhausted interior,
  using consistent identifications. For the inner estimates alone these
  uniform bounds between fixed sections may depend on R.

Then after choosing ε=ε(R) small enough and normalizing solutions of
§2 on a fixed outer shell there is a nonzero ∇ᵉ-parallel spinor in the
smooth connected interior limit and P vanishes there.

To prove this let I be the nonnegative integral on the left in (1)
for a solution, and let X² be the squared L² norm of its full outer
trace. For a coordinate direction v the norm u=|χ| satisfies

    |v(u)−e(v)u/2| ≤ |∇ᵉ_v χ|.                                             (3)

Use it weakly at zeros, or restrict to lines where absolute values are
absolutely continuous. In the compact middle region all fixed inner
section squared norms are ≤ C_R(X²+I). In fact (3) controls an H¹
norm by a constant times the L² norm plus √I. If the L² estimate with
the outer trace failed, renormalize to unit L² on the fixed truncated
region ending at R. Rellich and the trace theorem would give a unit
nonnegative limit with zero trace there and |du|≤C_R u. This last
inequality passes by testing against compactly supported vectors, or
by weak closedness of the corresponding convex cone for (u,du) and
the vanishing error. It forces zero by one-dimensional Gronwall on
almost all inward lines starting on the outer face, then through
overlapping coordinate boxes. This is a contradiction. In this argument
one can use only a fixed background metric and uniform equivalence.

Apply (3) along the inner collars in the second case, using the fixed
angular measure. The squared boundary norm is bounded by

    C_R ε^(−δ₁) (1+|log ε|)(X²+I),

by the scalar integrating factor and Cauchy–Schwarz, with the bounded
length version even simpler. Thus all inner errors sum to at most
o_R(1)(X²+I) as ε→0. For the first case there is no error. Orthogonality
of the outer spectral subspaces and (2) bound the outer term by
C R^(−1−a) X² regardless of the negative component. Consequently (1)
gives, choosing ε small enough first,

    I ≤ C' R^(−1−a) X².                                                    (4)

In particular X is nonzero, since otherwise the parallel spinor of
zero trace would be zero everywhere.

On the outer cylinder let U(σ) be the L² angular norm of u for the
fixed round measure. Integrate (3) backwards, using
U'≤(1+δ)U/2+‖∇ᵉ_∂σ χ‖. Uniform equivalence and (4) give on a fixed
unit shell inside that cylinder

    U(σ) ≥ c R^(−(1+δ)/2) X − C√(log R) √I
         ≥ c' R^(−(1+δ)/2) X.

The lower bound uses only e(∂σ), not an operator norm bound for e on
all directions. After normalizing by the actual L² norm on this shell,
I→0. On compact connected patches containing the shell the same Rellich
argument works for the spinors using smooth convergence of connections.
Indeed an unbounded L² norm would give after further normalization a unit
parallel limit zero on the shell. Thus there are uniform local H¹
bounds, and a diagonal subsequence converges locally in L² to a
parallel spinor of unit norm on the shell. One can fix the spin
structures on an exhaustion, passing to subsequences if needed.
Parallel transport gives nonvanishing throughout the connected limit.
Local smooth convergence of P and (4) now imply P=0 there. This proves
the lemma.

## 4. One inner test and a pointwise equality consequence

A simple sufficient inner test is ∫(q_∞)_+²≤4π for the limiting
sphere data, if h and q_s there converge uniformly at rate O(ε^b) in
fixed coordinates. Indeed if this inequality is strict one can take
a smooth majorant and there is no error. At equality choose p approximating
(q_s)_+ uniformly within O(ε^b), then decrease it by a multiplicative
factor 1−Cε^b to force strictness of the integral. Smooth approximation
is by ordinary compact smoothing or the regularized positive part. This
gives the second alternative of §3, also when the limiting operator
has kernel. A long collar needs its stated additional bound in this
case. For instance if the limiting mean curvature is zero and e(s)
is nonnegative with product-orthogonal limiting normal direction, the
inward bound is automatic. It is not needed if the inequality is strict.
Under conformal change (6) of weighted-electric.md the potential q_s
scales by exp(−a), so its squared integral is unchanged.

For the data of that note take h here to be h̄ there. Vanishing of the
defect under (4)–(5) there with 0≤n/m≤1/2 gives L=0, V=0. In the
notation of weighted-electric.md one then has

    dR=2Rn C,      dn=(R−1−n²) C,      d(2Rn²−R²+2R)=0.                    (5)

For the second identity use KB=−|B|² C and
E=(R/2)(1−z²)C. The last identity follows by differentiation. In
particular if n→0 at an inner end, R has a continuous limiting function
on its connected sphere and all limiting points are realized, this
function is constant there since it satisfies a fixed quadratic.

At a rotating component R=2/(1+ψ²) at both poles. Equal R gives equal
ψ² and hence zero individual period of Θ₀ in connected-horizon.tex by
the meridian formula there. At a nonrotating component the same
conclusion needs a different argument. The tangential two-form relation
on the graph is P=−c ℂ, since U=−c C, with P in this sentence denoting
the form dA/2 of linear-dilaton-current.md. The form P is exact. If
integrals of ℂ have bounded total variation on approaching sections,
c→R_H β uniformly implies R_H β ∫ℂ=0 by integration and Stokes.
Here β is the constant twist on that horizon, R_H>0 and ∫ℂ=4π times
the component Komar mass. Again the individual period vanishes. These
arguments require control at the inner ends but no axial extension
through the exterior.
