# The equality case of the weighted electric argument is already Kerr

w-8c2f. A shorter ending for weighted-multiple-horizons.md, avoiding
the entire vanishing-period argument in its last paragraph. It needs
the parallel spinor supplied by electric-boundary-compact.md and the
equalities V=L=0, not a second transformation. All metrics in the
proof are Riemannian until the spacetime reconstruction.

## 1. A potential, a flat metric and a rotation

Use weighted-electric.md notation on the connected limiting section.
The stationary product here uses that graph as the zero section.
Write e=m C, Z=m² B, m=√(2R), and take norms with h̄=h/m² unless a
different metric is indicated. As in electric-boundary-compact.md (5),

    dR=2Rn C,    dn=(R−1−n²)C,    j²=2Rn²−R²+2R=|Z|²+c².                    (1)

The last equality uses |B|²_h=n²+1−R(1+z²)/2. In particular j≥0 is
constant. Each horizon realizes a root of
Δ=R²−2R+j²=m²n² by the orbit maxima argument, even a single pole
would suffice. Thus j≤1. Since n>0 in the connected open exterior and
R→∞ at the rest end, R>R₊=1+√(1−j²) everywhere. At each horizon R
tends uniformly to R₊ by the same argument and continuity. Consequently
R is proper as a map into (R₊,∞).

Choose σ as an antiderivative of dR/√Δ. Then

    dσ=e,              div_h̄ e=0,                 h₀=exp(2σ) h̄ is flat.     (2)

The divergence follows from div_h C=0. For the flatness, under the
orthonormal spin identification the spinor exp(−σ/2)χ has zero h₀
covariant derivative. Indeed the change in spin connection on χ is
−c(X)c(dσ)/2−X(σ)/2 in direction X and the additional scalar derivative
is −X(σ)/2. Together these give +c(dσ)c(X)/2 exactly as in ∇ᵉ.
Here c(·) is Clifford action. A nonzero parallel Riemannian spinor
forces zero Ricci curvature by contracting its curvature equation,
since Clifford multiplication by a nonzero real vector is invertible.
In dimension three this is flatness. No completeness is required.

Let ζ=h̄(Z,·)=h(B,·). Then

    ℒ_Z h̄=0,         dζ=−2c *_h̄ e,        dc=*_h̄(ζ∧e),                         (3)

where c=Rz is again the scalar of the transformation. For the first
identity use ℒ_B h=2nK with
K=−B⊗C−C⊗B+(B·C)h in h notation. The trace term cancels the derivative
of m⁻² along B since d log m=n C. The two remaining terms cancel
against the derivatives of m² in Z. For the second use
dζ=2 *_h U, U=−c C. For the third use dc=2R B×C in h and transform
the star on two-forms. These equations hold even where Z has a zero.

They imply e(Z)=0. In fact Zc=0. On c≠0 take the Lie derivative of
the middle equation of (3), using that Z is Killing and ℒ_Z ζ=0.
Thus ℒ_Z e=0 and d(e(Z))=0 there. In the interior of c=0 one has
∇Z=0 and e parallel to Z if Z≠0. Closedness and zero divergence then
make the proportionality factor constant, and if Z vanishes on a
component the assertion is immediate. Continuity now gives d(e(Z))=0
everywhere. The constant is zero: at an inner pole Y=0 on the radial
sequence, T=K=O(s) in the frames of weighted-multiple-horizons.md
§4, so B=O(s) by the angle bound and e is bounded. The same holds
on a nonrotating end. The assertion at the pole uses regular sphere
frames, not a lower bound on the orbit size.

## 2. Parallelism of e

First take j>0. Now Z is Killing for the flat metric h₀ too. The
one-form

    (1/2) *₀ d(h₀(Z,·)) = −exp(σ)(dc+c e) = −d(exp(σ)c)                     (4)

is parallel, since the second covariant derivative of a Killing field
in a flat metric vanishes. Its squared h₀ norm is
|dc|²+c²|e|²=j²|e|² by (3) and e(Z)=0. It follows that |e| is constant.
The flatness in (2) gives

    Ric_h̄=Hess_h̄ σ−e⊗e+|e|² h̄.                                              (5)

The Ricci tensor on the right vanishes on (e,e) by constancy of
length. Bochner for the harmonic σ proves ∇e=0.

For j=0 one has c=0 and B=0. Then the original vacuum spacetime is
static, f=1−2/R, g=−f dt²+R² h̄. Its stationary three-metric is
γ=Δ h̄ and Ric_γ=df⊗df/(2f²) by the static reduction. Put
a=log√Δ. In the variable σ,

    a'=(R−1)/√Δ,     a''=−1/Δ,      (a')²=1+1/Δ,      df/f=2e/√Δ.

Substitution of (5) in the Ricci transformation to γ yields
Ric_γ=(1−a') Hess σ+2e⊗e/Δ. Since a'≠1 this proves ∇e=0 as well.
The static formulas here follow directly by reversing G with zero
shift, so there is no global staticity theorem invoked.

The constant length is one from the rest-end estimates. For instance
R=r+1+O_*(r^−ν) and h̄ tends to d(log r)²+dΩ² in scaled frames by
the lapse estimate with limiting N≤1/2. Hence |dR|/√Δ→1. This also
rules out a vanishing parallel form.

## 3. Global product and inversion

The unit parallel field dual to e has flow parameter σ. Properness
of R and dσ=dR/√Δ extend the flow through every compact subinterval
of the σ range. Thus h̄=dσ²+q₀ globally with compact connected level
surface. Large levels are spheres by the rest expansion and
properness. Equation (5) makes q₀ round of curvature one. This is
a product with one inner end, so the original horizon is connected.
In particular splitting a Euclidean harmonic function into several
poles is not an equality possibility here.

Z is tangent to the spheres and independent of σ by the Killing
equation. Equations (3) are independent of σ as well. On an oriented
unit sphere rotate coordinates so Z=−a₀∂φ with a₀≥0. Then
dζ=−2c *_h̄ dσ gives c=a₀ cos θ and (1) gives a₀=j. The formula also
holds when j=0. Since the time coordinate t is along T from the graph,
its lapse n and shift B now give

    G=−Δ dt²/(2R)+2R [dR²/Δ+dθ²+sin²θ(dφ−j dt/(2R))²].

Finally u=(R²+c²)/(2R), A=G(T,·)=u α and
g=uG+(u+1)A⊗A/u. The tt, tφ, φφ entries become
−1+2R/Σ, −2jR sin²θ/Σ, (R²+j²+2Rj² sin²θ/Σ) sin²θ
where Σ=R²+j²cos²θ. The radial and meridional entries are Σ/Δ
and Σ. This is precisely the mass-one Kerr exterior. Nothing has
been divided by the original norm f at its zero set.

The proof retains the hypotheses of weighted-multiple-horizons.md.
In particular it does not show the remaining positive-gravity
rotating boundary estimate. It gives a direct route to uniqueness
when that estimate is available and unconditionally when every
rotating component has zero mean surface gravity.
