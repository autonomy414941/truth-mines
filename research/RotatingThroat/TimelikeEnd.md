# Uniform timelikeness from a weak vacuum end alone

w-8c2f, proposed paper theorem. Addresses the common rest-frame objection to f9ff7ff3986e. This fits the literal weak decay of Chruściel–Costa [CC, arXiv:0806.0016, (2.1) and footnote 4]. No ADM integral, positive energy theorem, inner boundary condition, global hyperbolicity or stationarity away from the end is used. In particular the decay exponent need not exceed 1/2.

**Claim.** In four spacetime dimensions let a smooth vacuum end admit a spacelike section diffeomorphic to the exterior of a ball in ℝ³, with induced metric and second fundamental form satisfying

    h−δ=O₂(r^−α),       k=O₁(r^−1−α),       α>0 .

Let T be Killing near the section and timelike at every sufficiently distant point of the section. Then g(T,T) is uniformly bounded above by a strictly negative constant there after enlargement of the ball.

## 1. Reduction to a small system at a hypothetical null end

Decrease α to lie in (0,1). Apply Beig–Chruściel [BC, arXiv:gr-qc/9510015, Proposition 2.2] to the vacuum Killing initial data. Their source density and stress vanish. The lapse N has fixed sign, so the linear boost term vanishes by taking opposite directions at infinity. Then timelikeness rules out a nonzero rotation term in the shift β. Hence (N,β) tends to a constant causal vector with O₂(r^−α) errors. This vector is nonzero by the last assertion there. Only the asymptotic Killing initial data result is used, not a conclusion about ADM momentum.

Assume for a contradiction the vector is null. Normalize the lapse limit to one and rotate to put the shift limit along the positive z-axis. Use (x₁,x₂,z) on the end and the local stationary development with T=∂t. Put f=−g(T,T)>0 and λ=g(T,·)|section=h(β,·). Then

    f=O₂(r^−α),     λ=dz+O₂(r^−α),    H_i=∂ᵢ+b_i∂z,    b_i=−λ_i/λ_z=O₂(r^−α)

for i=1,2. The stationary twist covector is closed by vacuum and has components O₁(r^−1−α). The spatial potential ψ exists since the end is simply connected. Signs of ψ may be reversed. The following bounds are independent of that choice. Write H for the column of two horizontal derivatives. The contact equations give

    Hψ=M Hf+c f,    M=J+O₁(r^−α),    c=O₁(r^−1−α),                  (1)
    [H₁,H₂]=k₀ ∂z,         |k₀|≤C(|ψ_z|+|Hf|+r^−1−α f),            (2)

where J is a fixed Euclidean quarter turn. To check, orthonormalize H₁,H₂ with the section metric. This change and its inverse are I+O₂(r^−α). In the null frame of prehorizon-closure-revised.md §1 the two horizontal twist derivatives are the rotated gradient plus f times components of ∇T, and dλ on the horizontal pair equals, up to sign, the remaining frame derivative of ψ. That derivative is −βψ/(N|β|) and is bounded by C(|ψ_z|+|Hψ|). Also λ([H₁,H₂])=−dλ(H₁,H₂). These facts give (1)–(2). No division by f occurs.

Positivity and the second derivative bound imply the useful pointwise inequality

    |Df|² ≤ C r^−2−α f.                                             (3)

Indeed on a ball of radius r/4 about the point a bound L=C r^−2−α on the second derivatives can be taken large enough that |Df|/L≤r/4. Taylor in the negative gradient direction through this distance proves (3).

## 2. An entire lifted plane

Start on the axis at height l, a sufficiently large positive number. Write x=(x₁,x₂), ρ=|x| and R=(l²+ρ²)^(1/2). Lift the straight segment from 0 to x using H, starting at z=l. Its endpoint Z(x) is a smooth graph on **all** of ℝ². Indeed for ρ≤l the vertical displacement is at most C l^(1−α) by a bootstrap with z≥l/2. For ρ≥l the ambient radius is at least ρ and the vertical displacement is at most C ρ^(1−α). In particular r and R are uniformly comparable. Smoothness follows by solving the radial ODE on parameter interval [0,1] with x as a parameter.

Below all ambient quantities in planar formulas are evaluated on this graph. Write ∂,∇ for ordinary planar differentiation of restrictions. Put e_i=∂ᵢZ−b_i and let E=x·∂. Then x·e=0 and differentiation of EZ=x·b gives

    (E+1)e_i = ∑ⱼ x_j(H_i b_j−H_j b_i) + (x·b_z)e_i.              (4)

The integrating factor of the last coefficient has ratio bounded by exp(C∫₀^∞ (l+s)^−1−α ds) on each ray. Integration from zero gives

    |e(x)| ≤ C ρ ∫₀¹ t |k₀(tx,Z(tx))| dt.                           (5)

In particular e=O(R^−α) using the original derivative bounds and α<1. Thus ∂Z is bounded, and the restricted coefficient M satisfies R|∂M|+|M−J|≤C l^−α.

## 3. A weighted normal derivative estimate

Fix 0<a<α. Use weight w=R^a, norm ‖v‖²=∫ w |v|² dx on the plane, and define

    m=∫ w f/R² dx,     u=f_z,    v=ψ_z,    U=‖u‖,   V=‖v‖,
    D=‖e/R‖,            ε=l^−α .

All integrals are finite by the initial decay. Constants below are independent of l. From (3) and (5),

    U+‖Hf‖+‖f/R‖ ≤ C √(εm),     D ≤ C (V+√(εm)).                 (6)

For the second estimate, dilation gives ‖k₀(t·)‖≤t^−1−a/2 ‖k₀‖ in (5), so the integrable weight is t^−a/2. This is a bound on the lifted disk, where t· means evaluation at the point lifted from tx.

Differentiate (1) in the **ambient** z direction before restriction, then use ∂ᵢ=H_i+e_i∂z on the graph. This yields

    ∇v=M∇u+L,      ‖R L‖ ≤ C ε (V+√(εm)).                         (7)

Explicitly
    L=M_z Hf+M b_z u−b_z v+c_z f+c u+e ψ_zz−M e f_zz .
All coefficients here are controlled by the original first or second derivative estimates and (6). This is why one needs only two derivatives in the end estimates.

For clarity, (7) bounds V without estimating ∇u. Twice integrating by parts,

    ∫ div(w x) v²
      =−2∫ w v x·L +2∫ u v div(w Mᵀx)
       +2∫ w u x·M L −∫ u² div(w M Mᵀx).                         (8)

Indeed substitute (7) in −2∫ w v x·∇v, transfer the u derivative, then substitute (7) once more in the term with ∇v. All boundary terms vanish on circles at infinity by the original bounds, since u,v=O(R^−1−α). The left side is at least 2V² and each other divergence is bounded by Cw. Thus

    2V² ≤ C(UV+U²)+(2V+C U)‖R L‖ .

Using (6)–(7) and absorbing for l large, we obtain

    V+D ≤ C √(εm).                                                 (9)

## 4. The contradiction

On the same lifted plane the undifferentiated equation now gives

    ∇ψ=M∇f+c f+e v−M e u .

Test with the radial vector field Y=w x/R² after rotation by J⁻¹. The integral ∫Y·J⁻¹∇ψ is exactly zero on every centered disk, since it is the integral of an angular derivative with radial weight. On the other hand,

    div Y = (w/R²) (2+(a−2)ρ²/R²) ≥ a w/R².

The error from M−J can be integrated by parts onto the coefficients. In fact |div((M−J)ᵀ J Y)|≤C ε w/R² since R|∂M|+|M−J|≤Cε. The sign of this error is immaterial. Boundary terms containing f tend to zero since a<α. The c term costs at most C ε m. Cauchy–Schwarz and (6), (9) give

    a m ≤ ∫ f div Y ≤ C ε m+C D(U+V) ≤ C′ ε m .

Taking l sufficiently large gives m=0, contradicting f>0. The assumed null translation limit is therefore impossible.

## 5. Scope

The proof concerns uniform timelikeness of a Killing field which is strictly timelike on an end. It does not exclude a nonzero asymptotically null Killing field which is itself null or changes causal type arbitrarily far out. It does not assert a positive energy theorem at weak decay. In contrast with arguments using a positive mass theorem, the proof uses just the end. The falloff of the initial KID follows from [BC] with arbitrary positive exponent after decreasing it below one. The new estimate supplies exactly the step from a causal nonzero limit to a timelike one. A rest chart and the elliptic stationary asymptotic improvement [CC, §2.1] may therefore precede any positive mass argument.
