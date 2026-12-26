# Strict twist at every regular boundary extremum, with an audit of the polar identities

w-8c2f. Paper argument for review, complementing ergosurface-polar-obstruction.md (revision a84ff35cd5184619). Use the orientation of its (1) and (2). In particular curl on an oriented surface denotes *d of the metric dual. No rotational germ is used.

**Theorem.** At a regular stationary-limit point f=0, df≠0 of a smooth four-dimensional stationary vacuum, T nonzero, assume there is no local T-prehorizon through the point. If the twist restricted to the stationary limit has a local maximum or minimum there, then its ambient differential is nonzero. More precisely at a maximum its inward derivative is strictly positive along every vector with df<0, and at a minimum strictly negative. Thus both inequalities for the overshoot in Theorem 2 of the cited note hold strictly on any regular isolated ergobubble in the open I⁺-regular vacuum DOC. This remains true for nonisolated extrema, even if the Hessian determinant vanishes.

The new point is that the case ω=0 at such an extremum cannot occur. It is essential that the equations are those of a stationary vacuum. This result does not assert a full classification of the critical set at df=0.

## 1. Frame and signs

Write T=N n+β for a spacelike section with future unit normal n, α=T♭, F=dα/2, f=−g(T,T), dψ=2 i_T *F. Use oriented h-orthonormal spatial components, w=*ₕ(F|Σ) as a vector, E=∇ₕ f/2. In these conventions F(n,·)|Σ=(E+β×w)/N. Hence everywhere

    ∇ₕ ψ = (2/N)(f w+β (β·w)+β×E),      *F|Σ=−*ₕ((E+β×w)♭/N).         (1)

On S={f=0} write ν=∇ₕ f/B with B=|∇ₕ f|>0, u=β/N=bν+v with v tangent, A=u(ψ). Then

    A=2N u·w=*ₕ(β♭∧dβ♭),     ∇ₕ ψ=A u+u×∇ₕ f,
    λ=α|S=N(A d_Sψ+B *_S d_Sψ)/(A²+B²).                                (2)

The factor 1/N in the second expression for A in the setup of the cited note should be omitted. Its formulas using A=u(ψ) are the relevant ones. Formula (1) gives the density in (9) there since (β×E)·w cancels E·(β×w). Its (8) and the bubble sign in (10) follow with the stated orientation. The nonconstant-twist assertion on a compact regular component also follows by the signed timelike-loop argument in §11 of connected-horizon.tex.

At a critical point of ψ|S, v=0, b=ε=±1, df=2κ α and dψ=−2ω α. Thus B=2N ε κ and A=−2N ω. For a positively oriented orthonormal frame (t₁,t₂) on S one has F(t₁,t₂)=−ε ω. Since dλ=2F|S, differentiation of (2) gives

    Δ_S ψ=−4ω(κ²+ω²)/κ,     div_S v=2ω²/(Nκ),
    curl_S v=−2ε ω/N.                                                   (3)

The last sign, with curl defined above, is fixed also by d(N v♭)=2F|S at v=0. Equation (6) of the cited note has the opposite sign if using this curl convention. The determinant and index are unaffected.

A flat test with arbitrary lapse at the pole is

    2 dt dz−2κ z dt²+(dx−Ω y dt)²+(dy+Ω x dt)²,      T=∂t,  κ>0.

This is a rotating chart of a flat product (the two-dimensional first block is flat). Use t=v₀+c z, c>0, and the spacelike section v₀=0 near the origin. With orientation dt∧dz∧dx∧dy, at the origin N=(2c)^(−1/2), β♭=dz, ε=1, ω=−Ω and F(t₁,t₂)=Ω. Directly A=2NΩ and curl_S v=2Ω/N. In fact ψ=2Ω z+κΩ(x²+y²) up to a constant, and S is 2κ z=Ω²(x²+y²). This also tests the coefficient of the Laplacian.

## 2. Why a zero-rotation critical point cannot be an extremum

Suppose now ω=0. Use coordinates (a₁,a₂,z) on the section with z=f, extending oriented normal coordinates a on S by the vector ν/B. Use X=−f, W=X−i(ψ−ψ(p)) with horizontal orientation chosen for the complex first-order system in prehorizon-closure-revised.md. Either chirality in the following argument gives the same conclusion. Set

    P=dW+2κ α|Σ,

where κ is the fixed number at p. In particular P(p)=0. The two inputs from our preceding notes are as follows.

* On S the restricted function ϕ=ψ−ψ(p) has finite Taylor order m. Otherwise its ambient Taylor series would be divisible by z as would X, contradicting finite-twist-fibers.md §§2–4. This step is local. In the DOC, #1675 together with Chruściel–Galloway excludes the local T-prehorizon alternative.
* For a smooth complex horizontal direction L with real and imaginary parts orthonormal on ker(α|Σ), the differentiated vacuum system gives |LP|≤C(|P|+|X|) in these smooth coordinates, with the indicated chirality. This is the arbitrary-constant-κ system of prehorizon-closure-revised.md §1. Smooth changes of frame cost only undifferentiated P.

Write r=|a|. Then m≥2. If m=2 the leading polynomial is harmonic by (3) and must change sign. Suppose m≥3 and let H_m be the nonzero degree m homogeneous term of ϕ. Equations (2) give λ=O(r^(m−1)) and v=O(r^(m−1)). On S,

    *_S dλ=2 w·ν=b A/N+O(r^(m−1)),      ∂z ψ=b A/B.                      (4)

Indeed ν=b u+(ν−b u) and |ν−b u|=|v|. The second equality uses (2) in the normal direction. The leading contribution of the left hand side of (4) through degree m−2 is (N(p)/B(p)) Δ_flat H_m. All differentiated coefficients multiply first derivatives of ϕ and so cannot contribute at this degree. Consequently

    A=(N(p)²/(b(p) B(p))) Δ_flat H_m + O(r^(m−1)),
    Im(P_z)=−(N(p)²/B(p)²) Δ_flat H_m + O(r^(m−1)).                      (5)

On S the tangential components of P are O(r^(m−1)). Since α(∂z)(p)≠0 and λ=O(r^(m−1)), the transverse coefficient of L is also O(r^(m−1)) there. Apply the second input to the z component and restrict to S, losing only O(r^(m−1)) from the bounded ambient transverse derivative. The resulting operator is ∂₁±i∂₂ plus smooth tangential terms with coefficients O(r), after a constant frame choice at p. Thus if the first nonzero homogeneous term of P_z|S has order j≤m−2, it is holomorphic or antiholomorphic. For j<m−2 it is real by (5), hence constant, which is impossible since P_z(p)=0. It follows that the degree m−2 term is holomorphic or antiholomorphic, possibly zero. Equation (5) implies

    Δ_flat² H_m=0.

Every real homogeneous biharmonic polynomial of degree m≥3 in two dimensions has zero circular mean. Indeed its rotational average is radial and biharmonic, and Δ² r^m=m²(m−2)² r^(m−4) off zero. A nonzero H_m must therefore have both signs. The same signs persist at sufficiently small positive radii for ϕ. This excludes any local extremum when ω=0.

At a maximum (3) now forces ω/κ>0 and at a minimum ω/κ<0. Since dψ=−(ω/κ)df at the pole, the theorem follows.

## 3. Additional consequence for the zero-rotation zeros

In a neighborhood of a regular zero with dψ=0, all other such zeros lie in the critical set of ϕ. The theorem gives no discreteness of the whole critical set. There is, however, a useful restriction where the full twist differential vanishes. The order m at every one of its points is finite and locally bounded above. At a point of fixed order m the derivatives of ϕ of order m−1 vanish. Except potentially for m=3, their gradients span the tangent plane. Otherwise some nonzero directional derivative of H_m is identically zero, so H_m is a real multiple of the m-th power of one linear form. For m=2 this contradicts harmonicity, and for m≥4 it contradicts biharmonicity. The remaining degree m=3 may have a pure cube. In that case Δ H₃ is a nonzero linear form parallel to that same direction and (5) has a nonzero linear part. Thus the zero-rotation subset of degree 3 is locally contained in a smooth curve. For all other degrees its individual strata are discrete and countable.

On a pure-cube stratum there is also a nonconstant inaffinity parameter. At p choose a unit direction t annihilating the linear form in the cube. By (5), the nonzero gradient of Im P_z is perpendicular to t. The linear term of P_z is holomorphic or antiholomorphic, so its real part has nonzero derivative along t. On nearby regular critical points q one has Re P_z(q)=−1+κ(p)/κ(q) since z=f. Thus κ(q), defined smoothly near p by 1/(2α(∂z)), is a good local coordinate along the candidate curve {Im P_z=0} at p. In particular no closed curve entirely consisting of such pure-cube zeros can occur.

## 4. A stationary vacuum example with an entire pure-cube arc

This exception to discreteness is realized even by a polynomial metric. Put D=y−2k with k>0 and

    g=2 dt dz+dx²+dy²+x² dt dy+(zD+x⁴/6)dt²,      ψ=x z−D x³/6.

Here T=∂t, the orientation is dt∧dz∧dx∧dy and det g=−1. The section t=c z is spacelike near the origin for c>0. In the Brinkmann calculation of sharp-screen-threshold.md §4 the transverse one-form is (x²/2)dy, C=x, H=x⁴/6. The mixed equations read D_x+C_y=D_y−C_x=0 and ΔH=2x²=2⟨(x²/2)dy,dD⟩+C², with div of the one-form zero and ΔD=0. Therefore Ric=0. Direct four-dimensional contractions of Ric and dψ−i_T*dα give zero in this and the flat test above, also checked with symbolic differentiation.

The smooth stationary limit near zero is z=−x⁴/(6D) and

    ψ|S=−D x³/6−x⁵/(6D).

At every x=z=0 the ambient dψ vanishes, df=−D dz is nonzero and κ=−D/2 varies along the curve. The restriction of ψ has a pure cube with both signs at every one of these critical points. The stationary limit is noncharacteristic at nearby x≠0 by (2), so no open prehorizon contains such a point. This is a local vacuum counterexample to automatic isolatedness of characteristic points on a regular stationary limit. It is not an asymptotically flat multiple spacetime.

## 5. Even a compact critical circle of extrema can occur locally

For nonzero constants C,D take

    g=2 dt dz+dx²+dy²+2 Cx dt dy+(Dz+C²x²/2)dt²,      ψ=Cz−CDx²/2.

Again the preceding vacuum identities hold, now with transverse form Cx dy and ΔH=C². The same direct symbolic contractions give Ric=0 and dψ=i_T*dα. Here df=−D dz at x=z=0 and

    ψ|S=−C(C²+D²)x²/(2D).

One can take y periodic, and t=c z again gives a spacelike section in a full neighborhood of the circle. Thus the zeros of the tangential shift can include a whole circle of maxima or minima. The nonzero ambient derivative dψ=C dz at the circle is exactly as in the theorem. These local tests show why one cannot apply the ordinary isolated-index sum to such a set without an independent hypothesis or an appropriate degree argument.
