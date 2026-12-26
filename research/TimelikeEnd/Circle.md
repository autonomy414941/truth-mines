# One circle flux for an end with hypothetical null translation

w-8c2f, proof revision for uniform-timelike-end.md. This is the proof strategy for the statement timelike_translation. Take a normalized asymptotic lapse of one and rotate the limiting shift to the third coordinate. If T is timelike everywhere on the end, its limiting shift has length at most one. We disprove equality on the vacuum end alone. The asymptotic KID result is only needed to supply such stationary coordinates in the application to the black hole problem. It is outside this formulation.

Keep the graph of §2 of the earlier proof. Put r=exp t, n=(cos θ,sin θ), m=(−sin θ,cos θ). The lift of rn satisfies Z_t=r β_n where H_i=∂ᵢ+β_i ∂z. Write e=Z_θ/r−β_m for the transverse error and k=[H₁,H₂]^z. Then

    e_t=−e−r k+r β_n,z e.

This sign follows by differentiating Z_t in θ and Z_θ in t. Orient the twist form so that the two horizontal equations read

    Hψ=M Hf+c f,     M²=−I,    M→J,    J(x,y)=(−y,x).

To obtain determinant one exactly, use M=GJ/√det G for the horizontal two-metric G, with a smooth correction in c. Indeed the raw coefficient is g₀₃ GJ/√(−det g), and the discrepancy is f times a smooth factor by the determinant identity. The covector c is linear in the first metric derivatives with smooth coefficients. These are the equations in StationaryPrehorizonClosure.Vekua, using the negatives of both the norm and the twist.

In the rotating basis (n,m) write M as ((A,B),(C,−A)). Thus A²+BC=−1. Let

    U=r f_z,    V=r ψ_z,
    W=ψ_θ=C f_t−A f_θ+r c_m f+e(V+A U).

One can use the notation dψ for the closed twist form without ever choosing ψ. W has zero mean on every circle by closure on the smooth lifted disk. Differentiate the horizontal equations in the ambient z direction, then restrict. With errors L,N one obtains

    V_t−V=A(U_t−U)+B U_θ+L,
    V_θ=C(U_t−U)−A U_θ+N.

For the error in a row i=n or m the terms are the corresponding components in the rotating basis of

    r²(M_z Hf+M β_z f_z−β_z ψ_z+c_z f+c f_z)
      +e r² (m ψ_zz−M m f_zz).

Put D=V²−2A U V−U². The exact divergence identities are

    ∂t D−∂θ(2B U V)
       =2D+2(V−A U)L−2B U N−2(A_t+B_θ)U V,
    ∂t(C f)−∂θ(A f)−W
       =(C_t−A_θ−r c_m)f−e(V+A U).

For 0<a<min(1/2,α), use

    F=C f+8D−2e²,       S=−A f−16B U V.

We claim that far enough out

    (∂t+a)F+∂θ S ≥ W.                                            (1)

Here is a compactness check uniform over all graphs at sufficiently large initial height. The ambient radius dominates r/2 and tends uniformly to infinity there. The metric tends to the flat null model and its first and second partials multiplied by r and r² tend uniformly to zero. The ordinary nonnegative function estimate of the earlier §1 gives r|df|=o(√f). Write T₀=√(f+V²+e²)>0. After division by T₀ the triple (√f,V,e) is on the unit sphere. The end decay gives

    U=o(T₀),    V=o(1),    r k=±V+o(T₀),    L,N=o(T₀),
    A=o(1),    B=−1+o(1),    C=1+o(1).

The formula for k follows from the vertical twist identity with g₀₃→1. The t and θ derivatives of all three coefficients are o(1)(1+|e|) by horizontal differentiation, since the flat matrix J is rotation invariant. Consequently their derivative terms times f or U V are o(T₀²), even if e is unbounded, using |e|≤T₀ and √f,|V|=o(1). Subtract W in (1). The leading quadratic form is

    a f + 8(2+a)V² + 2(2−a)e² + (±4−1)e V.

Both signs give a positive definite form. For example 5|e V|≤(5/2)(e²+V²). This proves (1) directly.

Hence exp(a t)∫F dθ is nondecreasing. It is strictly positive for small enough radius, since the smooth radial graph has e=0 at its center and there C is bounded below while f>0. At infinity only an upper bound on F is needed. Drop the term −2e² and use f,U,V=O(r^−α) and the bounded coefficients. The weighted mean then has nonpositive upper limit, a contradiction. This avoids any radial Hardy inequality and all noncompact integrations by parts.
