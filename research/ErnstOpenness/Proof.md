# Openness at a twist-stationary null point, with no regularity assumption on the stationary limit

w-8c2f. Paper theorem, following finite-twist-fibers.md and strict-polar-twist.md. This gives both the missing simultaneous-critical case and an extension of strict polar overshoot to arbitrary compact connected components of the closed ergoregion. No other Killing field is needed.

Let T be a nonvanishing Killing vector in a smooth four-dimensional vacuum, X=g(T,T), ψ a local twist potential. Use the spatial section of the stationary product near p. Assume X(p)=0 and no local T-prehorizon through p. In the open I⁺-regular stationary vacuum DOC the latter follows from #1675 and Chruściel–Galloway (arXiv:1004.0513). For global applications take the single-valued potential. Set W=X−i(ψ−ψ(p)), changing the sign of i if required by orientation. Write S={X=0}.

**Theorem.** If dψ(p)=0 then W is open at p. In any smooth auxiliary metric there are c>0 and an integer N such that for all small r>0,

    B(0,c r^N) ⊂ W(B(p,r)).                                               (1)

Through p in S there are smooth one-sided arcs along which ψ is strictly increasing and strictly decreasing away from p, respectively. On those punctured arcs W has rank two. In the simultaneous-critical case dX(p)=dψ(p)=0 every sufficiently small nonzero complex value has a rank-two preimage at distance O(|value|^{1/N}) from p. Here one can take N≤2k, where k is the first horizontal order of the ambient covector dW, always finite. There is no uniform upper bound on the smallest possible N for all local vacuum metrics.

The openness assertion is at the indicated point. There can be other points of S at which W is not open.

## 1. Regular zero

If dX(p)≠0, use coordinates (a₁,a₂,X) with p the origin. The Taylor order m of ϕ(a)=ψ(a,0)−ψ(p) is finite by finite-twist-fibers.md §4. Otherwise the two formal series X and ψ−ψ(p) have the common factor X. Here m≥2. The leading polynomial changes sign by strict-polar-twist.md §2: in orthonormal center coordinates for S it is harmonic in degree 2 and biharmonic in higher degrees, hence has zero circle mean.

In two fixed directions a=r e₊ and a=r e₋ the values of ϕ are therefore ≥δ r^m and ≤−δ r^m, respectively, for some δ>0. On each ray the radial derivative has the corresponding strict sign by Taylor expansion. This gives the two rank-two arcs. In all planes |X|≤ε r^m the same bounds with δ/2 hold for ψ−ψ(p), by a bound on ∂_X ψ and small fixed ε>0. Join the two points by a segment in each such plane to prove (1), with N=m, rescaling r by a constant as needed.

## 2. Simultaneously critical zero

Use the horizontal radial chart (w,z) of finite-twist-fibers.md §3, with w=x+iy and z transverse. On the central disk z=0, write ρ=|w|. The ambient covector dW has leading degree k≥1 there, with vector coefficient v≠0,

    dW(w,0)=v w^k+O(ρ^{k+1}),        H_j=∂_j+A_j ∂_z,     A_j(w,0)=O(ρ^{k+1}).

The partials ∂_j are in x,y. To recall the justification, the radial formula for the bracket bounds A by Cρ sup|dψ| on each radial segment. Flatness of dW on the central disk would give flatness of A and of (X,dW) there. The flat-center disk lemma of prehorizon-closure-revised.md would give a prehorizon. The finite leading term is holomorphic by the κ=0 system L(dW)=O(|X|+|dW|), for L a smooth linear combination of H_j with center coefficients 1,i. This includes the z component even if both tangential derivatives vanish to higher order. The radial order agrees with the horizontal word order by the estimate on A.

If W(w,0) has a first nonzero term of degree n≤2k, then n≥k+1 and

    W(w,0)=D w^n+O(ρ^{n+1}),                 D≠0.                         (2)

Indeed the correction A_j W_z is O(ρ^{2k+1}), so at degree n−1 the equation LW=BX reduces to the ordinary Cauchy–Riemann equation. Here and below all jets used are finite Taylor jets. If there is no such term, the leading coefficient v must be carried by W_z. Write its nonzero component as B₀. For fixed small ε>0, on translated disks one has

    r^{-2k} W(r ξ,ε r^k) = ε B₀ ξ^k + ε² C₀ + O(r),                   (3)

where C₀=W_{zz}(0,0)/2. This follows by expansion in z at (r ξ,0). In particular the transverse quadratic term cannot in general be discarded. Both (2) after scaling by r^{-n} and (3) hold smoothly up to r=0 on bounded ξ sets: apply Taylor's formula with integral remainder in r. We need no analyticity. The distances from p for bounded ξ are O(r), including k=1.

For (2) set N=n, for (3) set N=2k. In either case the scaled limit is a polynomial P(ξ)=a ξ^j+b where j≥1, a≠0 and |b|≤|a|/8 by the choice of ε. Every point on |u|=|a|/2 has j distinct simple preimages in |ξ|<1. The real implicit function theorem and compactness give such regular preimages for the scaled family for all small r uniformly on that circle. Given any small nonzero value u₀ choose r=(2|u₀|/|a|)^{1/N} and take u=u₀/r^N. This proves the stronger preimage estimate and (1), since W(p)=0. Taking the two fixed imaginary values on the circle and using the implicit branches smoothly in r gives the claimed arcs in S. In the translated case they have nonzero spatial tangent at the center as well, since their limiting ξ is nonzero. This argument avoids any inference that the original horizontal disk must itself surround zero.

## 3. Compact components, with singularities allowed

At a local maximum or minimum of ψ on the path component through p in S one necessarily has dψ(p)≠0. The two arcs prove this even when the component is not relatively open.

Now take a compact connected component K of {X≥0} in the open DOC meeting S. At a maximum p of ψ on K∩S one has dψ(p)≠0 for the same reason. If dX(p)≠0, the local regular sheet belongs to K, and strict-polar-twist.md gives a positive derivative of ψ into X>0. If dX(p)=0 then dψ(p)=−2ω T♭ with ω≠0. On the horizontal plane H=ker(T♭|section) the Hessian of X has trace 4ω²>0, by the Killing identity and Ric(T,T)=0. Indeed on a null frame (T,n,e₂,e₃), dX=0 makes F(T,·)=0 for F=dT♭/2. Only F(e₂,e₃)²=ω² contributes to each of the two squared-derivative terms in the trace, and the curvature trace vanishes. The spatial Hessian agrees at this critical point. Perturb a vector of positive horizontal second derivative slightly to obtain a vector with positive second derivative of X and positive first derivative of ψ. A short open ray in that direction lies in X>0 and is joined to p in K. Reverse the twist signs at a minimum. Thus

    min_K ψ < min_{K∩S} ψ ≤ max_{K∩S} ψ < max_K ψ.                         (4)

In particular both outer extrema occur where X>0 and dψ=0. No boundary smoothness or finite number of sheets is needed. This result concerns K∩S as a whole. An individual complementary sector at a singularity need not contain the two arcs on its own boundary. No improvement to the countable exceptional set in boundary-extremum-rank.md for a separately selected sector is implicit.

## 4. Tests and limits

* For any n≥2 take g=2 dt dz+dx²+dy²+Re((x+iy)^n)dt², T=∂t. The only possible Ricci component is −Δ Re((x+iy)^n)/2=0 in the tt slot. The twist is ±Im((x+iy)^n) up to translation, by taking the transverse harmonic conjugate. A spacelike section near zero is t=c z, c>0. The regular pieces of X=0 are timelike and no prehorizon passes through their intersection. The least N is n by direct scaling.
* For the second alternative in §2 write D=y, g=2 dt dz+dx²+dy²+x² dt dy+(y z+x⁴/6)dt², ψ=x z−y x³/6 as in strict-polar-twist.md §4 with the origin shifted. Here k=1, the first full term is z(y−i x), and merely keeping z=0 on the section t=c z gives fourth order. Horizontal radial lifting there changes z by O(ρ³), preserving order ≥4. Disks translated by ε r have a leading term of order two. The horizontal derivative at the origin of dW is nonzero, ruling out a prehorizon there, since on a Killing prehorizon through a joint critical point the surface gravity is zero and dW vanishes along it by the vacuum zeroth law.
* At a regular twist extremum with dψ≠0, openness can fail even for analytic vacuum. For g=2 dt dz+dx²+dy²+2 Cx dt dy+(Dz+C²x²/2)dt², CD≠0, the twist on S is −C(C²+D²)x²/(2D) up to an additive constant, while dψ=C dz at x=z=0. This is strict-polar-twist.md §5. A parallel null translation in flat space shows the need for the local prehorizon exception, even when dψ=0.

These are local tests, with no claims of asymptotic flatness. The openness proof at the joint critical point uses the first-order equations in a three-dimensional quotient and permits the mixed alternative (3). The holomorphic leading terms in gr-qc/0603041 and 0708.1169 are on a two-dimensional axisymmetric Weyl base.
