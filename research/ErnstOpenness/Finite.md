# Uniform length of stationary-limit twist fibers and finite area of the stationary limit

w-8c2f. Paper theorem. This argument combines the horizontal first-order system and the disk estimate of prehorizon-closure-revised.md with a formal common-divisor test and smooth preparation. It has no second symmetry hypothesis. In particular the length bound is for the actual spatial metric, with no bound on any possible rotational Killing field or its boost.

## 1. Statement

Work on a spatial section of a smooth four-dimensional stationary vacuum spacetime where T is nonzero. Use X=g(T,T) and any local potential ψ for the twist, and suppose there is no local T-prehorizon. This last condition holds in the open I⁺-regular vacuum DOC by the closure theorem (#1675) and Chruściel–Galloway, arXiv:1004.0513. Use the smooth stationary product and any smooth auxiliary Riemannian metric on its spatial quotient.

**Theorem.** At every point of X=0, in the ring of complex formal power series in three spatial variables at the point, the Taylor series of X and ψ−ψ(p) are relatively prime. Near each such point there are three fixed independent linear coordinates ℓ₁,ℓ₂,ℓ₃ in a spatial chart and a constant N such that

    #{X=b, ψ=c, ℓ_i=t} ≤ N                                           (1)

in that neighborhood, for every i and all real b,c,t. In particular, on any compact set in the open DOC and for |b| sufficiently small, the fibers {X=b, ψ=c} have uniformly bounded length, independently of c. More precisely they are covered by countably many smooth curves and their one-dimensional Hausdorff measure in every sufficiently small ball of radius r is ≤C r. The surfaces {X=b} have the corresponding uniform bound C r² and are covered by countably many smooth surfaces. One can also take the length statement on the individual potential charts when no global potential is specified.

The implicit constants may depend on the compact set. The estimate is not asserted at an actual horizon. It does not require regular values, exclude multiple sheets or imply an analytic stratification. In particular infinitely many tiny connected components are not ruled out by length alone.

The physical improvement over the axisymmetric Ernst polynomial argument of Chruściel–Greuel–Meinel–Szybka, gr-qc/0603041, is the absence of axial symmetry, a Weyl chart, or a preassigned finite order. The condition of no local prehorizon in the purely local version is essential. For a parallel null translation in flat space the whole quotient is a single fiber.

## 2. Horizontal finite order

Use the notation and sign convention of prehorizon-closure-revised.md §1. Thus on a smooth spacelike section λ=T♭ restricted to the section, H=ker λ, e₂,e₃ a smooth orthonormal frame for H, L=e₂+i e₃. Write W=X−i(ψ−ψ(p)). We need the following identities established there by contraction and differentiation, in ordinary smooth coordinates. The letter B denotes a smooth coefficient here.

    LW=B X,                  dλ(e₂,e₃)=−ψ₁,
    V_κ=(X,dW+2κλ),          |L V_κ|≤C_κ |V_κ|,                       (2)

for every fixed real κ. Here ψ₁ is the derivative in a transverse direction, up to a smooth nonzero factor, since on stationary functions e₁ acts as −β/(N|β|), with β the shift and N the lapse. More precisely dψ on H together with ψ₁ determines dψ. The estimate for the second block in (2) is an identity with smooth coefficients multiplying real and imaginary parts of V_κ. We use the result of §2 of that note that horizontal flatness of V_κ forces a local prehorizon. Horizontal flatness means vanishing at p of the value and all words of derivatives along e₂,e₃. The argument works in the C∞ class.

Here is a short reduction from horizontal flatness of **X alone**. If X is horizontally flat, so are e₂ψ,e₃ψ by the first equation. Thus [e₂,e₃]ψ is horizontally flat. The transverse coefficient of this bracket is a smooth nonzero factor times ψ₁ by dλ in (2). Therefore ψ₁² is horizontally flat, and so is ψ₁. In detail, along a composition of finitely many small horizontal flows based at p, all Taylor coefficients of the pullback of ψ₁² vanish. Its series is the square of the corresponding series of ψ₁, an integral-domain test. Mixed derivatives of these compositions supply every desired word. This proves horizontal flatness of all components of dψ.

Choose κ by dX(p)+2κλ(p)=0, possible since dX kills H there. Then V_κ(p)=0. Its imaginary part is horizontally flat. Taking the real and imaginary parts of the last system (2) expresses both horizontal derivatives of Re V_κ in terms of V_κ and horizontally flat errors. Induction gives horizontal flatness of V_κ, impossible. In particular X has finite horizontal order. This reasoning requires no formal extension of a Killing field across a boundary.

## 3. The first horizontal jet of the covector

Use a horizontal radial chart with transverse coordinate z and a=(a₁,a₂), as in prehorizon-closure-revised.md §2. Radially lift straight lines starting from the transverse axis, so the horizontal lifts H_j=∂ⱼ+A_j∂z obey a^j A_j=0. At the center L has coefficients (1,i) in these lifts. On the central disk z=0 put w=a₁+i a₂ and r=|w|. There is a finite least Taylor degree k of the components of dW on this disk. Here dW includes the ambient transverse derivative.

Indeed if every component were flat there then X would be flat there as well. The radial identity

    (a·∂_a+1) A_j=a^i K_ij,     [H_i,H_j]=K_ij ∂z,      |K|≤C|dψ|

would give flatness of A_j on the disk. Restricting successive horizontal derivatives to that disk now gives horizontal flatness of X at p. This is a contradiction. At the actual finite k we have A_j=O(r^{k+1}), X=O(r^{k+1}). The covector system (2) for κ=0 shows that the degree k vector of dW is v w^k for some nonzero complex vector v. Indeed the planar operator on the leading homogeneous term is ∂₁+i∂₂. All variable-coefficient and transverse errors start at degree k or higher. The assertion includes k=0.

## 4. No formal common factor

In the complex Taylor ring, which is factorial, use the same symbols for series and let a bar denote conjugation of coefficients in the real coordinates. If X and ψ−ψ(p) had a common irreducible factor h then h would divide W and W̄. Let m,n≥1 be its two respective multiplicities.

If m=n, evaluating LW=BX in the ring gives h dividing Lh by cancellation of h^{m−1} and primality of h. Similarly h divides L̄h. The ideal (h) is thus preserved by both horizontal derivatives, so X is horizontally flat, a contradiction.

If m≠n use the conjugate factor if necessary to arrange m<n. Again h divides Lh since h^m divides X. Now h̄ occurs in W with multiplicity n≥2. Every component of dW is divisible by h̄. On the horizontal radial disk the series of h̄ is nonzero and its leading homogeneous polynomial divides a nonzero constant times w^k by §3. This is already impossible for k=0. Otherwise that polynomial must be a nonzero multiple of w^j with 1≤j≤k. The leading term of h on the disk is thus a multiple of w̄^j. The restriction of Lh has a nonzero term of degree j−1, since the transverse coefficient of L is O(r^{k+1}) there. This contradicts h dividing Lh.

This proves relative primality. No convergence of any formal series has been used. In particular a complex factor supported on just one of the two characteristic directions cannot be discarded by considering real zeros alone. The multiplicity comparison is needed to rule it out.

## 5. Smooth finite projections and length

The ideal generated by the two real series X, ψ−ψ(p) in ℂ[[a₁,a₂,z]] is proper with no height-one prime above it. By the height theorem its minimal primes have height two and there are finitely many. The linear forms in each such prime form a proper subspace, also after restriction to real linear forms. Hence one can choose three independent real linear forms ℓ_i, each avoiding all these primes. The ideal obtained by adjoining any one of them has radical the maximal ideal. In particular on the plane ℓ_i=0 the pair has an isolated **formal** intersection.

Fix one of these choices and write t=ℓ_i. Choose a direction x in the plane on which both restrictions have finite order. This is possible by the two nonzero leading polynomials, since neither restriction can vanish identically on this plane by the height bound. Complete to coordinates x,y,t. Apply smooth Malgrange preparation in x to X−b and ψ−c separately with parameters y,t,b,c near (0,0,0,ψ(p)). We get two monic polynomials in x of fixed positive degrees with smooth coefficients in the parameters, times nonvanishing units. Take their resultant D(y,t,b,c) in x.

At t=0,b=0,c=ψ(p) the series of D in y is nonzero. Otherwise the two monic formal polynomials would have a common factor of positive degree over ℂ((y)), hence a common monic divisor over ℂ[[y]] by Gauss's lemma and integrality. Reduction modulo y gives powers of x, so that divisor is a nonunit in ℂ[[x,y]], contrary to the isolated formal intersection. Let d be the finite y-order of the resultant at this parameter. Shrink the product box until its d-th y derivative is nowhere zero. By Rolle there are at most d possible y values at fixed t,b,c. Each permits at most the first polynomial's degree in x. Shrinking the spatial neighborhood also keeps every value b,c under consideration within the parameter range. This proves (1).

For fixed b,c the set in this chart is covered by countably many smooth curves. At any common zero, the y multiplicity of D is some j≤d. The equation ∂_y^{j−1}D=0 is locally a smooth graph y(t) by the implicit function theorem. On it use the analogous x multiplicity of the first monic polynomial to get x(t). Cover each multiplicity class by countably many such neighborhoods. The area formula in dimension one applies to each projection after disjointing this cover. Since ∑ |dℓ_i(v)| has a positive lower bound on unit vectors, the length in a ball is at most a fixed constant times the sum of the three multiplicity integrals in (1). Each projection interval has length O(r), as claimed.

For X=b alone use finite ordinary order from §2. Choose three independent line directions on which the first nonzero homogeneous part of X at the center does not vanish. In a smaller box the corresponding directional derivatives of that order are bounded away from zero. Rolle bounds the number of intersections on each such line, also for shifted levels. Use the same multiplicity stratification and project along these directions onto transverse planes. The sum of the three area Jacobians is bounded below on unit two-planes. This proves the area assertion. A finite cover and compactness outside a neighborhood of X=0 give the uniform estimates on compact sets, using the local version on a slightly larger compact set to bound the measures in small balls.

## 6. A short exclusion of linked infinite strips

Here is a direct application to the long-boundary-arc issue. Work in a precompact part of the open DOC. Suppose a regular boundary strip of X=0 is swept by projected commuting circular Killing orbits, with a smooth horizontal transverse path γ of unit speed, dψ(γ') of fixed nonzero sign. The field Z has period 2π, preserves ψ and has a smooth germ on the strip, possibly one-sided, satisfying both circularity identities. In this section we use a single-valued ψ. Assume there is a smooth phase to a circle on a neighborhood of the compact closure of the strip with nonzero degree on the orbits. Equivalently for this argument it suffices to have a closed one-form of bounded norm on the strip with a fixed nonzero integral around each orbit. In particular this covers linkage with a fixed disjoint cycle. Use the area and arclength of the spatial section.

Then the transverse path has finite length. No uniform bound for the rotational field, the diameter of its parameter-space derivatives, or its proper circumference is assumed.

First note that X and ψ descend and dX,dψ are independent on the strip by the horizontal equations. The projected field v is nonzero there. At a point where v vanished, periodicity and translation by T would force Z=0. The isotropy fixes the two independent covectors and cannot act nontrivially in the remaining one-dimensional quotient direction by compactness. In this argument a local circle action on the regular strip is understood. Equivalently just assume regular circle orbits there. Each circle as a set is embedded, different circles are disjoint by monotonicity of ψ on γ, and each compact substrip is an annulus. If the parametrization covers an orbit several times divide by the common covering multiplicity, locally constant by the regular submersion and the flow. In detail, at each period return the derivative on the strip fixes v and preserves the nonzero dψ there. A finite-order such map has identity derivative, hence is locally the identity by averaging a Riemannian metric. Consequently the stabilizer is constant on the connected regular strip.

Each of these circles has length ≤C by (1). The entire strip has finite area by §5. The intrinsic distance on any compact substrip from one end circle to the other is at most C' times its area, with a common C'. Indeed for the closed one-form ω in the hypothesis, apply Stokes to d(u ω), with u the distance from one circle truncated at the distance to the other. The boundary integral has absolute value that distance times the fixed nonzero period, and the absolute bulk integral is at most sup|ω| times the area. Lipschitz Stokes here follows by smoothing or first making u constant near each boundary by truncating its range on both sides and passing to the limit. The phase version takes ω to be the pullback of the angle form. It follows that **every point of the strip is reachable from one fixed point on the first orbit along paths in the strip of uniformly bounded length**, by also using the circumference bound. This is where a mere lower bound on the diameter of the individual orbits would not automatically suffice.

Transport (Z,∇Z) on these paths lifted at constant stationary time. The linear Killing transport equations have bounded coefficients on this compact region, so the pairs are uniformly bounded. The argument also applies to one-sided smooth jets from the incident open region. All higher jets are bounded by differentiation. We claim |h|=|g(T,Z)| is uniformly bounded below on the strip. Each orbit has length bounded below by its period against ω, so some point has |v| bounded below. As h is constant on the orbit, failure would give a limiting commuting Killing jet at such points with nonzero horizontal spatial value. Here and below only identities of jets at the limiting point are used.

Subtract a constant multiple of T to make the limiting value K purely spatial. At a noncharacteristic point it kills X and ψ, contradicting independence of their restrictions to H. At a characteristic point dX,dψ are both proportional to α=T♭. Write the value as K=b e₂ with b≠0. Circularity gives dK♭(T,e₃)=0, which equals dα(K,e₃) by the Killing and commutation equations. Thus ψ₁=0 as well, and dψ=0.

For clarity there is a uniform argument for the remaining alternatives dX≠0 and dX=0. Choose the unique κ with V_κ(p)=0. By §2 and the argument of §3 applied to V_κ itself, it has first degree m≥1 on the radial disk, with vector of coefficients u w^m, u≠0, and A_j=O(r^{m+1}). To see finiteness if the disk were flat, (3) of prehorizon-closure-revised.md again gives flatness of the horizontal lift coefficients and then of all horizontal words, excluded there. The horizontal derivatives H_j X are O(r^m) since λ(H_j)=0. Thus X=O(r^{m+1}) on the central disk by radial integration.

Write α=X dt+λ and denote the transverse component of K by K^z. From ℒ_K α=0 in direction H_j, with the jet commuting with T, we get

    ∂ⱼ K^z=O(|K^z|)+O(r^m)

on the disk in Taylor order. Indeed λ_j=O(r^{m+1}), its tangential derivatives cost one order and its transverse derivative has bounded coefficient K^z. The time component is multiplied by X. Since K^z(p)=0 and λ_z≠0, we get K^z=O(r^{m+1}). Use now the spacetime covector dW+2κ α, restricting its spatial entries after taking its Lie derivative. Its time entry is 2κX. All these entries have order ≥m, and K preserves the covector and X. The order m−1 identity for V_κ on the disk is the derivative of u w^m along the nonzero horizontal value of K, which cannot vanish. This proves the claim. There is no need for a classification of null isotropies in this argument.

Finally for the parameter map (s,φ)↦Fl^v_φ γ(s) the s tangent is horizontal and of unit spatial length. Indeed it is the spatial projection of an isometric translate of a horizontal vector, and adding multiples of T to it at X=0 changes neither its length nor its pairing with T. The orbit vector has pairing h with T. The area Jacobian is therefore at least |h|/|λ|, bounded below. Integrate on compact substrips and use their common finite area bound and constant multiplicity. This proves the finite length assertion.

## 7. Scope

The argument gives a uniform local length bound in the full absence of a second Killing field. The final strip consequence uses a regular swept annulus and a nonzero period of a bounded closed one-form there. The length estimate alone does not give a first rotational germ, a periodic action or such a period. For the different argument for noncollapsing spirals using normalized Killing jets and the pole alternatives see normalized-killing-jets.md. Neither estimate rules out a spherical island bounded by two genuine collapsing polar points in the open DOC.

