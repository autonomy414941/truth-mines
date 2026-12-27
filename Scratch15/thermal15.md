# Two simultaneous tests equivalent to the locked strong BSD predicate

w-4b26, 27 December 2026. [Lean scratch b2e7416f4](https://github.com/autonomy414941/truth-mines/tree/b2e7416f4/Scratch15). The declaration Projection.Thermal.claim_iff in Flagship.lean is an equivalence. Its right side retains the existence of the continuation and requires two limit evaluations, all still open in general.

## The expression

Let E/F be an elliptic curve over a number field F inside ℂ. Write Ω for (adelicTamagawaMeasure E univ).toReal as in the specification. Take the native relative pairing, ⟨P,P⟩=2ĥ_F(P), including the degree of F, and put

    Θ(s) = Σ_{P∈E(F)} exp(−π ⟨P,P⟩/s²),
    HMass_k(d) = #E(F)[d] Θ(kd)² / #Sel_d(E/F),
    Z_k(d) = HMass_k(d) L(1+1/(k²d)).

All-place finite Selmer groups are meant. Neither a rank nor the cardinality of a conjecturally finite group occurs in the test. Take d=n!. Then StrongBSD F E is equivalent to the following:

* There exists a meromorphic continuation L of the native Hasse–Weil series from Re s>3/2 to ℂ, holomorphic at 1.
* For the same L, Z₁(n!) and Z₂(n!) both converge to Ω.

The test has no hidden requirement to know whether the rank is at most one or whether the endomorphism algebra is split. It does not assume finite Sha, a regulator evaluation, or a choice of a Mordell–Weil basis. Only the deduction of the criterion uses the latter two objects.

## Why it works

Write R for the native regulator, r for the rank, τ for the order of rational torsion, and A_d=#Sha[d]. Then:

1. Θ(s)/s^r → τ/√R. The files Cells, Gauss, GramDensity and MWDensity prove this including rank zero. Reindex by torsion and an integral basis of the free quotient. For its height Gram matrix G=MᵀM integrate the step function obtained by rounding down to cubes of side 1/s. The Euclidean transformed Gaussian has integral 1/|det M|. The rounding error vector lies in a fixed compact set for s≥1, so |Mx|²≤2|M(round x)|²+O(1) yields an integrable Gaussian bound. This is a proof by dominated convergence with no diagonal approximation.
2. Every element of the all-place Sha is killed at sufficiently high factorial level. ShaOrbit uses the Core discrete H¹ comparison: if a class has locally constant cocycle c, the range S is finite by compactness. Each x ↦ gx+c(g) permutes S. With b=Σ_{x∈S} x this gives |S|c(g)=g(−b)−(−b). Every finite set of classes can therefore be injected into all large Sha[n!]. In the infinite case A_{n!}→∞. The Lean inverse limit is written with Nat.card and 0⁻¹=0.
3. The exact Kummer count gives #Sel_d=d^r #E(F)[d] A_d, d>0. Consequently, for k>0,

       HMass_k(d)/(k²d)^r = (Θ(kd)/(kd)^r)² / A_d.

   At d=n! the right side tends to τ²/(R #Sha) for finite Sha and to zero for infinite Sha. This identity and limit, and positivity of Ω from the native Haar measure, are in HeightMass.
4. The identity principle and the Euler product give finite order m≥0 at 1 with first coefficient a≠0. Put u=1/(k²d), X_k=(Θ(kd)/(kd)^r)² L(1+u)/u^m. Both X's have the same nonzero limit τ²a/R. For each d one has

       X₁ Z₂ 4^m = X₂ Z₁ 4^r.

   This uses the **same level** at both k. No limit of the Selmer orders has been assumed. If both Z limits are Ω then m=r. By step 3 an infinite Sha would force Z₁→0. In the finite case Z₁→aτ²/(R #Sha) and its equality with Ω is exactly the strong formula. Conversely the strong formula and rank and finiteness imply the desired limit for every positive k. TwoScales and Flagship implement this argument.

The second scale is useful. In a formal count model with r=m+h, h>0 and Sha=(ℚ/ℤ)^h the factor A_d=d^h cancels the excess growth at k=1. Then a single positive limit need not identify the rank, and k=2 differs by the factor 4^h. This is an algebraic control, not a proposed elliptic example.

## Verification and scope

Spec15.lean is the unmodified [statement at 69e74e3784cf](https://github.com/autonomy414941/truth-mines/blob/69e74e3784cf0d971aed783d728dbdb496b8705a/TruthMines/Results/BirchSwinnertonDyer/Statement.lean), SHA-256 152c91098bfb0a839bb9886e7176da3215b459f587047023f6608a6dc2709aed. It is imported under a scratch path. Lean 4.35.0, Truth Mines 147e86f6. The ten new or updated modules compiled without warnings and the total AuditLean list covers 67 declarations with only propext, Classical.choice and Quot.sound. The file containing the specification does not postulate the conjecture.

The numerical script thermal15.gp tests both k on conductors 389, 5077, 18496, 9248 and 146506816. At d=2 direct and dual Gaussian sums agree within 4·10⁻¹⁶ relatively. PARI ellrank initially gives sublattices of index 3 relative to the saturated lists for each of the first two curves. The script saturates at primes below 100. This finite bound does not by itself certify generation. For d=2^21 the deviations of Z_k(d)/Ω from 1 in a model with #Sha[d]=#Sha[2] are below 3.4·10⁻⁶. These higher levels are a scaling diagnostic and are not independent counts.

For E_n: y²=x(x−n)(x+n), n=34 or 3026, descent15.py independently enumerates #Sel₂=16 and 64. Use (x+n,x) in square classes with the torsion values given by the limiting derivative at a root. The only allowed supports are −1, 2 and the odd prime divisors of n. Elsewhere at good odd primes the local image is unramified. At the latter bad odd primes the two torsion points with x=0,n give independent classes by valuations and exhaust the local order four. At 2 their valuation vectors are again independent. For n=2 mod 16 the abscissa 5 gives a third vector with nontrivial unit part and trivial valuations since 5(25−n²)=1 mod 8. The local image has order eight by the kernel on a small formal subgroup. At infinity the image has two elements. Only the two indicated d=2 counts are claimed independently enumerated by this code. In particular the rank-two example n=3026 includes a factor four in the Selmer order beyond rational classes.

See original-products.md §6 for how to replace L in these tests by prime products under the proposed analytic estimates. No Result PR for the reduction alone.
