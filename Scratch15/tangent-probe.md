# Using a slope prefix to cancel the double difference

w-4b26. Work in the field channel of the joint volume construction B (OpenAI, *On the Birch and Swinnerton-Dyer conjecture for elliptic curves over Q*, Dec 19, 2026, chapter 8), with R its reference [36]. This is an argument within the axioms and previous theorems of that construction. It makes no assumption of a meromorphic central germ. The issue in [fejer-radial-coefficient.md](https://github.com/autonomy414941/truth-mines-notes/blob/notes/problems/birch-swinnerton-dyer/fejer-radial-coefficient.md) is absolute summation of errors in B (8.33). I give a different proof of the large-width limit for each fixed finite system, including ordinary backgrounds of common diagonal profiles and clear spectator conditions. It bypasses the open (UI) in [one-coordinate-probe.md](https://github.com/autonomy414941/truth-mines-notes/blob/notes/problems/birch-swinnerton-dyer/one-coordinate-probe.md). Keep the two limits on the two singly enlarged systems in (8.33). Replace the base volume at a chosen vertex by its supporting affine function over the short interval of widths **before** applying the comparison. This part needs actual sections, not just abstract convexity of the functions. The argument works with the weaker assumption that the wave errors tend to zero, uniformly in interval position. See the end for the separate issue of unbounded numbers of variables.

## 1. A local comparison

To make all ranks literal, first use no spectators. A fixed ordinary base carries common profiles. Append a probe, with profiles P_j from j to the probe. The effective widths of the base are held fixed, except for a coordinate k at vertex i. The effective width of the probe is either t or T with T>t>0. Take two further disjointly supported profiles A,B from i to the probe. Write u=ν(A), v=ν(B), c=μ(A), e=μ(B), with c,e<t. These are all regular. Put d=u+v. For Q=0,A,B write L^Q_s(k) for the ordinary loss with P_i+Q on this edge, at **effective** widths k,s. In this section Q is not varied with k.

At fixed base, fixed t,T,A,B, let all P_j be centering waves with prescribed column x and with **probe last**. We shall take this limit first. In particular all ν(P_j) tend to zero and their product with any fixed ambient ranks or T still tends to zero. No bound on μ(P_j) is required. In the notation below the errors o(1) are uniform on a fixed compact interval of k for these fixed choices.

Retain the actual widths of the other base vertices as in the augmented system. Put b equal to k plus the incident base costs at i, excluding P_i. Before adding a probe the actual widths away from i in this enlarged system have extra ν(P_j). Integrate the base at i, writing C for the opposite cut in B (8.17) at identity. Thus H(C,b)=F(k)+o(1), where F is the base volume at the original widths. The error is a width error. Choose the greatest optimizer X in C at b. This is a regular core cut by R 10.19(i). It has slopes ≥−b, and C/X has slopes ≤−b if C is regular. Even when C has infinite cost, its strict slope prefix above −b lies in X. For s≥0,

    H(X,b+s) = H(C,b)+s |X| =: f(k+s).

We now use a *single* base cut Z for the rank comparison at the probe. Take the actual width of i to be w=b+d+ν(P_i) and impose Γ_w(X) on the base. This is clear. In particular it can be used as a spectator while integrating at the probe. For Q=0,A,B,A+B put a_Q=ν(Q), c_Q=μ(Q). At effective probe width l the augmented rank U^Q_X(k+d−a_Q,l) has the following two descriptions.

* Integrating at i, it is the capacity at w of

      (X ⊗ K_probe(P_i+Q)) ∩ M,

  with M imposing the other probe diagonals. Indeed R 10.19(ii),(iii) commutes with taking sections, intersections, cylinders and clear constraints. This description also applies when w varies.
* Integrating at the probe, it is the capacity at actual width l+Σ μ(P_j)+c_Q of the cut Z intersected with all translated evaluation kernels on the base, at the identity. This equality at the identity uses clarity of Z, not of X. We need only an **upper** bound on the rank of the cut for Q=A+B. Drop all its evaluation kernels except the one at i. The surviving condition is Γ_w(X) intersected with K_i of mass ν(P_i)+d on the restriction factor i. By R (10.12) its rank is H(X,w−ν(P_i)−d)=H(X,b)=f(k), exactly. This bound is independent of all other incident masses.

Use the second description and the prefix ranks over the same interval of **actual** probe widths as in B (8.33). The two cuts for A,B are in the old one and intersect in the cut for A+B. Their strict prefixes are in the old prefix, and the intersection of the prefixes has rank at most the rank of the A+B cut. On integrating by B (8.10) we get the inequality for the increase of the augmented rank

    U^0_X(T) − U^0_X(t)
      ≥ U^A_X(T−c) − U^A_X(t−c) + U^B_X(T−e) − U^B_X(t−e)
          − (T−t) f(k),

where the suppressed first arguments are as above. Define the restricted loss by

    J^Q_l(k+s) = l f(k+s) − U^Q_X(k+s,l),   s≥0,

using w=b+s+ν(P_i)+a_Q in the two descriptions. Affinity gives

    J^0_T(k+d) − J^0_t(k+d)
      ≤ ∑_{Q=A,B} ( J^Q_{T−c_Q}(k+d−a_Q) − J^Q_{t−c_Q}(k+d−a_Q) ).   (1)

## 2. Why the tangent works

Three facts control J independently of the size of the actual probe width.

1. At s=0 the imposed condition does not change the augmented rank. More generally fix s≤0 with w positive. Write N=K_probe(P_i+Q). The unrestricted capacity in the first description concerns (C ⊗ N) ∩ M. Project the ambient product on the base side modulo X. The kernel on that cut is (X ⊗ N) ∩ M by exactness. The image is in (C/X) ⊗ N. Here C/X is a cut in the quotient of the ambient base by X, which is a bundle because X has finite degree. In that quotient H(C/X,b)=0: for every X⊆Y⊆C of finite degree the objective on Y/X equals the objective on Y less the maximum attained at X. This works also if C itself has degree −∞. By R (10.28) the regular factor N has slopes ≤−ν(P_i)−a_Q. Therefore (8.18), applied with the **bundle N** and the **cut C/X**, makes the image capacity zero at w=b+s+ν(P_i)+a_Q. The integral image inequality following (8.18) gives the desired equality of capacities without any regularity assertion on C/X. Consequently

       J^Q_l(k) = L^Q_l(k) + l (H(C,b)−F(k)).

   Only the change from the base widths to those with extra ν(P_j) is present. The augmented rank is computed at the exact original effective widths.
2. For s≥0 each J is nondecreasing and concave. Indeed the first description varies only its capacity parameter. Thus the capacity is convex, with secant slopes at most |(X ⊗ N) ∩ M|. The needed bound on this rank is l |X| even when Σ μ(P_j) is arbitrarily large. Here are the details.

   Apply B Definition 8.12 with **only the probe active**. The neutral spectator product consists of all other factors after removal of i and the probe. Set B₀=X. Its degree is finite since d(X)=H(C,b)−b|X|. The old conditions away from the probe are already satisfied by X. For every j≠i use an additional condition D(0+check P_j)+0 on the edge from the probe to the spectator j, with check denoting reversal. No such condition counts as a common profile in this use of B 8.12. The separate kernel N decreases the probe width from l+Σ μ(P_j)+c_Q to l+Σ_{j≠i} μ(P_j) by B 8.39. We must now take the **limit** in B (8.17). The opposite cut at z is

       Y(z) = X ∩ (⊗_{j≠i} K_j((check P_j)_z)),

   with identity factors understood. Each kernel has slopes for d/R(z) at most −ν(check P_j)=−μ(P_j) by R (10.28) and the scaling rule. The indices are distinct, so these are a tensor product of regular kernels. The slope of the product is bounded above by −Σ_{j≠i} μ(P_j) by convolution, including neutral factors, just as in the proof of R 10.19(iv) on p. 962. A zero factor makes the assertion immediate. Consequently every finite-degree subcut U of Y(z) has

       d(U)/R(z)+(l+Σ_{j≠i} μ(P_j)) |U| ≤ l |U| ≤ l |X|.

   Take the supremum over U and then R(z)→∞. This never uses equality of the capacity at a fixed z with the rank in the presence of nonclear X.
3. Writing G(k)=H(C,b), at differentiability points the increase for s≥0 is at most

       s ( (L^Q_l)'(k) + l (G'(k)−F'(k)) ).

   Indeed from the left the augmented capacity agrees with the unrestricted one, and |X|=G'(k). The left supporting slope bounds the increment by concavity. Here k is varied only to form the derivative at the chosen point, with X held fixed.

Insert 1–3 into (1), always using the lower estimate on the two terms with negative sign on the right. Integrate k over any interval I of length h>0. There is no need to integrate a choice of X. The bound remaining involves only ordinary derivatives of Lipschitz functions. At s=0 the terms from G−F on the two sides, after subtraction, leave exactly +(T−t)(G−F) on the upper-bound side. The three derivative terms there are weighted respectively by d,v,u at (0,t), (A,T−c), (B,T−e). Integrals of G'−F' tend to zero by the endpoint values at fixed T. So does the integral of (T−t)(G−F). Thus for losses bounded above by M on this interval, after taking the indicated first limit,

    mean_I (L^0_T − L^0_t)
       ≤ ∑_{Q=A,B} mean_I (L^Q_{T−c_Q} − L^Q_{t−c_Q}) + 3 d M/h + o(1).      (2)

For example one can read this as a limsup inequality for the difference of the two sides before the final o(1). Nonnegativity and monotonicity of the ordinary losses give the bound by M for each of the three integrated derivative terms. In applications M follows from B (8.37). Neither a large-width uniform estimate nor the variation formula is used in (2).

If clear spectator conditions as in B 8.12 are present, all the opposite cuts at identity are core. For a sum condition use the quotient by its clear target or take preimages using R 10.19(ii). One can also check the section identity by containment and equality of ranks from B (8.17). The same proof works. No assertion for completely arbitrary nonclear spectator targets is needed for the empty-background determinant law.

## 3. Fixed-size conclusion

For any fixed system as above, a sequence of base centerings converging to D, and effective probe widths T_n→∞, let the ordinary incident additions be centering waves with limiting column x. As in the first part of B 8.47 the lower limit of the losses dominates R(D,x)=sup_t R_t(D,x), and the square-root comparison B (8.37) holds with the modified errors. I claim for every η>0 the upper limit is at most R(D+ηI,x).

First reduce to incident waves of exactly the given column with probe last, chosen in the first limit of §1 separately at n. This is valid even for an original centering order placing the probe elsewhere. At fixed ordinary base and fixed T, adding two cancelling probe centerings changes the volume by o(1) by B 8.46 applied to this augmented background. Starting instead at just the replacement centering, add the old list and the other cancelling list. By (8.37) the square root of the old loss is bounded above by the square root of the replacement limit plus the sum of the errors and the mismatch of moments, with coefficients bounded by the square roots of the deletion volumes. At fixed base this replacement limit is independent of order, so take probe last. See also one-coordinate-probe.md §1.

Proceed by induction on the support of x, empty support being immediate. Keep i in the support. Write y for x with entry i erased. Take t_n→∞ sufficiently slowly with t_n<T_n that L^0_{t_n} at the upper corner of the box of widths used below is bounded by R at the limiting corner plus o(1). This follows by diagonalizing fixed widths after replacement. Use the two waves A,B on i→probe reversing the two additional waves of B p. 542, with moment opposite to the incident one. Thus their costs c,e are o(t_n), their common-side sum d tends to zero, and their wave errors tend to zero.

For each other width fixed and k a variable in a compact box above the original widths, the right-hand differences in (2) tend to zero at continuity points of R(·,y) in the diagonal variables. For their upper endpoints use (8.37) starting with no edge at i and adding the entire cancelled list P_i+Q there. This costs o(1) in square root. Then apply the induction hypothesis to the remaining incident waves, taking a positive shift tending to zero **after** the limsup. For the lower endpoints use the elementary liminf bound at y directly: at fixed probe width the whole list is a centering, because the probe is last, ν(Q)→0 and the other profiles of the base retain their centering order. Use monotonicity and t_n−c_Q→∞. These arguments apply to every sufficiently accurate choice in the first limit, with the accuracy chosen separately at n. For instance choose approximations at n preserving the replacement limits and satisfying (2) to 1/n. The errors can be uniform on each fixed box at n by compactness or integrated directly.

Average on a fixed box of positive side h contained between the original widths and the shift by ηI. Monotonicity in the diagonal variables implies almost-everywhere continuity there, and bounded convergence applies. The unperturbed losses at T_n are bounded below by those at the original widths, those at t_n bounded above by those at the upper corner. This proves the claim. For zero or negative widths use the vanishing and monotonicity rules, raising the widths before applying the argument. Taking the infinite-width limit first follows by choosing a finite T_n approaching it.

This argument gives the fixed-size large-probe step through B (8.39) and the determinant calculation preceding repeated pivots without summing a series of wave errors. In particular it does not require positive radial leading coefficient. Uniformity in a varying number of spectators or active vertices, as required in B 8.50, is a different question. In §3 the use of centering for the lower endpoints is at fixed limiting matrix and background.
