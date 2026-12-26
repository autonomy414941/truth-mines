# A charge-defect route past splitting of horizon charge

Read with the [rotating throat argument](../RotatingThroat/README.md). This argument addresses splitting of transformed horizon charge among multiple components. It still requires the individual periods of Θ₀ to vanish in order to construct a global Harrison family. Nothing about the sum of squared horizon charges is assumed or inferred. We first prove a local electrovac rigidity lemma and a compactness result for the limiting end. The claims of the note are paper arguments. Pointwise algebraic tests are identified below.

Use signature (−+++), the orientation of Radu arXiv:2610.09729, called [R], and contraction in the first slot. For this section F is the Maxwell two-form, not the vacuum Killing two-form.

## Two parallel pairs

Let an electrovacuum satisfy [R, (3.1)], let ℱ=F+i*F and assume ℱ_{ab}ℱ^{ab}≠0 on the open set under consideration. Say a pair consisting of a real vector X and complex function z satisfies the following equations,

    ∇_a X_b=Re(z̄ ℱ_{ab}),            dz=i_X ℱ.                (1)

The real inner product g(X,Y)+Re(z̄w) of two solutions is constant by direct differentiation. Its signature on the bundle is (1,5), with one negative direction.

**Lemma.** Suppose (S,Φ) satisfies (1) with g(S,S)+|Φ|²=1. If there is also a nonzero solution (V,Ψ) with g(V,V)+|Ψ|²=0, the Weyl tensor vanishes and ∇F=0 wherever Φ≠0.

Indeed write H¹=F, H²=*F. Commuting derivatives in (1), using dHⁱ=0, gives

    R_{ab cd} X^d
      = ∑ᵢ (Hⁱ_{da}Hⁱ_{bc}−Hⁱ_{db}Hⁱ_{ac}) X^d − Re(z̄ ∇_c ℱ_{ab}).

Here [∇_a,∇_b]X_c=R_{ab cd}X^d. The quadratic term equals the Ricci part of the Riemann tensor,

    (g_{ac}Ric_{bd}+g_{bd}Ric_{ac}−g_{ad}Ric_{bc}−g_{bc}Ric_{ad})/2.

This follows by substituting Ric_{ab}=2F_{ac}F_b{}^c−g_{ab}F²/2 and contracting the two alternating tensors. Equivalently check in a principal orthonormal frame with E and B parallel. The only independent nonzero entries on either side there are 0101 and 2323, both E²+B². Write 𝒞=C+i* C, the star on the first pair of the Weyl tensor. Taking the self-dual combination yields

    𝒞_{ab cd} X^d = −z̄ ∇_c ℱ_{ab}.                              (2)

Thus 𝒞 annihilates the complex vector D=Φ̄ V−Ψ̄ S. If 𝒞 is nonzero, D must be complex null, allowing D=0. Indeed choose a nonzero two-form among its rows in cd. This row is self-dual also in the last pair by the Weyl symmetries. Contraction from a non-null vector is injective on self-dual two-forms by an orthogonal frame over ℂ, since the electric entries determine all entries.

Put b=g(S,V)+Re(Φ̄Ψ), a real constant. The two norms give the exact complex bilinear identity

    g(D,D)=Ψ̄(Ψ̄−2b Φ̄).                                         (3)

On any open set where C≠0 this forces either Ψ≡0 or Ψ=2bΦ on a smaller nonempty open set. The first alternative is impossible because i_V ℱ=0 and ℱ is invertible. In fact (g⁻¹ℱ)²=−(ℱ_{ab}ℱ^{ab}/4) I. In the second alternative, differentiation and invertibility give V=2bS there, incompatible with the two norms and nonzero pair. A nonzero parallel pair cannot vanish at one point by ordinary differential uniqueness along curves. Thus C vanishes. Formula (2) for S gives ∇ℱ=0 where Φ≠0.

A symbolic expansion with six independent real entries of F checked the self-dual square, all 256 Ricci entries and (3). In particular (3) is a bilinear square, not a Hermitian norm. This distinction is necessary.

## Why the two pairs occur

For a Harrison limit in the conventions of [R, (3.4)–(3.6)], use S=S₀, Φ=Φ₀. Since the transformed Ernst potential is −1, we have

    g₀(S,S)=1−|Φ|²,   dΦ=i_S ℱ,
    i_S(dS♭+i*dS♭)=2Φ̄ dΦ.

At any point with S non-null, contraction with S determines the self-dual form, so ∇_a S_b=Re(Φ̄ℱ_{ab}). These equations hold through the stationary limit as well. Substitute the transformation in first jets at a point and change just the stationary metric value to make S non-null, prescribing dψ and the antisymmetric derivative of W by the potential and primitive equations. The symmetric spatial derivative of W stays free. The mixed components are fixed by stationarity and W(T)=d−D. The compatibility i_T dW=dD holds algebraically. The twist identity here uses only these first-order data, as in [R, (A.12)–(A.15)], so the equality passes to the original jets by continuity. This argument needs no axial symmetry.

A supercovariantly constant spinor on an open spacelike patch in the electrovac development gives the second pair locally, already if parallel only along the patch. Here are details of this use of the spinor equations. Use Chruściel–Reall–Tod, arXiv:gr-qc/0512116, equations (2.10)–(2.18), (5.13) and Appendix B, and the local development argument of Reall arXiv:2410.11956, Theorem 2.8, equations (24)–(25). The spinor current V is nonzero causal, with strictly positive normal component, and the scalar bilinear has squared modulus −g(V,V). The Killing development constructed from the lapse and shift of this current has the same initial metric, second form and electric and magnetic data, with the spinor fully parallel there. The construction is local. The auxiliary matter in that development has tensor χ V⊗V and electric and magnetic currents proportional to χ V, by the timelike and null alternatives and continuity. Its energy density vanishes on the original patch by the electrovac constraints. Since the current has nonzero normal component, χ vanishes there and hence locally along its Killing flow. Thus the auxiliary development is electrovac and agrees locally with the physical one by local uniqueness of the Einstein–Maxwell Cauchy problem. The bilinear identities give (1) for V. To track the conventions, in the opposite signature of (5.13) the derivative there contracts on the second index. Negate its scalar when changing to first-index contraction and reverse the lowered Killing one-form with the metric. With the dual orientation matched this gives precisely ∇V=Re(Ψ̄ℱ), dΨ=i_Vℱ. No assertion of supersymmetry at infinity of the original vacuum spacetime is involved.

In particular, the existence of a nonzero limiting parallel spinor on an end patch implies C=0 and ∇F=0 there. The hypotheses ℱ²≠0 and Φ≠0 hold far out since the limiting electric field tends to unit magnitude and Φ=−x+O(1) for inverted radius x. On a patch with possible zeros of Φ, they have empty interior as long as ℱ is invertible and S≠0. Continuity extends the conclusion. A parallel non-null Maxwell form and conformal flatness give a local product of a Lorentzian and a Riemannian surface. The two planes are the eigenspaces of the parallel Maxwell stress, and Einstein–Maxwell gives equal and opposite constant curvatures. On the connected region reached from this end they are −1 and +1 by the end normalization, and the Maxwell field is purely the oriented Lorentzian area form up to sign.

## A nonvanishing estimate independent of interior geometry

Here is the precise geometric hypothesis on hypersurfaces for this part. Suppose for q↓0 there are smooth complete spacelike hypersurfaces in the global Harrison spacetimes, each with one AF end and compact weakly future outer trapped boundary, arbitrary number of components. We use only the compact-interior-with-boundary version below. Suppose that for x≥R, with R large and fixed, each agrees with the radial end slice τ=constant in [R, (3.27), (4.33)], up to stationary translation. In the local argument the hypersurfaces may also be spacelike immersions with the stated initial data and a global future normal. The initial data theorems are intrinsic.

Set L=1+qx, x=1/ρ, and B=D_q/(4f). The AF time unit is τ/q, spatial coordinates are scaled by q. The ADM energy is 1 and the ADM momentum is zero. Indeed B=q²+2q/x+O_q(x⁻²) while γ has no ADM mass in the inverted chart. The relation m̂²+ŝ²=1+Ω_c gives dm̂(0)=0. If the cubic term of Ω_c in γ̂-normal coordinates is retained, γ has a pure odd angular trace term at order 1/x. It has zero spherical average and contributes zero to the ADM energy by the Euclidean flux formula. The remainder is O₂(x⁻²). Thus the ADM computation does not require removal of that cubic term. The shift decays quadratically at fixed q. The total electric charge is Q_q=√(1−q²) and the magnetic charge zero, by [R, (3.30)–(3.31)]. No componentwise charge inequality is being used.

Apply Bartnik–Chruściel arXiv:math/0307278, (11.19), (11.26) and the proofs of Theorems 11.9, 11.12. The slice is orientable and spin, the electrovac constraints make the matter terms zero, and the smooth data have the required decay for every fixed q. Choose an asymptotic constant spinor of norm one in the negative electric-charge eigenspace in (11.26). The boundary chirality condition (11.14) annihilates the two additional electromagnetic terms, with the geometric boundary term having the favorable trapped sign. Thus there is a Witten spinor ε_q with

    ∫ |𝒟^q ε_q|² ≤ 4π(1−Q_q) ≤ 4π q².                     (4)

All norms here are the positive hypersurface spin norms. The inequality concerns the entire supercovariant derivative, not just the contracted Dirac operator. We need no q-uniform estimate for the inverse Dirac operator. The asymptotic condition implies spherical L² convergence in norm to the constant along radii going to infinity, or along a subsequence, which suffices. For example the weighted square integrability of the difference against x⁻² times Euclidean volume implies the subsequence assertion at fixed q.

We now check estimates on the long transition 1≪x<∞ with constants uniform in 0<q≤1. Use Cartesian components with x the Euclidean radius. From [R, (4.2), (4.5), (4.33)–(4.35)] and the radial gauge,

    B=(L/x)²(1+O(x⁻¹)),   γ=δ+O(x⁻¹),    ϑ_q=O(L/x³),
    g_q=−B⁻¹(dτ+ϑ_q)²+Bγ.

The errors have one more power of decay after a Cartesian derivative, retaining the displayed factors of L. The slice metric h_q is (L/x)²(δ+O(x⁻¹)), with lapse (x/L)(1+O(x⁻¹)), shift covector O(1/(Lx)) and |k_q|_{h_q}=O(1/(L²x)). The last estimate follows by one derivative of the shift divided by the lapse, then raising two spatial indices to measure the norm. The unit stationary observer sees the complex electromagnetic covector with norm |dΦ_q|_γ because the lapse factor cancels the spatial metric scale. From Φ′_q(σ)=−2√(1−q²)/(1+q−(1−q)σ)² and dσ=(2/x²)dx+O(x⁻³) one gets

    |E|≤(1+O(x⁻¹))/L²,      |B_mag|=O(1/(xL²)).

Indeed the denominator before squaring is 2L/x+O(x⁻²), with imaginary part O(x⁻²), and the boost from this observer to the slice normal is O(1/(Lx)). The electric term of the spin connection (11.19) has operator norm ≤|E|/2 on a unit tangent vector by the Clifford relations. The other two terms cost at most C(|k|+|B_mag|). The intrinsic spin connection is metric compatible. Since |∂_x|_{h_q}=(L/x)(1+O(x⁻¹)), this proves the one-sided differential bound

    N′(x) ≤ [1/(2xL)+C/x²] N(x)+e(x),

where N(x) is the L² norm of ε_q over angles with the fixed unit sphere measure, and e(x) is the corresponding norm of 𝒟^q_{∂_x} ε_q. One can apply the norm inequality weakly, or regularize the squared norm before taking a square root. By volume and radial inverse metric comparison, (4) implies

    ∫_R^∞ x L e(x)² dx ≤ C q².

Integrate the differential inequality with the decreasing integrating factor from x to infinity. The factor in front of the error is at most one. Cauchy–Schwarz gives

    N(x) ≥ √(4π) exp(−C/x) √(qx/(1+qx))
               − C q √log(1+1/(qx)).                          (5)

In particular the L² norm on R<x<2R is ≥c_R√q for all sufficiently small q. The logarithmic error is o(√q). This calculation is sensitive to the coefficient of the electric term and to integrating the inequality in the correct direction.

Normalize by the actual L² norm on this one shell. The derivatives in (4) now tend to zero in L². On any connected fixed compact smooth chain of uniformly spacelike patches attached to that shell, with smooth limiting data, the normalized spinors have bounded H¹ norm on smaller patches. For precision, on a connected bounded Lipschitz domain containing the shell, failure of a uniform L² bound would allow further normalization to have unit L² norm on the domain. The covariant derivatives would tend to zero and the shell norm would tend to zero. Bounded connection coefficients give an H¹ bound in fixed smooth local frames. Rellich compactness would give an L²-unit parallel limit zero on the shell, impossible by parallel transport. Spin bundles can be identified by smooth orthonormalization on a fixed simply connected subdomain or on a finite chain with a fixed spin structure after passing to a subsequence. The same estimates give a nonzero parallel limit with the original normalization, smooth by the first-order equations. Its norm on the shell is one. This proves the local hypothesis of the two-pair lemma, without control of the interior hypersurfaces away from the chosen domains.

## End conclusion

On the radial end at q=0, (5) and the lemma prove that C=0 and ∇F=0. Apply the argument on each larger finite end interval and use stationarity to saturate the conclusion. In particular Ric is parallel. On the past null cone used in the [rotating throat argument](../RotatingThroat/README.md), Ric(L,L) is constant on each generator and tends to zero at the vertex in physical affine parameter, by the conformal estimates or by the expansion equation and θ=O(x⁻²), ∂_r θ=O(x⁻³). Thus it vanishes. The entire null tidal matrix vanishes by conformal flatness. The optical equation is now B′=−B² in a parallel screen. A nonzero eigenvalue would evolve as 1/(r+c), giving a nonzero positive 1/r term in the expansion at infinity, impossible. Therefore the screen stays round and F(L,e_A)=0. The development computation of the revised argument gives the exact product with Δ=r²+J²−1, and the original vacuum end is Kerr by inversion. This conclusion holds even when positive transformed charges are split among several horizons, provided the global family and hypersurfaces above exist. No inference about the interior is made from equality on the end alone.
