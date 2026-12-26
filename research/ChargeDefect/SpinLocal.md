# Direct propagation of the charged parallel spinor

w-8c2f. Replacement for the paragraph on the auxiliary Killing development in charge-defect-rigidity.md. This also fixes the duality convention for the Lean row calculation. Here and below electromagnetic fields are in the Einstein–Maxwell normalization Ric_ab = 2 F_ac F_b{}^c − g_ab F²/2.

## 1. A local propagation lemma

Let a smooth four-dimensional electrovacuum contain an open spacelike patch on which a smooth spinor is parallel in tangential directions for the spacetime supercovariant connection. The spinor extends locally across the patch as a fully supercovariantly parallel spinor. No assumption on the causal type of its current is required.

Use g with signature −+++ and ε₀₁₂₃=1 in a positive unit frame with future e₀. Use Clifford matrices for η=−g, so {γᵃ,γᵇ}=2ηᵃᵇ, and in this paragraph lower a gamma index with η. In the convention of Reall arXiv:2410.11956 (7), set

    P=F_ab γᵃ γᵇ/2,      A_a=P γ_a/2,      D_a=∇_a+A_a.

For the tensor indices and the Hodge star we keep g. Its Levi-Civita connection agrees with that of η. The key endomorphism identity is

    γᵃ [D_a,D_b]=0,                                                    (1)

where the bracket denotes curvature. Here is a proof with the coefficients. Adopt the convention [∇_a,∇_b]v_c=R_abcd v^d. The spin-curvature term with η is γᵃ R^η_abcd γᶜγᵈ/4 = Ric_bc γᶜ/2 by the algebraic Bianchi identity. Ric with both indices down is the same for g and η. The derivative terms vanish by γᵃ ∇_a P=0 (the two Maxwell equations), and γᵃ Q γ_a=0 for any pure two-form Q. The remaining term is

    γᵃ[A_a,A_b]=−γᵃ P γ_b P γ_a/4=P γ_b P/2=−Ric_bc γᶜ/2.

Indeed P γ_b P is a pure vector. Clifford reversion fixes it and it is odd. To verify the final equality, take the dense case of non-null F in a principal frame F₀₁=E, F₂₃=B. On the first two Clifford directions sandwiching with P gives the factor −(E²+B²), on the other two it gives +(E²+B²). Ric down is (E²+B²) diag(1,−1,1,1). This gives the stated equality, hence also the polynomial identity for null F.

Solve γᵃD_a ε=0 locally with the given spinor on the patch. This is the usual first-order symmetric hyperbolic Cauchy problem. In a frame adapted to a spacelike time foliation multiply by γ⁰, so the normal matrix is the identity and the spatial matrices γ⁰γⁱ are Hermitian. Work on a smaller coordinate neighborhood if necessary. Put U_b=D_b ε. Initially U_i=0 tangentially, and U_0=0 since γ⁰ is invertible. The tensor-spinor U satisfies

    γᵃD_a U_b = γᵃD_b U_a = −[A_b,γᵃ] U_a.

The first equality uses (1), the second differentiates the Dirac equation and uses Levi-Civita parallelism of the gamma tensor. D acts on the covector index by Levi-Civita. This is again a linear symmetric hyperbolic system with the same principal matrices repeated four times. Uniqueness gives U=0. Only a local development is needed, including when the initial data are immersed.

In particular there is no need to assert that electromagnetic currents and a matter scalar vanish on a glued Killing development. For precision on the earlier source citation, Reall Theorem 2.8 itself is a vanishing-charge theorem. Its *proof* at (24) discusses both current types and their common limit, and Chruściel–Reall–Tod gr-qc/0512116 Appendix B (B.9)–(B.15) constructs the auxiliary Killing development. Neither of these global conclusions is an input to (1).

## 2. Matching the intrinsic boundary problem

Take K_ij=g(∇_i e₀,e_j), E_i=F₀ᵢ and B_i=−(*F)₀ᵢ. For Bartnik–Chruściel math/0307278 use c(e₀)=γ⁰, c(e_i)=−γⁱ. Then the spin Gauss formula gives the intrinsic spin connection plus K_ij c(e_j)c(e₀)/2. The remaining term P γ_i/2 is exactly

    −c(E)c(e_i)c(e₀)/2 − ε_jkl B_j c(e_k)c(e_l)c(e_i)/4.

Thus the intrinsic connection in (11.19) is the restriction used in §1. The momentum equation in (11.18) has the right sign since Ric₀ᵢ=−2(E×B)_i. The Hamiltonian and both Gauss constraints vanish in the conventions of (11.18). The outward null expansion toward infinity is H+tr_boundary K as in (11.12). Flipping a charge sign only interchanges the charge eigenspaces at infinity. At the limiting end we need one nonzero parallel spinor, without prescribing a sign for its bilinears.

## 3. Bilinears without a timelike-current assumption

Set ε̄=ε†γ⁰, I=γ⁰γ¹γ²γ³, Vᵃ=ε̄ γᵃ ε, s=ε̄ε, p=ε̄ I ε. Both scalar functions are real. For Ψ=−s+i p, ℱ=F+i*F one has

    g(V,V)=−|Ψ|²,     V⁰=ε†ε,
    ∇_a V_b=Re(Ψ̄ ℱ_ab),     dΨ=i_V ℱ.                            (2)

Here V_b uses g. To check, ∇_a ε=−P γ_a ε/2 and ∇_a ε̄=ε̄ γ_a P/2, so s_a=F_ab Vᵇ and p_a=−(*F)_ab Vᵇ. The vector derivative uses

    −(γ_a P γ_b−γ_b P γ_a)/2=−F_ab Id+(*F)_ab I.

These identities follow by expanding on the six basis two-forms, or by Clifford anticommutation. For the norm take the Dirac frame γ⁰=diag(1,1,−1,−1), γⁱ with top right Pauli matrix σ_i and bottom left −σ_i, zero diagonal blocks. For ε=(u,v), V⁰=|u|²+|v|², Vⁱ=2Re(u†σ_i v), s=|u|²−|v|² and p=±2Im(u†v). The Pauli completeness relation gives ∑(Vⁱ)²=4(|u|²|v|²−Im(u†v)²). This proves the norm. Direct symbolic matrix expansion with arbitrary real F and complex spinor components independently verified the norm, both derivative formulas and the quadratic curvature signs (computation).

## 4. Frame dictionary for the two-pair argument

Keep (1)–(3) of charge-defect-rigidity.md, including the conjugation on the right of its commutator. For a complex two-form row H with H₂₃=j H₀₁ and its two cyclic analogues, j²=−1, the function contract j with E_i=H₀ᵢ is (i_X H)^♯, using g and first-index contraction. With ε₀₁₂₃=1, ℱ has j=−i, and the self-dual Weyl rows in the last pair have the same j. The commuted relation contracts on the *second* member of that pair, hence the row equation in first-index convention has **positive** right hand side z R for z=Φ̄ and R=(∇ℱ_ab)^♯. Similarly w=Ψ̄. Their gradients use ℱ̄ and the opposite parameter k=−j. This distinction is necessary even though both row calculations use the identical elementary inverse formula. The corrected Lean lemma two_pairs_row_zero uses independent j,k with j²=k²=−1. No larger geometry theorem is claimed by that file.

The resulting C=0 and ∇F=0 hold on open spacetime neighborhoods, so that no time-saturation argument at a tangency is needed. Neither the local curvature lemma nor the propagation lemma removes the global period obstruction for the existence of the Harrison metrics.
