# A conditional comparison for the adelic boundary pole, with a rank-two witness

The proposed boundary pole in the higher adelic approach to the rank conjecture can disappear entirely. The [Lean comparison](Statement.lean) takes two independent points (via the resulting lower bound on the Mordell–Weil rank), a specified Artin factorization and functional equation, and five central analytic decisions in an elliptic Euler product. It derives analytic rank two and rules out the predicted pole for **every** possible arithmetic rank $r\ge2$ with the specified fibre and unit data.

The [certificate and arithmetic reduction](../../../certificates/fesenko-central-zeros/README.md) apply this to 11a1 over Serre's real quaternion field. The two-point proof is independent of any rank upper bound. Classical rank-zero and rank-one theorems on the constituents further give $r=2$. This is an example of rank equality where the unit-corrected prediction calls for an eighth-order pole but the boundary is holomorphic. The application includes written proofs using classical theorems. It is not an end-to-end Lean construction of the example.

## What is being tested?

Let $I$ index the zero section and sections for a basis modulo torsion. Let $J$ index all components of singular fibres except the one meeting the zero section in each. Write $h=|I|=r+1$, $j=|J|$ and $u=r_1+r_2-1$.

1. [Fesenko, Moscow Math. J. **8** (2008), §9, pp. 36–37 of the linked text](https://ivanfesenko.org/wp-content/uploads/2021/10/ada.pdf#page=36) specifies these sets and says “We would like to show that the order of the pole of the zeta integral at $s=1$ equals $2|I|+2|J|$.” Part (b) proposes this same order for the integrated boundary. This is explicitly an expectation. The example rules out this positive pole without needing the thesis below or a condition on a weak closure.
2. [Fesenko, *Analysis on arithmetic schemes. II*, §58, pp. 89–90](https://ivanfesenko.org/wp-content/uploads/2021/10/a2.pdf#page=89) adds “taking into account the structure of the group of units of the ring of integers of $k$”. For the vertical product in §48 the unit contribution to the order is $2u$. Even subtracting this from the expected pole order fails here.
3. [W. Czerniawska (2018), §§8.1–8.2](https://eprints.nottingham.ac.uk/56069/1/Thesis.pdf#page=176) spells out the unit-corrected criterion. Direct access to this thesis can be restricted. For audit, here is the text from the indexed copy, printed p. 173, with typesetting normalized and the repeated “model” retained.

> Theorem 8.2.5. For an elliptic curve the property ⊚ for model its model with only double multiplicative split singularities holds if and only if the pole of $\omega(|\ |^s_2)$ equals $2(|I|+|J|-r_1-r_2+1)$.
>
> Corollary 8.2.6. The property ⊚ for a model of an elliptic curve with double multiplicative split singularities is equivalent to the fact that the order of zero of $L_E$ at $s=1$ equals the rank of the free part of $E(k)$ i.e. the rank part of the BSD Conjecture.

Section 8.1 (pp. 164–165) specifies the sections and components and assumes meromorphic continuation and functional equation. The property in Definition 8.2.4 concerns the inner integrals on a space and its weak closure. It is one side of each equivalence. Thus their conjunction implies that rank equality forces a pole of order $2(h+j-u)$ when this is positive. We test this implication. We do not identify which step involving ⊚ fails, or assess the unpublished reference there.

## Checking the integral against public formulas

Use the standard test and suppress a common positive constant. The following references are to [*Analysis on arithmetic schemes. II*](https://ivanfesenko.org/wp-content/uploads/2021/10/a2.pdf).

* [§40, pp. 53–54](https://ivanfesenko.org/wp-content/uploads/2021/10/a2.pdf#page=54) gives the square of the one-dimensional integral “at $s/2$ on $k(y)$” and the product over the horizontal curves. Here $k(y)=K$ for each section. The real and complex gamma terms involve $\Gamma(s/4)^2$ and $\Gamma(s/2)^2$, respectively. This gives the factor $H(s)=\Lambda_K(s/2)^{2h}$ of [Statement/Integral.lean](Statement/Integral.lean). In particular the central argument is $1/2$.
* [§48, p. 72](https://ivanfesenko.org/wp-content/uploads/2021/10/a2.pdf#page=72) gives the minimal Weierstrass quotient and the affine-line factors for the regular model. Each split $I_m$ contributes $m-1$ factors with exponent $1-s$. Combining with §40 gives the whole integral
$$
 Z(s)=H(s)C^{1-s}
 \left(\frac{\zeta_K(s)\zeta_K(s-1)}
 {L(E/K,s)\prod_{i=1}^{j}(1-q_i^{1-s})}\right)^2 .
$$
Here $C=\prod_{v\ {\rm bad}}q_v^{f_v+m_v-1}$, $f_v$ the conductor exponent. The component norms are repeated. The code calls the expression after $H$ the vertical part and removes $\zeta_K(s-1)^2$ temporarily in the proof.
* [§§45–46, pp. 66–68](https://ivanfesenko.org/wp-content/uploads/2021/10/a2.pdf#page=67) give $\omega=Z-\xi(s)-\xi(2-s)$ with $\xi$ entire. Only analyticity of the subtraction is used. The formula on the convergence half-plane determines the continuation. See also [Suzuki 0805.4547, pp. 3–4](https://arxiv.org/pdf/0805.4547#page=3).

In the example, the functional equation follows as well. The elliptic completion has weight $(205^6\,11^4)^s(\Gamma(s)/(2\pi)^s)^8$. The archimedean quotient from the two completed Dedekind factors relative to the elliptic completion is proportional to $(s-1)^{-8}$ by duplication. The conductor and the eight component factors contribute $11^8$ and $(11^4)^8$ to $C$, respectively. Squaring removes the sign.

## What the calculation establishes

The product and quaternionic central zeros are classical, going back in particular to [Armitage](https://link.springer.com/article/10.1007/BF01404125). Neither the product alone nor such a zero decides whether the elliptic denominator cancels all the zeros or whether the ranks agree. Here we determine all five elliptic contributions, independently exhibit two rational directions, and check the split model and hypotheses on the same field. This gives an actual test of both the pole proposal and the numerical implication at equal ranks.

For this field, $u=7$, $j=8$. The faithful Artin factor has sign $-1$ and occurs twice, so $H$ has order at least $4(r+1)$. The shifted zeta contributes at least $14$ after squaring. The denominator and zeta pole cost $2(8+2+1)=22$. The remaining order is at least $4(r-1)\ge4$, whereas $2(h+j-u)\ge8$. Subtracting an analytic function cannot produce a pole. The argument concerns this integral and leaves BSD itself open.

The [field input audit](fields.md) supplies the witness for every clause of the Artin predicate. The [arithmetic reduction](../../../certificates/fesenko-central-zeros/README.md) identifies the elliptic factors and the precise boundary of the verified computations.
