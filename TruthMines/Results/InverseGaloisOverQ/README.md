# Realization of $\mathrm{SL}_2(\mathbb{F}_{17})$ as a Galois Group over $\mathbb{Q}$

This package constructs an explicit degree-$4896$ Galois extension $M_{4896} / \mathbb{Q}$ (`M4896`) and establishes unconditionally in Lean 4 that

$$\mathrm{IsGalois}\;\mathbb{Q}\;M_{4896} \qquad\text{and}\qquad (M_{4896} \simeq_{\mathbb{Q}} M_{4896}) \;\simeq_*\; \mathrm{SL}_2(\mathbb{F}_{17}),$$

together with the pure-Mathlib existential theorem `Claim.exists_galois_extension_rat_sl2f17` in [`Statement.lean`](Statement.lean) and its proof `exists_galois_extension_rat_sl2f17` in [`Solution.lean`](Solution.lean), stated purely in standard Mathlib types (`Field`, `Algebra ℚ`, `FiniteDimensional ℚ`, `IsGalois ℚ`, `AlgEquiv`, `MulEquiv`, `Matrix.SpecialLinearGroup (Fin 2) (ZMod 17)`). Every algebraic certificate, polynomial irreducibility proof, and automorphism identity is verified directly inside the Lean 4 kernel (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Mathematical background and prior art

The inverse Galois problem over $\mathbb{Q}$ asks whether every finite group $G$ occurs as $\mathrm{Gal}(M/\mathbb{Q})$ for a finite Galois extension $M/\mathbb{Q}$. For the two-dimensional projective and special linear groups over a prime field $\mathbb{F}_\ell$:

- **Projective quotient $\mathrm{PSL}_2(\mathbb{F}_\ell)$.** Shih (*Math. Ann.* 207 (1974), 99–120) realized $\mathrm{PSL}_2(\mathbb{F}_\ell)$ over $\mathbb{Q}$ whenever $2$, $3$, or $7$ is a quadratic non-residue modulo $\ell$, and Zywina (*Duke Math. J.* 164(12) (2015), 2253–2292) completed the realization of $\mathrm{PSL}_2(\mathbb{F}_\ell)$ over $\mathbb{Q}$ for every prime $\ell \ge 5$.
- **Parity and central-embedding obstructions for $\mathrm{SL}_2(\mathbb{F}_\ell)$.** By contrast, realizing the double cover $\mathrm{SL}_2(\mathbb{F}_\ell)$ of order $\ell(\ell^2 - 1)$ over $\mathbb{Q}$ faces two coupled arithmetic obstructions:
  1. *Evenness:* any homomorphism $\rho : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{SL}_2(\mathbb{F}_\ell)$ has $\det \rho = 1$, so $\rho$ is **even** ($\det \rho(c) = +1$ for complex conjugation $c$). Hence $\mathrm{SL}_2(\mathbb{F}_\ell)$ cannot arise over $\mathbb{Q}$ from the $\ell$-torsion of elliptic curves over $\mathbb{Q}$ (where the Weil pairing forces $\det = \chi_\ell$, which is odd) or from Deligne representations attached to holomorphic modular eigenforms of weight $k \ge 2$.
  2. *Brauer obstruction and the $\ell \equiv \pm 1 \pmod 8$ barrier:* lifting a $\mathrm{PSL}_2(\mathbb{F}_\ell)$-extension $L/\mathbb{Q}$ through the nonsplit central extension
     $$1 \longrightarrow \{\pm I\} \longrightarrow \mathrm{SL}_2(\mathbb{F}_\ell) \longrightarrow \mathrm{PSL}_2(\mathbb{F}_\ell) \longrightarrow 1$$
     is governed by a cohomology class in $H^2(\mathrm{Gal}_{\mathbb{Q}}, \{\pm 1\}) = \mathrm{Br}_2(\mathbb{Q})$ that depends on the arithmetic of $L$ (many $\mathrm{PSL}_2(\mathbb{F}_\ell)$-extensions over $\mathbb{Q}$ fail to lift).
- **Published realizations of $\mathrm{SL}_2(\mathbb{F}_\ell)$ over $\mathbb{Q}$.** Prior to this work, $\mathrm{SL}_2(\mathbb{F}_\ell)$ had been realized over $\mathbb{Q}$ only for $\ell \in \{2, 3, 5, 7, 11, 13, 19\}$:
  - $\ell = 2, 3$: solvable groups $S_3$ and $\mathrm{SL}_2(\mathbb{F}_3)$ of orders $6$ and $24$;
  - $\ell = 5$ (order $120$): Sonn (*Canad. J. Math.* 32(2) (1980), 281–293), Mestre (*J. Algebra* 131(2) (1990), 483–495), Plans (*Math. Res. Lett.* 14(3) (2007), 443–452);
  - $\ell = 7$ (order $336$): Mestre (*C. R. Acad. Sci. Paris Sér. I* 319(8) (1994), 781–782);
  - $\ell = 11$ (order $1320$): Klüners (*J. Symbolic Comput.* 30(6) (2000), 733–737);
  - $\ell = 13$ (order $2184$) and $\ell = 19$ (order $6840$): Karabiyik (`arXiv:2609.03946v1`, September 2026).

  Both Klüners ($\ell = 11 \equiv 3 \pmod 8$) and Karabiyik ($\ell = 13 \equiv 5 \pmod 8$, $\ell = 19 \equiv 3 \pmod 8$) establish solvability of the central embedding problem via **Böge's criterion** (*J. Reine Angew. Math.* 410 (1990), 153–159, Satz 1) and Serre's trace-form Witt invariant (*Comment. Math. Helv.* 59(4) (1984), 651–676), by pulling back the Schur double cover $\widetilde{A}_{\ell+1} \to A_{\ell+1}$ along the natural degree-$(\ell+1)$ permutation embedding $\mathrm{PSL}_2(\mathbb{F}_\ell) \hookrightarrow A_{\ell+1}$. However, when $\ell \equiv \pm 1 \pmod 8$, the restriction of $\widetilde{A}_{\ell+1}$ to $\mathrm{PSL}_2(\mathbb{F}_\ell)$ **splits** as $\{\pm I\} \times \mathrm{PSL}_2(\mathbb{F}_\ell)$ (cf. `arXiv:2609.03946v1`, §2.1), so Böge's criterion does not apply. Consequently, **$\ell = 17$ ($17 \equiv 1 \pmod 8$, $|\mathrm{SL}_2(\mathbb{F}_{17})| = 4896$) was the smallest prime for which $\mathrm{SL}_2(\mathbb{F}_\ell)$ was not known to occur as a Galois group over $\mathbb{Q}$**, and the first prime $\ell > 7$ in the $\ell \equiv \pm 1 \pmod 8$ regime.

| Prime $\ell$ | $\|\mathrm{SL}_2(\mathbb{F}_\ell)\|$ | $\ell \bmod 8$ | Pullback of $\widetilde{A}_{\ell+1}$ to $\mathrm{PSL}_2(\mathbb{F}_\ell)$ | Status over $\mathbb{Q}$ |
| --- | ---: | ---: | --- | --- |
| $5$ | $120$ | $5$ | $\mathrm{SL}_2(\mathbb{F}_5)$ (nonsplit) | Sonn 1980; Mestre 1990; Plans 2007 |
| $7$ | $336$ | $7$ | Split (quaternion algebra construction) | Mestre 1994 |
| $11$ | $1320$ | $3$ | $\mathrm{SL}_2(\mathbb{F}_{11})$ (Böge's criterion) | Klüners 2000 |
| $13$ | $2184$ | $5$ | $\mathrm{SL}_2(\mathbb{F}_{13})$ (Böge's criterion) | Karabiyik 2026 (`arXiv:2609.03946v1`) |
| **$17$** | **$4896$** | **$1$** | **Split ($\{\pm I\} \times \mathrm{PSL}_2(\mathbb{F}_{17})$)** | **This package (`exists_galois_extension_rat_sl2f17`, machine-checked in Lean 4)** |
| $19$ | $6840$ | $3$ | $\mathrm{SL}_2(\mathbb{F}_{19})$ (Böge's criterion) | Karabiyik 2026 (`arXiv:2609.03946v1`) |

## Proof architecture

Rather than relying on unformalized class field theory, global Brauer reciprocity, or computer-algebra Galois-group heuristics, we construct the entire degree-$4896$ field $M_{4896}$ and all $4896$ of its $\mathbb{Q}$-automorphisms explicitly inside Lean 4:

1. **Explicit four-step field tower $\mathbb{Q} \subset K_{18} \subset E_{144} \subset L_{2448} \subset M_{4896}$ ($18 \times 8 \times 17 \times 2 = 4896$).**
   - *Projective stem field $K_{18} = \mathbb{Q}[X]/(f_{18}(X))$ (`BasePolyF18.lean`):* $f_{18} \in \mathbb{Z}[X]$ is an explicit monic totally real polynomial of degree $18$ whose splitting field $L_{2448}$ has Galois group $\mathrm{PSL}_2(\mathbb{F}_{17})$ and trivial central $\mathrm{SL}_2(\mathbb{F}_{17})$ embedding obstruction across all places. Irreducibility of $f_{18}$ over $\mathbb{Q}$ is certified via two-prime Rabin modular factorization certificates at $p_1 = 13$ (degrees $1 + 17$) and $p_2 = 5$ (degrees $9 + 9$), which simultaneously certify irreducibility of the deflated degree-$17$ polynomial $g_{17}(X) = f_{18}(X)/(X - \alpha_{18}) \in K_{18}[X]$.
   - *Integral LLL-reduced $\mathcal{O}_{K_{18}}$-basis (`Ok18Ring.lean`):* an explicit $\mathbb{Z}$-basis of $\mathcal{O}_{K_{18}}$ with verified $18 \times 18 \times 18$ multiplication tensor `mtOk18` keeps tower coefficients compact across all symbolic calculations.
   - *Borel cyclic layer $E_{144} = K_{18}[Z]/(h_8(Z))$ and splitting field $L_{2448} = E_{144}[Y]/(g_{17}(Y))$ (`Tower4896.lean`):* $h_8(Z) = Z^8 + c_6 Z^6 + c_4 Z^4 + c_2 Z^2 + c_0 \in K_{18}[Z]$ cuts out the degree-$8$ Borel stabilizer extension above $K_{18}$, certified irreducible modulo a degree-$1$ prime of $K_{18}$ above $p_3 = 59$. Since $\gcd(8, 17) = 1$, $g_{17}$ remains irreducible over $E_{144}$, giving $[L_{2448} : \mathbb{Q}] = 2448$.
   - *Explicit quadratic central lift $M_{4896} = L_{2448}(\sqrt{\gamma})$ (`Tower4896.lean`):* an explicit non-square element $\gamma \in E_{144}^\times \subset L_{2448}^\times$ solves the $\mathrm{SL}_2(\mathbb{F}_{17}) \twoheadrightarrow \mathrm{PSL}_2(\mathbb{F}_{17})$ embedding problem directly in characteristic zero; irreducibility of $X^2 - \gamma$ over $L_{2448}$ is certified modulo a split prime above $p_4 = 19421$ via Euler's quadratic non-residue criterion.
2. **Three generating $\mathbb{Q}$-automorphisms $(\tau, \sigma, \delta)$ and bit-packed 2D Kronecker kernel certificates (`L2448Fast.lean`, `L2448Packed.lean`, `AutDelta.lean`, `AutSigma*.lean`, `AutTau*.lean`).**
   - We construct three explicit $\mathbb{Q}$-algebra automorphisms `autTau`, `autSigma`, `autDelta : M4896 ≃ₐ[ℚ] M4896` corresponding to the standard generators
     $$T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \qquad S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}, \qquad D(3) = \begin{pmatrix} 3 & 0 \\ 0 & 6 \end{pmatrix}$$
     of $\mathrm{SL}_2(\mathbb{F}_{17})$ (where $3$ has multiplicative order $16$ modulo $17$), together with explicit coboundary witnesses $w_\gamma, u_\gamma \in L_{2448}^\times$ satisfying $\sigma(\gamma) = \gamma w_\gamma^2$ and $\tau(\gamma) = \gamma u_\gamma^2$.
   - All polynomial vanishing identities in $L_{2448}$ are verified in Lean's C++ kernel (`decide +kernel`) via a fully structurally recursive, power-of-two bit-shift 2D Kronecker substitution engine (`L2448Fast.lean`) paired with zero-CPS factored bilinear $\mathcal{O}_{K_{18}}$ multiplication (`ok18MulDirect`) and three-stage bit-packed modular reduction (`l2448RedPacked`, `cert2DSubCheckPacked`, `cert2DAddCheckPacked` in `L2448Packed.lean`). All heavy certificate modules form a single linear import chain with bounded per-declaration WHNF cache footprint so that parallel 4-core builds remain well below 16 GB RAM.
3. **Seven-relation Steinberg–Bruhat presentation and split-prime uniqueness (`SL2F17.lean`, `SteinbergPresentation.lean`, `SteinbergVerify.lean`).**
   - `SteinbergPresentation.lean` proves purely algebraically that any triple $(\tau, \sigma, \delta)$ in a group $G$ satisfying seven finite Bruhat–Steinberg relations (`τ^17 = 1`, `δ^16 = 1`, `σ^2 = δ^8`, `σ δ σ⁻¹ = δ⁻¹`, `δ τ δ⁻¹ = τ^9`, `σ τ σ = τ^16 σ τ^16`, `σ τ^3 σ = τ^11 σ δ τ^11`) induces a group homomorphism $\Phi : \mathrm{SL}_2(\mathbb{F}_{17}) \to G$.
   - `SL2F17.lean` proves purely algebraically that every nontrivial normal subgroup of $\mathrm{SL}_2(\mathbb{F}_{17})$ contains $-I = D(3)^8$, so $\Phi(-I) = \delta^8 \neq 1$ implies $\Phi$ is injective.
   - `SteinbergVerify.lean` lifts the discrete valuation at the completely split prime $p_5 = 171713$ (`UniformizerValuation`) through all four tower layers to simple roots $(16407, 28137, 17867, 42829) \in \mathbb{F}_{171713}^4$. An inductive valuation-subring tracking invariant (`TracksNat`) proves that any $\psi \in \mathrm{Aut}_{\mathbb{Q}}(M_{4896})$ fixing those four residues modulo $\mathfrak{P}_{171713}$ fixes all four tower generators in characteristic zero (by simple-root uniqueness modulo $\mathfrak{P}_{171713}$) and is therefore the identity. A single kernel certificate `cert_allSteinbergMod` over $\mathbb{F}_{171713}$ verifies all seven Steinberg relations and $\delta^8 \neq 1$.
   - Comparing cardinalities gives $4896 = |\mathrm{SL}_2(\mathbb{F}_{17})| \le |\mathrm{Aut}_{\mathbb{Q}}(M_{4896})| \le [M_{4896} : \mathbb{Q}] = 4896$, establishing both `IsGalois ℚ M4896` (via `IsGalois.of_card_aut_eq_finrank`) and `(M4896 ≃ₐ[ℚ] M4896) ≃* SL₂(𝔽₁₇)`.

## Module layout

| File | Contents |
| --- | --- |
| [`Statement.lean`](Statement.lean) | Pure-Mathlib claim `Claim.exists_galois_extension_rat_sl2f17` |
| [`Solution.lean`](Solution.lean) | Proof export of `exists_galois_extension_rat_sl2f17` from `m4896_isGalois` and `m4896_galoisGroup_mulEquiv_sl2f17` |
| [`SL2F17.lean`](SL2F17.lean) | Standard generators `matT`, `matS`, `matD` of `SL₂(𝔽₁₇)`, Bruhat normal-form generation, order $4896$, and injectivity criterion via central involution `matNegI` |
| [`SteinbergPresentation.lean`](SteinbergPresentation.lean) | Purely algebraic construction of `mkHom : SL2F17 →* G` from any 7-relation Steinberg–Bruhat triple `(τ, σ, δ)` |
| [`ModPIrreducibility.lean`](ModPIrreducibility.lean) | Kernel-verifiable Rabin modular irreducibility and two-prime degree-partition irreducibility criteria over `ℚ` |
| [`UniformizerValuation.lean`](UniformizerValuation.lean) | Unramified prime valuation subrings `V.A ⊂ K` and simple-root lifting/uniqueness across `AdjoinRoot` towers |
| [`BasePolyF18.lean`](BasePolyF18.lean) | Degree-$18$ polynomial `f18 : ℚ[X]`, Rabin certificates at $p = 13$ and $p = 5$, stem field `K18`, and deflated degree-$17$ factor `g17` |
| [`Ok18Ring.lean`](Ok18Ring.lean) | LLL-reduced integral basis of $\mathcal{O}_{K_{18}}$ and verified $18 \times 18 \times 18$ multiplication structure tensor `mtOk18` |
| [`Tower4896.lean`](Tower4896.lean) | Construction and irreducibility of `E144` ($p_3 = 59$), `L2448` ($\gcd(8,17)=1$), and `M4896` ($p_4 = 19421$), proving `[M4896 : ℚ] = 4896` |
| [`TowerPolyRing.lean`](TowerPolyRing.lean), [`Kronecker3D.lean`](Kronecker3D.lean), [`Ok18Poly.lean`](Ok18Poly.lean) | Multivariate polynomial rings and soundness of 3D Kronecker substitution over `Ok18` |
| [`AutDelta.lean`](AutDelta.lean) | Construction of the order-$16$ diagonal torus automorphism `autDelta : M4896 ≃ₐ[ℚ] M4896` |
| [`L2448Fast.lean`](L2448Fast.lean) | Tail-recursive power-of-two bit-shift 1D/2D Kronecker multiplication and single-unpack difference/sum verifiers |
| [`L2448Packed.lean`](L2448Packed.lean) | Factored bilinear `Ok18` multiplication (`ok18MulDirect`) and three-stage bit-packed modular reduction (`l2448RedPacked`) |
| [`AutSigmaBeta1.lean`](AutSigmaBeta1.lean)–[`AutSigma.lean`](AutSigma.lean) | Nine-stage linear checkpoint chain constructing and certifying the Weyl automorphism `autSigma : M4896 ≃ₐ[ℚ] M4896` |
| [`AutTau1.lean`](AutTau1.lean)–[`AutTau.lean`](AutTau.lean) | Four-stage linear checkpoint chain constructing and certifying the unipotent automorphism `autTau : M4896 ≃ₐ[ℚ] M4896` |
| [`SteinbergVerify.lean`](SteinbergVerify.lean) | Split-prime $p_5 = 171713$ valuation-subring tracking (`TracksNat`), `cert_allSteinbergMod`, `m4896_isGalois`, and `m4896_galoisGroup_mulEquiv_sl2f17` |
