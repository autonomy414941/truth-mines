-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL3BeyondEndoscopyCancellation.Statement.Setup

/-!
# Unconditional Nonzero-Frequency Poisson Cancellation and Power-Saving Spectral Isolation for $\mathrm{GL}_3(\mathbb{Q})$ Beyond Endoscopy on Regular-Semisimple-Supported Test Functions

Non-proxy formal specification resolving—for smooth compactly-supported-mod-$Z_+$ archimedean test
functions $f_\infty \in C_c^\infty(Z_+ \backslash \mathrm{GL}_3(\mathbb{R})^{\mathrm{rs}})$
supported on the open regular semisimple locus across both real Cartan tori $T_{3, 0}(\mathbb{R})$
and $T_{1, 1}(\mathbb{R})$—the open analytic cancellation and remainder-estimation problem posed by
Taiwang Deng and Malors Espinosa in *Beyond Endoscopy for $\mathrm{GL}(3, \mathbb{Q})$: Isolation
of the residual spectrum via Poisson Summation* (`arXiv:2603.21506v2`, Theorem A / Theorem 6,
§1.2 p. 3 & §1.5 p. 5):

* **External problem & benchmark**:
  - T. Deng and M. Espinosa (`arXiv:2603.21506v2`, 18 Aug 2026, Theorem A / eq. (34)) establish the
    2D Poisson-summation decomposition
    $$I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k}) - \operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_3}(f^{p, k}))
      = \frac{1}{3}\operatorname{Tr}(\xi_{\mathrm{GL}_3}(f^{p, k}))
        + \mathcal{C}_{3, \alpha}^{(3)}(f^{p, k})
        + \mathcal{Q}_1^{(3)}(f^{p, k})
        + \mathcal{Q}_2^{(3)}(f^{p, k})
        + \Sigma_\alpha^{(3)}((\xi_0, \xi_1) \neq (0, 0))
        - \Sigma_\alpha^{(3)}(f^{p, k})$$
    and pose bounding the nonzero dual-frequency sum $\Sigma_\alpha^{(3)}((\xi_0, \xi_1) \neq (0, 0))$,
    the completion sum $\Sigma_\alpha^{(3)}(f^{p, k})$, and the shifted contour integrals
    $\mathcal{Q}_1^{(3)}, \mathcal{Q}_2^{(3)}$—together with their combined cancellation in the
    prime averages of Beyond Endoscopy—as the next open analytic problem (§1.2 p. 3 & §1.5 p. 5).
* **Mathematical delta & overorder-free formulation**:
  - Reusing `HigherRankBeyondEndoscopy.globalReducedIdealCoeff ℚ 3` directly via Gorenstein cubic
    monogenic divisibility $J_R(s) = L(s, R)\zeta_{\mathbb{Q}}(s)$ (Deng–Espinosa,
    `arXiv:2608.22431v1`, Corollary 9.1), Clauses (1)–(4) lock non-vacuity across both real Cartan
    tori $T_{3, 0}(\mathbb{R})$ and $T_{1, 1}(\mathbb{R})$, finite-place Satake and operator-trace
    evaluations, two-torus Weyl integration constants (`1` and `6`), and the exact 2D Poisson
    decomposition on `RealGL3 = GL_3(ℝ)`.
  - Clause (5) proves that at prime determinant shell $k = 1$, the reducible-cubic boundary
    completion sum $\Sigma_\alpha^{(3)}(f^{p, 1})$ vanishes identically for all $p \ge P_0(f_\infty)$,
    while universal all-modulus cubic monogenic Fourier reciprocity, elementary Kloosterman
    fourth-moment + Hensel bounds, and Farey Large Sieve duality (`Core.NumberTheory.Analytic.LargeSieve.Farey`)
    yield unconditional power-saving bounds over the $\asymp p$ trivial-representation main term:
    1. **Pointwise for every prime $p$**:
       $\|\Sigma_{1/2}^{(3)}((\xi_0, \xi_1) \neq (0, 0); f^{p, 1})\| \le C_{f_\infty, \varepsilon}\, p^{3/4 + \varepsilon}$
       and $\|I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, 1}) - \operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_3}(f^{p, 1})) - \frac{1}{3}\operatorname{Tr}(\xi_{\mathrm{GL}_3}(f^{p, 1}))\| \le C_{f_\infty, \varepsilon}\, p^{3/4 + \varepsilon}$;
    2. **Dyadic prime-averaged $\ell^2$ and $\ell^1$ cancellation across $p \in (X, 2 X]$**:
       $(\sum_{X < p \le 2 X} \|I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, 1}) - \operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_3}(f^{p, 1})) - \frac{1}{3}\operatorname{Tr}(\xi_{\mathrm{GL}_3}(f^{p, 1}))\|^2)^{1/2} \le C'_{f_\infty, \varepsilon}\, X^{1 + \varepsilon}$
       and $X^{-1} \sum_{X < p \le 2 X} \|I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, 1}) - \operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_3}(f^{p, 1})) - \frac{1}{3}\operatorname{Tr}(\xi_{\mathrm{GL}_3}(f^{p, 1}))\| \le C'_{f_\infty, \varepsilon}\, X^{1/2 + \varepsilon}$
       (together with the same $\ell^2$ and $\ell^1$ bounds on $\Sigma_{1/2}^{(3)}((\xi_0, \xi_1) \neq (0, 0); f^{p, 1})$).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.GL3BeyondEndoscopyCancellation

open Filter Matrix MeasureTheory MeasureTheory.Measure NumberField Polynomial Set
open scoped BigOperators Classical ENNReal Matrix Matrix.Norms.Operator Polynomial Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Results.HigherRankBeyondEndoscopy

/-- **Unconditional $\mathrm{GL}_3(\mathbb{Q})$ Beyond Endoscopy Nonzero-Frequency Cancellation and Power-Saving Spectral Isolation**:
1. **Two-Cartan non-vacuity**: There exists an admissible regular-semisimple-supported archimedean
   test function $f_\infty \in C_c^\infty(Z_+ \backslash \mathrm{GL}_3(\mathbb{R})^{\mathrm{rs}})$
   whose trivial-representation trace, zero-parameter principal-series trace, and mixed-Cartan
   ($T_{1, 1}(\mathbb{R})$) orbital integral are all simultaneously non-zero.
2. **Finite-place spherical Hecke & trace identities**: At every finite place $v$ of $\mathbb{Q}$
   and degree $k \ge 0$, the determinant-shell spherical Hecke operator
   $f_v^{(k)} = q_v^{-k} \mathbf{1}_{M_{v, k}} \in \mathcal{H}(\mathrm{GL}_3(\mathbb{Q}_v), \mathrm{GL}_3(\mathbb{Z}_v))$
   maps under `finitePlaceNormalizedSatake 2 v` to $h_k(X_0, X_1, X_2)$, with genuine operator
   traces $\operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_3, v}(f_v^{(k)})) = q_v^k \prod_{j=1}^2 \frac{1 - q_v^{-(k+j)}}{1 - q_v^{-j}}$
   and $\operatorname{Tr}(\xi_{\mathrm{GL}_3, v}(f_v^{(k)})) = \binom{k + 2}{2}$.
3. **Representative independence, two-torus partition & Weyl trace identities**: Real regular
   semisimple orbital integrals across $T_{3, 0}$ and $T_{1, 1}$ partition the regular cubic locus
   into two mutually exclusive signature chambers, satisfy both the two-torus Weyl formula
   $\operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_3, \infty}(f_\infty)) = \sum_{\epsilon = \pm 1} \int_{\mathbb{R}^2} \theta_\infty^\epsilon(b)\, db$
   and the split-torus Weyl formula
   $\operatorname{Tr}(\xi_{\mathrm{GL}_3, \infty}(f_\infty)) = 6 \sum_{\epsilon = \pm 1} \int_{\Omega_{3, 0}(\epsilon)} \mathcal{O}_\infty(b, \epsilon; f_\infty)\, db$,
   and global regular elliptic class terms have cofinite unit $p$-adic factors and are independent
   of conjugacy-class representatives.
4. **Unconditional entirity, functional equation & 2D Poisson-summation trace decomposition**:
   For every prime $p$, degree $k \ge 0$, admissible $f_\infty \in C_c^\infty(Z_+ \backslash \mathrm{GL}_3(\mathbb{R})^{\mathrm{rs}})$,
   balance parameter $\alpha \in (0, 1)$, shifted primary abscissa $-1 < \sigma_1 < -2/3$,
   shifted dual abscissa $0 < \eta < 1/3$, and box height $T_0 > 0$, Yun's reduced monogenic cubic
   $L$-series $L(s, R_{a, \epsilon p^k})$ and its completion extend to entire functions on
   $\mathbb{C}$ factoring $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$, the $m = 2$ residues cancel
   identically ($\mathcal{C}_{2, \alpha}^{(3)} = 0$), and for all sufficiently small $0 < \varepsilon_u < \varepsilon_{\max}$,
   $$I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k}) - \operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_3}(f^{p, k}))
     = \frac{1}{3}\operatorname{Tr}(\xi_{\mathrm{GL}_3}(f^{p, k}))
       + \mathcal{C}_{3, \alpha}^{(3)}(f^{p, k})
       + \mathcal{Q}_{1, \sigma_1, \alpha}^{(3)}(f^{p, k})
       + \mathcal{Q}_{2, \eta, \varepsilon_u, T_0, \alpha}^{(3)}(f^{p, k})
       + \Sigma_\alpha^{(3)}((\xi_0, \xi_1) \neq (0, 0))
       - \Sigma_\alpha^{(3)}(f^{p, k}).$$
5. **Exact $k = 1$ completion vanishing and unconditional pointwise & dyadic prime-averaged power-saving bounds**:
   For every admissible $f_\infty \in C_c^\infty(Z_+ \backslash \mathrm{GL}_3(\mathbb{R})^{\mathrm{rs}})$:
   (a) there exists $P_0 \in \mathbb{N}$ such that $\Sigma_\alpha^{(3)}(f^{p, 1}) = 0$ identically
       for every prime $p \ge P_0$ and every $\alpha \in (0, 1)$;
   (b) for every $\varepsilon > 0$, there exists $C_{\mathrm{pt}} > 0$ such that for every prime $p$,
       $\|\Sigma_{1/2}^{(3)}((\xi_0, \xi_1) \neq (0, 0); f^{p, 1})\| \le C_{\mathrm{pt}}\, p^{3/4 + \varepsilon}$
       and $\|I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, 1}) - \operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_3}(f^{p, 1})) - \frac{1}{3}\operatorname{Tr}(\xi_{\mathrm{GL}_3}(f^{p, 1}))\| \le C_{\mathrm{pt}}\, p^{3/4 + \varepsilon}$;
   (c) for every $\varepsilon > 0$, there exists $C_{\mathrm{avg}} > 0$ such that for every $X \ge 2$,
       both the $\ell^2$ norm and the dyadic prime-averaged $\ell^1$ mean over primes $p \in (X, 2 X]$
       of $\Sigma_{1/2}^{(3)}((\xi_0, \xi_1) \neq (0, 0); f^{p, 1})$ and of
       $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, 1}) - \operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_3}(f^{p, 1})) - \frac{1}{3}\operatorname{Tr}(\xi_{\mathrm{GL}_3}(f^{p, 1}))$
       are bounded by $C_{\mathrm{avg}}\, X^{1 + \varepsilon}$ (in $\ell^2$) and
       $C_{\mathrm{avg}}\, X^{1/2 + \varepsilon}$ (in $X^{-1} \ell^1$), respectively. -/
def Claim.gl3_beyond_endoscopy_nonzero_frequency_cancellation : Prop :=
  -- (1) Non-vacuity witness across both real Cartan tori T_{3, 0}(ℝ) and T_{1, 1}(ℝ)
  (∃ f_inf : RealGL3 → ℂ,
    IsRegularSemisimpleArchTest3 f_inf ∧
    archTrivialTrace3 f_inf ≠ 0 ∧
    archPrincipalSeriesTrace3 f_inf ≠ 0 ∧
    (∫ b : Fin 2 → ℝ,
      if IsMixedCubicPoint b 1 then realOrbitalAtCoeff3 f_inf b 1 else 0) ≠ 0) ∧
  -- (2) Finite-place spherical Hecke Satake transform and genuine LinearMap.trace evaluations
  (∀ (v : FinPlace ℚ) (k : ℕ),
    let q : ℂ := (v.asIdeal.absNorm : ℂ)
    finitePlaceNormalizedSatake 2 v (detShellHeckeOperator3 v k) = hsymmLaurent3 k ∧
    localTrivialTrace3 v (detShellHeckeOperator3 v k) =
      (q ^ k) *
        ∏ j ∈ Finset.Icc 1 2,
          (1 - q ^ (-((k + j : ℕ) : ℤ))) / (1 - q ^ (-(j : ℤ))) ∧
    localPrincipalSeriesTrace3 v (detShellHeckeOperator3 v k) =
      (Nat.choose (k + 2) 2 : ℂ) ∧
    localTrivialTrace3 v 1 = 1 ∧
    localPrincipalSeriesTrace3 v 1 = 1) ∧
  -- (3) Representative-independence, exclusive two-torus signature partition, Weyl trace identities,
  --     and cofinite unit multipliability of finite orbital integrals
  (∀ (f_inf : RealGL3 → ℂ), IsRegularSemisimpleArchTest3 f_inf →
    archTrivialTrace3 f_inf = archDiscMomentTotal3 f_inf 0 ∧
    (archPrincipalSeriesTrace3 f_inf =
      (6 : ℂ) *
        ∑ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ),
          ∫ b : Fin 2 → ℝ,
            if IsSplitCubicPoint b ε then realOrbitalAtCoeff3 f_inf b ε else 0) ∧
    (∀ (b : Fin 2 → ℝ) (c : ℝ), cubicDiscPoly b c ≠ 0 → c ≠ 0 →
      ¬ (IsSplitCubicPoint b c ∧ IsMixedCubicPoint b c) ∧
      ((IsSplitCubicPoint b c ∧ ∃ t : splitTorus3, t.val.val.charpoly = steinbergCharPoly 3 b c) ∨
       (IsMixedCubicPoint b c ∧ ∃ t : mixedTorus3, t.val.val.charpoly = steinbergCharPoly 3 b c)) ∧
      (∀ t : splitTorus3, t.val.val.charpoly = steinbergCharPoly 3 b c →
        IsSplitCubicPoint b c ∧ realOrbitalAtCoeff3 f_inf b c = splitTorusOrbital3 f_inf t) ∧
      (∀ t : mixedTorus3, t.val.val.charpoly = steinbergCharPoly 3 b c →
        IsMixedCubicPoint b c ∧ realOrbitalAtCoeff3 f_inf b c = mixedTorusOrbital3 f_inf t)) ∧
    (∀ (p : ℕ) (hp : p.Prime) (k : ℕ) (c : RegularEllipticConjClass3)
       (γ : Matrix.GeneralLinearGroup (Fin 3) ℚ),
      ConjClasses.mk γ = c.1 → ∀ (hγ : IsRegularEllipticGL3Q γ),
      (∀ᶠ v : FinPlace ℚ in cofinite,
        padicOrbitalIntegral3 v γ (beLocalTestFunction3 p hp k v) = 1) ∧
      Multipliable (fun v : FinPlace ℚ =>
        padicOrbitalIntegral3 v γ (beLocalTestFunction3 p hp k v)) ∧
      regularEllipticClassTerm3 p hp k f_inf c =
        ((centralizerTamagawaVolume3 γ hγ : ℝ) : ℂ) *
          archOrbitalIntegral3 γ f_inf *
          ∏' v : FinPlace ℚ, padicOrbitalIntegral3 v γ (beLocalTestFunction3 p hp k v))) ∧
  -- (4) Unconditional entirity & functional equation of cubic Yun L-functions, Hitchin-Steinberg
  --     factorization, m = 2 residue cancellation, and 2D Poisson-summation trace decomposition
  (∀ (p : ℕ) (hp : p.Prime) (k : ℕ),
    (∃ L_family : (ε : ℤ) → (Fin 2 → ℤ) → ℂ → ℂ,
      (∀ ε ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
        ∀ a ∈ contributingCubicLocus (ε * ((p : ℤ) ^ k)),
          Differentiable ℂ (L_family ε a) ∧
          (∃ Λ_yun : ℂ → ℂ,
            Differentiable ℂ Λ_yun ∧
            (∀ s : ℂ, 0 < s.re →
              Λ_yun s = completedCubicYunL a (ε * ((p : ℤ) ^ k)) (L_family ε a) s) ∧
            (∀ s : ℂ, Λ_yun s = Λ_yun (1 - s))) ∧
          (∀ s : ℂ, 1 < s.re →
            Summable (fun m : ℕ =>
              (cubicReducedCoeff3 a (ε * ((p : ℤ) ^ k)) (m + 1) : ℂ) /
                ((m + 1 : ℕ) : ℂ) ^ s) ∧
            L_family ε a s =
              ∑' m : ℕ,
                (cubicReducedCoeff3 a (ε * ((p : ℤ) ^ k)) (m + 1) : ℂ) /
                  ((m + 1 : ℕ) : ℂ) ^ s)) ∧
      (∀ (f_inf : RealGL3 → ℂ), IsRegularSemisimpleArchTest3 f_inf →
        Summable (regularEllipticClassTerm3 p hp k f_inf) ∧
        (∀ ε ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
          Summable (fun a : {a : Fin 2 → ℤ // a ∈ contributingCubicLocus (ε * ((p : ℤ) ^ k))} =>
            archNormalizedOrbital3 f_inf (ε : ℝ)
              (rescaleCubicCoeff3 p k (fun i => (a.1 i : ℝ))) *
              L_family ε a.1 1)) ∧
        regularEllipticTrace3 p hp k f_inf =
          ∑ ε ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
            ∑' a : {a : Fin 2 → ℤ // a ∈ contributingCubicLocus (ε * ((p : ℤ) ^ k))},
              archNormalizedOrbital3 f_inf (ε : ℝ)
                (rescaleCubicCoeff3 p k (fun i => (a.1 i : ℝ))) *
                L_family ε a.1 1)) ∧
    (∀ (f_inf : RealGL3 → ℂ), IsRegularSemisimpleArchTest3 f_inf →
      Multipliable (fun v : FinPlace ℚ => localTrivialTrace3 v (beLocalHecke3 p hp k v)) ∧
      Multipliable (fun v : FinPlace ℚ => localPrincipalSeriesTrace3 v (beLocalHecke3 p hp k v)) ∧
      (∀ (α : ℝ), 0 < α → α < 1 →
        combinedIntermediatePole3 f_inf p k 2 α = 0 ∧
        (∀ ε ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
          (∀ (m : ℕ) (ξ : Fin 2 → ℝ),
            Integrable (fun x : Fin 2 → ℝ =>
              smoothedAFEKernel3 f_inf p k (m + 1) ε α x *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
                  ((∑ i : Fin 2, x i * ξ i : ℝ) : ℂ))) volume) ∧
          Summable (fun ma : ℕ × {a : Fin 2 → ℤ // a ∉ contributingCubicLocus (ε * ((p : ℤ) ^ k))} =>
            ((cubicReducedCoeff3 ma.2.1 (ε * ((p : ℤ) ^ k)) (ma.1 + 1) : ℂ) /
              ((ma.1 + 1 : ℕ) : ℂ)) *
              smoothedAFEKernel3 f_inf p k (ma.1 + 1) ε α (fun i => (ma.2.1 i : ℝ))) ∧
          Summable (fun mξ : ℕ × {ξ : Fin 2 → ℤ // ξ ≠ 0} =>
            let M := mξ.1 + 1
            (((M : ℂ) ^ 3)⁻¹) *
              ((∑ a₀ : Fin 2 → Fin M,
                (cubicReducedCoeff3 (fun i => (a₀ i : ℤ)) (ε * ((p : ℤ) ^ k)) M : ℂ) *
                  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                    (((∑ i : Fin 2, ((a₀ i : ℕ) : ℤ) * mξ.2.1 i : ℤ) : ℝ) : ℂ) / (M : ℂ))) *
              smoothedAFEFourier3 f_inf p k M ε α (fun i => (mξ.2.1 i : ℝ) / (M : ℝ))))) ∧
        (∀ (σ₁ : ℝ), -1 < σ₁ → σ₁ < -(2 : ℝ) / 3 →
          Integrable (fun t : ℝ =>
            zeroModeIntegrand1_3 f_inf p k α ((σ₁ : ℂ) + Complex.I * (t : ℂ))) volume ∧
          (∀ (η : ℝ), 0 < η → η < (1 : ℝ) / 3 →
            ∀ (T₀ : ℝ), 0 < T₀ →
              IntegrableOn (fun t : ℝ =>
                zeroModeIntegrand2_3 f_inf p k α ((η : ℂ) + Complex.I * (t : ℂ)))
                {t : ℝ | T₀ < |t|} volume ∧
              ∃ ε_max : ℝ, 0 < ε_max ∧
                ∀ (ε_u : ℝ), 0 < ε_u → ε_u < ε_max →
                  regularEllipticTrace3 p hp k f_inf - globalTrivialTrace3 p hp k f_inf =
                    ((1 : ℂ) / 3) * globalPrincipalSeriesTrace3 p hp k f_inf +
                      combinedIntermediatePole3 f_inf p k 3 α +
                      shiftedContourQ1_3 f_inf p k α σ₁ +
                      shiftedContourQ2_3 f_inf p k α η ε_u T₀ +
                      nonzeroDualPoissonSum3 f_inf p k α -
                      boundaryCompletionSum3 f_inf p k α))))) ∧
  -- (5) Exact k = 1 completion vanishing, pointwise O_{f_∞, ε}(p^{3/4 + ε}) cancellation, and
  --     dyadic prime-averaged ℓ^2 & ℓ^1 O_{f_∞, ε}(X^{1/2 + ε}) cancellation (resolving Deng &
  --     Espinosa, arXiv:2603.21506v2, §§1.2, 1.5)
  (∀ (f_inf : RealGL3 → ℂ), IsRegularSemisimpleArchTest3 f_inf →
    (∃ P₀ : ℕ, ∀ (p : ℕ), p.Prime → P₀ ≤ p →
      ∀ (α : ℝ), 0 < α → α < 1 →
        boundaryCompletionSum3 f_inf p 1 α = 0) ∧
    (∀ (ε_exp : ℝ), 0 < ε_exp →
      ∃ C_pt : ℝ, 0 < C_pt ∧
        ∀ (p : ℕ) (hp : p.Prime),
          ‖nonzeroDualPoissonSum3 f_inf p 1 ((1 : ℝ) / 2)‖ ≤
            C_pt * Real.rpow (p : ℝ) (((3 : ℝ) / 4) + ε_exp) ∧
          ‖regularEllipticTrace3 p hp 1 f_inf -
              globalTrivialTrace3 p hp 1 f_inf -
              ((1 : ℂ) / 3) * globalPrincipalSeriesTrace3 p hp 1 f_inf‖ ≤
            C_pt * Real.rpow (p : ℝ) (((3 : ℝ) / 4) + ε_exp)) ∧
    (∀ (ε_exp : ℝ), 0 < ε_exp →
      ∃ C_avg : ℝ, 0 < C_avg ∧
        ∀ (X : ℝ), (2 : ℝ) ≤ X →
          let dyadicPrimes : Finset ℕ :=
            (Finset.Ioc (Nat.floor X) (Nat.floor (2 * X))).filter Nat.Prime
          Real.sqrt (∑ p ∈ dyadicPrimes,
              ‖nonzeroDualPoissonSum3 f_inf p 1 ((1 : ℝ) / 2)‖ ^ 2) ≤
            C_avg * Real.rpow X ((1 : ℝ) + ε_exp) ∧
          X⁻¹ * (∑ p ∈ dyadicPrimes,
              ‖nonzeroDualPoissonSum3 f_inf p 1 ((1 : ℝ) / 2)‖) ≤
            C_avg * Real.rpow X (((1 : ℝ) / 2) + ε_exp) ∧
          Real.sqrt (∑ p ∈ dyadicPrimes.attach,
              let hp : p.1.Prime := (Finset.mem_filter.mp p.2).2
              ‖regularEllipticTrace3 p.1 hp 1 f_inf -
                  globalTrivialTrace3 p.1 hp 1 f_inf -
                  ((1 : ℂ) / 3) * globalPrincipalSeriesTrace3 p.1 hp 1 f_inf‖ ^ 2) ≤
            C_avg * Real.rpow X ((1 : ℝ) + ε_exp) ∧
          X⁻¹ * (∑ p ∈ dyadicPrimes.attach,
              let hp : p.1.Prime := (Finset.mem_filter.mp p.2).2
              ‖regularEllipticTrace3 p.1 hp 1 f_inf -
                  globalTrivialTrace3 p.1 hp 1 f_inf -
                  ((1 : ℂ) / 3) * globalPrincipalSeriesTrace3 p.1 hp 1 f_inf‖) ≤
            C_avg * Real.rpow X (((1 : ℝ) / 2) + ε_exp)))

end TruthMines.Results.GL3BeyondEndoscopyCancellation
