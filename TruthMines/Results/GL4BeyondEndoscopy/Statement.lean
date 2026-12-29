-- SPDX-License-Identifier: MIT
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TruthMines.Results.GL4BeyondEndoscopy.Statement.Setup

/-!
# Unconditional Beyond Endoscopy Poisson-Summation Isolation of $\mathbf{1}_{\mathrm{GL}_4}$ and $-\frac{1}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4})$ from $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$ for $\mathrm{GL}_4(\mathbb{Q})$

Non-proxy formal specification of the unconditional Beyond Endoscopy Poisson-summation isolation
of the trivial representation $\mathbf{1}_{\mathrm{GL}_4}$ and the zero-frequency principal-series
contribution $-\frac{1}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4}(f^{p, k}))$ from the regular
elliptic part $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$ of the Arthur–Selberg trace formula for
$\mathrm{GL}_4(\mathbb{Q})$:

* extending the unconditional Beyond Endoscopy Poisson-summation zero-mode isolation stage from
  $\mathrm{GL}_2(\mathbb{Q})$ (Altuğ, *Compositio Math.* **151** (2015)) and
  $\mathrm{GL}_3(\mathbb{Q})$ (Deng & Espinosa, `arXiv:2603.21506v2`, Theorem 6; cf. Lee,
  `arXiv:2607.03083v1`, Theorem 1.3) to the regular elliptic trace $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$
  of $\mathrm{GL}_4(\mathbb{Q})$ (towards the first problem in Arthur, *A stratification related to
  characteristic polynomials*, *Adv. Math.* **327** (2018), 425–469,
  DOI 10.1016/j.aim.2017.06.020), excluding non-regular elliptic classes
  ($Q(X)^2$ and $4 \mid k$ central classes) from $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$.
  No spectral decomposition or identification of the Speh contributions in the remainder is
  asserted; and
* bypassing (rather than solving) the degree-4 non-Gorenstein overorder recursion problem posed in
  Deng & Espinosa (`arXiv:2608.22431v1`, §1.5, p. 5) by feeding known quartic monogenic inputs—Yun's
  local orbital/ideal-zeta identity and local functional equation (`arXiv:1303.2420`, Theorems 1.2 &
  2.5, Corollary 4.6), Tate's global Hecke functional equation (`TruthMines.Core.NumberTheory.Arith.Thesis`),
  and Uchida / van der Waall Dedekind divisibility $\zeta_{\mathbb{Q}}(s) \mid \zeta_E(s)$ via the
  solvable $S_4$ Galois closure and monomial Artin induction of the 3D augmentation representation
  (the signed pair-partition argument in `QuarticArtinDivisibility.lean`, using the Core
  Artin Euler theory and nontrivial quadratic Hecke $L$-function holomorphy)—into an overorder-free single-sum approximate
  functional equation, `HigherRankBeyondEndoscopy` zero-frequency $q$-binomial evaluation, and
  three-torus ($T_{4, 0}, T_{2, 1}, T_{0, 2}$) Weyl integration on $\mathrm{GL}_4(\mathbb{R})$.

Clauses (1)–(4) serve as non-vacuity and fidelity witnesses locking measure normalizations,
Hecke traces, Cartan signature partitions, and known Yun / Uchida–van der Waall $L$-function inputs;
Clause (5) states the $\mathrm{GL}_4(\mathbb{Q})$ zero-mode isolation identity.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.GL4BeyondEndoscopy

open Filter Matrix MeasureTheory MeasureTheory.Measure NumberField Polynomial Set
open scoped BigOperators Classical ENNReal Matrix Matrix.Norms.Operator Polynomial Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

/-- **Unconditional Beyond Endoscopy Poisson isolation from $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$ for $\mathrm{GL}_4(\mathbb{Q})$**:
1. **Non-vacuity**: There exists an admissible smooth compactly-supported-mod-$Z_+$ archimedean
   test function $f_\infty \in C_c^\infty(Z_+ \backslash \mathrm{GL}_4(\mathbb{R}))$ whose
   trivial-representation trace and zero-parameter principal-series trace are both non-zero.
2. **Finite-place spherical Hecke & trace identities**: At every finite place $v$ of $\mathbb{Q}$
   and degree $k \ge 0$, the determinant-shell spherical Hecke operator
   $f_v^{(k)} = q_v^{-3k/2} \mathbf{1}_{M_{v, k}} \in \mathcal{H}(\mathrm{GL}_4(\mathbb{Q}_v), \mathrm{GL}_4(\mathbb{Z}_v))$
   maps under the normalized Satake isomorphism to the complete homogeneous symmetric polynomial
   $h_k(X_0, X_1, X_2, X_3)$, with genuine operator traces
   $\operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_4, v}(f_v^{(k)})) = q_v^{3k/2} \prod_{j=1}^3 \frac{1 - q_v^{-(k+j)}}{1 - q_v^{-j}}$
   and $\operatorname{Tr}(\xi_{\mathrm{GL}_4, v}(f_v^{(k)})) = \binom{k + 3}{3}$.
3. **Representative independence, torus partition & Weyl trace identities**: Real regular
   semisimple orbital integrals across $T_{4, 0}, T_{2, 1}, T_{0, 2}$ partition the regular quartic
   locus into three mutually exclusive signature chambers, satisfy both the three-torus Weyl formula
   $\operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_4, \infty}(f_\infty)) = \sum_{\epsilon = \pm 1} \int_{\mathbb{R}^3} \theta_\infty^\epsilon(b)\, db$
   and the split-torus Weyl formula
   $\operatorname{Tr}(\xi_{\mathrm{GL}_4, \infty}(f_\infty)) = 24 \sum_{\epsilon = \pm 1} \int_{\Omega_{4, 0}(\epsilon)} \mathcal{O}_\infty(b, \epsilon; f_\infty)\, db$,
   and global regular elliptic class terms have cofinite unit $p$-adic factors (`Multipliable`) and
   are independent of representatives.
4. **Unconditional entirity, completed functional equation & Hitchin–Steinberg factorization**:
   For every prime $p$, degree $k \ge 0$, sign $\epsilon \in \{\pm 1\}$, and irreducible quartic
   parameter $a \in V_4(\epsilon p^k)$, Yun's reduced monogenic quartic $L$-series
   $L^{\mathrm{Yun}}(s, R_{a, \epsilon p^k}) = \sum_{m \ge 1} C_4(a, \epsilon p^k; m) m^{-s}$
   and its archimedean completion $\Lambda^{\mathrm{Yun}}(s, R_{a, \epsilon p^k})$ extend to entire
   functions on $\mathbb{C}$ satisfying $\Lambda^{\mathrm{Yun}}(s) = \Lambda^{\mathrm{Yun}}(1 - s)$,
   and $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$ equals
   $\sum_{\epsilon = \pm 1} \sum_{a \in V_4(\epsilon p^k)} \theta_\infty^\epsilon(p^{-k \bullet / 4} a) L^{\mathrm{Yun}}(1, R_{a, \epsilon p^k})$.
5. **Overorder-free 3D Poisson summation and the exact regular-elliptic identity**:
   For every prime $p$, degree $k \ge 0$, admissible $f_\infty$, balance parameter
   $\alpha \in (0, 1)$, shifted primary abscissa $\max(-1, -3/(4\alpha)) < \sigma_1 < -3/4$,
   shifted dual abscissa $0 < \eta < 1/4$, and box height $T_0 > 0$, all double series, Fourier
   integrals, discriminant moments, and contour segments converge absolutely (with no degenerate
   fallback values), the $z = -1/2$ and $u = +1/2$ intermediate zeta-pole residues cancel
   identically ($\mathcal{C}_{2, \alpha}^{(4)} = 0$), and for all sufficiently small indentation
   widths $0 < \varepsilon_u < \varepsilon_{\max}$,
   $$I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k}) - \operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_4}(f^{p, k}))
     = -\frac{1}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4}(f^{p, k}))
       + \mathcal{C}_{3, \alpha}^{(4)}(f^{p, k})
       + \mathcal{C}_{4, \alpha}^{(4)}(f^{p, k})
       + \mathcal{Q}_{1, \sigma_1, \alpha}^{(4)}(f^{p, k})
       + \mathcal{Q}_{2, \eta, \varepsilon_u, T_0, \alpha}^{(4)}(f^{p, k})
       + \Sigma_\alpha^{(4)}(\xi \neq 0)
       - \Sigma_\alpha^{(4)}(f^{p, k}).$$ -/
def Claim.gl4_beyond_endoscopy_isolation : Prop :=
  -- (1) Non-vacuity witness: genuine admissible archimedean test with non-zero traces
  (∃ f_inf : RealGL4 → ℂ,
    IsAdmissibleArchTest4 f_inf ∧
    archTrivialTrace4 f_inf ≠ 0 ∧
    archPrincipalSeriesTrace4 f_inf ≠ 0) ∧
  -- (2) Finite-place spherical Hecke Satake transform and genuine LinearMap.trace evaluations
  (∀ (v : FinPlace ℚ) (k : ℕ),
    let q : ℂ := (v.asIdeal.absNorm : ℂ)
    finitePlaceNormalizedSatake 3 v (detShellHeckeOperator4 v k) = hsymmLaurent4 k ∧
    localTrivialTrace4 v (detShellHeckeOperator4 v k) =
      ((residueCardSqrt v : ℂ) ^ (3 * k)) *
        ∏ j ∈ Finset.Icc 1 3,
          (1 - q ^ (-((k + j : ℕ) : ℤ))) / (1 - q ^ (-(j : ℤ))) ∧
    localPrincipalSeriesTrace4 v (detShellHeckeOperator4 v k) =
      (Nat.choose (k + 3) 3 : ℂ) ∧
    localTrivialTrace4 v 1 = 1 ∧
    localPrincipalSeriesTrace4 v 1 = 1) ∧
  -- (3) Representative-independence, exclusive signature partition, Weyl trace identities,
  --     and cofinite unit multipliability of finite orbital integrals
  (∀ (f_inf : RealGL4 → ℂ), IsAdmissibleArchTest4 f_inf →
    archTrivialTrace4 f_inf = archDiscMomentTotal4 f_inf 0 ∧
    (archPrincipalSeriesTrace4 f_inf =
      (24 : ℂ) *
        ∑ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ),
          ∫ b : Fin 3 → ℝ,
            if IsSplitQuarticPoint b ε then realOrbitalAtCoeff4 f_inf b ε else 0) ∧
    (∀ (b : Fin 3 → ℝ) (c : ℝ), quarticDiscPoly b c ≠ 0 → c ≠ 0 →
      (¬ (IsSplitQuarticPoint b c ∧ IsMixedQuarticPoint b c) ∧
       ¬ (IsSplitQuarticPoint b c ∧ IsEllipticQuarticPoint b c) ∧
       ¬ (IsMixedQuarticPoint b c ∧ IsEllipticQuarticPoint b c)) ∧
      ((IsSplitQuarticPoint b c ∧ ∃ t : splitTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c) ∨
       (IsMixedQuarticPoint b c ∧ ∃ t : mixedTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c) ∨
       (IsEllipticQuarticPoint b c ∧ ∃ t : ellipticTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c)) ∧
      (∀ t : splitTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c →
        IsSplitQuarticPoint b c ∧ realOrbitalAtCoeff4 f_inf b c = splitTorusOrbital4 f_inf t) ∧
      (∀ t : mixedTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c →
        IsMixedQuarticPoint b c ∧ realOrbitalAtCoeff4 f_inf b c = mixedTorusOrbital4 f_inf t) ∧
      (∀ t : ellipticTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c →
        IsEllipticQuarticPoint b c ∧ realOrbitalAtCoeff4 f_inf b c = ellipticTorusOrbital4 f_inf t)) ∧
    (∀ (p : ℕ) (hp : p.Prime) (k : ℕ) (c : RegularEllipticConjClass4)
       (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ),
      ConjClasses.mk γ = c.1 → ∀ (hγ : IsRegularEllipticGL4Q γ),
      (∀ᶠ v : FinPlace ℚ in cofinite,
        padicOrbitalIntegral4 v γ (beLocalTestFunction4 p hp k v) = 1) ∧
      Multipliable (fun v : FinPlace ℚ =>
        padicOrbitalIntegral4 v γ (beLocalTestFunction4 p hp k v)) ∧
      regularEllipticClassTerm4 p hp k f_inf c =
        ((centralizerTamagawaVolume4 γ hγ : ℝ) : ℂ) *
          archOrbitalIntegral4 γ f_inf *
          ∏' v : FinPlace ℚ, padicOrbitalIntegral4 v γ (beLocalTestFunction4 p hp k v))) ∧
  -- (4) Unconditional entirity & completed functional equation of quartic Yun L-functions
  --     and Hitchin-Steinberg factorization of the regular elliptic trace
  (∀ (p : ℕ) (hp : p.Prime) (k : ℕ),
    ∃ L_family : (ε : ℤ) → (Fin 3 → ℤ) → ℂ → ℂ,
      (∀ ε ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
        ∀ a ∈ contributingQuarticLocus (ε * ((p : ℤ) ^ k)),
          Differentiable ℂ (L_family ε a) ∧
          (∃ Λ_yun : ℂ → ℂ,
            Differentiable ℂ Λ_yun ∧
            (∀ s : ℂ, 0 < s.re →
              Λ_yun s = completedQuarticYunL a (ε * ((p : ℤ) ^ k)) (L_family ε a) s) ∧
            (∀ s : ℂ, Λ_yun s = Λ_yun (1 - s))) ∧
          (∀ s : ℂ, 1 < s.re →
            Summable (fun m : ℕ =>
              (quarticReducedCoeffZ a (ε * ((p : ℤ) ^ k)) (m + 1) : ℂ) /
                ((m + 1 : ℕ) : ℂ) ^ s) ∧
            L_family ε a s =
              ∑' m : ℕ,
                (quarticReducedCoeffZ a (ε * ((p : ℤ) ^ k)) (m + 1) : ℂ) /
                  ((m + 1 : ℕ) : ℂ) ^ s)) ∧
      (∀ (f_inf : RealGL4 → ℂ), IsAdmissibleArchTest4 f_inf →
        Summable (regularEllipticClassTerm4 p hp k f_inf) ∧
        (∀ ε ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
          Summable (fun a : {a : Fin 3 → ℤ // a ∈ contributingQuarticLocus (ε * ((p : ℤ) ^ k))} =>
            archNormalizedOrbital4 f_inf (ε : ℝ)
              (rescaleQuarticCoeff4 p k (fun i => (a.1 i : ℝ))) *
              L_family ε a.1 1)) ∧
        regularEllipticTrace4 p hp k f_inf =
          ∑ ε ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
            ∑' a : {a : Fin 3 → ℤ // a ∈ contributingQuarticLocus (ε * ((p : ℤ) ^ k))},
              archNormalizedOrbital4 f_inf (ε : ℝ)
                (rescaleQuarticCoeff4 p k (fun i => (a.1 i : ℝ))) *
                L_family ε a.1 1)) ∧
  -- (5) Joint absolute convergence, swallowtail integrability, exact m = 2 pole cancellation,
  --     and the exact regular-elliptic geometric identity
  (∀ (p : ℕ) (hp : p.Prime) (k : ℕ) (f_inf : RealGL4 → ℂ),
    IsAdmissibleArchTest4 f_inf →
    Multipliable (fun v : FinPlace ℚ => localTrivialTrace4 v (beLocalHecke4 p hp k v)) ∧
    Multipliable (fun v : FinPlace ℚ => localPrincipalSeriesTrace4 v (beLocalHecke4 p hp k v)) ∧
    (∀ (w : ℂ), -(3 : ℝ) / 4 < w.re →
      ∀ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ),
        ∀ r₂ ∈ Finset.range 3,
          Integrable (fun b : Fin 3 → ℝ =>
            if quarticRealSignatureR2 b ε = r₂ ∧ quarticDiscPoly b ε ≠ 0 then
              archNormalizedOrbital4 f_inf ε b * (((|quarticDiscPoly b ε| : ℝ) : ℂ) ^ w)
            else 0) volume) ∧
    (∀ (α : ℝ), 0 < α → α < 1 →
      combinedIntermediatePole4 f_inf p k 2 α = 0 ∧
      (∀ ε ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
        (∀ (m : ℕ) (ξ : Fin 3 → ℝ),
          Integrable (fun x : Fin 3 → ℝ =>
            smoothedAFEKernel4 f_inf p k (m + 1) ε α x *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
                ((∑ i : Fin 3, x i * ξ i : ℝ) : ℂ))) volume) ∧
        Summable (fun ma : ℕ × {a : Fin 3 → ℤ // a ∉ contributingQuarticLocus (ε * ((p : ℤ) ^ k))} =>
          ((quarticReducedCoeffZ ma.2.1 (ε * ((p : ℤ) ^ k)) (ma.1 + 1) : ℂ) /
            ((ma.1 + 1 : ℕ) : ℂ)) *
            smoothedAFEKernel4 f_inf p k (ma.1 + 1) ε α (fun i => (ma.2.1 i : ℝ))) ∧
        Summable (fun mξ : ℕ × {ξ : Fin 3 → ℤ // ξ ≠ 0} =>
          let M := mξ.1 + 1
          (((M : ℂ) ^ 4)⁻¹) *
            ((∑ a₀ : Fin 3 → Fin M,
              (quarticReducedCoeffZ (fun i => (a₀ i : ℤ)) (ε * ((p : ℤ) ^ k)) M : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                  (((∑ i : Fin 3, ((a₀ i : ℕ) : ℤ) * mξ.2.1 i : ℤ) : ℝ) : ℂ) / (M : ℂ))) *
            smoothedAFEFourier4 f_inf p k M ε α (fun i => (mξ.2.1 i : ℝ) / (M : ℝ))))) ∧
      (∀ (σ₁ : ℝ), max (-1 : ℝ) (-(3 : ℝ) / (4 * α)) < σ₁ → σ₁ < -(3 : ℝ) / 4 →
        Integrable (fun t : ℝ =>
          zeroModeIntegrand1 f_inf p k α ((σ₁ : ℂ) + Complex.I * (t : ℂ))) volume ∧
        (∀ (η : ℝ), 0 < η → η < (1 : ℝ) / 4 →
          ∀ (T₀ : ℝ), 0 < T₀ →
            IntegrableOn (fun t : ℝ =>
              zeroModeIntegrand2 f_inf p k α ((η : ℂ) + Complex.I * (t : ℂ)))
              {t : ℝ | T₀ < |t|} volume ∧
            ∃ ε_max : ℝ, 0 < ε_max ∧
              ∀ (ε_u : ℝ), 0 < ε_u → ε_u < ε_max →
                IntervalIntegrable (fun x : ℝ =>
                  zeroModeIntegrand2 f_inf p k α ((x : ℂ) + Complex.I * (T₀ : ℂ)))
                  volume (-ε_u) η ∧
                IntervalIntegrable (fun x : ℝ =>
                  zeroModeIntegrand2 f_inf p k α ((x : ℂ) - Complex.I * (T₀ : ℂ)))
                  volume (-ε_u) η ∧
                IntervalIntegrable (fun t : ℝ =>
                  zeroModeIntegrand2 f_inf p k α ((-(ε_u : ℂ)) + Complex.I * (t : ℂ)))
                  volume (-T₀) T₀ ∧
                regularEllipticTrace4 p hp k f_inf - globalTrivialTrace4 p hp k f_inf =
                  -((1 : ℂ) / 4) * globalPrincipalSeriesTrace4 p hp k f_inf +
                  combinedIntermediatePole4 f_inf p k 3 α +
                  combinedIntermediatePole4 f_inf p k 4 α +
                  shiftedContourQ1 f_inf p k α σ₁ +
                  shiftedContourQ2 f_inf p k α η ε_u T₀ +
                  nonzeroDualPoissonSum4 f_inf p k α -
                  boundaryCompletionSum4 f_inf p k α))))

end TruthMines.Results.GL4BeyondEndoscopy
