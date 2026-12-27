/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.Statement

/-!
# Diophantine-Free Horizon Reslicing Core Identities on Curved 3-Manifolds

Mechanically verified curved-3-manifold PDE core for removing the Diophantine hypothesis from
Hollands–Ishibashi's degenerate-horizon Gaussian-null reslicing lemma
(S. Hollands and A. Ishibashi, *Commun. Math. Phys.* **291** (2009), 443–471, `arXiv:0809.2659`,
§2 eqs. (14), (18)–(26), Lemma 1, and Appendix A eq. (96)):

1. **Exact `e^{-F}` Integrating-Factor Linearization (`hollandsIshibashi_exp_integrating_factor_linearization3`
   and `hollandsIshibashi_vacuum_horizon_source_identity3`)**:
   Under `β̃ = β + 2 dF`, the nonlinear quadratic gradient `-2 |∇_γ F|_γ²` from `-2 Δ_γ(e^{-F})`
   cancels identically against `-(1 / 2) |β̃|_γ²` on any curved Riemannian 3-metric `γ(z)`, turning
   the vacuum horizon spatial Ricci trace constraint `q^{ab} R_{ab}|_H = 0` (HI eq. (96)) into the
   exact linear elliptic equation `𝓜_{γ, β̃}(e^{-F}) = - ℒ_s(e^{-F} θ_ℓ)`.
2. **Elliptic–Transport Commutation (`hollandsIshibashiOp3_commutes_with_lieAlongConst3`)**:
   Because `ℒ_s γ = 0` and `ℒ_s β̃ = ℒ_s β + 2 d α = 0` (HI eq. (14)), the linear elliptic operator
   `𝓜_{γ, β̃}` commutes identically with `ℒ_s`: `[𝓜_{γ, β̃}, ℒ_s] = 0`.
3. **Curved-Manifold Jacobi Coercivity Identity (`hollandsIshibashi_jacobi_coercivity_divergence_identity3`)**:
   Pointwise on any curved 3-metric `γ(z)` with volume density `ρ = √(det γ)`,
   `q v₀ 𝓜(q u₀) - (1/2) q² u₀ 𝓜*(v₀) - (1/2) q² v₀ 𝓜(u₀) = 2 u₀ v₀ |∇_γ q|_γ² - div_γ J`,
   certifying `ker 𝓜 = ℝ u₀` (`ℒ_s u₀ = 0`) when `𝓜 u₀ = 0`, `𝓜* v₀ = 0`, and `u₀, v₀ > 0`.
4. **Diophantine-Free Global Reslicing Closure (`diophantine_free_global_reslicing_closure3`)**:
   From `e^{-F} - c₁ u₀ = - ℒ_s w₁` (`c₁ > 0`, `u₀ > 0`, `ℒ_s u₀ = 0`), setting
   `F_new := F + log(c₁ u₀)` (matching `F - F_*` in HI eq. (26)) and `uTilde₀ := w₁ / (c₁ u₀)`
   solves **both** HI eq. (19) (`ℒ_s F_new = α`, hence `α̃ ≡ 0`) and HI eq. (22)
   (`ℒ_s uTilde₀ = 1 - e^{-F_new}`, hence `1 - ℒ_s uTilde₀ = e^{-F_new} > 0`) smoothly for every
   angular-velocity pair `(Ω₁, Ω₂) ≠ (0, 0)`, without Fourier small divisors.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped ContDiff Real Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. Intrinsic divergence-form elliptic operators on a curved 3-chart `(U3, γ)` -/

/-- Riemannian volume density `ρ(z) = √(det γ(z))` on a 3-chart. -/
def volDensity3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ) (z : Vec3) : ℝ :=
  Real.sqrt (γ z).det

/-- Intrinsic inner product `⟨α1, η1⟩_γ(z) = γ^{ab}(z) α1_a(z) η1_b(z)` of covariant `1`-forms. -/
def oneFormInner3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ)
    (α1 η1 : Vec3 → Fin 3 → ℝ) (z : Vec3) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, (γ z)⁻¹ a b * α1 z a * η1 z b

/-- Squared norm `|α1|_γ²(z) = ⟨α1, α1⟩_γ(z)` of a covariant `1`-form. -/
def oneFormNormSq3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ)
    (α1 : Vec3 → Fin 3 → ℝ) (z : Vec3) : ℝ :=
  oneFormInner3 γ α1 α1 z

/-- Squared Riemannian gradient norm `|∇_γ f|_γ²(z) = γ^{ab}(z) ∂_a f(z) ∂_b f(z)`. -/
def gradNormSq3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ) (f : Vec3 → ℝ) (z : Vec3) : ℝ :=
  oneFormNormSq3 γ (fun w a => pderiv3 a f w) z

/-- Intrinsic divergence `div_γ X(z) = (1 / ρ(z)) ∂_a (ρ X^a)(z)` of a vector field. -/
def covDivVec3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ)
    (X : Vec3 → Fin 3 → ℝ) (z : Vec3) : ℝ :=
  (1 / volDensity3 γ z) *
    ∑ a : Fin 3, pderiv3 a (fun w => volDensity3 γ w * X w a) z

/-- Intrinsic divergence `div_γ α1(z) = (1 / ρ(z)) ∂_a (ρ γ^{ab} α1_b)(z)` of a covariant `1`-form. -/
def divOneForm3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ)
    (α1 : Vec3 → Fin 3 → ℝ) (z : Vec3) : ℝ :=
  covDivVec3 γ (fun w a => ∑ b : Fin 3, (γ w)⁻¹ a b * α1 w b) z

/-- Laplace–Beltrami operator `Δ_γ f(z) = (1 / ρ(z)) ∂_a (ρ γ^{ab} ∂_b f)(z)`. -/
def laplaceBeltrami3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ) (f : Vec3 → ℝ) (z : Vec3) : ℝ :=
  divOneForm3 γ (fun w b => pderiv3 b f w) z

/-- Directional Lie derivative `(ℒ_s f)(z) = ∑_c s^c ∂_c f(z)` along a constant torus vector `s`. -/
def lieAlongConst3 (s : Vec3) (f : Vec3 → ℝ) (z : Vec3) : ℝ :=
  ∑ c : Fin 3, s c * pderiv3 c f z

/-- Rescaled Hollands–Ishibashi potential `V_{γ, β̃}(z) = R3(z) - div_γ β̃(z) - (1/2)|β̃|_γ²(z)`. -/
def hiPotential3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ)
    (R3 : Vec3 → ℝ) (βTilde : Vec3 → Fin 3 → ℝ) (z : Vec3) : ℝ :=
  R3 z - divOneForm3 γ βTilde z - (1 / 2 : ℝ) * oneFormNormSq3 γ βTilde z

/-- Linear second-order Hollands–Ishibashi elliptic operator
`𝓜_{γ, β̃, V}(u) = -2 Δ_γ u - 2 ⟨β̃, d u⟩_γ + V u`. -/
def hollandsIshibashiOp3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ)
    (βTilde : Vec3 → Fin 3 → ℝ) (V : Vec3 → ℝ) (u : Vec3 → ℝ) (z : Vec3) : ℝ :=
  -2 * laplaceBeltrami3 γ u z -
    2 * oneFormInner3 γ βTilde (fun w b => pderiv3 b u w) z +
    V z * u z

/-- Formal `L²(ρ dz)`-adjoint operator
`𝓜*_{γ, β̃, V}(v) = -2 Δ_γ v + 2 div_γ(v β̃) + V v`. -/
def hollandsIshibashiAdjointOp3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ)
    (βTilde : Vec3 → Fin 3 → ℝ) (V : Vec3 → ℝ) (v : Vec3 → ℝ) (z : Vec3) : ℝ :=
  -2 * laplaceBeltrami3 γ v z +
    2 * divOneForm3 γ (fun w b => v w * βTilde w b) z +
    V z * v z

/-- Covariant Jacobi coercivity flux `1`-form
`J_b = 2 u₀ v₀ q ∂_b q + q² (v₀ ∂_b u₀ - u₀ ∂_b v₀ + u₀ v₀ β̃_b)`. -/
def jacobiFluxOneForm3 (βTilde : Vec3 → Fin 3 → ℝ) (u₀ v₀ q : Vec3 → ℝ)
    (w : Vec3) (b : Fin 3) : ℝ :=
  2 * u₀ w * v₀ w * q w * pderiv3 b q w +
    (q w) ^ 2 * (v₀ w * pderiv3 b u₀ w - u₀ w * pderiv3 b v₀ w + u₀ w * v₀ w * βTilde w b)

/-! ### 2. First-order coordinate calculus rules on `U3 ⊆ ℝ³` -/

private lemma diffAt3_of_smooth {U3 : Set Vec3} (hOpen : IsOpen U3) {f : Vec3 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U3) {z : Vec3} (hz : z ∈ U3) :
    DifferentiableAt ℝ f z :=
  (hf.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)

private lemma pderiv3_congr_nhds {f g : Vec3 → ℝ} {z : Vec3}
    (h : f =ᶠ[𝓝 z] g) (a : Fin 3) :
    pderiv3 a f z = pderiv3 a g z :=
  congr_arg (fun L => L (basisVec3 a)) (h.fderiv_eq (𝕜 := ℝ))

private lemma pderiv3_add {f g : Vec3 → ℝ} {z : Vec3}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Fin 3) :
    pderiv3 a (fun w => f w + g w) z = pderiv3 a f z + pderiv3 a g z := by
  unfold pderiv3 Coordinate.partialAlong
  change (fderiv ℝ (f + g) z) (basisVec3 a) = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]; rfl

private lemma pderiv3_sub {f g : Vec3 → ℝ} {z : Vec3}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Fin 3) :
    pderiv3 a (fun w => f w - g w) z = pderiv3 a f z - pderiv3 a g z := by
  unfold pderiv3 Coordinate.partialAlong
  change (fderiv ℝ (f - g) z) (basisVec3 a) = _
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]; rfl

private lemma pderiv3_const_mul (c : ℝ) {f : Vec3 → ℝ} {z : Vec3}
    (hf : DifferentiableAt ℝ f z) (a : Fin 3) :
    pderiv3 a (fun w => c * f w) z = c * pderiv3 a f z := by
  unfold pderiv3 Coordinate.partialAlong
  simpa using congr_arg (fun L => L (basisVec3 a)) (hf.hasFDerivAt.const_mul c).fderiv

private lemma pderiv3_mul {f g : Vec3 → ℝ} {z : Vec3}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Fin 3) :
    pderiv3 a (fun w => f w * g w) z = f z * pderiv3 a g z + pderiv3 a f z * g z := by
  unfold pderiv3 Coordinate.partialAlong
  change (fderiv ℝ (f * g) z) (basisVec3 a) = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [mul_comm]

private lemma pderiv3_sum {ι : Type} (S : Finset ι) {f : ι → Vec3 → ℝ} {z : Vec3}
    (hf : ∀ i ∈ S, DifferentiableAt ℝ (f i) z) (a : Fin 3) :
    pderiv3 a (fun w => ∑ i ∈ S, f i w) z = ∑ i ∈ S, pderiv3 a (f i) z := by
  have hfn : (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, f i := by ext w; simp
  unfold pderiv3 Coordinate.partialAlong
  rw [hfn, (HasFDerivAt.sum fun i hi => (hf i hi).hasFDerivAt).fderiv]
  simp

private lemma pderiv3_exp_neg {f : Vec3 → ℝ} {z : Vec3}
    (hf : DifferentiableAt ℝ f z) (a : Fin 3) :
    pderiv3 a (fun w => Real.exp (-f w)) z = -Real.exp (-f z) * pderiv3 a f z := by
  unfold pderiv3 Coordinate.partialAlong
  change (fderiv ℝ (Real.exp ∘ (-f)) z) (basisVec3 a) = _
  rw [((Real.hasDerivAt_exp (-f z)).comp_hasFDerivAt z hf.hasFDerivAt.neg).fderiv]
  simp

private lemma pderiv3_log_const_mul {c : ℝ} {f : Vec3 → ℝ} {z : Vec3}
    (hc : c ≠ 0) (hf0 : f z ≠ 0) (hf : DifferentiableAt ℝ f z) (a : Fin 3) :
    pderiv3 a (fun w => Real.log (c * f w)) z = pderiv3 a f z / f z := by
  have hfn : (fun w => Real.log (c * f w)) = Real.log ∘ (fun w => c * f w) := rfl
  unfold pderiv3 Coordinate.partialAlong
  rw [hfn, ((Real.hasDerivAt_log (mul_ne_zero hc hf0)).comp_hasFDerivAt z
    (hf.hasFDerivAt.const_mul c)).fderiv]
  simp [div_eq_inv_mul]
  field_simp [hc, hf0]

private lemma contDiffOn_pderiv3 {U3 : Set Vec3} (hOpen : IsOpen U3) {f : Vec3 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U3) (a : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 a f) U3 :=
  (hf.fderiv_of_isOpen hOpen (by simp)).clm_apply contDiffOn_const

private lemma contDiffOn_volDensity3 {U3 : Set Vec3}
    {γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hγ : ∀ a b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => γ w a b) U3)
    (hdet : ∀ w ∈ U3, 0 < (γ w).det) :
    ContDiffOn ℝ (⊤ : ℕ∞) (volDensity3 γ) U3 := fun w hw =>
  ((Coordinate.smooth_det hγ w hw).sqrt (hdet w hw).ne')

private lemma isSymm_inv3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hSymm : M.IsSymm) :
    M⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSymm.eq]

/-! ### 3. Four Headline Target A Theorems -/

/-- **Target A Core Identity 1 (`e^{-F}` Integrating-Factor Linearization)**:
under `β̃ = β + 2 dF` on any smooth curved Riemannian 3-chart `(U3, γ)`, the nonlinear gradient square
`|∇_γ F|_γ²` cancels identically, yielding
`𝓜_{γ, β̃, V}(e^{-F}) = e^{-F} (R3 - div_γ β - (1/2)|β|_γ²)`. -/
theorem hollandsIshibashi_exp_integrating_factor_linearization3
    {U3 : Set Vec3} (hOpen : IsOpen U3)
    {γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hγ_smooth : ∀ a b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => γ w a b) U3)
    (hγ_symm : ∀ w ∈ U3, (γ w).IsSymm)
    (hγ_det : ∀ w ∈ U3, 0 < (γ w).det)
    {R3 F : Vec3 → ℝ} {β : Vec3 → Fin 3 → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U3)
    (hβ : ∀ b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => β w b) U3)
    {z : Vec3} (hz : z ∈ U3) :
    let βTilde : Vec3 → Fin 3 → ℝ := fun w b => β w b + 2 * pderiv3 b F w
    let V : Vec3 → ℝ := hiPotential3 γ R3 βTilde
    hollandsIshibashiOp3 γ βTilde V (fun w => Real.exp (-F w)) z =
      Real.exp (-F z) *
        (R3 z - divOneForm3 γ β z - (1 / 2 : ℝ) * oneFormNormSq3 γ β z) := by
  intro βTilde V
  have hdet_ne : ∀ w ∈ U3, (γ w).det ≠ 0 := fun w hw => (hγ_det w hw).ne'
  have hρ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (volDensity3 γ) U3 := contDiffOn_volDensity3 hγ_smooth hγ_det
  have hρ_pos : 0 < volDensity3 γ z := Real.sqrt_pos.mpr (hγ_det z hz)
  have hinv_sm : ∀ a b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (γ w)⁻¹ a b) U3 :=
    Coordinate.smooth_inv hγ_smooth hdet_ne
  have hinv_symm : (γ z)⁻¹.IsSymm := isSymm_inv3 (hγ_symm z hz)
  have hdF_sm : ∀ b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 b F) U3 :=
    contDiffOn_pderiv3 hOpen hF
  have hexp_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => Real.exp (-F w)) U3 := hF.neg.exp
  let ΦF : Fin 3 → Vec3 → ℝ := fun a w =>
    volDensity3 γ w * ∑ b : Fin 3, (γ w)⁻¹ a b * pderiv3 b F w
  let Φβ : Fin 3 → Vec3 → ℝ := fun a w =>
    volDensity3 γ w * ∑ b : Fin 3, (γ w)⁻¹ a b * β w b
  have hΦF_sm : ∀ a : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (ΦF a) U3 := fun a =>
    hρ_sm.mul (ContDiffOn.sum fun b _ => (hinv_sm a b).mul (hdF_sm b))
  have hΦβ_sm : ∀ a : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (Φβ a) U3 := fun a =>
    hρ_sm.mul (ContDiffOn.sum fun b _ => (hinv_sm a b).mul (hβ b))
  have hlap_exp :
      laplaceBeltrami3 γ (fun w => Real.exp (-F w)) z =
        Real.exp (-F z) * (gradNormSq3 γ F z - laplaceBeltrami3 γ F z) := by
    have hcongr : ∀ a : Fin 3,
        pderiv3 a (fun w => volDensity3 γ w *
          ∑ b : Fin 3, (γ w)⁻¹ a b * pderiv3 b (fun y => Real.exp (-F y)) w) z =
        pderiv3 a (fun w => (-1 * Real.exp (-F w)) * ΦF a w) z := by
      intro a
      refine pderiv3_congr_nhds ?_ a
      filter_upwards [hOpen.mem_nhds hz] with w hw
      have hdFw : DifferentiableAt ℝ F w := diffAt3_of_smooth hOpen hF hw
      dsimp only [ΦF]
      simp only [pderiv3_exp_neg hdFw, Fin.sum_univ_three]
      ring
    have hprod : ∀ a : Fin 3,
        pderiv3 a (fun w => (-1 * Real.exp (-F w)) * ΦF a w) z =
          Real.exp (-F z) * pderiv3 a F z * ΦF a z - Real.exp (-F z) * pderiv3 a (ΦF a) z := by
      intro a
      have hdF : DifferentiableAt ℝ F z := diffAt3_of_smooth hOpen hF hz
      have hexpz : DifferentiableAt ℝ (fun w => Real.exp (-F w)) z :=
        diffAt3_of_smooth hOpen hexp_sm hz
      have hdΦ : DifferentiableAt ℝ (ΦF a) z := diffAt3_of_smooth hOpen (hΦF_sm a) hz
      rw [pderiv3_mul (f := fun w => -1 * Real.exp (-F w)) (g := ΦF a)
            (hexpz.const_mul (-1)) hdΦ,
          pderiv3_const_mul (-1) hexpz a, pderiv3_exp_neg hdF a]
      ring
    have hlapF_eq : laplaceBeltrami3 γ F z =
        (1 / volDensity3 γ z) * ∑ a : Fin 3, pderiv3 a (ΦF a) z := rfl
    have hlapE_eq : laplaceBeltrami3 γ (fun w => Real.exp (-F w)) z =
        (1 / volDensity3 γ z) * ∑ a : Fin 3,
          pderiv3 a (fun w => volDensity3 γ w *
            ∑ b : Fin 3, (γ w)⁻¹ a b * pderiv3 b (fun y => Real.exp (-F y)) w) z := rfl
    rw [hlapE_eq, hlapF_eq]
    simp_rw [hcongr, hprod]
    unfold gradNormSq3 oneFormNormSq3 oneFormInner3
    dsimp only [ΦF]
    simp only [Fin.sum_univ_three]
    field_simp [hρ_pos.ne']
    ring
  have hdiv_bt :
      divOneForm3 γ βTilde z = divOneForm3 γ β z + 2 * laplaceBeltrami3 γ F z := by
    have hlin : ∀ a : Fin 3,
        pderiv3 a (fun w => volDensity3 γ w * ∑ b : Fin 3, (γ w)⁻¹ a b * βTilde w b) z =
          pderiv3 a (Φβ a) z + 2 * pderiv3 a (ΦF a) z := by
      intro a
      have heq_fn : (fun w => volDensity3 γ w * ∑ b : Fin 3, (γ w)⁻¹ a b * βTilde w b) =
          fun w => Φβ a w + 2 * ΦF a w := by
        ext w; dsimp only [βTilde, Φβ, ΦF]
        simp only [Fin.sum_univ_three]; ring
      rw [heq_fn,
          pderiv3_add (f := Φβ a) (g := fun w => 2 * ΦF a w)
            (diffAt3_of_smooth hOpen (hΦβ_sm a) hz)
            ((diffAt3_of_smooth hOpen (hΦF_sm a) hz).const_mul 2),
          pderiv3_const_mul 2 (diffAt3_of_smooth hOpen (hΦF_sm a) hz)]
    have h1 : divOneForm3 γ βTilde z =
        (1 / volDensity3 γ z) * ∑ a : Fin 3,
          pderiv3 a (fun w => volDensity3 γ w * ∑ b : Fin 3, (γ w)⁻¹ a b * βTilde w b) z := rfl
    have h2 : divOneForm3 γ β z =
        (1 / volDensity3 γ z) * ∑ a : Fin 3, pderiv3 a (Φβ a) z := rfl
    have h3 : laplaceBeltrami3 γ F z =
        (1 / volDensity3 γ z) * ∑ a : Fin 3, pderiv3 a (ΦF a) z := rfl
    rw [h1, h2, h3]
    simp_rw [hlin]
    simp only [Fin.sum_univ_three]
    ring
  have hnorm_bt :
      oneFormNormSq3 γ βTilde z =
        oneFormNormSq3 γ β z +
          4 * oneFormInner3 γ β (fun w b => pderiv3 b F w) z +
          4 * gradNormSq3 γ F z := by
    unfold gradNormSq3 oneFormNormSq3 oneFormInner3
    dsimp only [βTilde]
    have hsym : ∀ a b : Fin 3, (γ z)⁻¹ b a = (γ z)⁻¹ a b := fun a b =>
      congr_fun (congr_fun hinv_symm a) b
    simp only [Fin.sum_univ_three, hsym 0 1, hsym 0 2, hsym 1 2]
    ring
  have hinner_exp :
      oneFormInner3 γ βTilde (fun w b => pderiv3 b (fun y => Real.exp (-F y)) w) z =
        -Real.exp (-F z) *
          (oneFormInner3 γ β (fun w b => pderiv3 b F w) z + 2 * gradNormSq3 γ F z) := by
    have hdFz : DifferentiableAt ℝ F z := diffAt3_of_smooth hOpen hF hz
    unfold gradNormSq3 oneFormNormSq3 oneFormInner3
    dsimp only [βTilde]
    simp only [pderiv3_exp_neg hdFz, Fin.sum_univ_three]
    ring
  unfold hollandsIshibashiOp3
  dsimp only [V, hiPotential3]
  rw [hlap_exp, hinner_exp, hdiv_bt, hnorm_bt]
  ring

/-- **Corollary (`𝓜_{γ, β̃}(e^{-F}) = - ℒ_s(e^{-F} θ_ℓ)`)**:
combining `hollandsIshibashi_exp_integrating_factor_linearization3` with `ℒ_s F = α` (HI eq. (19))
and the vacuum horizon spatial Ricci trace constraint
`ℒ_s θ_ℓ - α θ_ℓ + R^{(γ)} - div_γ β - (1/2)|β|_γ² = 0` (HI Appendix A eq. (96)) puts `𝓜_{γ, β̃}(e^{-F})`
identically in the image `- ℒ_s(e^{-F} θ_ℓ)`. -/
theorem hollandsIshibashi_vacuum_horizon_source_identity3
    {U3 : Set Vec3} (hOpen : IsOpen U3)
    {γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hγ_smooth : ∀ a b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => γ w a b) U3)
    (hγ_symm : ∀ w ∈ U3, (γ w).IsSymm)
    (hγ_det : ∀ w ∈ U3, 0 < (γ w).det)
    {s : Vec3} {R3 F α θL : Vec3 → ℝ} {β : Vec3 → Fin 3 → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U3)
    (hθL : ContDiffOn ℝ (⊤ : ℕ∞) θL U3)
    (hβ : ∀ b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => β w b) U3)
    {z : Vec3} (hz : z ∈ U3)
    (hLsF : lieAlongConst3 s F z = α z)
    (hVacTrace :
      lieAlongConst3 s θL z - α z * θL z +
        R3 z - divOneForm3 γ β z - (1 / 2 : ℝ) * oneFormNormSq3 γ β z = 0) :
    let βTilde : Vec3 → Fin 3 → ℝ := fun w b => β w b + 2 * pderiv3 b F w
    let V : Vec3 → ℝ := hiPotential3 γ R3 βTilde
    hollandsIshibashiOp3 γ βTilde V (fun w => Real.exp (-F w)) z =
      -lieAlongConst3 s (fun w => Real.exp (-F w) * θL w) z := by
  intro βTilde V
  rw [hollandsIshibashi_exp_integrating_factor_linearization3
    hOpen hγ_smooth hγ_symm hγ_det hF hβ hz]
  have hdF : DifferentiableAt ℝ F z := diffAt3_of_smooth hOpen hF hz
  have hexp : DifferentiableAt ℝ (fun w => Real.exp (-F w)) z :=
    diffAt3_of_smooth hOpen hF.neg.exp hz
  have hdθ : DifferentiableAt ℝ θL z := diffAt3_of_smooth hOpen hθL hz
  have hLs_prod :
      lieAlongConst3 s (fun w => Real.exp (-F w) * θL w) z =
        Real.exp (-F z) * (lieAlongConst3 s θL z - α z * θL z) := by
    unfold lieAlongConst3
    simp_rw [pderiv3_mul hexp hdθ, pderiv3_exp_neg hdF]
    rw [← hLsF]; unfold lieAlongConst3
    simp only [Fin.sum_univ_three]; ring
  rw [hLs_prod]
  have htr : R3 z - divOneForm3 γ β z - (1 / 2 : ℝ) * oneFormNormSq3 γ β z =
      -(lieAlongConst3 s θL z - α z * θL z) := by linarith
  rw [htr]; ring

/-- **Target A Core Identity 2 (`[𝓜_{γ, β̃, V}, ℒ_s] = 0`)**:
when `(γ, β̃, V)` are `s`-invariant (`ℒ_s ρ = 0`, `ℒ_s γ^{ab} = 0`, `ℒ_s β̃_b = 0`, `ℒ_s V = 0`),
the Hollands–Ishibashi elliptic operator commutes identically with `ℒ_s`. -/
theorem hollandsIshibashiOp3_commutes_with_lieAlongConst3
    {U3 : Set Vec3} (hOpen : IsOpen U3)
    {γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hγ_smooth : ∀ a b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => γ w a b) U3)
    (hγ_det : ∀ w ∈ U3, 0 < (γ w).det)
    {s : Vec3} {βTilde : Vec3 → Fin 3 → ℝ} {V u : Vec3 → ℝ}
    (hβT : ∀ b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => βTilde w b) U3)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V U3)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U3)
    (hLs_ρ : ∀ w ∈ U3, lieAlongConst3 s (volDensity3 γ) w = 0)
    (hLs_inv : ∀ a b : Fin 3, ∀ w ∈ U3, lieAlongConst3 s (fun y => (γ y)⁻¹ a b) w = 0)
    (hLs_βT : ∀ b : Fin 3, ∀ w ∈ U3, lieAlongConst3 s (fun y => βTilde y b) w = 0)
    (hLs_V : ∀ w ∈ U3, lieAlongConst3 s V w = 0)
    {z : Vec3} (hz : z ∈ U3) :
    hollandsIshibashiOp3 γ βTilde V (lieAlongConst3 s u) z =
      lieAlongConst3 s (hollandsIshibashiOp3 γ βTilde V u) z := by
  have hdet_ne : ∀ w ∈ U3, (γ w).det ≠ 0 := fun w hw => (hγ_det w hw).ne'
  have hρ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (volDensity3 γ) U3 := contDiffOn_volDensity3 hγ_smooth hγ_det
  have hρ_pos : 0 < volDensity3 γ z := Real.sqrt_pos.mpr (hγ_det z hz)
  have hinv_sm : ∀ a b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (γ w)⁻¹ a b) U3 :=
    Coordinate.smooth_inv hγ_smooth hdet_ne
  have hdu_sm : ∀ b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 b u) U3 :=
    contDiffOn_pderiv3 hOpen hu
  have hLs_comm_pderiv : ∀ {f : Vec3 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) f U3 →
      ∀ (b : Fin 3), ∀ w ∈ U3, pderiv3 b (lieAlongConst3 s f) w = lieAlongConst3 s (pderiv3 b f) w := by
    intro f hf b w hw
    unfold lieAlongConst3
    rw [pderiv3_sum Finset.univ (fun c _ =>
      (diffAt3_of_smooth hOpen (contDiffOn_pderiv3 hOpen hf c) hw).const_mul (s c)) b]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [pderiv3_const_mul (s c) (diffAt3_of_smooth hOpen (contDiffOn_pderiv3 hOpen hf c) hw) b]
    congr 1
    exact Coordinate.partial_comm basisVec3 hOpen hf hw b c
  have hLs_add : ∀ {f g : Vec3 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) f U3 → ContDiffOn ℝ (⊤ : ℕ∞) g U3 →
      ∀ w ∈ U3, lieAlongConst3 s (fun y => f y + g y) w =
        lieAlongConst3 s f w + lieAlongConst3 s g w := by
    intro f g hf hg w hw
    unfold lieAlongConst3
    simp_rw [pderiv3_add (diffAt3_of_smooth hOpen hf hw) (diffAt3_of_smooth hOpen hg hw)]
    simp only [Fin.sum_univ_three]; ring
  have hLs_sub : ∀ {f g : Vec3 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) f U3 → ContDiffOn ℝ (⊤ : ℕ∞) g U3 →
      ∀ w ∈ U3, lieAlongConst3 s (fun y => f y - g y) w =
        lieAlongConst3 s f w - lieAlongConst3 s g w := by
    intro f g hf hg w hw
    unfold lieAlongConst3
    simp_rw [pderiv3_sub (diffAt3_of_smooth hOpen hf hw) (diffAt3_of_smooth hOpen hg hw)]
    simp only [Fin.sum_univ_three]; ring
  have hLs_const_mul : ∀ (c : ℝ) {f : Vec3 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) f U3 →
      ∀ w ∈ U3, lieAlongConst3 s (fun y => c * f y) w = c * lieAlongConst3 s f w := by
    intro c f hf w hw
    unfold lieAlongConst3
    simp_rw [pderiv3_const_mul c (diffAt3_of_smooth hOpen hf hw)]
    simp only [Fin.sum_univ_three]; ring
  have hLs_mul_inv : ∀ {f g : Vec3 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) f U3 → ContDiffOn ℝ (⊤ : ℕ∞) g U3 →
      ∀ w ∈ U3, lieAlongConst3 s f w = 0 →
        lieAlongConst3 s (fun y => f y * g y) w = f w * lieAlongConst3 s g w := by
    intro f g hf hg w hw h0
    unfold lieAlongConst3 at h0 ⊢
    simp_rw [pderiv3_mul (diffAt3_of_smooth hOpen hf hw) (diffAt3_of_smooth hOpen hg hw)]
    have hsplit : (∑ c : Fin 3, s c * (f w * pderiv3 c g w + pderiv3 c f w * g w)) =
        f w * (∑ c : Fin 3, s c * pderiv3 c g w) +
          (∑ c : Fin 3, s c * pderiv3 c f w) * g w := by
      simp only [Fin.sum_univ_three]; ring
    rw [hsplit, h0, zero_mul, add_zero]
  have hLs_sum : ∀ {ι : Type} (S : Finset ι) (f : ι → Vec3 → ℝ),
      (∀ i ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U3) →
      ∀ w ∈ U3, lieAlongConst3 s (fun y => ∑ i ∈ S, f i y) w =
        ∑ i ∈ S, lieAlongConst3 s (f i) w := by
    intro ι S f hf w hw
    unfold lieAlongConst3
    simp_rw [pderiv3_sum S (fun i hi => diffAt3_of_smooth hOpen (hf i hi) hw), Finset.mul_sum]
    exact Finset.sum_comm
  let Ψ : Fin 3 → Vec3 → ℝ := fun a w =>
    volDensity3 γ w * ∑ b : Fin 3, (γ w)⁻¹ a b * pderiv3 b u w
  have hΨ_sm : ∀ a : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (Ψ a) U3 := fun a =>
    hρ_sm.mul (ContDiffOn.sum fun b _ => (hinv_sm a b).mul (hdu_sm b))
  have hlap_comm :
      laplaceBeltrami3 γ (lieAlongConst3 s u) z =
        lieAlongConst3 s (laplaceBeltrami3 γ u) z := by
    have hterm : ∀ a : Fin 3,
        pderiv3 a (fun w => volDensity3 γ w *
          ∑ b : Fin 3, (γ w)⁻¹ a b * pderiv3 b (lieAlongConst3 s u) w) z =
        lieAlongConst3 s (pderiv3 a (Ψ a)) z := by
      intro a
      have hev : (fun w => volDensity3 γ w *
          ∑ b : Fin 3, (γ w)⁻¹ a b * pderiv3 b (lieAlongConst3 s u) w) =ᶠ[𝓝 z]
          lieAlongConst3 s (Ψ a) := by
        filter_upwards [hOpen.mem_nhds hz] with w hw
        have hΨ_eq : Ψ a = fun y => volDensity3 γ y *
            ∑ b : Fin 3, ((fun x => (γ x)⁻¹ a b) * pderiv3 b u) y := rfl
        rw [hΨ_eq,
          hLs_mul_inv (f := volDensity3 γ)
            (g := fun y => ∑ b : Fin 3, ((fun x => (γ x)⁻¹ a b) * pderiv3 b u) y)
            hρ_sm (ContDiffOn.sum fun b _ => (hinv_sm a b).mul (hdu_sm b)) w hw (hLs_ρ w hw),
          hLs_sum Finset.univ (fun b y => ((fun x => (γ x)⁻¹ a b) * pderiv3 b u) y)
            (fun b _ => (hinv_sm a b).mul (hdu_sm b)) w hw]
        congr 1; refine Finset.sum_congr rfl fun b _ => ?_
        change (γ w)⁻¹ a b * pderiv3 b (lieAlongConst3 s u) w =
          lieAlongConst3 s (fun y => (γ y)⁻¹ a b * pderiv3 b u y) w
        rw [hLs_mul_inv (f := fun y => (γ y)⁻¹ a b) (g := pderiv3 b u)
              (hinv_sm a b) (hdu_sm b) w hw (hLs_inv a b w hw),
            hLs_comm_pderiv hu b w hw]
      rw [pderiv3_congr_nhds hev a, hLs_comm_pderiv (hΨ_sm a) a z hz]
    have hinv_ρ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => 1 / volDensity3 γ w) U3 :=
      (contDiffOn_const (c := (1 : ℝ))).div hρ_sm fun w hw => (Real.sqrt_pos.mpr (hγ_det w hw)).ne'
    have hLs_inv_ρ : lieAlongConst3 s (fun w => 1 / volDensity3 γ w) z = 0 := by
      have h1 := hLs_mul_inv hρ_sm hinv_ρ_sm z hz (hLs_ρ z hz)
      have hev1 : (fun y => volDensity3 γ y * (1 / volDensity3 γ y)) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
        filter_upwards [hOpen.mem_nhds hz] with y hy
        exact mul_one_div_cancel (Real.sqrt_pos.mpr (hγ_det y hy)).ne'
      have hconst0 : lieAlongConst3 s (fun y => volDensity3 γ y * (1 / volDensity3 γ y)) z = 0 := by
        unfold lieAlongConst3
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [pderiv3_congr_nhds hev1 c]; unfold pderiv3 Coordinate.partialAlong; simp
      rw [hconst0] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hρ_pos.ne'
    have hsumΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => ∑ a : Fin 3, pderiv3 a (Ψ a) w) U3 :=
      ContDiffOn.sum fun a _ => contDiffOn_pderiv3 hOpen (hΨ_sm a) a
    have hRHS : lieAlongConst3 s (laplaceBeltrami3 γ u) z =
        (1 / volDensity3 γ z) * ∑ a : Fin 3, lieAlongConst3 s (pderiv3 a (Ψ a)) z := by
      have hlap_eq : laplaceBeltrami3 γ u =
          fun w => (1 / volDensity3 γ w) * ∑ a : Fin 3, pderiv3 a (Ψ a) w := rfl
      rw [hlap_eq, hLs_mul_inv (f := fun w => 1 / volDensity3 γ w)
            (g := fun w => ∑ a : Fin 3, pderiv3 a (Ψ a) w) hinv_ρ_sm hsumΨ_sm z hz hLs_inv_ρ,
          hLs_sum Finset.univ (fun a w => pderiv3 a (Ψ a) w)
            (fun a _ => contDiffOn_pderiv3 hOpen (hΨ_sm a) a) z hz]
    rw [hRHS]
    unfold laplaceBeltrami3 divOneForm3 covDivVec3
    congr 1; refine Finset.sum_congr rfl fun a _ => hterm a
  have hdrift_comm :
      oneFormInner3 γ βTilde (fun w b => pderiv3 b (lieAlongConst3 s u) w) z =
        lieAlongConst3 s (oneFormInner3 γ βTilde (fun w b => pderiv3 b u w)) z := by
    have hRHS : lieAlongConst3 s (oneFormInner3 γ βTilde (fun w b => pderiv3 b u w)) z =
        ∑ a : Fin 3, ∑ b : Fin 3,
          (γ z)⁻¹ a b * βTilde z a * lieAlongConst3 s (pderiv3 b u) z := by
      have hfn : oneFormInner3 γ βTilde (fun w b => pderiv3 b u w) =
          fun w => ∑ a : Fin 3, ∑ b : Fin 3, ((γ w)⁻¹ a b * βTilde w a) * pderiv3 b u w := rfl
      rw [hfn, hLs_sum Finset.univ
        (fun a w => ∑ b : Fin 3, ((γ w)⁻¹ a b * βTilde w a) * pderiv3 b u w)
        (fun a _ => ContDiffOn.sum fun b _ => ((hinv_sm a b).mul (hβT a)).mul (hdu_sm b)) z hz]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hLs_sum Finset.univ
        (fun b w => ((γ w)⁻¹ a b * βTilde w a) * pderiv3 b u w)
        (fun b _ => ((hinv_sm a b).mul (hβT a)).mul (hdu_sm b)) z hz]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hLs_gb : lieAlongConst3 s (fun y => (γ y)⁻¹ a b * βTilde y a) z = 0 := by
        rw [hLs_mul_inv (f := fun y => (γ y)⁻¹ a b) (g := fun y => βTilde y a)
          (hinv_sm a b) (hβT a) z hz (hLs_inv a b z hz), hLs_βT a z hz, mul_zero]
      exact hLs_mul_inv (f := fun y => (γ y)⁻¹ a b * βTilde y a) (g := pderiv3 b u)
        ((hinv_sm a b).mul (hβT a)) (hdu_sm b) z hz hLs_gb
    rw [hRHS]
    unfold oneFormInner3
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    rw [hLs_comm_pderiv hu b z hz]
  have hpot_comm :
      V z * lieAlongConst3 s u z = lieAlongConst3 s (fun w => V w * u w) z :=
    (hLs_mul_inv hV hu z hz (hLs_V z hz)).symm
  have hlap_sm : ContDiffOn ℝ (⊤ : ℕ∞) (laplaceBeltrami3 γ u) U3 := by
    unfold laplaceBeltrami3 divOneForm3 covDivVec3
    exact ((contDiffOn_const (c := (1 : ℝ))).div hρ_sm fun w hw =>
      (Real.sqrt_pos.mpr (hγ_det w hw)).ne').mul
      (ContDiffOn.sum fun a _ => contDiffOn_pderiv3 hOpen (hΨ_sm a) a)
  have hdr_sm : ContDiffOn ℝ (⊤ : ℕ∞) (oneFormInner3 γ βTilde (fun w b => pderiv3 b u w)) U3 :=
    ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      ((hinv_sm a b).mul (hβT a)).mul (hdu_sm b)
  have hM_eq : hollandsIshibashiOp3 γ βTilde V u =
      fun w => (-2 * laplaceBeltrami3 γ u w -
        2 * oneFormInner3 γ βTilde (fun y b => pderiv3 b u y) w) + V w * u w := rfl
  rw [hM_eq,
      hLs_add (f := fun w => -2 * laplaceBeltrami3 γ u w -
        2 * oneFormInner3 γ βTilde (fun y b => pderiv3 b u y) w)
        (g := fun w => V w * u w)
        ((contDiffOn_const.mul hlap_sm).sub (contDiffOn_const.mul hdr_sm)) (hV.mul hu) z hz,
      hLs_sub (f := fun w => -2 * laplaceBeltrami3 γ u w)
        (g := fun w => 2 * oneFormInner3 γ βTilde (fun y b => pderiv3 b u y) w)
        (contDiffOn_const.mul hlap_sm) (contDiffOn_const.mul hdr_sm) z hz,
      hLs_const_mul (-2) hlap_sm z hz,
      hLs_const_mul 2 hdr_sm z hz]
  unfold hollandsIshibashiOp3
  rw [hlap_comm, hdrift_comm, hpot_comm]

/-- **Target A Core Identity 3 (Curved-Manifold Jacobi Coercivity Divergence Identity)**:
pointwise on any smooth curved 3-chart `(U3, γ)`,
`q v₀ 𝓜(q u₀) - (1/2) q² u₀ 𝓜*(v₀) - (1/2) q² v₀ 𝓜(u₀) = 2 u₀ v₀ |∇_γ q|_γ² - div_γ J`. -/
theorem hollandsIshibashi_jacobi_coercivity_divergence_identity3
    {U3 : Set Vec3} (hOpen : IsOpen U3)
    {γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hγ_smooth : ∀ a b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => γ w a b) U3)
    (hγ_symm : ∀ w ∈ U3, (γ w).IsSymm)
    (hγ_det : ∀ w ∈ U3, 0 < (γ w).det)
    {βTilde : Vec3 → Fin 3 → ℝ} {V u₀ v₀ q : Vec3 → ℝ}
    (hβT : ∀ b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => βTilde w b) U3)
    (hu₀ : ContDiffOn ℝ (⊤ : ℕ∞) u₀ U3)
    (hv₀ : ContDiffOn ℝ (⊤ : ℕ∞) v₀ U3)
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) q U3)
    {z : Vec3} (hz : z ∈ U3) :
    q z * v₀ z * hollandsIshibashiOp3 γ βTilde V (fun w => q w * u₀ w) z -
      (1 / 2 : ℝ) * (q z) ^ 2 * u₀ z * hollandsIshibashiAdjointOp3 γ βTilde V v₀ z -
      (1 / 2 : ℝ) * (q z) ^ 2 * v₀ z * hollandsIshibashiOp3 γ βTilde V u₀ z =
      2 * u₀ z * v₀ z * gradNormSq3 γ q z -
        divOneForm3 γ (jacobiFluxOneForm3 βTilde u₀ v₀ q) z := by
  have hdet_ne : ∀ w ∈ U3, (γ w).det ≠ 0 := fun w hw => (hγ_det w hw).ne'
  have hρ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (volDensity3 γ) U3 := contDiffOn_volDensity3 hγ_smooth hγ_det
  have hρ_pos : 0 < volDensity3 γ z := Real.sqrt_pos.mpr (hγ_det z hz)
  have hinv_sm : ∀ a b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (γ w)⁻¹ a b) U3 :=
    Coordinate.smooth_inv hγ_smooth hdet_ne
  have hinv_symm : (γ z)⁻¹.IsSymm := isSymm_inv3 (hγ_symm z hz)
  have hsym : ∀ a b : Fin 3, (γ z)⁻¹ b a = (γ z)⁻¹ a b := fun a b =>
    congr_fun (congr_fun hinv_symm a) b
  let Au : Fin 3 → Vec3 → ℝ := fun a w =>
    volDensity3 γ w * ∑ b : Fin 3, (γ w)⁻¹ a b * pderiv3 b u₀ w
  let Av : Fin 3 → Vec3 → ℝ := fun a w =>
    volDensity3 γ w * ∑ b : Fin 3, (γ w)⁻¹ a b * pderiv3 b v₀ w
  let Aq : Fin 3 → Vec3 → ℝ := fun a w =>
    volDensity3 γ w * ∑ b : Fin 3, (γ w)⁻¹ a b * pderiv3 b q w
  let Ab : Fin 3 → Vec3 → ℝ := fun a w =>
    volDensity3 γ w * ∑ b : Fin 3, (γ w)⁻¹ a b * βTilde w b
  have hAu_sm : ∀ a : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (Au a) U3 := fun a =>
    hρ_sm.mul (ContDiffOn.sum fun b _ => (hinv_sm a b).mul (contDiffOn_pderiv3 hOpen hu₀ b))
  have hAv_sm : ∀ a : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (Av a) U3 := fun a =>
    hρ_sm.mul (ContDiffOn.sum fun b _ => (hinv_sm a b).mul (contDiffOn_pderiv3 hOpen hv₀ b))
  have hAq_sm : ∀ a : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (Aq a) U3 := fun a =>
    hρ_sm.mul (ContDiffOn.sum fun b _ => (hinv_sm a b).mul (contDiffOn_pderiv3 hOpen hq b))
  have hAb_sm : ∀ a : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (Ab a) U3 := fun a =>
    hρ_sm.mul (ContDiffOn.sum fun b _ => (hinv_sm a b).mul (hβT b))
  have hduz : DifferentiableAt ℝ u₀ z := diffAt3_of_smooth hOpen hu₀ hz
  have hdvz : DifferentiableAt ℝ v₀ z := diffAt3_of_smooth hOpen hv₀ hz
  have hdqz : DifferentiableAt ℝ q z := diffAt3_of_smooth hOpen hq hz
  have hlap_qu :
      laplaceBeltrami3 γ (fun w => q w * u₀ w) z =
        (1 / volDensity3 γ z) *
          ∑ a : Fin 3,
            (q z * pderiv3 a (Au a) z + pderiv3 a q z * Au a z +
             u₀ z * pderiv3 a (Aq a) z + pderiv3 a u₀ z * Aq a z) := by
    have hterm : ∀ a : Fin 3,
        pderiv3 a (fun w => volDensity3 γ w *
          ∑ b : Fin 3, (γ w)⁻¹ a b * pderiv3 b (fun y => q y * u₀ y) w) z =
        q z * pderiv3 a (Au a) z + pderiv3 a q z * Au a z +
          u₀ z * pderiv3 a (Aq a) z + pderiv3 a u₀ z * Aq a z := by
      intro a
      have hev : (fun w => volDensity3 γ w *
          ∑ b : Fin 3, (γ w)⁻¹ a b * pderiv3 b (fun y => q y * u₀ y) w) =ᶠ[𝓝 z]
          fun w => q w * Au a w + u₀ w * Aq a w := by
        filter_upwards [hOpen.mem_nhds hz] with w hw
        have hqw := diffAt3_of_smooth hOpen hq hw
        have huw := diffAt3_of_smooth hOpen hu₀ hw
        dsimp only [Au, Aq]
        simp only [Fin.sum_univ_three, pderiv3_mul hqw huw]
        ring
      rw [pderiv3_congr_nhds hev a,
          pderiv3_add (f := fun w => q w * Au a w) (g := fun w => u₀ w * Aq a w)
            (hdqz.mul (diffAt3_of_smooth hOpen (hAu_sm a) hz))
            (hduz.mul (diffAt3_of_smooth hOpen (hAq_sm a) hz)),
          pderiv3_mul (f := q) (g := Au a) hdqz (diffAt3_of_smooth hOpen (hAu_sm a) hz),
          pderiv3_mul (f := u₀) (g := Aq a) hduz (diffAt3_of_smooth hOpen (hAq_sm a) hz)]
      ring
    unfold laplaceBeltrami3 divOneForm3 covDivVec3
    congr 1; refine Finset.sum_congr rfl fun a _ => hterm a
  have hdiv_vβ :
      divOneForm3 γ (fun w b => v₀ w * βTilde w b) z =
        (1 / volDensity3 γ z) *
          ∑ a : Fin 3, (v₀ z * pderiv3 a (Ab a) z + pderiv3 a v₀ z * Ab a z) := by
    have hterm : ∀ a : Fin 3,
        pderiv3 a (fun w => volDensity3 γ w * ∑ b : Fin 3, (γ w)⁻¹ a b * (v₀ w * βTilde w b)) z =
          v₀ z * pderiv3 a (Ab a) z + pderiv3 a v₀ z * Ab a z := by
      intro a
      have heq_fn : (fun w => volDensity3 γ w * ∑ b : Fin 3, (γ w)⁻¹ a b * (v₀ w * βTilde w b)) =
          fun w => v₀ w * Ab a w := by
        ext w; dsimp only [Ab]; simp only [Fin.sum_univ_three]; ring
      rw [heq_fn, pderiv3_mul hdvz (diffAt3_of_smooth hOpen (hAb_sm a) hz)]
    unfold divOneForm3 covDivVec3
    congr 1; refine Finset.sum_congr rfl fun a _ => hterm a
  have hdiv_J :
      divOneForm3 γ (jacobiFluxOneForm3 βTilde u₀ v₀ q) z =
        (1 / volDensity3 γ z) *
          ∑ a : Fin 3,
            (2 * u₀ z * v₀ z * q z * pderiv3 a (Aq a) z +
             2 * (v₀ z * q z * pderiv3 a u₀ z + u₀ z * q z * pderiv3 a v₀ z +
                  u₀ z * v₀ z * pderiv3 a q z) * Aq a z +
             (q z) ^ 2 * v₀ z * pderiv3 a (Au a) z +
             (2 * q z * pderiv3 a q z * v₀ z + (q z) ^ 2 * pderiv3 a v₀ z) * Au a z -
             ((q z) ^ 2 * u₀ z * pderiv3 a (Av a) z +
              (2 * q z * pderiv3 a q z * u₀ z + (q z) ^ 2 * pderiv3 a u₀ z) * Av a z) +
             (q z) ^ 2 * u₀ z * v₀ z * pderiv3 a (Ab a) z +
             (2 * q z * pderiv3 a q z * u₀ z * v₀ z +
              (q z) ^ 2 * pderiv3 a u₀ z * v₀ z +
              (q z) ^ 2 * u₀ z * pderiv3 a v₀ z) * Ab a z) := by
    have hterm : ∀ a : Fin 3,
        pderiv3 a (fun w => volDensity3 γ w *
          ∑ b : Fin 3, (γ w)⁻¹ a b * jacobiFluxOneForm3 βTilde u₀ v₀ q w b) z =
        2 * u₀ z * v₀ z * q z * pderiv3 a (Aq a) z +
        2 * (v₀ z * q z * pderiv3 a u₀ z + u₀ z * q z * pderiv3 a v₀ z +
             u₀ z * v₀ z * pderiv3 a q z) * Aq a z +
        (q z) ^ 2 * v₀ z * pderiv3 a (Au a) z +
        (2 * q z * pderiv3 a q z * v₀ z + (q z) ^ 2 * pderiv3 a v₀ z) * Au a z -
        ((q z) ^ 2 * u₀ z * pderiv3 a (Av a) z +
         (2 * q z * pderiv3 a q z * u₀ z + (q z) ^ 2 * pderiv3 a u₀ z) * Av a z) +
        (q z) ^ 2 * u₀ z * v₀ z * pderiv3 a (Ab a) z +
        (2 * q z * pderiv3 a q z * u₀ z * v₀ z +
         (q z) ^ 2 * pderiv3 a u₀ z * v₀ z +
         (q z) ^ 2 * u₀ z * pderiv3 a v₀ z) * Ab a z := by
      intro a
      let c1 : Vec3 → ℝ := fun w => ((2 * u₀ w) * v₀ w) * q w
      let c2 : Vec3 → ℝ := fun w => (q w * q w) * v₀ w
      let c3 : Vec3 → ℝ := fun w => (q w * q w) * u₀ w
      let c4 : Vec3 → ℝ := fun w => c3 w * v₀ w
      have heq_J : (fun w => volDensity3 γ w *
          ∑ b : Fin 3, (γ w)⁻¹ a b * jacobiFluxOneForm3 βTilde u₀ v₀ q w b) =
          fun w => ((c1 w * Aq a w + c2 w * Au a w) - c3 w * Av a w) + c4 w * Ab a w := by
        ext w; dsimp only [jacobiFluxOneForm3, c1, c2, c3, c4, Aq, Au, Av, Ab]
        simp only [Fin.sum_univ_three]; ring
      have hdc1 : DifferentiableAt ℝ c1 z := ((hduz.const_mul 2).mul hdvz).mul hdqz
      have hdc2 : DifferentiableAt ℝ c2 z := (hdqz.mul hdqz).mul hdvz
      have hdc3 : DifferentiableAt ℝ c3 z := (hdqz.mul hdqz).mul hduz
      have hdc4 : DifferentiableAt ℝ c4 z := hdc3.mul hdvz
      have hdAq := diffAt3_of_smooth hOpen (hAq_sm a) hz
      have hdAu := diffAt3_of_smooth hOpen (hAu_sm a) hz
      have hdAv := diffAt3_of_smooth hOpen (hAv_sm a) hz
      have hdAb := diffAt3_of_smooth hOpen (hAb_sm a) hz
      have hpc1 : pderiv3 a c1 z =
          2 * (v₀ z * q z * pderiv3 a u₀ z + u₀ z * q z * pderiv3 a v₀ z +
               u₀ z * v₀ z * pderiv3 a q z) := by
        dsimp only [c1]
        rw [pderiv3_mul (f := fun w => (2 * u₀ w) * v₀ w) (g := q)
              ((hduz.const_mul 2).mul hdvz) hdqz,
            pderiv3_mul (f := fun w => 2 * u₀ w) (g := v₀) (hduz.const_mul 2) hdvz,
            pderiv3_const_mul 2 hduz]; ring
      have hpc2 : pderiv3 a c2 z =
          2 * q z * pderiv3 a q z * v₀ z + (q z) ^ 2 * pderiv3 a v₀ z := by
        dsimp only [c2]
        rw [pderiv3_mul (f := fun w => q w * q w) (g := v₀) (hdqz.mul hdqz) hdvz,
            pderiv3_mul (f := q) (g := q) hdqz hdqz]; ring
      have hpc3 : pderiv3 a c3 z =
          2 * q z * pderiv3 a q z * u₀ z + (q z) ^ 2 * pderiv3 a u₀ z := by
        dsimp only [c3]
        rw [pderiv3_mul (f := fun w => q w * q w) (g := u₀) (hdqz.mul hdqz) hduz,
            pderiv3_mul (f := q) (g := q) hdqz hdqz]; ring
      have hpc4 : pderiv3 a c4 z =
          2 * q z * pderiv3 a q z * u₀ z * v₀ z +
          (q z) ^ 2 * pderiv3 a u₀ z * v₀ z +
          (q z) ^ 2 * u₀ z * pderiv3 a v₀ z := by
        dsimp only [c4]
        rw [pderiv3_mul (f := c3) (g := v₀) hdc3 hdvz, hpc3]; ring
      rw [heq_J,
          pderiv3_add
            (f := fun w => (c1 w * Aq a w + c2 w * Au a w) - c3 w * Av a w)
            (g := fun w => c4 w * Ab a w)
            (((hdc1.mul hdAq).add (hdc2.mul hdAu)).sub (hdc3.mul hdAv)) (hdc4.mul hdAb),
          pderiv3_sub
            (f := fun w => c1 w * Aq a w + c2 w * Au a w)
            (g := fun w => c3 w * Av a w)
            ((hdc1.mul hdAq).add (hdc2.mul hdAu)) (hdc3.mul hdAv),
          pderiv3_add
            (f := fun w => c1 w * Aq a w)
            (g := fun w => c2 w * Au a w)
            (hdc1.mul hdAq) (hdc2.mul hdAu),
          pderiv3_mul (f := c1) (g := Aq a) hdc1 hdAq,
          pderiv3_mul (f := c2) (g := Au a) hdc2 hdAu,
          pderiv3_mul (f := c3) (g := Av a) hdc3 hdAv,
          pderiv3_mul (f := c4) (g := Ab a) hdc4 hdAb,
          hpc1, hpc2, hpc3, hpc4]
      ring
    unfold divOneForm3 covDivVec3
    congr 1; refine Finset.sum_congr rfl fun a _ => hterm a
  have hdr_qu :
      oneFormInner3 γ βTilde (fun w b => pderiv3 b (fun y => q y * u₀ y) w) z =
        q z * oneFormInner3 γ βTilde (fun w b => pderiv3 b u₀ w) z +
        u₀ z * oneFormInner3 γ βTilde (fun w b => pderiv3 b q w) z := by
    unfold oneFormInner3
    simp only [Fin.sum_univ_three, pderiv3_mul hdqz hduz]; ring
  unfold hollandsIshibashiOp3 hollandsIshibashiAdjointOp3
  rw [hlap_qu, hdiv_vβ, hdiv_J, hdr_qu]
  have hlap_u : laplaceBeltrami3 γ u₀ z = (1 / volDensity3 γ z) * ∑ a : Fin 3, pderiv3 a (Au a) z := rfl
  have hlap_v : laplaceBeltrami3 γ v₀ z = (1 / volDensity3 γ z) * ∑ a : Fin 3, pderiv3 a (Av a) z := rfl
  rw [hlap_u, hlap_v]
  unfold gradNormSq3 oneFormNormSq3 oneFormInner3
  dsimp only [Au, Av, Aq, Ab]
  simp only [Fin.sum_univ_three, hsym 0 1, hsym 0 2, hsym 1 2]
  field_simp [hρ_pos.ne']
  ring

/-- **Target A Core Identity 4 (Diophantine-Free Global Reslicing Closure of HI Eqs. (19) & (22))**:
given `e^{-F} - c₁ u₀ = - ℒ_s w₁` with `0 < c₁`, `0 < u₀`, `ℒ_s u₀ = 0`, and `ℒ_s F = α`,
the shifted scale `F_new(z) := F(z) + log(c₁ u₀(z))` (matching `F - F_*` in HI eq. (26)) and
time-shift `uTilde₀(z) := w₁(z) / (c₁ u₀(z))` satisfy everywhere on `U3`:
1. `ℒ_s F_new = α` (HI eq. (19)) and rescaled surface gravity `α̃ = -ℒ_s(e^{F_new}) + α e^{F_new} = 0`;
2. `ℒ_s uTilde₀ = 1 - e^{-F_new}` (HI eq. (22)); and
3. strict spacelike reslicing Jacobian `0 < 1 - ℒ_s uTilde₀`. -/
theorem diophantine_free_global_reslicing_closure3
    {U3 : Set Vec3} (hOpen : IsOpen U3)
    {s : Vec3} {F α u₀ w₁ : Vec3 → ℝ} {c₁ : ℝ}
    (hc₁ : 0 < c₁)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U3)
    (hu₀ : ContDiffOn ℝ (⊤ : ℕ∞) u₀ U3)
    (hw₁ : ContDiffOn ℝ (⊤ : ℕ∞) w₁ U3)
    (hu₀_pos : ∀ z ∈ U3, 0 < u₀ z)
    (hLs_u₀ : ∀ z ∈ U3, lieAlongConst3 s u₀ z = 0)
    (hLs_F : ∀ z ∈ U3, lieAlongConst3 s F z = α z)
    (hDecomp : ∀ z ∈ U3, Real.exp (-F z) - c₁ * u₀ z = -lieAlongConst3 s w₁ z) :
    let F_new : Vec3 → ℝ := fun z => F z + Real.log (c₁ * u₀ z)
    let uTilde₀ : Vec3 → ℝ := fun z => w₁ z / (c₁ * u₀ z)
    ContDiffOn ℝ (⊤ : ℕ∞) F_new U3 ∧
    ContDiffOn ℝ (⊤ : ℕ∞) uTilde₀ U3 ∧
    (∀ z ∈ U3, lieAlongConst3 s F_new z = α z) ∧
    (∀ z ∈ U3, -lieAlongConst3 s (fun w => Real.exp (F_new w)) z +
      α z * Real.exp (F_new z) = 0) ∧
    (∀ z ∈ U3, lieAlongConst3 s uTilde₀ z = 1 - Real.exp (-F_new z)) ∧
    (∀ z ∈ U3, 0 < 1 - lieAlongConst3 s uTilde₀ z) := by
  intro F_new uTilde₀
  have hcu_ne : ∀ z ∈ U3, c₁ * u₀ z ≠ 0 := fun z hz => mul_ne_zero hc₁.ne' (hu₀_pos z hz).ne'
  have hF_new_sm : ContDiffOn ℝ (⊤ : ℕ∞) F_new U3 :=
    hF.add ((contDiffOn_const.mul hu₀).log hcu_ne)
  have huT_sm : ContDiffOn ℝ (⊤ : ℕ∞) uTilde₀ U3 :=
    hw₁.div (contDiffOn_const.mul hu₀) hcu_ne
  have hLs_F_new : ∀ z ∈ U3, lieAlongConst3 s F_new z = α z := by
    intro z hz
    unfold lieAlongConst3
    have hdF := diffAt3_of_smooth hOpen hF hz
    have hdu := diffAt3_of_smooth hOpen hu₀ hz
    have hdlog : DifferentiableAt ℝ (fun w => Real.log (c₁ * u₀ w)) z :=
      ((hdu.const_mul c₁).hasFDerivAt.log (hcu_ne z hz)).differentiableAt
    simp_rw [show F_new = fun w => F w + Real.log (c₁ * u₀ w) from rfl,
      pderiv3_add hdF hdlog,
      pderiv3_log_const_mul hc₁.ne' (hu₀_pos z hz).ne' hdu]
    have hsplit : (∑ c : Fin 3, s c * (pderiv3 c F z + pderiv3 c u₀ z / u₀ z)) =
        lieAlongConst3 s F z + lieAlongConst3 s u₀ z / u₀ z := by
      unfold lieAlongConst3; simp only [Fin.sum_univ_three]; ring
    rw [hsplit, hLs_F z hz, hLs_u₀ z hz, zero_div, add_zero]
  have hαTilde_zero : ∀ z ∈ U3,
      -lieAlongConst3 s (fun w => Real.exp (F_new w)) z + α z * Real.exp (F_new z) = 0 := by
    intro z hz
    have hdFn := diffAt3_of_smooth hOpen hF_new_sm hz
    have hLs_exp : lieAlongConst3 s (fun w => Real.exp (F_new w)) z =
        Real.exp (F_new z) * lieAlongConst3 s F_new z := by
      unfold lieAlongConst3
      have hexp_d : ∀ c : Fin 3, pderiv3 c (fun w => Real.exp (F_new w)) z =
          Real.exp (F_new z) * pderiv3 c F_new z := by
        intro c; unfold pderiv3 Coordinate.partialAlong
        rw [hdFn.hasFDerivAt.exp.fderiv]; simp
      simp_rw [hexp_d]; simp only [Fin.sum_univ_three]; ring
    rw [hLs_exp, hLs_F_new z hz]; ring
  have hLs_uT : ∀ z ∈ U3, lieAlongConst3 s uTilde₀ z = 1 - Real.exp (-F_new z) := by
    intro z hz
    have hcu_pos : 0 < c₁ * u₀ z := mul_pos hc₁ (hu₀_pos z hz)
    have hu0_ne : u₀ z ≠ 0 := (hu₀_pos z hz).ne'
    have hexp_Fn : Real.exp (-F_new z) = Real.exp (-F z) / (c₁ * u₀ z) := by
      dsimp only [F_new]
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (c₁ * u₀ z)),
          Real.exp_log hcu_pos]
      rw [div_eq_mul_inv]
    have hdu := diffAt3_of_smooth hOpen hu₀ hz
    have hdw := diffAt3_of_smooth hOpen hw₁ hz
    have hdinv : DifferentiableAt ℝ (fun w => (c₁ * u₀ w)⁻¹) z :=
      (hdu.const_mul c₁).inv (hcu_ne z hz)
    have hpinv : ∀ c : Fin 3, pderiv3 c (fun w => (c₁ * u₀ w)⁻¹) z =
        -(c₁ * pderiv3 c u₀ z) / (c₁ * u₀ z) ^ 2 := by
      intro c
      have hfn : (fun w => (c₁ * u₀ w)⁻¹) = (fun y : ℝ => y⁻¹) ∘ (fun y => c₁ * u₀ y) := rfl
      unfold pderiv3 Coordinate.partialAlong
      rw [hfn, ((hasDerivAt_inv (hcu_ne z hz)).comp_hasFDerivAt z
        (hdu.hasFDerivAt.const_mul c₁)).fderiv]
      simp [div_eq_inv_mul]
    have hLs_quot : lieAlongConst3 s uTilde₀ z = lieAlongConst3 s w₁ z / (c₁ * u₀ z) := by
      have heq_uT : uTilde₀ = fun w => w₁ w * (c₁ * u₀ w)⁻¹ := by
        ext w; dsimp only [uTilde₀]; rw [div_eq_mul_inv]
      rw [heq_uT]
      unfold lieAlongConst3
      simp_rw [pderiv3_mul hdw hdinv, hpinv]
      have halg : (∑ c : Fin 3, s c *
          (w₁ z * (-(c₁ * pderiv3 c u₀ z) / (c₁ * u₀ z) ^ 2) +
           pderiv3 c w₁ z * (c₁ * u₀ z)⁻¹)) =
          (∑ c : Fin 3, s c * pderiv3 c w₁ z) / (c₁ * u₀ z) -
          (w₁ z * c₁ / (c₁ * u₀ z) ^ 2) * (∑ c : Fin 3, s c * pderiv3 c u₀ z) := by
        simp only [Fin.sum_univ_three]; ring
      rw [halg]
      have hu0z : (∑ c : Fin 3, s c * pderiv3 c u₀ z) = 0 := hLs_u₀ z hz
      rw [hu0z, mul_zero, sub_zero]
    rw [hLs_quot, hexp_Fn]
    have hdec := hDecomp z hz
    have hLw : lieAlongConst3 s w₁ z = c₁ * u₀ z - Real.exp (-F z) := by linarith
    rw [hLw]
    field_simp [hc₁.ne', hu0_ne]
  refine ⟨hF_new_sm, huT_sm, hLs_F_new, hαTilde_zero, hLs_uT, fun z hz => ?_⟩
  rw [hLs_uT z hz, sub_sub_cancel]
  exact Real.exp_pos _

/-- **1D Meridian Angle-Shear Orthogonalization (`0 ⊕ 2` Block Diagonalization)**:
for any symmetric `3 × 3` belt metric `γ` whose `2 × 2` torus block `H_{ij} = γ_{i+1, j+1}` is
invertible (`H * H⁻¹ = 1`), the sheared meridian tangent vector
`v_shear = (1, -(H⁻¹ A)₀, -(H⁻¹ A)₁)` (`A_j = γ_{0, j+1}`) is `γ`-orthogonal to both torus
generators `e₁ = (0, 1, 0)` and `e₂ = (0, 0, 1)` and has Schur-complement norm
`∑_{a, b} γ_{ab} v_a v_b = γ_{00} - ∑_{i, j} A_i (H⁻¹)_{ij} A_j`. -/
theorem meridian_shear_orthogonalizes_belt_metric3
    (γ : Matrix (Fin 3) (Fin 3) ℝ) (hsym : γ.IsSymm) :
    let H : Matrix (Fin 2) (Fin 2) ℝ := fun i j => γ i.succ j.succ
    let A : Fin 2 → ℝ := fun j => γ 0 j.succ
    H * H⁻¹ = 1 →
    let s : Fin 2 → ℝ := fun i => - ∑ j : Fin 2, H⁻¹ i j * A j
    let v : Fin 3 → ℝ := ![1, s 0, s 1]
    (∑ a : Fin 3, γ a 1 * v a = 0) ∧
    (∑ a : Fin 3, γ a 2 * v a = 0) ∧
    (∑ a : Fin 3, ∑ b : Fin 3, γ a b * v a * v b =
      γ 0 0 - ∑ i : Fin 2, ∑ j : Fin 2, A i * H⁻¹ i j * A j) := by
  intro H A hHinv s v
  have hHsym : H.IsSymm := by
    ext i j
    exact congr_fun (congr_fun hsym i.succ) j.succ
  have hHinvsym : H⁻¹.IsSymm := hHsym.inv
  have hinv00 := congr_fun (congr_fun hHinv 0) 0
  have hinv01 := congr_fun (congr_fun hHinv 0) 1
  have hinv10 := congr_fun (congr_fun hHinv 1) 0
  have hinv11 := congr_fun (congr_fun hHinv 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte] at hinv00 hinv01 hinv10 hinv11
  have hsym01 : γ 1 0 = γ 0 1 := congr_fun (congr_fun hsym 0) 1
  have hsym02 : γ 2 0 = γ 0 2 := congr_fun (congr_fun hsym 0) 2
  have hHi10 : H⁻¹ 1 0 = H⁻¹ 0 1 := congr_fun (congr_fun hHinvsym 0) 1
  have hH10 : H 1 0 = H 0 1 := congr_fun (congr_fun hHsym 0) 1
  have hA0 : γ 0 1 = A 0 := rfl
  have hA1 : γ 0 2 = A 1 := rfl
  have hγ11 : γ 1 1 = H 0 0 := rfl
  have hγ12 : γ 1 2 = H 0 1 := rfl
  have hγ21 : γ 2 1 = H 1 0 := rfl
  have hγ22 : γ 2 2 = H 1 1 := rfl
  have ho1 : ∑ a : Fin 3, γ a 1 * v a = 0 := by
    simp only [Fin.sum_univ_three, Fin.isValue, v, s, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hA0, hγ11, hγ21, hH10, hHi10]
    rw [hHi10] at hinv00
    linear_combination -(A 0) * hinv00 - (A 1) * hinv01
  have ho2 : ∑ a : Fin 3, γ a 2 * v a = 0 := by
    simp only [Fin.sum_univ_three, Fin.isValue, v, s, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hA1, hγ12, hγ22, hHi10]
    rw [hH10, hHi10] at hinv10
    rw [hH10] at hinv11
    linear_combination -(A 0) * hinv10 - (A 1) * hinv11
  refine ⟨ho1, ho2, ?_⟩
  have hquad : ∑ a : Fin 3, ∑ b : Fin 3, γ a b * v a * v b =
      (∑ a : Fin 3, γ a 0 * v a) + s 0 * (∑ a : Fin 3, γ a 1 * v a) +
      s 1 * (∑ a : Fin 3, γ a 2 * v a) := by
    simp only [Fin.sum_univ_three, Fin.isValue, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  rw [hquad, ho1, ho2, mul_zero, mul_zero, add_zero, add_zero]
  simp only [Fin.sum_univ_three, Fin.isValue, v, s, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hsym01, hsym02, hA0, hA1, hHi10]
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
