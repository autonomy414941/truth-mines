module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.WeylReferenceErnst4

/-!
# Critical-Point-Free Covariant Weyl–Mazur Reduction, `κ = 0` Pole-Corner Bounds, & Extremal Kerr Ernst Uniqueness

Completes Milestone 4 (Stage IIb Ernst uniqueness) of `SmoothExtremalKerrUniqueness`:

1. **Analytic `c = 0` Extremal Kerr Weyl–Ernst Reference Pair (`ekErnstX`, `ekErnstU`, `ekOmega`)**:
   Defines the closed-form `c = 0` Extremal Kerr axial norm, twist, and frame-dragging potentials on
   `weylHalfPlane = {(ρ, z) ∈ ℝ × ℝ | 0 < ρ}` via `r_0 = √(ρ² + z²)` and verifies both flat-Weyl
   first-order Cauchy–Riemann twist identities (`ρ ∂_ρ u_EK / X_EK² = ∂_z ω_EK`,
   `ρ ∂_z u_EK / X_EK² = -∂_ρ ω_EK`), twist conservation, and the flat-Weyl scalar norm Ernst PDE.
2. **Critical-Point-Free 4-Direction Covariant 2D Mazur Subharmonicity**:
   Around every off-axis point `q₀ ∈ S₀.Q \ Axis₃` (`0 < W₃ q₀`), constructs a local circular
   block-diagonal chart normalized to `q(0) = I_2` on `(span{T, Z})^⊥`, decomposes the symmetric
   positive-definite `ρ`-weighted elliptic tensor `A^{ab} = √(-det h) (h⁻¹)^{ab}` into four fixed
   constant planar directions `e_four : Fin 4 → ℝ × ℝ` with strictly positive smooth weights
   `w_four`, proves both `(X, u₃)` and `(ekErnstX ∘ (ρ, z_Weyl), ekErnstU ∘ (ρ, z_Weyl))` conserve
   their matrix Ernst currents **without assuming `dρ ≠ 0`**, and concludes via
   `TruthMines.Core.Geometry.Lorentzian.Ernst.mazur_subharmonic_on` that
   `0 ≤ weightedLaplacian e_four w_four (σ_chart + ε * log(W_chart / B_R))`.
3. **2D Hopf Annulus Strong Maximum Principle, `κ = 0` Pole-Corner Boundedness, & Global Exhaustion**:
   Proves the 2D Hopf strong maximum principle for `weightedLaplacian e_four w_four`, establishes
   uniform boundedness of `σ` across `Γ_plus`, `Γ_minus`, regular horizon points, and both `κ = 0`
   horizon–axis pole corners (`w_plus, w_minus`) together with `r → ∞` decay `σ → 0`, and deduces
   `X q = ekErnstX M (ρ q) (z_Weyl q)` and `G_tw.u₃ q = ekErnstU M a_W (ρ q) (z_Weyl q)` on all of
   `S₀.Q \ Axis₃`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Matrix Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Frobenius

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension
open RotatingDegenerateVacuumExterior4
open TruthMines.Core.Geometry.Lorentzian.Ernst

/-! ### 3b. Normalized Local Circular Block-Diagonal Chart & Local Ernst Maximum Constancy -/

/-- Embedding `(p.1, p.2) ↦ ![0, p.1, p.2, 0]` of the meridional `(1, 2)` slice into `Vec4`. -/
def slice12 (p : ℝ × ℝ) : Vec4 :=
  ![0, p.1, p.2, 0]

lemma contDiff_slice12 : ContDiff ℝ (⊤ : ℕ∞) slice12 := by
  rw [contDiff_pi]; intro μ; fin_cases μ
  · exact contDiff_const
  · exact contDiff_fst
  · exact contDiff_snd
  · exact contDiff_const

lemma slice12_zero : slice12 (0 : ℝ × ℝ) = 0 := by
  ext μ; fin_cases μ <;> rfl

lemma slice12_mem_openBox4 {δ : ℝ} (hδ : 0 < δ) {p : ℝ × ℝ}
    (hp : p ∈ Metric.ball (0 : ℝ × ℝ) δ) :
    slice12 p ∈ openBox4 δ := by
  rw [Metric.mem_ball, Prod.dist_eq] at hp
  have hp1 : |p.1| < δ := by simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hp
  have hp2 : |p.2| < δ := by simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hp
  intro μ; fin_cases μ
  · simpa [slice12] using hδ
  · simpa [slice12] using hp1
  · simpa [slice12] using hp2
  · simpa [slice12] using hδ

lemma pderiv2_comp_slice12 {F : Vec4 → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (slice12 p)) :
    pderiv2_0 (fun y => F (slice12 y)) p = pderiv4 1 F (slice12 p) ∧
    pderiv2_1 (fun y => F (slice12 y)) p = pderiv4 2 F (slice12 p) := by
  have hd_sl : DifferentiableAt ℝ slice12 p :=
    (contDiff_slice12.contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
  have hd_comp : DifferentiableAt ℝ (fun y => F (slice12 y)) p := hF.comp p hd_sl
  constructor
  · rw [pderiv2_0_eq_deriv _ p hd_comp]
    have hsh : (fun s : ℝ => slice12 (s, p.2)) =
        fun s : ℝ => slice12 p + (s - p.1) • basisVec4 1 := by
      ext s μ; fin_cases μ <;> simp [slice12, basisVec4]
    have hlin : HasDerivAt (fun s : ℝ => s - p.1) 1 p.1 := by
      simpa using (hasDerivAt_id p.1).sub_const p.1
    have hcurve : HasDerivAt (fun s : ℝ => slice12 p + (s - p.1) • basisVec4 1)
        (basisVec4 1) p.1 := by
      simpa using (hlin.smul_const (basisVec4 1)).const_add (slice12 p)
    have hat : HasFDerivAt F (fderiv ℝ F (slice12 p))
        (slice12 p + (p.1 - p.1) • basisVec4 1) := by
      simp only [sub_self, zero_smul, add_zero]; exact hF.hasFDerivAt
    have hc := hat.comp_hasDerivAt p.1 hcurve
    rw [← hsh] at hc
    exact hc.deriv
  · rw [pderiv2_1_eq_deriv _ p hd_comp]
    have hsh : (fun t : ℝ => slice12 (p.1, t)) =
        fun t : ℝ => slice12 p + (t - p.2) • basisVec4 2 := by
      ext t μ; fin_cases μ <;> simp [slice12, basisVec4]
    have hlin : HasDerivAt (fun t : ℝ => t - p.2) 1 p.2 := by
      simpa using (hasDerivAt_id p.2).sub_const p.2
    have hcurve : HasDerivAt (fun t : ℝ => slice12 p + (t - p.2) • basisVec4 2)
        (basisVec4 2) p.2 := by
      simpa using (hlin.smul_const (basisVec4 2)).const_add (slice12 p)
    have hat : HasFDerivAt F (fderiv ℝ F (slice12 p))
        (slice12 p + (p.2 - p.2) • basisVec4 2) := by
      simp only [sub_self, zero_smul, add_zero]; exact hF.hasFDerivAt
    have hc := hat.comp_hasDerivAt p.2 hcurve
    rw [← hsh] at hc
    exact hc.deriv

/-- Transverse `{1, 2}`-block positivity `0 < M 1 1 * M 2 2 - (M 1 2)²` and `0 < M 1 1` for any
`{0, 3} ⊕ {1, 2}` block-diagonal Lorentzian `4 × 4` matrix `M` with `0 < W = (M 0 3)² - M 0 0 * M 3 3`
and `0 < M 3 3`. -/
lemma blockDiag_q_pos_of_lorentzian4
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hlor : IsLorentzianMatrix4 M)
    (hblk : M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0)
    (hW : 0 < (M 0 3) ^ 2 - M 0 0 * M 3 3) (h33 : 0 < M 3 3) :
    M.det = -((M 0 3) ^ 2 - M 0 0 * M 3 3) * (M 1 1 * M 2 2 - (M 1 2) ^ 2) ∧
    0 < M 1 1 * M 2 2 - (M 1 2) ^ 2 ∧
    0 < M 1 1 := by
  have hsym : ∀ a b : Fin 4, M a b = M b a := fun a b => by
    have := congr_fun (congr_fun hlor.symm b) a
    simpa [Matrix.transpose_apply] using this
  obtain ⟨h01, h02, h31, h32⟩ := hblk
  have h10 : M 1 0 = 0 := (hsym 1 0).trans h01
  have h20 : M 2 0 = 0 := (hsym 2 0).trans h02
  have h13 : M 1 3 = 0 := (hsym 1 3).trans h31
  have h23 : M 2 3 = 0 := (hsym 2 3).trans h32
  have h30 : M 3 0 = M 0 3 := hsym 3 0
  have h21 : M 2 1 = M 1 2 := hsym 2 1
  have hdet_eq : M.det = -((M 0 3) ^ 2 - M 0 0 * M 3 3) * (M 1 1 * M 2 2 - (M 1 2) ^ 2) := by
    rw [det_fin4_expand]
    simp only [h01, h02, h31, h32, h10, h20, h13, h23, h30, h21]
    ring
  have hdet_neg : M.det < 0 := hlor.det_neg
  have hq_det_pos : 0 < M 1 1 * M 2 2 - (M 1 2) ^ 2 := by
    by_contra hle
    push Not at hle
    have : 0 ≤ M.det := by
      rw [hdet_eq]
      have h1 : -((M 0 3) ^ 2 - M 0 0 * M 3 3) < 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt h1) hle
    linarith
  -- Timelike vector `w_tl` in `span{e_0, e_3}`:
  let w_tl : Vec4 := fun μ =>
    match μ with
    | 0 => M 3 3
    | 3 => -M 0 3
    | _ => 0
  have hw_ne : w_tl ≠ 0 := by
    intro h0; have : w_tl 0 = 0 := congr_fun h0 0; change M 3 3 = 0 at this; linarith
  have hw_quad : quadForm4 M w_tl = -M 3 3 * ((M 0 3) ^ 2 - M 0 0 * M 3 3) := by
    unfold quadForm4 bilinForm4
    simp only [w_tl, Fin.sum_univ_four, h30]
    ring
  have hw_neg : quadForm4 M w_tl < 0 := by
    rw [hw_quad]; nlinarith [mul_pos h33 hW]
  obtain ⟨t, _, ht_orth⟩ := hlor.timelike_split
  let α : ℝ := bilinForm4 M t w_tl
  have hα_ne : α ≠ 0 := fun hα0 =>
    not_lt_of_ge (le_of_lt hw_neg) (ht_orth w_tl hα0 hw_ne)
  let β : ℝ := -bilinForm4 M t (basisVec4 1)
  let u : Vec4 := α • basisVec4 1 + β • w_tl
  have hu_ne : u ≠ 0 := by
    intro hu0
    have h1 := congr_fun hu0 1
    simp only [u, w_tl, basisVec4_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Fin.isValue, ↓reduceIte, mul_one, mul_zero, add_zero] at h1
    exact hα_ne h1
  have htu_orth : bilinForm4 M t u = 0 := by
    have hexp : bilinForm4 M t u =
        α * bilinForm4 M t (basisVec4 1) + β * bilinForm4 M t w_tl := by
      unfold bilinForm4
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    rw [hexp]; dsimp only [α, β]; ring
  have hu_pos : 0 < quadForm4 M u := ht_orth u htu_orth hu_ne
  have hu_quad :
      quadForm4 M u = α ^ 2 * M 1 1 - β ^ 2 * M 3 3 * ((M 0 3) ^ 2 - M 0 0 * M 3 3) := by
    unfold quadForm4 bilinForm4
    simp only [u, w_tl, basisVec4_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, h01, h31, h10, h13, h30]
    ring
  have h11_pos : 0 < M 1 1 := by
    rw [hu_quad] at hu_pos
    have hsub_nn : 0 ≤ β ^ 2 * M 3 3 * ((M 0 3) ^ 2 - M 0 0 * M 3 3) :=
      mul_nonneg (mul_nonneg (sq_nonneg β) (le_of_lt h33)) (le_of_lt hW)
    have hα2_pos : 0 < α ^ 2 := sq_pos_of_ne_zero hα_ne
    have hmul_pos : 0 < α ^ 2 * M 1 1 := by linarith
    exact (mul_pos_iff_of_pos_left hα2_pos).mp hmul_pos
  exact ⟨hdet_eq, hq_det_pos, h11_pos⟩

/-- Pattern-matched `{0, 3} ⊕ {1, 2}` block-inverse matrix so entry lookups reduce by `rfl`. -/
def invBlockDiagMat4 (W q_det : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    match a, b with
    | 0, 0 => -M 3 3 / W
    | 0, 3 => M 0 3 / W
    | 3, 0 => M 0 3 / W
    | 3, 3 => -M 0 0 / W
    | 1, 1 => M 2 2 / q_det
    | 1, 2 => -M 1 2 / q_det
    | 2, 1 => -M 1 2 / q_det
    | 2, 2 => M 1 1 / q_det
    | _, _ => 0

/-- Explicit inverse matrix formula for a symmetric `{0, 3} ⊕ {1, 2}` block-diagonal `4 × 4`
matrix `M` with nonzero block determinants `W = (M 0 3)² - M 0 0 * M 3 3` and
`q_det = M 1 1 * M 2 2 - (M 1 2)²`. -/
lemma blockDiag_inv_eq4
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hsym : M.IsSymm)
    (hblk : M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0)
    (hW : (M 0 3) ^ 2 - M 0 0 * M 3 3 ≠ 0)
    (hq : M 1 1 * M 2 2 - (M 1 2) ^ 2 ≠ 0) :
    M⁻¹ = invBlockDiagMat4 ((M 0 3) ^ 2 - M 0 0 * M 3 3)
            (M 1 1 * M 2 2 - (M 1 2) ^ 2) M := by
  let W := (M 0 3) ^ 2 - M 0 0 * M 3 3
  let q_det := M 1 1 * M 2 2 - (M 1 2) ^ 2
  have hs : ∀ a b : Fin 4, M a b = M b a := fun a b => by
    have := congr_fun (congr_fun hsym b) a
    simpa [Matrix.transpose_apply] using this
  obtain ⟨h01, h02, h31, h32⟩ := hblk
  have h10 : M 1 0 = 0 := (hs 1 0).trans h01
  have h20 : M 2 0 = 0 := (hs 2 0).trans h02
  have h13 : M 1 3 = 0 := (hs 1 3).trans h31
  have h23 : M 2 3 = 0 := (hs 2 3).trans h32
  have h30 : M 3 0 = M 0 3 := hs 3 0
  have h21 : M 2 1 = M 1 2 := hs 2 1
  apply Matrix.inv_eq_right_inv
  ext a b
  change (M * invBlockDiagMat4 W q_det M) a b = (1 : Matrix (Fin 4) (Fin 4) ℝ) a b
  fin_cases a <;> fin_cases b <;>
    simp only [invBlockDiagMat4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte,
      h01, h02, h31, h32, h10, h20, h13, h23, h30, h21] <;>
    (dsimp only [W, q_det]; field_simp [hW, hq]; ring)

/-- Normalized local `{0, 3} ⊕ {1, 2}` circular block-diagonal chart around an off-axis exterior
point `q₀ ∈ S.toExterior.Q` (`A.Z (0, q₀) ≠ 0`), normalized to `h 0 1 1 = 1, h 0 1 2 = 0,
h 0 2 2 = 1` at the origin `0 ∈ openBox4 δ`. -/
structure LocalCircularBlockChart4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (q₀ : Vec3) where
  δ : ℝ
  δ_pos : 0 < δ
  ε_jac : ℝ
  ε_jac_cases : ε_jac = 1 ∨ ε_jac = -1
  Ψ : Vec4 → Vec4
  Ψ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ (openBox4 δ)
  Ψ_maps : MapsTo Ψ (openBox4 δ) S.toExterior.exteriorDomain
  Ψ_zero : Ψ 0 = spacetimePoint4 0 q₀
  jac_unit : ∀ z ∈ openBox4 δ, IsUnit (jacobianMat4 Ψ z).det
  jac_sign : ∀ z ∈ openBox4 δ, (jacobianMat4 Ψ z).det / |(jacobianMat4 Ψ z).det| = ε_jac
  push_stationary :
    ∀ z ∈ openBox4 δ, (jacobianMat4 Ψ z).mulVec (basisVec4 0) = stationaryVec4 (Ψ z)
  push_axial :
    ∀ z ∈ openBox4 δ, (jacobianMat4 Ψ z).mulVec (basisVec4 3) = A.Z (Ψ z)
  metric_lor : IsSmoothLorentzianMetric4 (pullbackSym2_4 Ψ S.toExterior.g) (openBox4 δ)
  metric_indep12 :
    ∀ z₁ ∈ openBox4 δ, ∀ z₂ ∈ openBox4 δ, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 →
      pullbackSym2_4 Ψ S.toExterior.g z₁ = pullbackSym2_4 Ψ S.toExterior.g z₂
  metric_block :
    ∀ z ∈ openBox4 δ,
      let h := pullbackSym2_4 Ψ S.toExterior.g
      h z 0 1 = 0 ∧ h z 0 2 = 0 ∧ h z 3 1 = 0 ∧ h z 3 2 = 0
  metric_norm_at_zero :
    let h := pullbackSym2_4 Ψ S.toExterior.g
    h 0 1 1 = 1 ∧ h 0 1 2 = 0 ∧ h 0 2 2 = 1
  orbit_area_pos :
    ∀ z ∈ openBox4 δ,
      0 < orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3)
            (pullbackSym2_4 Ψ S.toExterior.g) z
  axial_norm_pos :
    ∀ z ∈ openBox4 δ, 0 < (pullbackSym2_4 Ψ S.toExterior.g z) 3 3
  ricci_zero :
    ∀ z ∈ openBox4 δ, ∀ a b : Fin 4, ricci4 (pullbackSym2_4 Ψ S.toExterior.g) z a b = 0
  spatial_invariant :
    ∀ {f : Vec3 → ℝ},
      (∀ θ : ℝ, ∀ q ∈ S.toExterior.Q, f (exteriorSpatialFlow3 S A θ q) = f q) →
      ∀ z₁ ∈ openBox4 δ, ∀ z₂ ∈ openBox4 δ, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 →
        f (spatialProj4 (Ψ z₁)) = f (spatialProj4 (Ψ z₂))

private def gsBlockMat4 (c₁ c₂ M₁₁ M₁₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    match a, b with
    | 0, 0 => 1
    | 1, 1 => c₁
    | 1, 2 => -M₁₂ * c₂
    | 2, 2 => M₁₁ * c₂
    | 3, 3 => 1
    | _, _ => 0

private lemma gsBlockMat4_det (c₁ c₂ M₁₁ M₁₂ : ℝ) :
    (gsBlockMat4 c₁ c₂ M₁₁ M₁₂).det = c₁ * (M₁₁ * c₂) := by
  rw [det_fin4_expand]; simp only [gsBlockMat4, Matrix.of_apply]; ring

private lemma gsBlockMat4_mulVec_03 (c₁ c₂ M₁₁ M₁₂ : ℝ) :
    (gsBlockMat4 c₁ c₂ M₁₁ M₁₂).mulVec (basisVec4 0) = basisVec4 0 ∧
    (gsBlockMat4 c₁ c₂ M₁₁ M₁₂).mulVec (basisVec4 3) = basisVec4 3 := by
  constructor <;>
    (ext m; fin_cases m <;> simp [gsBlockMat4, basisVec4, Matrix.mulVec, dotProduct])

private lemma gsBlockMat4_mulVec_12_eq (c₁ c₂ M₁₁ M₁₂ : ℝ) {z₁ z₂ : Vec4}
    (h1 : z₁ 1 = z₂ 1) (h2 : z₁ 2 = z₂ 2) :
    ((gsBlockMat4 c₁ c₂ M₁₁ M₁₂).mulVec z₁) 1 = ((gsBlockMat4 c₁ c₂ M₁₁ M₁₂).mulVec z₂) 1 ∧
    ((gsBlockMat4 c₁ c₂ M₁₁ M₁₂).mulVec z₁) 2 = ((gsBlockMat4 c₁ c₂ M₁₁ M₁₂).mulVec z₂) 2 := by
  constructor <;>
    (simp only [gsBlockMat4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply, h1, h2];
     ring)

private lemma gsBlockMat4_conj_block (c₁ c₂ M₁₁ M₁₂ : ℝ) {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hb : M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0) :
    let L := gsBlockMat4 c₁ c₂ M₁₁ M₁₂
    (L.transpose * M * L) 0 1 = 0 ∧ (L.transpose * M * L) 0 2 = 0 ∧
    (L.transpose * M * L) 3 1 = 0 ∧ (L.transpose * M * L) 3 2 = 0 := by
  obtain ⟨b01, b02, b31, b32⟩ := hb
  dsimp only []
  simp only [gsBlockMat4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    Matrix.of_apply, b01, b02, b31, b32]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma gsBlockMat4_conj_03 (c₁ c₂ M₁₁ M₁₂ : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    let L := gsBlockMat4 c₁ c₂ M₁₁ M₁₂
    (L.transpose * M * L) 0 0 = M 0 0 ∧
    (L.transpose * M * L) 0 3 = M 0 3 ∧
    (L.transpose * M * L) 3 3 = M 3 3 := by
  dsimp only []
  simp only [gsBlockMat4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    Matrix.of_apply]
  exact ⟨by ring, by ring, by ring⟩

private lemma gsBlockMat4_conj_norm (c₁ c₂ : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hs21 : M 2 1 = M 1 2)
    (hc₁ : c₁ ^ 2 * M 1 1 = 1)
    (hc₂ : c₂ ^ 2 * (M 1 1 * (M 1 1 * M 2 2 - (M 1 2) ^ 2)) = 1) :
    let L := gsBlockMat4 c₁ c₂ (M 1 1) (M 1 2)
    (L.transpose * M * L) 1 1 = 1 ∧
    (L.transpose * M * L) 1 2 = 0 ∧
    (L.transpose * M * L) 2 2 = 1 := by
  dsimp only []
  refine ⟨?_, ?_, ?_⟩
  · simp only [gsBlockMat4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply]
    linear_combination hc₁
  · simp only [gsBlockMat4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, hs21]
    ring
  · simp only [gsBlockMat4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, hs21]
    linear_combination hc₂

/-- Construction of `LocalCircularBlockChart4` around any off-axis exterior point
`q₀ ∈ S.toExterior.Q` (`A.Z (0, q₀) ≠ 0`). -/
theorem exists_local_circular_block_chart4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {q₀ : Vec3} (hq₀ : q₀ ∈ S.toExterior.Q)
    (hZ_ne : A.Z (spacetimePoint4 0 q₀) ≠ 0) :
    Nonempty (LocalCircularBlockChart4 S A q₀) := by
  let S₀ := S.toExterior
  let U : Set Vec4 := S₀.exteriorDomain
  let g : Sym2Field4 := S₀.g
  let x₀ : Vec4 := spacetimePoint4 0 q₀
  have hU_open : IsOpen U := isOpen_stationaryCylinder4 S₀.isOpen_Q
  have hU_sub_Ω : U ⊆ stationaryCylinder4 S₀.Ω₃ := stationaryCylinder4_mono S₀.Q_sub_Ω₃
  have hx₀ : x₀ ∈ U := (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q₀).mpr hq₀
  have hvac : SatisfiesEinsteinVacuum4 g U :=
    { open_domain := hU_open
      smooth := fun μ ν => (S₀.vacuum.smooth μ ν).mono hU_sub_Ω
      lorentzian := fun x hx => S₀.vacuum.lorentzian x (hU_sub_Ω hx)
      ricci_zero := fun x hx => S₀.vacuum.ricci_zero x (hU_sub_Ω hx) }
  have hT_kill : IsKillingField4 stationaryVec4 g U :=
    { smooth := fun μ => (S₀.stationary_killing.smooth μ).mono hU_sub_Ω
      killing := fun x hx => S₀.stationary_killing.killing x (hU_sub_Ω hx) }
  have hflow := A.periodic_flow
  have hcirc := A.circularity
  obtain ⟨hX0_pos, hW0⟩ := (A.spacelike_and_orbit_area_pos_off_axis x₀ hx₀).2.2 hZ_ne
  -- 1. Transverse spatial vectors `(v₁, v₂)`:
  have hZ_sp_ne : A.Z x₀ 1 ≠ 0 ∨ A.Z x₀ 2 ≠ 0 ∨ A.Z x₀ 3 ≠ 0 := by
    by_contra hall; push Not at hall; obtain ⟨h1, h2, h3⟩ := hall
    have hZ_colin : A.Z x₀ = (A.Z x₀ 0) • stationaryVec4 x₀ := by
      ext μ; fin_cases μ <;> simp [stationaryVec4, basisVec4, h1, h2, h3]
    have hW_zero : orbitAreaInvariant4 stationaryVec4 A.Z g x₀ = 0 := by
      unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
      rw [hZ_colin]; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    linarith [hW0]
  obtain ⟨v₁, v₂, hdet_frame_ne⟩ :
      ∃ v₁ v₂ : Vec4,
        (Matrix.of fun μ c : Fin 4 =>
          match c with
          | 0 => basisVec4 0 μ
          | 1 => v₁ μ
          | 2 => v₂ μ
          | 3 => A.Z x₀ μ).det ≠ 0 := by
    rcases hZ_sp_ne with h1 | h2 | h3
    · refine ⟨basisVec4 2, basisVec4 3, ?_⟩; rw [det_fin4_expand]; simp [basisVec4_apply, h1]
    · refine ⟨basisVec4 1, basisVec4 3, ?_⟩; rw [det_fin4_expand]; simp [basisVec4_apply, h2]
    · refine ⟨basisVec4 1, basisVec4 2, ?_⟩; rw [det_fin4_expand]; simp [basisVec4_apply, h3]
  -- 2. Raw commuting-flow chart `Ψ_raw`:
  let p_plane : Vec4 → Vec4 := fun y => x₀ + (y 1) • v₁ + (y 2) • v₂
  have hp_cd : ContDiff ℝ (⊤ : ℕ∞) p_plane :=
    (contDiff_const.add (((coordCLM4 1).contDiff).smul contDiff_const)).add
      (((coordCLM4 2).contDiff).smul contDiff_const)
  have hp_0 : p_plane 0 = x₀ := by
    change x₀ + ((0 : Vec4) 1) • v₁ + ((0 : Vec4) 2) • v₂ = x₀; simp
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.isOpen_iff.mp (hU_open.preimage hp_cd.continuous) 0 (by simpa [hp_0] using hx₀)
  let δ₀ : ℝ := r₀ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hr₀_pos
  let B₀ := openBox4 δ₀
  have hB₀_open : IsOpen B₀ := isOpen_openBox4_chart δ₀
  have h0_B₀ : (0 : Vec4) ∈ B₀ := zero_mem_openBox4_chart hδ₀_pos
  have hp_maps_B₀ : MapsTo p_plane B₀ U := by
    intro y hy; apply hr₀_sub; rw [Metric.mem_ball, dist_pi_lt_iff hr₀_pos]; intro μ
    simpa [δ₀] using lt_trans (hy μ) (half_lt_self hr₀_pos)
  let Ψ_raw : Vec4 → Vec4 := fun y => stationaryFlow4 (y 0) (A.Φ (y 3) (p_plane y))
  have hΨ_raw_eq_add : ∀ y : Vec4, Ψ_raw y = A.Φ (y 3) (p_plane y) + (y 0) • basisVec4 0 :=
    fun y => stationaryFlow4_eq_add_smul (y 0) _
  have hΦ_joint_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Vec4 => A.Φ q.1 q.2) ((Set.univ : Set ℝ) ×ˢ U) :=
    contDiffOn_pi.mpr fun μ => hflow.flow_smooth μ
  have hΨ_raw_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_raw B₀ := by
    have hfl_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => A.Φ (y 3) (p_plane y)) B₀ := by
      change ContDiffOn ℝ (⊤ : ℕ∞)
        ((fun q : ℝ × Vec4 => A.Φ q.1 q.2) ∘ fun y : Vec4 => (y 3, p_plane y)) B₀
      exact hΦ_joint_cd.comp
        ((coordCLM4 3).contDiff.contDiffOn.prodMk hp_cd.contDiffOn)
        fun y hy => ⟨trivial, hp_maps_B₀ hy⟩
    have hsh_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => (y 0) • basisVec4 0) B₀ :=
      (coordCLM4 0).contDiff.contDiffOn.smul contDiffOn_const
    exact (hfl_cd.add hsh_cd).congr fun y _ => hΨ_raw_eq_add y
  have hΨ_raw_0 : Ψ_raw 0 = x₀ := by
    rw [hΨ_raw_eq_add, hp_0]
    have h03 : (0 : Vec4) 3 = 0 := rfl; have h00 : (0 : Vec4) 0 = 0 := rfl
    rw [h03, h00, zero_smul, add_zero, hflow.flow_zero x₀ hx₀]
  have hΨ_raw_maps_B₀ : MapsTo Ψ_raw B₀ U := by
    intro y hy
    have hz : A.Φ (y 3) (p_plane y) ∈ U := hflow.flow_maps (y 3) _ (hp_maps_B₀ hy)
    have hsp : spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) (p_plane y))) =
        spatialProj4 (A.Φ (y 3) (p_plane y)) := by
      ext i; simp [stationaryFlow4, spatialProj4]
    change spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) (p_plane y))) ∈ S₀.Q
    rw [hsp]; exact hz
  let e₀ : VecField4 := fun _ => basisVec4 0
  let e₃ : VecField4 := fun _ => basisVec4 3
  have hpush_raw0 : ∀ y ∈ B₀,
      (jacobianMat4 Ψ_raw y).mulVec (e₀ y) = stationaryVec4 (Ψ_raw y) := by
    intro y hy
    have hd : DifferentiableAt ℝ Ψ_raw y :=
      ((hΨ_raw_cd.contDiffAt (hB₀_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
    have hmv : (jacobianMat4 Ψ_raw y).mulVec (e₀ y) = fderiv ℝ Ψ_raw y (basisVec4 0) := by
      ext μ; rw [← jacobianMat4_eq_fderiv_apply hd μ 0]; simp [e₀, Matrix.mulVec, dotProduct]
    rw [hmv]
    have hl : HasDerivAt (fun t : ℝ => Ψ_raw (y + t • basisVec4 0))
        (fderiv ℝ Ψ_raw y (basisVec4 0)) 0 := by
      have hat : HasFDerivAt Ψ_raw (fderiv ℝ Ψ_raw y) (y + (0 : ℝ) • basisVec4 0) := by
        simp only [zero_smul, add_zero]; exact hd.hasFDerivAt
      exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 y 0 0)
    have heq : (fun t : ℝ => Ψ_raw (y + t • basisVec4 0)) =
        fun t : ℝ => Ψ_raw y + t • basisVec4 0 := by
      ext t μ; rw [hΨ_raw_eq_add, hΨ_raw_eq_add]
      have hp_eq : p_plane (y + t • basisVec4 0) = p_plane y := by dsimp [p_plane]; simp
      have hc0 : (y + t • basisVec4 0) 0 = y 0 + t := by simp [basisVec4]
      have hc3 : (y + t • basisVec4 0) 3 = y 3 := by simp [basisVec4]
      fin_cases μ <;> simp [hp_eq, hc0, hc3, basisVec4, add_assoc]
    rw [heq] at hl
    have hr : HasDerivAt (fun t : ℝ => Ψ_raw y + t • basisVec4 0) (basisVec4 0) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (basisVec4 0)).const_add (Ψ_raw y)
    rw [hl.unique hr]
    ext μ; fin_cases μ <;> simp [stationaryVec4, basisVec4]
  have hpush_raw3 : ∀ y ∈ B₀,
      (jacobianMat4 Ψ_raw y).mulVec (e₃ y) = A.Z (Ψ_raw y) := by
    intro y hy
    have hΨy_U : Ψ_raw y ∈ U := hΨ_raw_maps_B₀ hy
    have hd : DifferentiableAt ℝ Ψ_raw y :=
      ((hΨ_raw_cd.contDiffAt (hB₀_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
    have hmv : (jacobianMat4 Ψ_raw y).mulVec (e₃ y) = fderiv ℝ Ψ_raw y (basisVec4 3) := by
      ext μ; rw [← jacobianMat4_eq_fderiv_apply hd μ 3]; simp [e₃, Matrix.mulVec, dotProduct]
    rw [hmv]
    have hl : HasDerivAt (fun t : ℝ => Ψ_raw (y + t • basisVec4 3))
        (fderiv ℝ Ψ_raw y (basisVec4 3)) 0 := by
      have hat : HasFDerivAt Ψ_raw (fderiv ℝ Ψ_raw y) (y + (0 : ℝ) • basisVec4 3) := by
        simp only [zero_smul, add_zero]; exact hd.hasFDerivAt
      exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 y 3 0)
    have hpy_U : p_plane y ∈ U := hp_maps_B₀ hy
    have hz_U : A.Φ (y 3) (p_plane y) ∈ U := hflow.flow_maps (y 3) _ hpy_U
    have heq : (fun t : ℝ => Ψ_raw (y + t • basisVec4 3)) = fun t : ℝ => A.Φ t (Ψ_raw y) := by
      ext t μ; dsimp only [Ψ_raw]
      have hp_eq : p_plane (y + t • basisVec4 3) = p_plane y := by dsimp [p_plane]; simp
      have hc0 : (y + t • basisVec4 3) 0 = y 0 := by simp [basisVec4]
      have hc3 : (y + t • basisVec4 3) 3 = t + y 3 := by simp [basisVec4]; ring
      rw [hp_eq, hc0, hc3, hflow.flow_add t (y 3) _ hpy_U, ← hflow.flow_stationary t (y 0) _ hz_U]
    rw [heq] at hl
    have hr : HasDerivAt (fun t : ℝ => A.Φ t (Ψ_raw y)) (A.Z (Ψ_raw y)) 0 := by
      apply hasDerivAt_vec4_of_coords; intro μ
      have hd_μ : DifferentiableAt ℝ (fun q : ℝ × Vec4 => A.Φ q.1 q.2 μ) (0, Ψ_raw y) :=
        (((hflow.flow_smooth μ).contDiffAt
          ((isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hΨy_U⟩)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hin : HasDerivAt (fun t : ℝ => (t, Ψ_raw y)) ((1 : ℝ), (0 : Vec4)) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (Ψ_raw y))
      have hd1 := hd_μ.hasFDerivAt.comp_hasDerivAt 0 hin
      change HasDerivAt (fun t : ℝ => A.Φ t (Ψ_raw y) μ) _ 0 at hd1
      rwa [← hd1.deriv, hflow.flow_generator (Ψ_raw y) hΨy_U μ] at hd1
    exact hl.unique hr
  have hJ_raw0 : jacobianMat4 Ψ_raw 0 =
      Matrix.of fun μ c : Fin 4 =>
        match c with
        | 0 => basisVec4 0 μ
        | 1 => v₁ μ
        | 2 => v₂ μ
        | 3 => A.Z x₀ μ := by
    have hd0 : DifferentiableAt ℝ Ψ_raw 0 :=
      ((hΨ_raw_cd.contDiffAt (hB₀_open.mem_nhds h0_B₀)).of_le (by simp)).differentiableAt
        one_ne_zero
    ext μ c; fin_cases c
    · have h0 := congr_fun (hpush_raw0 0 h0_B₀) μ
      simpa [e₀, Matrix.mulVec, dotProduct, stationaryVec4, Matrix.of_apply] using h0
    · dsimp; rw [jacobianMat4_eq_fderiv_apply hd0 μ 1]
      have hl : HasDerivAt (fun t : ℝ => Ψ_raw ((0 : Vec4) + t • basisVec4 1))
          (fderiv ℝ Ψ_raw 0 (basisVec4 1)) 0 := by
        have hat : HasFDerivAt Ψ_raw (fderiv ℝ Ψ_raw 0) ((0 : Vec4) + (0 : ℝ) • basisVec4 1) := by
          simp only [zero_smul, add_zero]; exact hd0.hasFDerivAt
        exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 0 1 0)
      have hrc : Continuous (fun t : ℝ => (0 : Vec4) + t • basisVec4 1) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hpre := (hrc.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (hB₀_open.mem_nhds (by simpa using h0_B₀))
      have hev : (fun t : ℝ => Ψ_raw ((0 : Vec4) + t • basisVec4 1)) =ᶠ[nhds 0]
          fun t : ℝ => x₀ + t • v₁ := by
        filter_upwards [hpre] with t ht
        rw [hΨ_raw_eq_add]
        have hp_t : p_plane ((0 : Vec4) + t • basisVec4 1) = x₀ + t • v₁ := by
          dsimp [p_plane]; simp
        have hc0 : ((0 : Vec4) + t • basisVec4 1) 0 = 0 := by simp [basisVec4]
        have hc3 : ((0 : Vec4) + t • basisVec4 1) 3 = 0 := by simp [basisVec4]
        rw [hc0, hc3, zero_smul, add_zero, hflow.flow_zero _ (hp_maps_B₀ ht), hp_t]
      have hr : HasDerivAt (fun t : ℝ => x₀ + t • v₁) v₁ 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v₁).const_add x₀
      exact congr_fun ((hl.congr_of_eventuallyEq hev.symm).unique hr) μ
    · dsimp; rw [jacobianMat4_eq_fderiv_apply hd0 μ 2]
      have hl : HasDerivAt (fun t : ℝ => Ψ_raw ((0 : Vec4) + t • basisVec4 2))
          (fderiv ℝ Ψ_raw 0 (basisVec4 2)) 0 := by
        have hat : HasFDerivAt Ψ_raw (fderiv ℝ Ψ_raw 0) ((0 : Vec4) + (0 : ℝ) • basisVec4 2) := by
          simp only [zero_smul, add_zero]; exact hd0.hasFDerivAt
        exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 0 2 0)
      have hrc : Continuous (fun t : ℝ => (0 : Vec4) + t • basisVec4 2) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hpre := (hrc.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (hB₀_open.mem_nhds (by simpa using h0_B₀))
      have hev : (fun t : ℝ => Ψ_raw ((0 : Vec4) + t • basisVec4 2)) =ᶠ[nhds 0]
          fun t : ℝ => x₀ + t • v₂ := by
        filter_upwards [hpre] with t ht
        rw [hΨ_raw_eq_add]
        have hp_t : p_plane ((0 : Vec4) + t • basisVec4 2) = x₀ + t • v₂ := by
          dsimp [p_plane]; simp
        have hc0 : ((0 : Vec4) + t • basisVec4 2) 0 = 0 := by simp [basisVec4]
        have hc3 : ((0 : Vec4) + t • basisVec4 2) 3 = 0 := by simp [basisVec4]
        rw [hc0, hc3, zero_smul, add_zero, hflow.flow_zero _ (hp_maps_B₀ ht), hp_t]
      have hr : HasDerivAt (fun t : ℝ => x₀ + t • v₂) v₂ 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v₂).const_add x₀
      exact congr_fun ((hl.congr_of_eventuallyEq hev.symm).unique hr) μ
    · have h3 := congr_fun (hpush_raw3 0 h0_B₀) μ
      rw [← hΨ_raw_0]; simpa [e₃, Matrix.mulVec, dotProduct, Matrix.of_apply] using h3
  -- 3. Shrink to `B₁ = openBox4 δ₁ ⊆ B₀` where `det(DΨ_raw y) ≠ 0`, `0 < W_{h₀}(y)`, `0 < h₀_{33}(y)`:
  let h₀ : Sym2Field4 := pullbackSym2_4 Ψ_raw g
  have hWh₀_0 : orbitAreaInvariant4 e₀ e₃ h₀ 0 = orbitAreaInvariant4 stationaryVec4 A.Z g x₀ := by
    unfold orbitAreaInvariant4 killingNorm4 quadForm4 h₀
    rw [bilinForm4_pullback_mulVec_eq, bilinForm4_pullback_mulVec_eq,
        bilinForm4_pullback_mulVec_eq, hpush_raw0 0 h0_B₀, hpush_raw3 0 h0_B₀, hΨ_raw_0]
  have hh₀33_0 : h₀ 0 3 3 = killingNorm4 A.Z g x₀ := by
    have hq := bilinForm4_pullback_mulVec_eq Ψ_raw g 0 (e₃ 0) (e₃ 0)
    rw [hpush_raw3 0 h0_B₀, hΨ_raw_0] at hq
    have hlhs : bilinForm4 (h₀ 0) (e₃ 0) (e₃ 0) = h₀ 0 3 3 := by
      unfold bilinForm4 e₃; simp [basisVec4_apply]
    rw [← hlhs]; exact hq
  have hJ_raw_cd : ∀ m d : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => jacobianMat4 Ψ_raw y m d) B₀ :=
    fun m d => contDiffOn_pderiv4_top d hB₀_open ((coordCLM4 m).contDiff.comp_contDiffOn hΨ_raw_cd)
  have hdet_raw_cont : ContinuousOn (fun y => (jacobianMat4 Ψ_raw y).det) B₀ := by
    intro y hy
    exact (contDiffAt_matrix_det4 (n := 1) fun m d =>
      ((hJ_raw_cd m d).contDiffAt (hB₀_open.mem_nhds hy)).of_le
        (by simp)).continuousAt.continuousWithinAt
  have hh₀_cd_B₀ : ∀ m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => h₀ y m n) B₀ := by
    intro m n
    have hfn : (fun y => h₀ y m n) = fun y =>
        ∑ p : Fin 4, ∑ q : Fin 4,
          jacobianMat4 Ψ_raw y p m * g (Ψ_raw y) p q * jacobianMat4 Ψ_raw y q n := by
      ext y; exact pullbackSym2_4_apply Ψ_raw g y m n
    rw [hfn]
    exact ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
      ((hJ_raw_cd p m).mul ((hvac.smooth p q).comp hΨ_raw_cd hΨ_raw_maps_B₀)).mul (hJ_raw_cd q n)
  have hWh₀_cont : ContinuousOn (orbitAreaInvariant4 e₀ e₃ h₀) B₀ := by
    have hfn : orbitAreaInvariant4 e₀ e₃ h₀ = fun y =>
        (h₀ y 0 3) ^ 2 - h₀ y 0 0 * h₀ y 3 3 := by
      ext y; unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4 e₀ e₃
      simp [basisVec4_apply]
    rw [hfn]
    exact (((hh₀_cd_B₀ 0 3).pow 2).sub ((hh₀_cd_B₀ 0 0).mul (hh₀_cd_B₀ 3 3))).continuousOn
  let U_good1 : Set Vec4 :=
    {y ∈ B₀ | (jacobianMat4 Ψ_raw y).det ≠ 0} ∩
    ({y ∈ B₀ | 0 < orbitAreaInvariant4 e₀ e₃ h₀ y} ∩ {y ∈ B₀ | 0 < h₀ y 3 3})
  have hU_good1_open : IsOpen U_good1 :=
    (hdet_raw_cont.isOpen_inter_preimage hB₀_open isOpen_compl_singleton).inter
      ((hWh₀_cont.isOpen_inter_preimage hB₀_open isOpen_Ioi).inter
        ((hh₀_cd_B₀ 3 3).continuousOn.isOpen_inter_preimage hB₀_open isOpen_Ioi))
  have h0_good1 : (0 : Vec4) ∈ U_good1 :=
    ⟨⟨h0_B₀, by rwa [hJ_raw0]⟩, ⟨h0_B₀, by rwa [hWh₀_0]⟩, ⟨h0_B₀, by rwa [hh₀33_0]⟩⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU_good1_open 0 h0_good1
  let δ₁ : ℝ := min δ₀ (r₁ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (half_pos hr₁_pos)
  let B₁ := openBox4 δ₁
  have hB₁_open : IsOpen B₁ := isOpen_openBox4_chart δ₁
  have h0_B₁ : (0 : Vec4) ∈ B₁ := zero_mem_openBox4_chart hδ₁_pos
  have hB₁_sub_good1 : B₁ ⊆ U_good1 := by
    intro y hy; apply hr₁_sub; rw [Metric.mem_ball, dist_pi_lt_iff hr₁_pos]; intro μ
    simpa using lt_of_lt_of_le (hy μ) ((min_le_right _ _).trans (le_of_lt (half_lt_self hr₁_pos)))
  have hB₁_sub_B₀ : B₁ ⊆ B₀ := fun y hy => (hB₁_sub_good1 hy).1.1
  have hΨ_maps_B₁ : MapsTo Ψ_raw B₁ U := hΨ_raw_maps_B₀.mono_left hB₁_sub_B₀
  have hJ_raw_unit : ∀ y ∈ B₁, IsUnit (jacobianMat4 Ψ_raw y).det :=
    fun y hy => isUnit_iff_ne_zero.mpr (hB₁_sub_good1 hy).1.2
  have hWh₀_pos_B₁ : ∀ y ∈ B₁, 0 < orbitAreaInvariant4 e₀ e₃ h₀ y :=
    fun y hy => (hB₁_sub_good1 hy).2.1.2
  have hh₀33_pos_B₁ : ∀ y ∈ B₁, 0 < h₀ y 3 3 :=
    fun y hy => (hB₁_sub_good1 hy).2.2.2
  have hh₀_lor : IsSmoothLorentzianMetric4 h₀ B₁ :=
    isSmoothLorentzianMetric4_pullback_on hB₁_open hvac.toIsSmoothLorentzianMetric4
      (hΨ_raw_cd.mono hB₁_sub_B₀) hΨ_maps_B₁ hJ_raw_unit
  have he₀_kill_B₁ : IsKillingField4 e₀ h₀ B₁ :=
    isKillingField4_pullback_on hB₁_open hvac.toIsSmoothLorentzianMetric4 hT_kill
      (hΨ_raw_cd.mono hB₁_sub_B₀) hΨ_maps_B₁ hJ_raw_unit (fun _ => contDiffOn_const)
      (fun y hy => hpush_raw0 y (hB₁_sub_B₀ hy))
  have he₃_kill_B₁ : IsKillingField4 e₃ h₀ B₁ :=
    isKillingField4_pullback_on hB₁_open hvac.toIsSmoothLorentzianMetric4 hflow.killing
      (hΨ_raw_cd.mono hB₁_sub_B₀) hΨ_maps_B₁ hJ_raw_unit (fun _ => contDiffOn_const)
      (fun y hy => hpush_raw3 y (hB₁_sub_B₀ hy))
  have hh₀_indep : ∀ z₁ ∈ B₁, ∀ z₂ ∈ B₁, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → h₀ z₁ = h₀ z₂ := by
    intro z₁ hz₁ z₂ hz₂ h1 h2; ext m n
    have h1_le : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
    refine indep12_of_pderiv4_03_zero_on_openBox4 ((hh₀_lor.smooth m n).of_le h1_le)
      (fun z hz => ?_) (fun z hz => ?_) hz₁ hz₂ h1 h2
    · have hk := he₀_kill_B₁.killing z hz m n
      unfold lieDerivMetric4 e₀ at hk
      simp only [pderiv4_const, mul_zero, Finset.sum_const_zero, add_zero, basisVec4_apply,
        Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul] at hk
      linarith
    · have hk := he₃_kill_B₁.killing z hz m n
      unfold lieDerivMetric4 e₃ at hk
      simp only [pderiv4_const, mul_zero, Finset.sum_const_zero, add_zero, basisVec4_apply,
        Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul] at hk
      linarith
  have hP0_B₁ : ∀ y ∈ B₁, papapetrouFourForm4 e₀ e₃ e₀ h₀ y = 0 := by
    intro y hy
    have hΨy : Ψ_raw y ∈ U := hΨ_maps_B₁ hy
    obtain ⟨hp_dst, _⟩ := papapetrouFourForm4_eq_twist_contractions
      (T := stationaryVec4) (Z := A.Z) (hvac.lorentzian _ hΨy)
    rw [(hcirc _ hΨy).1] at hp_dst
    have hsdet_ne : Real.sqrt (-(g (Ψ_raw y)).det) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr (hvac.lorentzian _ hΨy).det_neg))
    have hZωT : (∑ σ : Fin 4, A.Z (Ψ_raw y) σ * twistOneForm4 g stationaryVec4 (Ψ_raw y) σ) = 0 :=
      (mul_eq_zero.mp hp_dst.symm).resolve_left hsdet_ne
    have hpb := pullback_twistOneForm4_on_open (X_src := e₀) hB₁_open
      hvac.toIsSmoothLorentzianMetric4 hT_kill
      (hΨ_raw_cd.mono hB₁_sub_B₀) hΨ_maps_B₁ hJ_raw_unit (fun _ => contDiffOn_const)
      (fun w hw => hpush_raw0 w (hB₁_sub_B₀ hw)) hy 3
    dsimp only [] at hpb
    have hJ3 : ∀ σ : Fin 4, jacobianMat4 Ψ_raw y σ 3 = A.Z (Ψ_raw y) σ := fun σ => by
      have := congr_fun (hpush_raw3 y (hB₁_sub_B₀ hy)) σ
      simpa [e₃, Matrix.mulVec, dotProduct] using this
    simp_rw [hJ3] at hpb; rw [hZωT] at hpb
    have hsgn_ne : (jacobianMat4 Ψ_raw y).det / |(jacobianMat4 Ψ_raw y).det| ≠ 0 :=
      div_ne_zero (hJ_raw_unit y hy).ne_zero (abs_ne_zero.mpr (hJ_raw_unit y hy).ne_zero)
    have htw3 : twistOneForm4 h₀ e₀ y 3 = 0 := (mul_eq_zero.mp hpb.symm).resolve_left hsgn_ne
    rw [(papapetrouFourForm4_eq_twist_contractions (T := e₀) (Z := e₃)
      (hh₀_lor.lorentzian y hy)).1]
    have hsum : (∑ σ : Fin 4, e₃ y σ * twistOneForm4 h₀ e₀ y σ) = twistOneForm4 h₀ e₀ y 3 := by
      simp [e₃, basisVec4_apply]
    rw [hsum, htw3, mul_zero]
  have hP3_B₁ : ∀ y ∈ B₁, papapetrouFourForm4 e₀ e₃ e₃ h₀ y = 0 := by
    intro y hy
    have hΨy : Ψ_raw y ∈ U := hΨ_maps_B₁ hy
    obtain ⟨_, hp_dst⟩ := papapetrouFourForm4_eq_twist_contractions
      (T := stationaryVec4) (Z := A.Z) (hvac.lorentzian _ hΨy)
    rw [(hcirc _ hΨy).2] at hp_dst
    have hsdet_ne : -Real.sqrt (-(g (Ψ_raw y)).det) ≠ 0 :=
      neg_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr (hvac.lorentzian _ hΨy).det_neg)))
    have hTωZ :
        (∑ σ : Fin 4, stationaryVec4 (Ψ_raw y) σ * twistOneForm4 g A.Z (Ψ_raw y) σ) = 0 :=
      (mul_eq_zero.mp hp_dst.symm).resolve_left hsdet_ne
    have hpb := pullback_twistOneForm4_on_open (X_src := e₃) hB₁_open
      hvac.toIsSmoothLorentzianMetric4 hflow.killing
      (hΨ_raw_cd.mono hB₁_sub_B₀) hΨ_maps_B₁ hJ_raw_unit (fun _ => contDiffOn_const)
      (fun w hw => hpush_raw3 w (hB₁_sub_B₀ hw)) hy 0
    dsimp only [] at hpb
    have hJ0 : ∀ σ : Fin 4, jacobianMat4 Ψ_raw y σ 0 = stationaryVec4 (Ψ_raw y) σ := fun σ => by
      have := congr_fun (hpush_raw0 y (hB₁_sub_B₀ hy)) σ
      simpa [e₀, Matrix.mulVec, dotProduct] using this
    simp_rw [hJ0] at hpb; rw [hTωZ] at hpb
    have hsgn_ne : (jacobianMat4 Ψ_raw y).det / |(jacobianMat4 Ψ_raw y).det| ≠ 0 :=
      div_ne_zero (hJ_raw_unit y hy).ne_zero (abs_ne_zero.mpr (hJ_raw_unit y hy).ne_zero)
    have htw0 : twistOneForm4 h₀ e₃ y 0 = 0 := (mul_eq_zero.mp hpb.symm).resolve_left hsgn_ne
    rw [(papapetrouFourForm4_eq_twist_contractions (T := e₀) (Z := e₃)
      (hh₀_lor.lorentzian y hy)).2]
    have hsum : (∑ σ : Fin 4, e₀ y σ * twistOneForm4 h₀ e₃ y σ) = twistOneForm4 h₀ e₃ y 0 := by
      simp [e₀, basisVec4_apply]
    rw [hsum, htw0, mul_zero]
  -- 4. Block-diagonalize `h₀` via `S_shift(z) = ![z 0 - τ z, z 1, z 2, z 3 - χ z]`:
  obtain ⟨τ, χ, hτ_cd, hχ_cd, hτ_0, hχ_0, hτχ_ind, hτχ_orth⟩ :=
    papapetrou_circularity_closes_shift_forms4 hδ₁_pos hh₀_lor hh₀_indep hWh₀_pos_B₁
      hP0_B₁ hP3_B₁
  let S_shift : Vec4 → Vec4 := fun z => ![z 0 - τ z, z 1, z 2, z 3 - χ z]
  have hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_shift B₁ := by
    rw [contDiffOn_pi]; intro μ; fin_cases μ
    · exact (coordCLM4 0).contDiff.contDiffOn.sub hτ_cd
    · exact (coordCLM4 1).contDiff.contDiffOn
    · exact (coordCLM4 2).contDiff.contDiffOn
    · exact (coordCLM4 3).contDiff.contDiffOn.sub hχ_cd
  have hS_0 : S_shift 0 = 0 := by ext μ; fin_cases μ <;> simp [S_shift, hτ_0, hχ_0]
  let U_pre2 : Set Vec4 := B₁ ∩ S_shift ⁻¹' B₁
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ :=
    Metric.isOpen_iff.mp (hS_cd.continuousOn.isOpen_inter_preimage hB₁_open hB₁_open) 0
      ⟨h0_B₁, by simpa [hS_0] using h0_B₁⟩
  let δ₂ : ℝ := min δ₁ (r₂ / 2)
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₁_pos (half_pos hr₂_pos)
  let B₂ := openBox4 δ₂
  have hB₂_open : IsOpen B₂ := isOpen_openBox4_chart δ₂
  have h0_B₂ : (0 : Vec4) ∈ B₂ := zero_mem_openBox4_chart hδ₂_pos
  have hB₂_sub_pre2 : B₂ ⊆ U_pre2 := by
    intro z hz; apply hr₂_sub; rw [Metric.mem_ball, dist_pi_lt_iff hr₂_pos]; intro μ
    simpa using lt_of_lt_of_le (hz μ) ((min_le_right _ _).trans (le_of_lt (half_lt_self hr₂_pos)))
  have hB₂_sub_B₁ : B₂ ⊆ B₁ := fun z hz => (hB₂_sub_pre2 hz).1
  have hS_maps_B₂ : MapsTo S_shift B₂ B₁ := fun z hz => (hB₂_sub_pre2 hz).2
  have hτ_d : ∀ y ∈ B₁, DifferentiableAt ℝ τ y := fun y hy =>
    ((hτ_cd.contDiffAt (hB₁_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
  have hχ_d : ∀ y ∈ B₁, DifferentiableAt ℝ χ y := fun y hy =>
    ((hχ_cd.contDiffAt (hB₁_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
  have hp03_τ : ∀ y ∈ B₁, pderiv4 0 τ y = 0 ∧ pderiv4 3 τ y = 0 :=
    fun y hy => pderiv4_03_zero_of_indep12
      (fun w₁ hw₁ w₂ hw₂ e1 e2 => (hτχ_ind w₁ hw₁ w₂ hw₂ e1 e2).1) hy (hτ_d y hy)
  have hp03_χ : ∀ y ∈ B₁, pderiv4 0 χ y = 0 ∧ pderiv4 3 χ y = 0 :=
    fun y hy => pderiv4_03_zero_of_indep12
      (fun w₁ hw₁ w₂ hw₂ e1 e2 => (hτχ_ind w₁ hw₁ w₂ hw₂ e1 e2).2) hy (hχ_d y hy)
  have hJ_S : ∀ y ∈ B₁,
      jacobianMat4 S_shift y =
        Matrix.of fun m c : Fin 4 =>
          match m, c with
          | 0, 0 => 1
          | 0, 1 => -pderiv4 1 τ y
          | 0, 2 => -pderiv4 2 τ y
          | 1, 1 => 1
          | 2, 2 => 1
          | 3, 1 => -pderiv4 1 χ y
          | 3, 2 => -pderiv4 2 χ y
          | 3, 3 => 1
          | _, _ => 0 := by
    intro y hy; ext m c; unfold jacobianMat4; simp only [Matrix.of_apply]
    fin_cases m
    · change pderiv4 c (fun w : Vec4 => w 0 - τ w) y = _
      rw [pderiv4_sub (differentiableAt_coord4 0 y) (hτ_d y hy) c, pderiv4_coord]
      fin_cases c <;> simp [(hp03_τ y hy).1, (hp03_τ y hy).2]
    · change pderiv4 c (fun w : Vec4 => w 1) y = _; rw [pderiv4_coord]; fin_cases c <;> simp
    · change pderiv4 c (fun w : Vec4 => w 2) y = _; rw [pderiv4_coord]; fin_cases c <;> simp
    · change pderiv4 c (fun w : Vec4 => w 3 - χ w) y = _
      rw [pderiv4_sub (differentiableAt_coord4 3 y) (hχ_d y hy) c, pderiv4_coord]
      fin_cases c <;> simp [(hp03_χ y hy).1, (hp03_χ y hy).2]
  have hJ_S_det1 : ∀ y ∈ B₁, (jacobianMat4 S_shift y).det = 1 := by
    intro y hy; rw [hJ_S y hy, det_fin4_expand]; simp only [Matrix.of_apply]; ring
  let Ψ_circ : Vec4 → Vec4 := Ψ_raw ∘ S_shift
  have hΨ_circ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_circ B₂ :=
    (hΨ_raw_cd.mono hB₁_sub_B₀).comp (hS_cd.mono hB₂_sub_B₁) hS_maps_B₂
  have hΨ_circ_maps : MapsTo Ψ_circ B₂ U := hΨ_maps_B₁.comp hS_maps_B₂
  have hΨ_circ_0 : Ψ_circ 0 = x₀ := by dsimp [Ψ_circ]; rw [hS_0, hΨ_raw_0]
  have hJ_circ_mul : ∀ z ∈ B₂,
      jacobianMat4 Ψ_circ z = jacobianMat4 Ψ_raw (S_shift z) * jacobianMat4 S_shift z := by
    intro z hz
    have hSz_B₀ : S_shift z ∈ B₀ := hB₁_sub_B₀ (hS_maps_B₂ hz)
    have hS_d : DifferentiableAt ℝ S_shift z :=
      (((hS_cd.mono hB₂_sub_B₁).contDiffAt (hB₂_open.mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero
    ext m c
    have hΨm_d : DifferentiableAt ℝ (fun y => Ψ_raw y m) (S_shift z) :=
      ((((coordCLM4 m).contDiff.comp_contDiffOn hΨ_raw_cd).contDiffAt
        (hB₀_open.mem_nhds hSz_B₀)).of_le (by simp)).differentiableAt one_ne_zero
    unfold jacobianMat4; simp only [Matrix.of_apply, Matrix.mul_apply]
    change pderiv4 c (fun w => Ψ_raw (S_shift w) m) z = _
    rw [pderiv4_comp_vec4 hΨm_d hS_d c]; rfl
  have hJ_circ_unit : ∀ z ∈ B₂, IsUnit (jacobianMat4 Ψ_circ z).det := by
    intro z hz
    rw [hJ_circ_mul z hz, Matrix.det_mul, hJ_S_det1 z (hB₂_sub_B₁ hz), mul_one]
    exact hJ_raw_unit (S_shift z) (hS_maps_B₂ hz)
  have hpush_circ0 : ∀ z ∈ B₂,
      (jacobianMat4 Ψ_circ z).mulVec (e₀ z) = stationaryVec4 (Ψ_circ z) := by
    intro z hz; rw [hJ_circ_mul z hz, ← Matrix.mulVec_mulVec]
    have hS0 : (jacobianMat4 S_shift z).mulVec (e₀ z) = e₀ (S_shift z) := by
      rw [hJ_S z (hB₂_sub_B₁ hz)]; ext m; fin_cases m <;> simp [e₀, Matrix.mulVec, dotProduct]
    rw [hS0]; exact hpush_raw0 (S_shift z) (hB₁_sub_B₀ (hS_maps_B₂ hz))
  have hpush_circ3 : ∀ z ∈ B₂,
      (jacobianMat4 Ψ_circ z).mulVec (e₃ z) = A.Z (Ψ_circ z) := by
    intro z hz; rw [hJ_circ_mul z hz, ← Matrix.mulVec_mulVec]
    have hS3 : (jacobianMat4 S_shift z).mulVec (e₃ z) = e₃ (S_shift z) := by
      rw [hJ_S z (hB₂_sub_B₁ hz)]; ext m; fin_cases m <;> simp [e₃, Matrix.mulVec, dotProduct]
    rw [hS3]; exact hpush_raw3 (S_shift z) (hB₁_sub_B₀ (hS_maps_B₂ hz))
  let h_circ : Sym2Field4 := pullbackSym2_4 Ψ_circ g
  have hh_circ_lor : IsSmoothLorentzianMetric4 h_circ B₂ :=
    isSmoothLorentzianMetric4_pullback_on hB₂_open hvac.toIsSmoothLorentzianMetric4
      hΨ_circ_cd hΨ_circ_maps hJ_circ_unit
  have hh_circ_eq_pbS : ∀ z ∈ B₂, h_circ z = pullbackSym2_4 S_shift h₀ z := by
    intro z hz
    change (jacobianMat4 Ψ_circ z).transpose * g (Ψ_circ z) * jacobianMat4 Ψ_circ z =
      (jacobianMat4 S_shift z).transpose *
        ((jacobianMat4 Ψ_raw (S_shift z)).transpose * g (Ψ_raw (S_shift z)) *
          jacobianMat4 Ψ_raw (S_shift z)) * jacobianMat4 S_shift z
    rw [hJ_circ_mul z hz, Matrix.transpose_mul]
    dsimp only [Ψ_circ, Function.comp_apply]; simp only [Matrix.mul_assoc]
  have hh_circ_indep : ∀ z₁ ∈ B₂, ∀ z₂ ∈ B₂, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → h_circ z₁ = h_circ z₂ := by
    intro z₁ hz₁ z₂ hz₂ h1 h2
    rw [hh_circ_eq_pbS z₁ hz₁, hh_circ_eq_pbS z₂ hz₂]
    have hJS_eq : jacobianMat4 S_shift z₁ = jacobianMat4 S_shift z₂ := by
      rw [hJ_S z₁ (hB₂_sub_B₁ hz₁), hJ_S z₂ (hB₂_sub_B₁ hz₂)]
      have hp1τ := pderiv4_indep12_of_indep12
        (fun w₁ hw₁ w₂ hw₂ e1 e2 => (hτχ_ind w₁ hw₁ w₂ hw₂ e1 e2).1) hτ_d 1
        (hB₂_sub_B₁ hz₁) (hB₂_sub_B₁ hz₂) h1 h2
      have hp2τ := pderiv4_indep12_of_indep12
        (fun w₁ hw₁ w₂ hw₂ e1 e2 => (hτχ_ind w₁ hw₁ w₂ hw₂ e1 e2).1) hτ_d 2
        (hB₂_sub_B₁ hz₁) (hB₂_sub_B₁ hz₂) h1 h2
      have hp1χ := pderiv4_indep12_of_indep12
        (fun w₁ hw₁ w₂ hw₂ e1 e2 => (hτχ_ind w₁ hw₁ w₂ hw₂ e1 e2).2) hχ_d 1
        (hB₂_sub_B₁ hz₁) (hB₂_sub_B₁ hz₂) h1 h2
      have hp2χ := pderiv4_indep12_of_indep12
        (fun w₁ hw₁ w₂ hw₂ e1 e2 => (hτχ_ind w₁ hw₁ w₂ hw₂ e1 e2).2) hχ_d 2
        (hB₂_sub_B₁ hz₁) (hB₂_sub_B₁ hz₂) h1 h2
      rw [hp1τ, hp2τ, hp1χ, hp2χ]
    have hh₀S_eq : h₀ (S_shift z₁) = h₀ (S_shift z₂) :=
      hh₀_indep _ (hS_maps_B₂ hz₁) _ (hS_maps_B₂ hz₂)
        (by simp [S_shift, h1]) (by simp [S_shift, h2])
    change (jacobianMat4 S_shift z₁).transpose * h₀ (S_shift z₁) * jacobianMat4 S_shift z₁ =
      (jacobianMat4 S_shift z₂).transpose * h₀ (S_shift z₂) * jacobianMat4 S_shift z₂
    rw [hJS_eq, hh₀S_eq]
  have hh_circ_blk : ∀ z ∈ B₂,
      h_circ z 0 1 = 0 ∧ h_circ z 0 2 = 0 ∧ h_circ z 3 1 = 0 ∧ h_circ z 3 2 = 0 := by
    intro z hz
    have hz₁ : z ∈ B₁ := hB₂_sub_B₁ hz
    have hSz₁ : S_shift z ∈ B₁ := hS_maps_B₂ hz
    have hpτ_S : ∀ A : Fin 4, pderiv4 A τ (S_shift z) = pderiv4 A τ z := fun A =>
      pderiv4_indep12_of_indep12
        (fun w₁ hw₁ w₂ hw₂ e1 e2 => (hτχ_ind w₁ hw₁ w₂ hw₂ e1 e2).1) hτ_d A
        hSz₁ hz₁ (by simp [S_shift]) (by simp [S_shift])
    have hpχ_S : ∀ A : Fin 4, pderiv4 A χ (S_shift z) = pderiv4 A χ z := fun A =>
      pderiv4_indep12_of_indep12
        (fun w₁ hw₁ w₂ hw₂ e1 e2 => (hτχ_ind w₁ hw₁ w₂ hw₂ e1 e2).2) hχ_d A
        hSz₁ hz₁ (by simp [S_shift]) (by simp [S_shift])
    obtain ⟨he01, he31⟩ := hτχ_orth (S_shift z) hSz₁ 1 (Or.inl rfl)
    obtain ⟨he02, he32⟩ := hτχ_orth (S_shift z) hSz₁ 2 (Or.inr rfl)
    rw [hpτ_S 1, hpχ_S 1] at he01 he31
    rw [hpτ_S 2, hpχ_S 2] at he02 he32
    rw [hh_circ_eq_pbS z hz]
    have hexp : ∀ a b : Fin 4,
        pullbackSym2_4 S_shift h₀ z a b =
          ((jacobianMat4 S_shift z).transpose * h₀ (S_shift z) * jacobianMat4 S_shift z) a b :=
      fun _ _ => rfl
    have hs30 : h₀ (S_shift z) 3 0 = h₀ (S_shift z) 0 3 := by
      have := congr_fun (congr_fun (hh₀_lor.lorentzian _ hSz₁).symm 0) 3
      simpa [Matrix.transpose_apply] using this
    rw [hexp 0 1, hexp 0 2, hexp 3 1, hexp 3 2, hJ_S z hz₁]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply, hs30]
    exact ⟨by linarith [he01], by linarith [he02], by linarith [he31], by linarith [he32]⟩
  have hh_circ_03_eq : ∀ z ∈ B₂,
      h_circ z 0 0 = h₀ (S_shift z) 0 0 ∧
      h_circ z 0 3 = h₀ (S_shift z) 0 3 ∧
      h_circ z 3 3 = h₀ (S_shift z) 3 3 := by
    intro z hz
    rw [hh_circ_eq_pbS z hz]
    have hexp : ∀ a b : Fin 4,
        pullbackSym2_4 S_shift h₀ z a b =
          ((jacobianMat4 S_shift z).transpose * h₀ (S_shift z) * jacobianMat4 S_shift z) a b :=
      fun _ _ => rfl
    rw [hexp 0 0, hexp 0 3, hexp 3 3, hJ_S z (hB₂_sub_B₁ hz)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply]
    exact ⟨by ring, by ring, by ring⟩
  have hW_circ_pos : ∀ z ∈ B₂, 0 < orbitAreaInvariant4 e₀ e₃ h_circ z := by
    intro z hz
    obtain ⟨e00, e03, e33⟩ := hh_circ_03_eq z hz
    have heq : orbitAreaInvariant4 e₀ e₃ h_circ z =
        orbitAreaInvariant4 e₀ e₃ h₀ (S_shift z) := by
      unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4 e₀ e₃
      simp [basisVec4_apply, e00, e03, e33]
    rw [heq]; exact hWh₀_pos_B₁ (S_shift z) (hS_maps_B₂ hz)
  have hh_circ33_pos : ∀ z ∈ B₂, 0 < h_circ z 3 3 := by
    intro z hz; rw [(hh_circ_03_eq z hz).2.2]; exact hh₀33_pos_B₁ (S_shift z) (hS_maps_B₂ hz)
  -- 5. `2 × 2` Gram–Schmidt normalization `L_map` at `0`:
  have hW_circ0 : 0 < (h_circ 0 0 3) ^ 2 - h_circ 0 0 0 * h_circ 0 3 3 := by
    have := hW_circ_pos 0 h0_B₂
    unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4 e₀ e₃ at this
    simpa [basisVec4_apply] using this
  obtain ⟨_, hq_det0_pos, hM₁₁_pos⟩ :=
    blockDiag_q_pos_of_lorentzian4 (hh_circ_lor.lorentzian 0 h0_B₂) (hh_circ_blk 0 h0_B₂)
      hW_circ0 (hh_circ33_pos 0 h0_B₂)
  let M₁₁ : ℝ := h_circ 0 1 1
  let M₁₂ : ℝ := h_circ 0 1 2
  let M₂₂ : ℝ := h_circ 0 2 2
  let q_det0 : ℝ := M₁₁ * M₂₂ - M₁₂ ^ 2
  let c₁ : ℝ := (Real.sqrt M₁₁)⁻¹
  let c₂ : ℝ := (Real.sqrt (M₁₁ * q_det0))⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (Real.sqrt_pos.mpr hM₁₁_pos)
  have hc₂_pos : 0 < c₂ := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hM₁₁_pos hq_det0_pos))
  let L_mat : Matrix (Fin 4) (Fin 4) ℝ := gsBlockMat4 c₁ c₂ M₁₁ M₁₂
  have hL_det_pos : 0 < L_mat.det := by
    dsimp only [L_mat]; rw [gsBlockMat4_det]
    exact mul_pos hc₁_pos (mul_pos hM₁₁_pos hc₂_pos)
  have hL_unit : IsUnit L_mat.det := isUnit_iff_ne_zero.mpr (ne_of_gt hL_det_pos)
  let L_map : Vec4 → Vec4 := fun z => L_mat.mulVec z
  have hL_cd : ContDiff ℝ (⊤ : ℕ∞) L_map :=
    (L_mat.mulVecLin.toContinuousLinearMap).contDiff
  have hL_0 : L_map 0 = 0 := Matrix.mulVec_zero L_mat
  have hJ_L : ∀ z : Vec4, jacobianMat4 L_map z = L_mat := by
    intro z; ext m c; unfold jacobianMat4; simp only [Matrix.of_apply]
    change pderiv4 c (fun w => (L_mat.mulVec w) m) z = L_mat m c
    have hfn : (fun w : Vec4 => (L_mat.mulVec w) m) =
        fun w : Vec4 => ∑ k : Fin 4, L_mat m k * w k := by
      ext w; simp [Matrix.mulVec, dotProduct]
    rw [hfn, pderiv4_sum Finset.univ
      (fun k _ => (differentiableAt_const _).fun_mul (differentiableAt_coord4 k z)) c]
    have hterm : ∀ k : Fin 4, pderiv4 c (fun w : Vec4 => L_mat m k * w k) z =
        L_mat m k * (if k = c then 1 else 0) := fun k => by
      rw [pderiv4_const_mul (differentiableAt_coord4 k z) (L_mat m k) c, pderiv4_coord]
    simp_rw [hterm]; simp
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ :=
    Metric.isOpen_iff.mp (hB₂_open.preimage hL_cd.continuous) 0 (by simpa [hL_0] using h0_B₂)
  let δ : ℝ := r₃ / 2
  have hδ_pos : 0 < δ := half_pos hr₃_pos
  let B := openBox4 δ
  have hB_open : IsOpen B := isOpen_openBox4_chart δ
  have h0_B : (0 : Vec4) ∈ B := zero_mem_openBox4_chart hδ_pos
  have hL_maps : MapsTo L_map B B₂ := by
    intro z hz; apply hr₃_sub; rw [Metric.mem_ball, dist_pi_lt_iff hr₃_pos]; intro μ
    simpa [δ] using lt_trans (hz μ) (half_lt_self hr₃_pos)
  let Ψ : Vec4 → Vec4 := Ψ_circ ∘ L_map
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ B := hΨ_circ_cd.comp hL_cd.contDiffOn hL_maps
  have hΨ_maps : MapsTo Ψ B U := hΨ_circ_maps.comp hL_maps
  have hΨ_0 : Ψ 0 = x₀ := by dsimp [Ψ]; rw [hL_0, hΨ_circ_0]
  have hJ_Ψ : ∀ z ∈ B, jacobianMat4 Ψ z = jacobianMat4 Ψ_circ (L_map z) * L_mat := by
    intro z hz
    have hL_d : DifferentiableAt ℝ L_map z :=
      (hL_cd.contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
    have hΨc_d : DifferentiableAt ℝ Ψ_circ (L_map z) :=
      ((hΨ_circ_cd.contDiffAt (hB₂_open.mem_nhds (hL_maps hz))).of_le
        (by simp)).differentiableAt one_ne_zero
    rw [jacobianMat4_comp hΨc_d hL_d, hJ_L z]
  have hJ_Ψ_unit : ∀ z ∈ B, IsUnit (jacobianMat4 Ψ z).det := by
    intro z hz; rw [hJ_Ψ z hz, Matrix.det_mul]
    exact (hJ_circ_unit (L_map z) (hL_maps hz)).mul hL_unit
  -- Constant sign `ε_jac` of `(jacobianMat4 Ψ z).det` on convex `B = openBox4 δ`:
  let ε_jac : ℝ := (jacobianMat4 Ψ 0).det / |(jacobianMat4 Ψ 0).det|
  have hJ0_ne : (jacobianMat4 Ψ 0).det ≠ 0 := (hJ_Ψ_unit 0 h0_B).ne_zero
  have hε_cases : ε_jac = 1 ∨ ε_jac = -1 := by
    rcases lt_or_gt_of_ne hJ0_ne with hneg | hpos
    · right; dsimp [ε_jac]; rw [abs_of_neg hneg]; field_simp [ne_of_lt hneg]
    · left; dsimp [ε_jac]; rw [abs_of_pos hpos]; exact div_self (ne_of_gt hpos)
  have hJ_Ψ_cd : ∀ m c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => jacobianMat4 Ψ z m c) B :=
    fun m c => contDiffOn_pderiv4_top c hB_open ((coordCLM4 m).contDiff.comp_contDiffOn hΨ_cd)
  have hdet_Ψ_cont : ContinuousOn (fun z => (jacobianMat4 Ψ z).det) B := by
    intro z hz
    exact (contDiffAt_matrix_det4 (n := 1) fun m c =>
      ((hJ_Ψ_cd m c).contDiffAt (hB_open.mem_nhds hz)).of_le
        (by simp)).continuousAt.continuousWithinAt
  have hjac_sign : ∀ z ∈ B, (jacobianMat4 Ψ z).det / |(jacobianMat4 Ψ z).det| = ε_jac := by
    intro z hz
    let g_t : ℝ → ℝ := fun t => (jacobianMat4 Ψ (t • z)).det
    have ht_mem : ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ B := by
      intro t ⟨ht0, ht1⟩ μ
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht0]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht1) (hz μ)
    have hg_cont : ContinuousOn g_t (Icc 0 1) :=
      hdet_Ψ_cont.comp (continuous_id.smul continuous_const).continuousOn ht_mem
    have hg_ne : ∀ t ∈ Icc (0 : ℝ) 1, g_t t ≠ 0 :=
      fun t ht => (hJ_Ψ_unit (t • z) (ht_mem t ht)).ne_zero
    have hg0 : g_t 0 = (jacobianMat4 Ψ 0).det := by dsimp [g_t]; rw [zero_smul]
    have hg1 : g_t 1 = (jacobianMat4 Ψ z).det := by dsimp [g_t]; rw [one_smul]
    rcases lt_or_gt_of_ne (hg_ne 0 ⟨le_rfl, zero_le_one⟩) with h0_neg | h0_pos
    · rcases lt_or_gt_of_ne (hg_ne 1 ⟨zero_le_one, le_rfl⟩) with h1_neg | h1_pos
      · dsimp only [ε_jac]
        rw [← hg0, ← hg1, abs_of_neg h1_neg, abs_of_neg h0_neg]
        field_simp [ne_of_lt h1_neg, ne_of_lt h0_neg]
      · obtain ⟨t_z, ht_z, hgt0⟩ :=
          intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont
            ⟨le_of_lt h0_neg, le_of_lt h1_pos⟩
        exact absurd hgt0 (hg_ne t_z ht_z)
    · rcases lt_or_gt_of_ne (hg_ne 1 ⟨zero_le_one, le_rfl⟩) with h1_neg | h1_pos
      · have hneg_cont : ContinuousOn (fun t => -g_t t) (Icc 0 1) := hg_cont.neg
        have h0_mem : (0 : ℝ) ∈ Icc (-g_t 0) (-g_t 1) := ⟨by linarith, by linarith⟩
        obtain ⟨t_z, ht_z, hgt0⟩ :=
          intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hneg_cont h0_mem
        exact absurd (neg_eq_zero.mp hgt0) (hg_ne t_z ht_z)
      · dsimp only [ε_jac]
        rw [← hg0, ← hg1, abs_of_pos h1_pos, abs_of_pos h0_pos,
            div_self (ne_of_gt h1_pos), div_self (ne_of_gt h0_pos)]
  have hpush_0 : ∀ z ∈ B, (jacobianMat4 Ψ z).mulVec (basisVec4 0) = stationaryVec4 (Ψ z) := by
    intro z hz; rw [hJ_Ψ z hz, ← Matrix.mulVec_mulVec, (gsBlockMat4_mulVec_03 c₁ c₂ M₁₁ M₁₂).1]
    exact hpush_circ0 (L_map z) (hL_maps hz)
  have hpush_3 : ∀ z ∈ B, (jacobianMat4 Ψ z).mulVec (basisVec4 3) = A.Z (Ψ z) := by
    intro z hz; rw [hJ_Ψ z hz, ← Matrix.mulVec_mulVec, (gsBlockMat4_mulVec_03 c₁ c₂ M₁₁ M₁₂).2]
    exact hpush_circ3 (L_map z) (hL_maps hz)
  let h : Sym2Field4 := pullbackSym2_4 Ψ g
  have hh_lor : IsSmoothLorentzianMetric4 h B :=
    isSmoothLorentzianMetric4_pullback_on hB_open hvac.toIsSmoothLorentzianMetric4
      hΨ_cd hΨ_maps hJ_Ψ_unit
  have hh_eq_L : ∀ z ∈ B, h z = L_mat.transpose * h_circ (L_map z) * L_mat := by
    intro z hz
    change (jacobianMat4 Ψ z).transpose * g (Ψ z) * jacobianMat4 Ψ z = _
    rw [hJ_Ψ z hz, Matrix.transpose_mul]
    dsimp only [Ψ, h_circ, pullbackSym2_4, Function.comp_apply]; simp only [Matrix.mul_assoc]
  have hh_indep : ∀ z₁ ∈ B, ∀ z₂ ∈ B, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → h z₁ = h z₂ := by
    intro z₁ hz₁ z₂ hz₂ h1 h2
    rw [hh_eq_L z₁ hz₁, hh_eq_L z₂ hz₂]
    obtain ⟨e1, e2⟩ := gsBlockMat4_mulVec_12_eq c₁ c₂ M₁₁ M₁₂ h1 h2
    rw [hh_circ_indep _ (hL_maps hz₁) _ (hL_maps hz₂) e1 e2]
  have hh_blk : ∀ z ∈ B, h z 0 1 = 0 ∧ h z 0 2 = 0 ∧ h z 3 1 = 0 ∧ h z 3 2 = 0 := by
    intro z hz
    rw [hh_eq_L z hz]
    exact gsBlockMat4_conj_block c₁ c₂ M₁₁ M₁₂ (hh_circ_blk (L_map z) (hL_maps hz))
  have hh_norm0 : h 0 1 1 = 1 ∧ h 0 1 2 = 0 ∧ h 0 2 2 = 1 := by
    have hs21 : h_circ 0 2 1 = h_circ 0 1 2 := by
      have := congr_fun (congr_fun (hh_circ_lor.lorentzian 0 h0_B₂).symm 1) 2
      simpa [Matrix.transpose_apply] using this
    have hc₁_sq : c₁ ^ 2 * h_circ 0 1 1 = 1 := by
      dsimp [c₁, M₁₁]; rw [inv_pow, Real.sq_sqrt (le_of_lt hM₁₁_pos),
        inv_mul_cancel₀ (ne_of_gt hM₁₁_pos)]
    have hc₂_sq : c₂ ^ 2 * (h_circ 0 1 1 * (h_circ 0 1 1 * h_circ 0 2 2 - (h_circ 0 1 2) ^ 2)) = 1 := by
      dsimp [c₂, M₁₁, M₁₂, M₂₂, q_det0]
      rw [inv_pow, Real.sq_sqrt (le_of_lt (mul_pos hM₁₁_pos hq_det0_pos)),
          inv_mul_cancel₀ (ne_of_gt (mul_pos hM₁₁_pos hq_det0_pos))]
    rw [hh_eq_L 0 h0_B, hL_0]
    exact gsBlockMat4_conj_norm c₁ c₂ (h_circ 0) hs21 hc₁_sq hc₂_sq
  have hh_03_eq : ∀ z ∈ B,
      h z 0 0 = h_circ (L_map z) 0 0 ∧
      h z 0 3 = h_circ (L_map z) 0 3 ∧
      h z 3 3 = h_circ (L_map z) 3 3 := by
    intro z hz
    rw [hh_eq_L z hz]
    exact gsBlockMat4_conj_03 c₁ c₂ M₁₁ M₁₂ (h_circ (L_map z))
  have hW_h_pos : ∀ z ∈ B, 0 < orbitAreaInvariant4 e₀ e₃ h z := by
    intro z hz
    obtain ⟨e00, e03, e33⟩ := hh_03_eq z hz
    have heq : orbitAreaInvariant4 e₀ e₃ h z = orbitAreaInvariant4 e₀ e₃ h_circ (L_map z) := by
      unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4 e₀ e₃
      simp [basisVec4_apply, e00, e03, e33]
    rw [heq]; exact hW_circ_pos (L_map z) (hL_maps hz)
  have hh33_pos : ∀ z ∈ B, 0 < h z 3 3 := by
    intro z hz; rw [(hh_03_eq z hz).2.2]; exact hh_circ33_pos (L_map z) (hL_maps hz)
  have hric_zero : ∀ z ∈ B, ∀ a b : Fin 4, ricci4 h z a b = 0 := by
    intro z hz a b
    have h3_le : (3 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
    have h2_le : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
    rw [ricci4_pullback_on hB_open hU_open hΨ_maps (hΨ_cd.of_le h3_le)
      (fun m n => (hvac.smooth m n).of_le h2_le)
      (fun w hw => (hvac.lorentzian w hw).symm)
      hz (hJ_Ψ_unit z hz)
      (isUnit_iff_ne_zero.mpr (ne_of_lt (hvac.lorentzian (Ψ z) (hΨ_maps hz)).det_neg)) a b]
    simp [hvac.ricci_zero (Ψ z) (hΨ_maps hz)]
  have hsp_inv : ∀ {f : Vec3 → ℝ},
      (∀ θ : ℝ, ∀ q ∈ S₀.Q, f (exteriorSpatialFlow3 S A θ q) = f q) →
      ∀ z₁ ∈ B, ∀ z₂ ∈ B, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 →
        f (spatialProj4 (Ψ z₁)) = f (spatialProj4 (Ψ z₂)) := by
    intro f hf z₁ hz₁ z₂ hz₂ h1 h2
    have heval : ∀ z ∈ B,
        f (spatialProj4 (Ψ z)) = f (spatialProj4 (p_plane (L_map z))) := by
      intro z hz
      let y := S_shift (L_map z)
      have hy_B₀ : y ∈ B₀ := hB₁_sub_B₀ (hS_maps_B₂ (hL_maps hz))
      have hp_y_U : p_plane y ∈ U := hp_maps_B₀ hy_B₀
      have hsp_Ψ : spatialProj4 (Ψ z) = spatialProj4 (A.Φ (y 3) (p_plane y)) := by
        ext i; simp [Ψ, Ψ_circ, Ψ_raw, y, stationaryFlow4, spatialProj4]
      have hpy_eq : p_plane y = p_plane (L_map z) := rfl
      rw [hsp_Ψ, spatialProj4_flow_eq_exteriorSpatialFlow3 S A (y 3) hp_y_U,
          hf (y 3) (spatialProj4 (p_plane y)) hp_y_U, hpy_eq]
    rw [heval z₁ hz₁, heval z₂ hz₂]
    have hL12 := gsBlockMat4_mulVec_12_eq c₁ c₂ M₁₁ M₁₂ h1 h2
    have hp_eq : p_plane (L_map z₁) = p_plane (L_map z₂) := by
      dsimp [p_plane, L_map, L_mat]; rw [hL12.1, hL12.2]
    rw [hp_eq]
  exact ⟨
    { δ := δ
      δ_pos := hδ_pos
      ε_jac := ε_jac
      ε_jac_cases := hε_cases
      Ψ := Ψ
      Ψ_smooth := hΨ_cd
      Ψ_maps := hΨ_maps
      Ψ_zero := hΨ_0
      jac_unit := hJ_Ψ_unit
      jac_sign := hjac_sign
      push_stationary := hpush_0
      push_axial := hpush_3
      metric_lor := hh_lor
      metric_indep12 := hh_indep
      metric_block := hh_blk
      metric_norm_at_zero := hh_norm0
      orbit_area_pos := hW_h_pos
      axial_norm_pos := hh33_pos
      ricci_zero := hric_zero
      spatial_invariant := hsp_inv }⟩

/-- Open 3D spatial neighborhood bridge: for any `r_b ∈ (0, C.δ]`, there exists an open neighborhood
`V_q ⊆ S.toExterior.Q` of `q₀` such that every `q ∈ V_q` agrees on `exteriorSpatialFlow3`-invariant
spatial functions with `spatialProj4 (C.Ψ (slice12 p))` for some `p ∈ Metric.ball (0 : ℝ × ℝ) r_b`. -/
lemma LocalCircularBlockChart4.exists_spatial_nhds_in_slice12
    {S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4}
    {A : GlobalSmoothExteriorAxisymmetry4 S}
    {q₀ : Vec3} (C : LocalCircularBlockChart4 S A q₀)
    {r_b : ℝ} (hr_pos : 0 < r_b) (hr_le : r_b ≤ C.δ) :
    ∃ V_q : Set Vec3,
      IsOpen V_q ∧ q₀ ∈ V_q ∧ V_q ⊆ S.toExterior.Q ∧
      ∀ q ∈ V_q, ∃ p ∈ Metric.ball (0 : ℝ × ℝ) r_b,
        ∀ {f : Vec3 → ℝ},
          (∀ θ : ℝ, ∀ y ∈ S.toExterior.Q, f (exteriorSpatialFlow3 S A θ y) = f y) →
          f q = f (spatialProj4 (C.Ψ (slice12 p))) := by
  have hsub : openBox4 r_b ⊆ openBox4 C.δ := fun z hz μ => lt_of_lt_of_le (hz μ) hr_le
  obtain ⟨U', V', G, _, _, hU'_sub, hV'_open, hx₀_V', _, _, hG_maps, _, hFG⟩ :=
    exists_smooth_local_inverse4 (isOpen_openBox4_chart r_b) (C.Ψ_smooth.mono hsub)
      (fun z hz => C.jac_unit z (hsub hz)) (zero_mem_openBox4_chart hr_pos)
  rw [C.Ψ_zero] at hx₀_V'
  have hsp0_cont : Continuous (fun q : Vec3 => spacetimePoint4 0 q) := by
    apply continuous_pi; intro μ; refine Fin.cases continuous_const (fun i => continuous_apply i) μ
  let V_q : Set Vec3 := S.toExterior.Q ∩ (fun q : Vec3 => spacetimePoint4 0 q) ⁻¹' V'
  refine ⟨V_q, S.toExterior.isOpen_Q.inter (hV'_open.preimage hsp0_cont),
    ⟨(mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 q₀).mp (C.Ψ_zero ▸ C.Ψ_maps
      (zero_mem_openBox4_chart C.δ_pos)), hx₀_V'⟩,
    Set.inter_subset_left, fun q ⟨_, hq_V'⟩ => ?_⟩
  let z := G (spacetimePoint4 0 q)
  have hz_rb : z ∈ openBox4 r_b := hU'_sub (hG_maps hq_V')
  have hz_δ : z ∈ openBox4 C.δ := hsub hz_rb
  have hΨz : C.Ψ z = spacetimePoint4 0 q := hFG _ hq_V'
  let p : ℝ × ℝ := (z 1, z 2)
  have hp_ball : p ∈ Metric.ball (0 : ℝ × ℝ) r_b := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (by simpa [p, Real.dist_eq] using hz_rb 1)
      (by simpa [p, Real.dist_eq] using hz_rb 2)
  have hsl_δ : slice12 p ∈ openBox4 C.δ := hsub (slice12_mem_openBox4 hr_pos hp_ball)
  refine ⟨p, hp_ball, fun {f} hf => ?_⟩
  have hsp_q : spatialProj4 (C.Ψ z) = q := by rw [hΨz, spatialProj4_spacetimePoint4]
  rw [← hsp_q]
  exact C.spatial_invariant hf z hz_δ (slice12 p) hsl_δ rfl rfl

private lemma one_le_coe_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
private lemma two_le_coe_top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp

/-- On any `{0, 3} ⊕ {1, 2}` block-diagonal `(1, 2)`-dependent Lorentzian metric `h` on `openBox4 δ`
(`0 < W₄`, `0 < h_{33}`), if `z₄` satisfies `∂_a z₄ = ε_s * weylConjugateOneForm4 h e₀ e₃ a` on `openBox4 δ`,
then `z_c = z₄ ∘ slice12` and `ρ_c = √W₄ ∘ slice12` satisfy the 2D conjugate Weyl equations on `Metric.ball 0 δ`. -/
private lemma blockDiag_weylConjugate_slice_pde
    {δ : ℝ} (hδ : 0 < δ) {h : Sym2Field4}
    (hh_lor : IsSmoothLorentzianMetric4 h (openBox4 δ))
    (hh_indep : ∀ z₁ ∈ openBox4 δ, ∀ z₂ ∈ openBox4 δ, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → h z₁ = h z₂)
    (hh_blk : ∀ z ∈ openBox4 δ, h z 0 1 = 0 ∧ h z 0 2 = 0 ∧ h z 3 1 = 0 ∧ h z 3 2 = 0)
    (hW_pos : ∀ z ∈ openBox4 δ,
      0 < orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h z)
    (h33_pos : ∀ z ∈ openBox4 δ, 0 < h z 3 3)
    {z₄ : Vec4 → ℝ} (hz₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) z₄ (openBox4 δ))
    {ε_s : ℝ} (hε_s_ne : ε_s ≠ 0)
    (hp_z4 : ∀ z ∈ openBox4 δ, ∀ a : Fin 4,
      pderiv4 a z₄ z =
        ε_s * weylConjugateOneForm4 h (fun _ => basisVec4 0) (fun _ => basisVec4 3) z a) :
    let U₂ : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) δ
    let W_c : ℝ × ℝ → ℝ := fun p =>
      orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h (slice12 p)
    let ρ_c : ℝ × ℝ → ℝ := fun p => Real.sqrt (W_c p)
    let z_c : ℝ × ℝ → ℝ := fun p => z₄ (slice12 p)
    let q_det : ℝ × ℝ → ℝ := fun p =>
      h (slice12 p) 1 1 * h (slice12 p) 2 2 - (h (slice12 p) 1 2) ^ 2
    let G_11 : ℝ × ℝ → ℝ := fun p => h (slice12 p) 2 2 / Real.sqrt (q_det p)
    let G_12 : ℝ × ℝ → ℝ := fun p => -h (slice12 p) 1 2 / Real.sqrt (q_det p)
    let G_22 : ℝ × ℝ → ℝ := fun p => h (slice12 p) 1 1 / Real.sqrt (q_det p)
    ∀ p ∈ U₂,
      pderiv2_0 z_c p = ε_s * (G_12 p * pderiv2_0 ρ_c p + G_22 p * pderiv2_1 ρ_c p) ∧
      pderiv2_1 z_c p = -ε_s * (G_11 p * pderiv2_0 ρ_c p + G_12 p * pderiv2_1 ρ_c p) := by
  intro U₂ W_c ρ_c z_c q_det G_11 G_12 G_22 p hp
  let B := openBox4 δ
  have hB_open : IsOpen B := isOpen_openBox4_chart δ
  let z := slice12 p
  have hz : z ∈ B := slice12_mem_openBox4 hδ hp
  let W₄ : Vec4 → ℝ := orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h
  have hW₄_eq : ∀ w : Vec4, W₄ w = (h w 0 3) ^ 2 - h w 0 0 * h w 3 3 := by
    intro w; unfold W₄ orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
    simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add]; ring
  have hW₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) W₄ B := by
    have hfn : W₄ = fun w => (h w 0 3) ^ 2 - h w 0 0 * h w 3 3 := funext hW₄_eq
    rw [hfn]; exact ((hh_lor.smooth 0 3).pow 2).sub ((hh_lor.smooth 0 0).mul (hh_lor.smooth 3 3))
  let ρ₄ : Vec4 → ℝ := fun w => Real.sqrt (W₄ w)
  have hρ₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ₄ B := fun w hw =>
    ((Real.contDiffAt_sqrt (ne_of_gt (hW_pos w hw))).comp w
      ((hW₄_cd.contDiffAt (hB_open.mem_nhds hw)))).contDiffWithinAt
  let q_det₄ : Vec4 → ℝ := fun w => h w 1 1 * h w 2 2 - (h w 1 2) ^ 2
  have hq_det₄_pos : ∀ w ∈ B, (h w).det = -W₄ w * q_det₄ w ∧ 0 < q_det₄ w ∧ 0 < h w 1 1 := by
    intro w hw
    have hWw : 0 < (h w 0 3) ^ 2 - h w 0 0 * h w 3 3 := by rw [← hW₄_eq w]; exact hW_pos w hw
    obtain ⟨hd, hq_p, h11_p⟩ :=
      blockDiag_q_pos_of_lorentzian4 (hh_lor.lorentzian w hw) (hh_blk w hw) hWw (h33_pos w hw)
    exact ⟨by rw [hW₄_eq w]; exact hd, hq_p, h11_p⟩
  let S₄ : Vec4 → ℝ := fun w => Real.sqrt (-(h w).det)
  have hS₄_eq : S₄ z = ρ₄ z * Real.sqrt (q_det₄ z) := by
    dsimp only [S₄, ρ₄]
    have hnd : -(h z).det = W₄ z * q_det₄ z := by rw [(hq_det₄_pos z hz).1]; ring
    rw [hnd, Real.sqrt_mul (le_of_lt (hW_pos z hz))]
  have hh_inv_eq : (h z)⁻¹ = invBlockDiagMat4 (W₄ z) (q_det₄ z) (h z) := by
    have h1 := blockDiag_inv_eq4 (hh_lor.lorentzian z hz).symm (hh_blk z hz)
      (ne_of_gt (by rw [← hW₄_eq z]; exact hW_pos z hz))
      (ne_of_gt (hq_det₄_pos z hz).2.1)
    rwa [← hW₄_eq z] at h1
  have hz₄_d : DifferentiableAt ℝ z₄ z :=
    ((hz₄_cd.contDiffAt (hB_open.mem_nhds hz)).of_le one_le_coe_top).differentiableAt one_ne_zero
  have hρ₄_d : DifferentiableAt ℝ ρ₄ z :=
    ((hρ₄_cd.contDiffAt (hB_open.mem_nhds hz)).of_le one_le_coe_top).differentiableAt one_ne_zero
  have hW₄_d : DifferentiableAt ℝ W₄ z :=
    ((hW₄_cd.contDiffAt (hB_open.mem_nhds hz)).of_le one_le_coe_top).differentiableAt one_ne_zero
  obtain ⟨hz_p0, hz_p1⟩ := pderiv2_comp_slice12 hz₄_d
  obtain ⟨hρ_p0, hρ_p1⟩ := pderiv2_comp_slice12 hρ₄_d
  have hp_W_ρ : ∀ lam : Fin 4, pderiv4 lam W₄ z = 2 * ρ₄ z * pderiv4 lam ρ₄ z := by
    intro lam
    have hev : W₄ =ᶠ[nhds z] fun w => (ρ₄ w) ^ 2 := by
      filter_upwards [hB_open.mem_nhds hz] with w hw
      dsimp [ρ₄]; exact (Real.sq_sqrt (le_of_lt (hW_pos w hw))).symm
    rw [pderiv4_eq_of_eventuallyEq hev lam]
    have hsq : (fun w => (ρ₄ w) ^ 2) = fun w => ρ₄ w * ρ₄ w := by ext w; ring
    rw [hsq, pderiv4_mul hρ₄_d hρ₄_d lam]; ring
  have hp03_W : pderiv4 0 W₄ z = 0 ∧ pderiv4 3 W₄ z = 0 :=
    pderiv4_03_zero_of_indep12
      (fun z₁ hz₁ z₂ hz₂ e1 e2 => by rw [hW₄_eq z₁, hW₄_eq z₂, hh_indep z₁ hz₁ z₂ hz₂ e1 e2])
      hz hW₄_d
  have hρ_ne : ρ₄ z ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hW_pos z hz))
  have hq_pos : 0 < q_det₄ z := (hq_det₄_pos z hz).2.1
  have hq_ne : q_det₄ z ≠ 0 := ne_of_gt hq_pos
  have hsq_q_ne : Real.sqrt (q_det₄ z) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  have hW_sq : W₄ z = (ρ₄ z) ^ 2 := (Real.sq_sqrt (le_of_lt (hW_pos z hz))).symm
  have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  constructor
  · change pderiv2_0 (fun y => z₄ (slice12 y)) p = _
    rw [hz_p0, hp_z4 z hz 1]
    have hG12_p : G_12 p = -h z 1 2 / Real.sqrt (q_det₄ z) := rfl
    have hG22_p : G_22 p = h z 1 1 / Real.sqrt (q_det₄ z) := rfl
    have hρ0_eq : pderiv2_0 ρ_c p = pderiv4 1 ρ₄ z := hρ_p0
    have hρ1_eq : pderiv2_1 ρ_c p = pderiv4 2 ρ₄ z := hρ_p1
    rw [hG12_p, hG22_p, hρ0_eq, hρ1_eq]
    unfold weylConjugateOneForm4 crossQuotientForm4
    rw [show Real.sqrt (-(h z).det) = S₄ z from rfl, hS₄_eq,
        show orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h = W₄ from rfl,
        hh_inv_eq]
    simp only [invBlockDiagMat4, Fin.sum_univ_four, basisVec4_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, leviCivita4, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, hval3,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      hp03_W.1, hp03_W.2, hp_W_ρ 1, hp_W_ρ 2]
    rw [hW_sq]
    field_simp [hρ_ne, hq_ne, hsq_q_ne, hε_s_ne]
    rw [Real.sq_sqrt (le_of_lt hq_pos)]
    ring
  · change pderiv2_1 (fun y => z₄ (slice12 y)) p = _
    rw [hz_p1, hp_z4 z hz 2]
    have hG11_p : G_11 p = h z 2 2 / Real.sqrt (q_det₄ z) := rfl
    have hG12_p : G_12 p = -h z 1 2 / Real.sqrt (q_det₄ z) := rfl
    have hρ0_eq : pderiv2_0 ρ_c p = pderiv4 1 ρ₄ z := hρ_p0
    have hρ1_eq : pderiv2_1 ρ_c p = pderiv4 2 ρ₄ z := hρ_p1
    rw [hG11_p, hG12_p, hρ0_eq, hρ1_eq]
    unfold weylConjugateOneForm4 crossQuotientForm4
    rw [show Real.sqrt (-(h z).det) = S₄ z from rfl, hS₄_eq,
        show orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h = W₄ from rfl,
        hh_inv_eq]
    simp only [invBlockDiagMat4, Fin.sum_univ_four, basisVec4_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, leviCivita4, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, hval3,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      hp03_W.1, hp03_W.2, hp_W_ρ 1, hp_W_ρ 2]
    rw [hW_sq]
    field_simp [hρ_ne, hq_ne, hsq_q_ne, hε_s_ne]
    rw [Real.sq_sqrt (le_of_lt hq_pos)]
    ring

/-- On any `{0, 3} ⊕ {1, 2}` block-diagonal `(1, 2)`-dependent Lorentzian metric `h` on `openBox4 δ`
(`0 < W₄`, `0 < h_{33}`) with Killing field `e₃ = basisVec4 3`, if `∂_a u₄ = ε_jac * twistOneForm4 h e₃ a`,
then `u_c = u₄ ∘ slice12` and `ω_c = (h_{03} / h_{33}) ∘ slice12` satisfy the frame-dragging Cauchy–Riemann system. -/
private lemma blockDiag_twist_slice_cauchy_riemann
    {δ : ℝ} (hδ : 0 < δ) {h : Sym2Field4}
    (hh_lor : IsSmoothLorentzianMetric4 h (openBox4 δ))
    (hh_indep : ∀ z₁ ∈ openBox4 δ, ∀ z₂ ∈ openBox4 δ, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → h z₁ = h z₂)
    (hh_blk : ∀ z ∈ openBox4 δ, h z 0 1 = 0 ∧ h z 0 2 = 0 ∧ h z 3 1 = 0 ∧ h z 3 2 = 0)
    (hW_pos : ∀ z ∈ openBox4 δ,
      0 < orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h z)
    (h33_pos : ∀ z ∈ openBox4 δ, 0 < h z 3 3)
    (he₃_kill : IsKillingField4 (fun _ => basisVec4 3) h (openBox4 δ))
    {u₄ : Vec4 → ℝ} (hu₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) u₄ (openBox4 δ))
    (ε_jac : ℝ)
    (hp_u4 : ∀ z ∈ openBox4 δ, ∀ a : Fin 4,
      pderiv4 a u₄ z = ε_jac * twistOneForm4 h (fun _ => basisVec4 3) z a) :
    let U₂ : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) δ
    let W_c : ℝ × ℝ → ℝ := fun p =>
      orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h (slice12 p)
    let ρ_c : ℝ × ℝ → ℝ := fun p => Real.sqrt (W_c p)
    let X_c : ℝ × ℝ → ℝ := fun p => h (slice12 p) 3 3
    let u_c : ℝ × ℝ → ℝ := fun p => u₄ (slice12 p)
    let ω_c : ℝ × ℝ → ℝ := fun p => h (slice12 p) 0 3 / h (slice12 p) 3 3
    let q_det : ℝ × ℝ → ℝ := fun p =>
      h (slice12 p) 1 1 * h (slice12 p) 2 2 - (h (slice12 p) 1 2) ^ 2
    let G_11 : ℝ × ℝ → ℝ := fun p => h (slice12 p) 2 2 / Real.sqrt (q_det p)
    let G_12 : ℝ × ℝ → ℝ := fun p => -h (slice12 p) 1 2 / Real.sqrt (q_det p)
    let G_22 : ℝ × ℝ → ℝ := fun p => h (slice12 p) 1 1 / Real.sqrt (q_det p)
    let A_11 : ℝ × ℝ → ℝ := fun p => ρ_c p * G_11 p
    let A_12 : ℝ × ℝ → ℝ := fun p => ρ_c p * G_12 p
    let A_22 : ℝ × ℝ → ℝ := fun p => ρ_c p * G_22 p
    ∀ p ∈ U₂,
      A_11 p * pderiv2_0 u_c p + A_12 p * pderiv2_1 u_c p =
        -ε_jac * (X_c p) ^ 2 * pderiv2_1 ω_c p ∧
      A_12 p * pderiv2_0 u_c p + A_22 p * pderiv2_1 u_c p =
        ε_jac * (X_c p) ^ 2 * pderiv2_0 ω_c p := by
  intro U₂ W_c ρ_c X_c u_c ω_c q_det G_11 G_12 G_22 A_11 A_12 A_22 p hp
  let B := openBox4 δ
  have hB_open : IsOpen B := isOpen_openBox4_chart δ
  let z := slice12 p
  have hz : z ∈ B := slice12_mem_openBox4 hδ hp
  let e₃ : VecField4 := fun _ => basisVec4 3
  let W₄ : Vec4 → ℝ := orbitAreaInvariant4 (fun _ => basisVec4 0) e₃ h
  have hW₄_eq : ∀ w : Vec4, W₄ w = (h w 0 3) ^ 2 - h w 0 0 * h w 3 3 := by
    intro w; unfold W₄ orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4 e₃
    simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add]; ring
  let ρ₄ : Vec4 → ℝ := fun w => Real.sqrt (W₄ w)
  let q_det₄ : Vec4 → ℝ := fun w => h w 1 1 * h w 2 2 - (h w 1 2) ^ 2
  have hq_det₄_pos : ∀ w ∈ B, (h w).det = -W₄ w * q_det₄ w ∧ 0 < q_det₄ w ∧ 0 < h w 1 1 := by
    intro w hw
    have hWw : 0 < (h w 0 3) ^ 2 - h w 0 0 * h w 3 3 := by rw [← hW₄_eq w]; exact hW_pos w hw
    obtain ⟨hd, hq_p, h11_p⟩ :=
      blockDiag_q_pos_of_lorentzian4 (hh_lor.lorentzian w hw) (hh_blk w hw) hWw (h33_pos w hw)
    exact ⟨by rw [hW₄_eq w]; exact hd, hq_p, h11_p⟩
  let S₄ : Vec4 → ℝ := fun w => Real.sqrt (-(h w).det)
  have hS₄_eq : S₄ z = ρ₄ z * Real.sqrt (q_det₄ z) := by
    dsimp only [S₄, ρ₄]
    have hnd : -(h z).det = W₄ z * q_det₄ z := by rw [(hq_det₄_pos z hz).1]; ring
    rw [hnd, Real.sqrt_mul (le_of_lt (hW_pos z hz))]
  let ω₄ : Vec4 → ℝ := fun w => h w 0 3 / h w 3 3
  have hω₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) ω₄ B :=
    (hh_lor.smooth 0 3).div (hh_lor.smooth 3 3) fun w hw => ne_of_gt (h33_pos w hw)
  have hh_sym : ∀ w ∈ B, ∀ a b : Fin 4, h w a b = h w b a := fun w hw a b => by
    have := congr_fun (congr_fun (hh_lor.lorentzian w hw).symm b) a
    simpa [Matrix.transpose_apply] using this
  have hh_diff : ∀ w ∈ B, ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => h y a b) w :=
    fun w hw a b =>
      (((hh_lor.smooth a b).contDiffAt (hB_open.mem_nhds hw)).of_le
        one_le_coe_top).differentiableAt one_ne_zero
  have hp03_h : ∀ a b : Fin 4,
      pderiv4 0 (fun y => h y a b) z = 0 ∧ pderiv4 3 (fun y => h y a b) z = 0 :=
    fun a b =>
      pderiv4_03_zero_of_indep12
        (fun z₁ hz₁ z₂ hz₂ h1 h2 => by rw [hh_indep z₁ hz₁ z₂ hz₂ h1 h2])
        hz (hh_diff z hz a b)
  have hu₄_d : DifferentiableAt ℝ u₄ z :=
    ((hu₄_cd.contDiffAt (hB_open.mem_nhds hz)).of_le one_le_coe_top).differentiableAt one_ne_zero
  have hω₄_d : DifferentiableAt ℝ ω₄ z :=
    ((hω₄_cd.contDiffAt (hB_open.mem_nhds hz)).of_le one_le_coe_top).differentiableAt one_ne_zero
  obtain ⟨hu_p0, hu_p1⟩ := pderiv2_comp_slice12 hu₄_d
  obtain ⟨hω_p0, hω_p1⟩ := pderiv2_comp_slice12 hω₄_d
  have hlow3 : ∀ w : Vec4, ∀ μ : Fin 4, covectorLower4 h e₃ w μ = h w μ 3 := by
    intro w μ; unfold covectorLower4 e₃
    rw [Fin.sum_univ_four]
    dsimp only [basisVec4_apply]
    norm_num
  have hlow3_fn : ∀ μ : Fin 4, (fun w : Vec4 => covectorLower4 h e₃ w μ) = fun w => h w μ 3 :=
    fun μ => funext fun w => hlow3 w μ
  obtain ⟨hb01, hb02, hb31, hb32⟩ := hh_blk z hz
  have hb13 : h z 1 3 = 0 := (hh_sym z hz 1 3).trans hb31
  have hb23 : h z 2 3 = 0 := (hh_sym z hz 2 3).trans hb32
  have hb30 : h z 3 0 = h z 0 3 := hh_sym z hz 3 0
  have hp_blk3 : ∀ (m : Fin 4) (a : Fin 4), (a = 1 ∨ a = 2) →
      pderiv4 m (fun w => h w a 3) z = 0 := by
    intro m a ha
    have hev : (fun w => h w a 3) =ᶠ[nhds z] fun _ => (0 : ℝ) := by
      filter_upwards [hB_open.mem_nhds hz] with w hw
      rcases ha with rfl | rfl
      · exact (hh_sym w hw 1 3).trans (hh_blk w hw).2.2.1
      · exact (hh_sym w hw 2 3).trans (hh_blk w hw).2.2.2
    rw [pderiv4_eq_of_eventuallyEq hev m, pderiv4_const]
  have hp_30_eq : ∀ m : Fin 4,
      pderiv4 m (fun w => h w 3 0) z = pderiv4 m (fun w => h w 0 3) z := by
    intro m; refine pderiv4_eq_of_eventuallyEq ?_ m
    filter_upwards [hB_open.mem_nhds hz] with w hw using hh_sym w hw 3 0
  have hterm_eq : ∀ a b c d : Fin 4,
      leviCivita4 a b c d * covectorLower4 h e₃ z b * covDerivCovec4 h e₃ z c d =
        leviCivita4 a b c d * h z b 3 *
          ((1 / 2 : ℝ) * (pderiv4 c (fun w => h w d 3) z - pderiv4 d (fun w => h w c 3) z)) := by
    intro a b c d
    rw [hlow3 z b, covDerivCovec4_killing_eq_half_curl hh_lor he₃_kill hz c d]
    change leviCivita4 a b c d * h z b 3 *
      ((1 / 2 : ℝ) * (pderiv4 c (fun w => covectorLower4 h e₃ w d) z -
                      pderiv4 d (fun w => covectorLower4 h e₃ w c) z)) = _
    rw [hlow3_fn d, hlow3_fn c]
  have hdual_sum : ∀ a : Fin 4,
      twistDualVec4 h e₃ z a =
        ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 a b c d * h z b 3 *
            ((1 / 2 : ℝ) * (pderiv4 c (fun w => h w d 3) z - pderiv4 d (fun w => h w c 3) z)) := by
    intro a; unfold twistDualVec4
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => hterm_eq a b c d
  have hdual1 : twistDualVec4 h e₃ z 1 =
      h z 3 3 * pderiv4 2 (fun w => h w 0 3) z -
      h z 0 3 * pderiv4 2 (fun w => h w 3 3) z := by
    rw [hdual_sum 1]
    simp only [Fin.sum_univ_four, leviCivita4, hb13, hb23,
      (hp03_h 0 3).1, (hp03_h 0 3).2,
      (hp03_h 3 3).1, (hp03_h 3 3).2,
      hp_blk3 0 1 (Or.inl rfl), hp_blk3 1 1 (Or.inl rfl),
      hp_blk3 2 1 (Or.inl rfl), hp_blk3 3 1 (Or.inl rfl),
      hp_blk3 0 2 (Or.inr rfl), hp_blk3 1 2 (Or.inr rfl),
      hp_blk3 2 2 (Or.inr rfl), hp_blk3 3 2 (Or.inr rfl)]
    norm_num; ring
  have hdual2 : twistDualVec4 h e₃ z 2 =
      -(h z 3 3 * pderiv4 1 (fun w => h w 0 3) z -
        h z 0 3 * pderiv4 1 (fun w => h w 3 3) z) := by
    rw [hdual_sum 2]
    simp only [Fin.sum_univ_four, leviCivita4, hb13, hb23,
      (hp03_h 0 3).1, (hp03_h 0 3).2,
      (hp03_h 3 3).1, (hp03_h 3 3).2,
      hp_blk3 0 1 (Or.inl rfl), hp_blk3 1 1 (Or.inl rfl),
      hp_blk3 2 1 (Or.inl rfl), hp_blk3 3 1 (Or.inl rfl),
      hp_blk3 0 2 (Or.inr rfl), hp_blk3 1 2 (Or.inr rfl),
      hp_blk3 2 2 (Or.inr rfl), hp_blk3 3 2 (Or.inr rfl)]
    norm_num; ring
  have hS_ne : S₄ z ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr
    (hh_lor.lorentzian z hz).det_neg))
  have hq_pos : 0 < q_det₄ z := (hq_det₄_pos z hz).2.1
  have hsq_q_ne : Real.sqrt (q_det₄ z) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  have h33_ne : h z 3 3 ≠ 0 := ne_of_gt (h33_pos z hz)
  have hb10 : h z 1 0 = 0 := (hh_sym z hz 1 0).trans hb01
  have hb20 : h z 2 0 = 0 := (hh_sym z hz 2 0).trans hb02
  have hb21 : h z 2 1 = h z 1 2 := hh_sym z hz 2 1
  have hp_ω4 : ∀ m : Fin 4,
      (h z 3 3) ^ 2 * pderiv4 m ω₄ z =
        h z 3 3 * pderiv4 m (fun w => h w 0 3) z -
        h z 0 3 * pderiv4 m (fun w => h w 3 3) z := by
    intro m
    have hev : (fun w => h w 3 3 * ω₄ w) =ᶠ[nhds z] fun w => h w 0 3 := by
      filter_upwards [hB_open.mem_nhds hz] with w hw
      dsimp [ω₄]; exact mul_div_cancel₀ _ (ne_of_gt (h33_pos w hw))
    have hd := pderiv4_eq_of_eventuallyEq hev m
    rw [pderiv4_mul (hh_diff z hz 3 3) hω₄_d m] at hd
    dsimp only [ω₄] at hd
    field_simp [h33_ne] at hd ⊢
    linarith
  have htw1 : twistOneForm4 h e₃ z 1 =
      -(S₄ z)⁻¹ * (h z 1 1 * twistDualVec4 h e₃ z 1 + h z 1 2 * twistDualVec4 h e₃ z 2) := by
    unfold twistOneForm4
    change -(S₄ z)⁻¹ * (∑ α : Fin 4, h z 1 α * twistDualVec4 h e₃ z α) = _
    simp only [Fin.sum_univ_four, hb10, hb13, zero_mul, zero_add, add_zero]
  have htw2 : twistOneForm4 h e₃ z 2 =
      -(S₄ z)⁻¹ * (h z 1 2 * twistDualVec4 h e₃ z 1 + h z 2 2 * twistDualVec4 h e₃ z 2) := by
    unfold twistOneForm4
    change -(S₄ z)⁻¹ * (∑ α : Fin 4, h z 2 α * twistDualVec4 h e₃ z α) = _
    simp only [Fin.sum_univ_four, hb20, hb23, hb21, zero_mul, zero_add, add_zero]
  have hA11_p : A_11 p = (S₄ z / Real.sqrt (q_det₄ z)) * (h z 2 2 / Real.sqrt (q_det₄ z)) := by
    change ρ₄ z * (h z 2 2 / Real.sqrt (q_det₄ z)) = _
    rw [hS₄_eq, mul_div_cancel_right₀ _ hsq_q_ne]
  have hA12_p : A_12 p = (S₄ z / Real.sqrt (q_det₄ z)) * (-h z 1 2 / Real.sqrt (q_det₄ z)) := by
    change ρ₄ z * (-h z 1 2 / Real.sqrt (q_det₄ z)) = _
    rw [hS₄_eq, mul_div_cancel_right₀ _ hsq_q_ne]
  have hA22_p : A_22 p = (S₄ z / Real.sqrt (q_det₄ z)) * (h z 1 1 / Real.sqrt (q_det₄ z)) := by
    change ρ₄ z * (h z 1 1 / Real.sqrt (q_det₄ z)) = _
    rw [hS₄_eq, mul_div_cancel_right₀ _ hsq_q_ne]
  have hXc_p : X_c p = h z 3 3 := rfl
  constructor
  · change A_11 p * pderiv2_0 (fun y => u₄ (slice12 y)) p +
        A_12 p * pderiv2_1 (fun y => u₄ (slice12 y)) p =
      -ε_jac * (X_c p) ^ 2 * pderiv2_1 (fun y => ω₄ (slice12 y)) p
    rw [hu_p0, hu_p1, hω_p1, hp_u4 z hz 1, hp_u4 z hz 2, htw1, htw2, hA11_p, hA12_p, hXc_p]
    have hrhs : -ε_jac * (h z 3 3) ^ 2 * pderiv4 2 ω₄ z = -ε_jac * twistDualVec4 h e₃ z 1 := by
      rw [hdual1]; linear_combination -ε_jac * hp_ω4 2
    rw [hrhs]
    field_simp [hS_ne, hsq_q_ne]
    rw [Real.sq_sqrt (le_of_lt hq_pos)]
    dsimp only [q_det₄]; ring
  · change A_12 p * pderiv2_0 (fun y => u₄ (slice12 y)) p +
        A_22 p * pderiv2_1 (fun y => u₄ (slice12 y)) p =
      ε_jac * (X_c p) ^ 2 * pderiv2_0 (fun y => ω₄ (slice12 y)) p
    rw [hu_p0, hu_p1, hω_p0, hp_u4 z hz 1, hp_u4 z hz 2, htw1, htw2, hA12_p, hA22_p, hXc_p]
    have hrhs : ε_jac * (h z 3 3) ^ 2 * pderiv4 1 ω₄ z = -ε_jac * twistDualVec4 h e₃ z 2 := by
      rw [hdual2]; linear_combination ε_jac * hp_ω4 1
    rw [hrhs]
    field_simp [hS_ne, hsq_q_ne]
    rw [Real.sq_sqrt (le_of_lt hq_pos)]
    dsimp only [q_det₄]; ring

/-- On any `{0, 3} ⊕ {1, 2}` block-diagonal `(1, 2)`-dependent vacuum metric `h` on `openBox4 δ`
(`R_{33}(h) = 0`, `0 < W₄`, `0 < h_{33}`), if `u_c` and `ω_c = h_{03} / h_{33}` satisfy the
first-order frame-dragging Cauchy–Riemann system on `Metric.ball 0 δ`, then `(X_c, u_c)` conserves
the 4-direction Ernst matrix current `weightedDivergence e_four (w_four ρ₀ A_11 A_12 A_22) (current e_four X_c u_c) = 0`. -/
private lemma blockDiag_vacuum_slice_current_div_zero
    {δ : ℝ} (hδ : 0 < δ) {h : Sym2Field4}
    (hh_lor : IsSmoothLorentzianMetric4 h (openBox4 δ))
    (hh_indep : ∀ z₁ ∈ openBox4 δ, ∀ z₂ ∈ openBox4 δ, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → h z₁ = h z₂)
    (hh_blk : ∀ z ∈ openBox4 δ, h z 0 1 = 0 ∧ h z 0 2 = 0 ∧ h z 3 1 = 0 ∧ h z 3 2 = 0)
    (hW_pos : ∀ z ∈ openBox4 δ,
      0 < orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h z)
    (h33_pos : ∀ z ∈ openBox4 δ, 0 < h z 3 3)
    (hric_33 : ∀ z ∈ openBox4 δ, ricci4 h z 3 3 = 0)
    {u_c : ℝ × ℝ → ℝ} (huc_cd : ContDiffOn ℝ (⊤ : ℕ∞) u_c (Metric.ball (0 : ℝ × ℝ) δ))
    {ε_jac : ℝ} (hε_sq : ε_jac ^ 2 = 1)
    (ρ₀ : ℝ) :
    let U₂ : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) δ
    let W_c : ℝ × ℝ → ℝ := fun p =>
      orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h (slice12 p)
    let ρ_c : ℝ × ℝ → ℝ := fun p => Real.sqrt (W_c p)
    let X_c : ℝ × ℝ → ℝ := fun p => h (slice12 p) 3 3
    let ω_c : ℝ × ℝ → ℝ := fun p => h (slice12 p) 0 3 / h (slice12 p) 3 3
    let q_det : ℝ × ℝ → ℝ := fun p =>
      h (slice12 p) 1 1 * h (slice12 p) 2 2 - (h (slice12 p) 1 2) ^ 2
    let G_11 : ℝ × ℝ → ℝ := fun p => h (slice12 p) 2 2 / Real.sqrt (q_det p)
    let G_12 : ℝ × ℝ → ℝ := fun p => -h (slice12 p) 1 2 / Real.sqrt (q_det p)
    let G_22 : ℝ × ℝ → ℝ := fun p => h (slice12 p) 1 1 / Real.sqrt (q_det p)
    let A_11 : ℝ × ℝ → ℝ := fun p => ρ_c p * G_11 p
    let A_12 : ℝ × ℝ → ℝ := fun p => ρ_c p * G_12 p
    let A_22 : ℝ × ℝ → ℝ := fun p => ρ_c p * G_22 p
    (∀ p ∈ U₂,
      A_11 p * pderiv2_0 u_c p + A_12 p * pderiv2_1 u_c p =
        -ε_jac * (X_c p) ^ 2 * pderiv2_1 ω_c p ∧
      A_12 p * pderiv2_0 u_c p + A_22 p * pderiv2_1 u_c p =
        ε_jac * (X_c p) ^ 2 * pderiv2_0 ω_c p) →
    ∀ p ∈ U₂,
      weightedDivergence e_four (w_four ρ₀ A_11 A_12 A_22) (current e_four X_c u_c) p = 0 := by
  intro U₂ W_c ρ_c X_c ω_c q_det G_11 G_12 G_22 A_11 A_12 A_22 hu_cr
  let B := openBox4 δ
  have hB_open : IsOpen B := isOpen_openBox4_chart δ
  have hU₂_open : IsOpen U₂ := Metric.isOpen_ball
  have hsl_maps : MapsTo slice12 U₂ B := fun p hp => slice12_mem_openBox4 hδ hp
  let W₄ : Vec4 → ℝ := orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h
  have hW₄_eq : ∀ z : Vec4, W₄ z = (h z 0 3) ^ 2 - h z 0 0 * h z 3 3 := by
    intro z; unfold W₄ orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
    simp [basisVec4_apply]
  have hW₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) W₄ B := by
    have hfn : W₄ = fun z => (h z 0 3) ^ 2 - h z 0 0 * h z 3 3 := funext hW₄_eq
    rw [hfn]; exact ((hh_lor.smooth 0 3).pow 2).sub ((hh_lor.smooth 0 0).mul (hh_lor.smooth 3 3))
  let ρ₄ : Vec4 → ℝ := fun z => Real.sqrt (W₄ z)
  have hρ₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ₄ B := fun z hz =>
    ((Real.contDiffAt_sqrt (ne_of_gt (hW_pos z hz))).comp z
      (hW₄_cd.contDiffAt (hB_open.mem_nhds hz))).contDiffWithinAt
  let q_det₄ : Vec4 → ℝ := fun z => h z 1 1 * h z 2 2 - (h z 1 2) ^ 2
  have hq_det₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) q_det₄ B :=
    ((hh_lor.smooth 1 1).mul (hh_lor.smooth 2 2)).sub ((hh_lor.smooth 1 2).pow 2)
  have hq_det₄_pos : ∀ z ∈ B,
      (h z).det = -W₄ z * q_det₄ z ∧ 0 < q_det₄ z ∧ 0 < h z 1 1 := by
    intro z hz
    have hWz : 0 < (h z 0 3) ^ 2 - h z 0 0 * h z 3 3 := by rw [← hW₄_eq z]; exact hW_pos z hz
    obtain ⟨hd, hq_p, h11_p⟩ :=
      blockDiag_q_pos_of_lorentzian4 (hh_lor.lorentzian z hz) (hh_blk z hz) hWz (h33_pos z hz)
    refine ⟨?_, hq_p, h11_p⟩
    rw [hW₄_eq z]; exact hd
  let S₄ : Vec4 → ℝ := fun z => Real.sqrt (-(h z).det)
  have hS₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) S₄ B := contDiffOn_sqrt_neg_det4 hh_lor
  have hS₄_eq : ∀ z ∈ B, S₄ z = ρ₄ z * Real.sqrt (q_det₄ z) := by
    intro z hz; dsimp only [S₄, ρ₄]
    have hnd : -(h z).det = W₄ z * q_det₄ z := by rw [(hq_det₄_pos z hz).1]; ring
    rw [hnd, Real.sqrt_mul (le_of_lt (hW_pos z hz))]
  let X₄ : Vec4 → ℝ := fun z => h z 3 3
  let ω₄ : Vec4 → ℝ := fun z => h z 0 3 / h z 3 3
  have hX₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) X₄ B := hh_lor.smooth 3 3
  have hω₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) ω₄ B :=
    (hh_lor.smooth 0 3).div (hh_lor.smooth 3 3) fun z hz => ne_of_gt (h33_pos z hz)
  have hρc_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ_c U₂ := hρ₄_cd.comp contDiff_slice12.contDiffOn hsl_maps
  have hXc_cd : ContDiffOn ℝ (⊤ : ℕ∞) X_c U₂ := hX₄_cd.comp contDiff_slice12.contDiffOn hsl_maps
  have hωc_cd : ContDiffOn ℝ (⊤ : ℕ∞) ω_c U₂ := hω₄_cd.comp contDiff_slice12.contDiffOn hsl_maps
  have hsq_qdet_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => Real.sqrt (q_det p)) U₂ := by
    intro p hp
    have hpos : 0 < q_det₄ (slice12 p) := (hq_det₄_pos (slice12 p) (hsl_maps hp)).2.1
    exact ((Real.contDiffAt_sqrt (ne_of_gt hpos)).comp p
      ((hq_det₄_cd.comp contDiff_slice12.contDiffOn hsl_maps).contDiffAt
        (hU₂_open.mem_nhds hp))).contDiffWithinAt
  have hG11_cd : ContDiffOn ℝ (⊤ : ℕ∞) G_11 U₂ :=
    ((hh_lor.smooth 2 2).comp contDiff_slice12.contDiffOn hsl_maps).div hsq_qdet_cd
      fun p hp => ne_of_gt (Real.sqrt_pos.mpr (hq_det₄_pos (slice12 p) (hsl_maps hp)).2.1)
  have hG12_cd : ContDiffOn ℝ (⊤ : ℕ∞) G_12 U₂ :=
    (((hh_lor.smooth 1 2).comp contDiff_slice12.contDiffOn hsl_maps).neg).div hsq_qdet_cd
      fun p hp => ne_of_gt (Real.sqrt_pos.mpr (hq_det₄_pos (slice12 p) (hsl_maps hp)).2.1)
  have hG22_cd : ContDiffOn ℝ (⊤ : ℕ∞) G_22 U₂ :=
    ((hh_lor.smooth 1 1).comp contDiff_slice12.contDiffOn hsl_maps).div hsq_qdet_cd
      fun p hp => ne_of_gt (Real.sqrt_pos.mpr (hq_det₄_pos (slice12 p) (hsl_maps hp)).2.1)
  have hdet_G : ∀ p ∈ U₂, G_11 p * G_22 p - (G_12 p) ^ 2 = 1 := by
    intro p hp
    have hqp : 0 < q_det p := (hq_det₄_pos (slice12 p) (hsl_maps hp)).2.1
    have hsq_ne : Real.sqrt (q_det p) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqp)
    dsimp only [G_11, G_12, G_22]; field_simp [hsq_ne]; rw [Real.sq_sqrt (le_of_lt hqp)]
    dsimp only [q_det]; ring
  have hh_sym : ∀ z ∈ B, ∀ a b : Fin 4, h z a b = h z b a := fun z hz a b => by
    have := congr_fun (congr_fun (hh_lor.lorentzian z hz).symm b) a
    simpa [Matrix.transpose_apply] using this
  have hh_det_ne : ∀ z ∈ B, (h z).det ≠ 0 :=
    fun z hz => ne_of_lt (hh_lor.lorentzian z hz).det_neg
  have hh_diff : ∀ z ∈ B, ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => h y a b) z :=
    fun z hz a b =>
      (((hh_lor.smooth a b).contDiffAt (hB_open.mem_nhds hz)).of_le one_le_coe_top).differentiableAt
        one_ne_zero
  have hp03_h : ∀ z ∈ B, ∀ a b : Fin 4,
      pderiv4 0 (fun y => h y a b) z = 0 ∧ pderiv4 3 (fun y => h y a b) z = 0 :=
    fun z hz a b =>
      pderiv4_03_zero_of_indep12
        (fun z₁ hz₁ z₂ hz₂ h1 h2 => by rw [hh_indep z₁ hz₁ z₂ hz₂ h1 h2])
        hz (hh_diff z hz a b)
  have hh_inv_eq : ∀ z ∈ B, (h z)⁻¹ = invBlockDiagMat4 (W₄ z) (q_det₄ z) (h z) := by
    intro z hz
    have h1 := blockDiag_inv_eq4 (hh_lor.lorentzian z hz).symm (hh_blk z hz)
      (ne_of_gt (by rw [← hW₄_eq z]; exact hW_pos z hz)) (ne_of_gt (hq_det₄_pos z hz).2.1)
    rw [← hW₄_eq z] at h1; exact h1
  have hA11_cd : ContDiffOn ℝ (⊤ : ℕ∞) A_11 U₂ := hρc_cd.mul hG11_cd
  have hA12_cd : ContDiffOn ℝ (⊤ : ℕ∞) A_12 U₂ := hρc_cd.mul hG12_cd
  have hA22_cd : ContDiffOn ℝ (⊤ : ℕ∞) A_22 U₂ := hρc_cd.mul hG22_cd
  have hw_diff : ∀ i : Fin 4, DifferentiableOn ℝ (w_four ρ₀ A_11 A_12 A_22 i) U₂ := by
    intro i; fin_cases i
    · exact ((hA11_cd.sub contDiffOn_const).of_le one_le_coe_top).differentiableOn one_ne_zero
    · exact ((hA22_cd.sub contDiffOn_const).of_le one_le_coe_top).differentiableOn one_ne_zero
    · exact ((contDiffOn_const.add (contDiffOn_const.mul hA12_cd)).of_le
        one_le_coe_top).differentiableOn one_ne_zero
    · exact ((contDiffOn_const.sub (contDiffOn_const.mul hA12_cd)).of_le
        one_le_coe_top).differentiableOn one_ne_zero
  intro p hp
  rw [current_conservation_iff e_four (w_four ρ₀ A_11 A_12 A_22) hU₂_open X_c u_c
      (hXc_cd.of_le two_le_coe_top) (huc_cd.of_le two_le_coe_top)
      (fun y hy => h33_pos (slice12 y) (hsl_maps hy)) hw_diff hp]
  have hA11_d : DifferentiableAt ℝ A_11 p :=
    ((hA11_cd.contDiffAt (hU₂_open.mem_nhds hp)).of_le one_le_coe_top).differentiableAt one_ne_zero
  have hA12_d : DifferentiableAt ℝ A_12 p :=
    ((hA12_cd.contDiffAt (hU₂_open.mem_nhds hp)).of_le one_le_coe_top).differentiableAt one_ne_zero
  have hA22_d : DifferentiableAt ℝ A_22 p :=
    ((hA22_cd.contDiffAt (hU₂_open.mem_nhds hp)).of_le one_le_coe_top).differentiableAt one_ne_zero
  have hXc_d : DifferentiableAt ℝ X_c p :=
    ((hXc_cd.contDiffAt (hU₂_open.mem_nhds hp)).of_le one_le_coe_top).differentiableAt one_ne_zero
  constructor
  · let z := slice12 p
    have hz : z ∈ B := hsl_maps hp
    unfold normResidual
    rw [weightedLaplacian_e_four_eq hU₂_open ρ₀ hp hA11_d hA12_d hA22_d (hXc_cd.of_le two_le_coe_top),
        w_four_quad_grad_eq, w_four_quad_grad_eq]
    have hchris_cd : ∀ a b c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => christoffel4 h w a b c) B :=
      fun a b c => contDiffOn_christoffel4 hB_open hh_lor.smooth hh_det_ne a b c
    have hchris_d : ∀ a b c : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 h w a b c) z :=
      fun a b c => (((hchris_cd a b c).contDiffAt (hB_open.mem_nhds hz)).of_le
        one_le_coe_top).differentiableAt one_ne_zero
    have hS₄_d : DifferentiableAt ℝ S₄ z :=
      ((hS₄_cd.contDiffAt (hB_open.mem_nhds hz)).of_le one_le_coe_top).differentiableAt one_ne_zero
    have hev_fl0 : (fun y => A_11 y * pderiv2_0 X_c y + A_12 y * pderiv2_1 X_c y) =ᶠ[𝓝 p]
        fun y => -2 * S₄ (slice12 y) * christoffel4 h (slice12 y) 1 3 3 := by
      filter_upwards [hU₂_open.mem_nhds hp] with y hy
      let w := slice12 y
      have hw : w ∈ B := hsl_maps hy
      have hX₄_dw : DifferentiableAt ℝ X₄ w :=
        ((hX₄_cd.contDiffAt (hB_open.mem_nhds hw)).of_le one_le_coe_top).differentiableAt one_ne_zero
      obtain ⟨hx0, hx1⟩ := pderiv2_comp_slice12 hX₄_dw
      change A_11 y * pderiv2_0 (fun v => X₄ (slice12 v)) y +
          A_12 y * pderiv2_1 (fun v => X₄ (slice12 v)) y = _
      rw [hx0, hx1]
      have hqw_pos : 0 < q_det₄ w := (hq_det₄_pos w hw).2.1
      have hsq_qw_ne : Real.sqrt (q_det₄ w) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqw_pos)
      have hqw_ne : q_det₄ w ≠ 0 := ne_of_gt hqw_pos
      dsimp only [A_11, A_12, G_11, G_12, ρ_c, q_det, X₄]
      change ρ₄ w * (h w 2 2 / Real.sqrt (q_det₄ w)) * pderiv4 1 (fun v => h v 3 3) w +
          ρ₄ w * (-h w 1 2 / Real.sqrt (q_det₄ w)) * pderiv4 2 (fun v => h v 3 3) w =
          -2 * S₄ w * christoffel4 h w 1 3 3
      unfold christoffel4
      rw [hh_inv_eq w hw, hS₄_eq w hw]
      simp only [invBlockDiagMat4, Fin.sum_univ_four, Matrix.of_apply,
        (hp03_h w hw 3 1).2, (hp03_h w hw 3 2).2,
        (hp03_h w hw 3 3).1, (hp03_h w hw 3 3).2]
      field_simp [hsq_qw_ne, hqw_ne]; rw [Real.sq_sqrt (le_of_lt hqw_pos)]; ring
    have hev_fl1 : (fun y => A_12 y * pderiv2_0 X_c y + A_22 y * pderiv2_1 X_c y) =ᶠ[𝓝 p]
        fun y => -2 * S₄ (slice12 y) * christoffel4 h (slice12 y) 2 3 3 := by
      filter_upwards [hU₂_open.mem_nhds hp] with y hy
      let w := slice12 y
      have hw : w ∈ B := hsl_maps hy
      have hX₄_dw : DifferentiableAt ℝ X₄ w :=
        ((hX₄_cd.contDiffAt (hB_open.mem_nhds hw)).of_le one_le_coe_top).differentiableAt one_ne_zero
      obtain ⟨hx0, hx1⟩ := pderiv2_comp_slice12 hX₄_dw
      change A_12 y * pderiv2_0 (fun v => X₄ (slice12 v)) y +
          A_22 y * pderiv2_1 (fun v => X₄ (slice12 v)) y = _
      rw [hx0, hx1]
      have hqw_pos : 0 < q_det₄ w := (hq_det₄_pos w hw).2.1
      have hsq_qw_ne : Real.sqrt (q_det₄ w) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqw_pos)
      have hqw_ne : q_det₄ w ≠ 0 := ne_of_gt hqw_pos
      dsimp only [A_12, A_22, G_12, G_22, ρ_c, q_det, X₄]
      change ρ₄ w * (-h w 1 2 / Real.sqrt (q_det₄ w)) * pderiv4 1 (fun v => h v 3 3) w +
          ρ₄ w * (h w 1 1 / Real.sqrt (q_det₄ w)) * pderiv4 2 (fun v => h v 3 3) w =
          -2 * S₄ w * christoffel4 h w 2 3 3
      unfold christoffel4
      rw [hh_inv_eq w hw, hS₄_eq w hw]
      simp only [invBlockDiagMat4, Fin.sum_univ_four, Matrix.of_apply,
        (hp03_h w hw 3 1).2, (hp03_h w hw 3 2).2,
        (hp03_h w hw 3 3).1, (hp03_h w hw 3 3).2]
      field_simp [hsq_qw_ne, hqw_ne]; rw [Real.sq_sqrt (le_of_lt hqw_pos)]; ring
    have hc_fl0 := directional_congr ((1 : ℝ), (0 : ℝ)) hev_fl0
    have hc_fl1 := directional_congr ((0 : ℝ), (1 : ℝ)) hev_fl1
    change pderiv2_0 _ p = pderiv2_0 (fun y => (-2 * S₄ (slice12 y) *
      christoffel4 h (slice12 y) 1 3 3)) p at hc_fl0
    change pderiv2_1 _ p = pderiv2_1 (fun y => (-2 * S₄ (slice12 y) *
      christoffel4 h (slice12 y) 2 3 3)) p at hc_fl1
    have hd_prod1 : DifferentiableAt ℝ (fun w => -2 * S₄ w * christoffel4 h w 1 3 3) z :=
      ((differentiableAt_const (-2)).fun_mul hS₄_d).fun_mul (hchris_d 1 3 3)
    have hd_prod2 : DifferentiableAt ℝ (fun w => -2 * S₄ w * christoffel4 h w 2 3 3) z :=
      ((differentiableAt_const (-2)).fun_mul hS₄_d).fun_mul (hchris_d 2 3 3)
    rw [hc_fl0, hc_fl1, (pderiv2_comp_slice12 hd_prod1).1, (pderiv2_comp_slice12 hd_prod2).2]
    have hWz_pos : 0 < W₄ z := hW_pos z hz
    have hWz_ne : W₄ z ≠ 0 := ne_of_gt hWz_pos
    have hqz_pos : 0 < q_det₄ z := (hq_det₄_pos z hz).2.1
    have hqz_ne : q_det₄ z ≠ 0 := ne_of_gt hqz_pos
    have hsq_qz_ne : Real.sqrt (q_det₄ z) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqz_pos)
    have hSz_ne : S₄ z ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr
      (hh_lor.lorentzian z hz).det_neg))
    have hp_blk : ∀ (m a b : Fin 4),
        ((a = 0 ∨ a = 3) ∧ (b = 1 ∨ b = 2)) → pderiv4 m (fun y => h y a b) z = 0 := by
      intro m a b hab
      have hev : (fun y => h y a b) =ᶠ[nhds z] fun _ => (0 : ℝ) := by
        filter_upwards [hB_open.mem_nhds hz] with w hw
        rcases hab with ⟨rfl | rfl, rfl | rfl⟩
        · exact (hh_blk w hw).1
        · exact (hh_blk w hw).2.1
        · exact (hh_blk w hw).2.2.1
        · exact (hh_blk w hw).2.2.2
      rw [pderiv4_eq_of_eventuallyEq hev m, pderiv4_const]
    have hp_sym : ∀ m a b : Fin 4,
        pderiv4 m (fun y => h y b a) z = pderiv4 m (fun y => h y a b) z := by
      intro m a b; refine pderiv4_eq_of_eventuallyEq ?_ m
      filter_upwards [hB_open.mem_nhds hz] with w hw using hh_sym w hw b a
    have hpS_trace : ∀ A_idx : Fin 4,
        pderiv4 A_idx S₄ z = S₄ z * ∑ σ : Fin 4, christoffel4 h z σ σ A_idx := by
      intro A_idx
      have hndet_pos : 0 < -(h z).det := neg_pos.mpr (hh_lor.lorentzian z hz).det_neg
      have hdet_dz : DifferentiableAt ℝ (fun w => (h w).det) z :=
        ((contDiffAt_matrix_det4 (n := 1) fun a b =>
          ((hh_lor.smooth a b).contDiffAt (hB_open.mem_nhds hz)).of_le
            one_le_coe_top).differentiableAt one_ne_zero)
      have hp_sqrt : pderiv4 A_idx S₄ z =
          pderiv4 A_idx (fun w => -(h w).det) z / (2 * S₄ z) := by
        unfold pderiv4 S₄
        rw [(hdet_dz.fun_neg.hasFDerivAt.sqrt (ne_of_gt hndet_pos)).fderiv]
        simp [div_eq_inv_mul, mul_comm]
      have hev_ndet : (fun w => -(h w).det) =ᶠ[nhds z] fun w => W₄ w * q_det₄ w := by
        filter_upwards [hB_open.mem_nhds hz] with w hw
        rw [(hq_det₄_pos w hw).1]; ring
      have hW₄_dz : DifferentiableAt ℝ W₄ z :=
        ((hW₄_cd.contDiffAt (hB_open.mem_nhds hz)).of_le one_le_coe_top).differentiableAt one_ne_zero
      have hq₄_dz : DifferentiableAt ℝ q_det₄ z :=
        ((hq_det₄_cd.contDiffAt (hB_open.mem_nhds hz)).of_le one_le_coe_top).differentiableAt one_ne_zero
      have hp_W4 : pderiv4 A_idx W₄ z =
          2 * h z 0 3 * pderiv4 A_idx (fun w => h w 0 3) z -
          (pderiv4 A_idx (fun w => h w 0 0) z * h z 3 3 +
           h z 0 0 * pderiv4 A_idx (fun w => h w 3 3) z) := by
        have hfn : W₄ = fun w => h w 0 3 * h w 0 3 - h w 0 0 * h w 3 3 := by
          ext w; rw [hW₄_eq w]; ring
        rw [hfn, pderiv4_sub ((hh_diff z hz 0 3).fun_mul (hh_diff z hz 0 3))
              ((hh_diff z hz 0 0).fun_mul (hh_diff z hz 3 3)) A_idx,
            pderiv4_mul (hh_diff z hz 0 3) (hh_diff z hz 0 3) A_idx,
            pderiv4_mul (hh_diff z hz 0 0) (hh_diff z hz 3 3) A_idx]
        ring
      have hp_q4 : pderiv4 A_idx q_det₄ z =
          pderiv4 A_idx (fun w => h w 1 1) z * h z 2 2 +
          h z 1 1 * pderiv4 A_idx (fun w => h w 2 2) z -
          2 * h z 1 2 * pderiv4 A_idx (fun w => h w 1 2) z := by
        have hfn : q_det₄ = fun w => h w 1 1 * h w 2 2 - h w 1 2 * h w 1 2 := by
          ext w; dsimp [q_det₄]; ring
        rw [hfn, pderiv4_sub ((hh_diff z hz 1 1).fun_mul (hh_diff z hz 2 2))
              ((hh_diff z hz 1 2).fun_mul (hh_diff z hz 1 2)) A_idx,
            pderiv4_mul (hh_diff z hz 1 1) (hh_diff z hz 2 2) A_idx,
            pderiv4_mul (hh_diff z hz 1 2) (hh_diff z hz 1 2) A_idx]
        ring
      have hSz_sq : (S₄ z) ^ 2 = W₄ z * q_det₄ z := by
        dsimp [S₄]
        have h1 : -(h z).det = W₄ z * q_det₄ z := by rw [(hq_det₄_pos z hz).1]; ring
        rw [h1, Real.sq_sqrt (le_of_lt (mul_pos hWz_pos hqz_pos))]
      rw [hp_sqrt, pderiv4_eq_of_eventuallyEq hev_ndet A_idx,
          pderiv4_mul hW₄_dz hq₄_dz A_idx, hp_W4, hp_q4]
      unfold christoffel4; rw [hh_inv_eq z hz]
      fin_cases A_idx <;>
      ( simp only [invBlockDiagMat4, Fin.sum_univ_four, Matrix.of_apply,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          hp_sym 0 1 0, hp_sym 0 2 0, hp_sym 0 3 0, hp_sym 0 2 1, hp_sym 0 3 1, hp_sym 0 3 2,
          hp_sym 1 1 0, hp_sym 1 2 0, hp_sym 1 3 0, hp_sym 1 2 1, hp_sym 1 3 1, hp_sym 1 3 2,
          hp_sym 2 1 0, hp_sym 2 2 0, hp_sym 2 3 0, hp_sym 2 2 1, hp_sym 2 3 1, hp_sym 2 3 2,
          hp_sym 3 1 0, hp_sym 3 2 0, hp_sym 3 3 0, hp_sym 3 2 1, hp_sym 3 3 1, hp_sym 3 3 2]
        field_simp [hSz_ne, hWz_ne, hqz_ne]; rw [hSz_sq]; ring )
    have hchris_indep : ∀ a b c : Fin 4, ∀ z₁ ∈ B, ∀ z₂ ∈ B,
        z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → christoffel4 h z₁ a b c = christoffel4 h z₂ a b c := by
      intro a b c z₁ hz₁ z₂ hz₂ e1 e2
      have hhz : h z₁ = h z₂ := hh_indep z₁ hz₁ z₂ hz₂ e1 e2
      have hpd : ∀ m p1 q1 : Fin 4,
          pderiv4 m (fun y => h y p1 q1) z₁ = pderiv4 m (fun y => h y p1 q1) z₂ :=
        fun m p1 q1 => pderiv4_indep12_of_indep12
          (fun w₁ hw₁ w₂ hw₂ s1 s2 => by rw [hh_indep w₁ hw₁ w₂ hw₂ s1 s2])
          (fun w hw => hh_diff w hw p1 q1) m hz₁ hz₂ e1 e2
      unfold christoffel4; rw [hhz]; simp_rw [hpd]
    have hp03_chris : ∀ a b c : Fin 4,
        pderiv4 0 (fun w => christoffel4 h w a b c) z = 0 ∧
        pderiv4 3 (fun w => christoffel4 h w a b c) z = 0 :=
      fun a b c => pderiv4_03_zero_of_indep12 (hchris_indep a b c) hz (hchris_d a b c)
    have hchris_033 : christoffel4 h z 0 3 3 = 0 ∧ christoffel4 h z 3 3 3 = 0 := by
      constructor <;>
        (unfold christoffel4; rw [hh_inv_eq z hz];
         simp [invBlockDiagMat4, Fin.sum_univ_four,
           (hp03_h z hz 3 0).2, (hp03_h z hz 3 3).1, (hp03_h z hz 3 3).2])
    have hric33 : pderiv4 1 (fun w => christoffel4 h w 1 3 3) z +
        pderiv4 2 (fun w => christoffel4 h w 2 3 3) z +
        (∑ σ : Fin 4, christoffel4 h z σ σ 1) * christoffel4 h z 1 3 3 +
        (∑ σ : Fin 4, christoffel4 h z σ σ 2) * christoffel4 h z 2 3 3 =
        ∑ σ : Fin 4, ∑ τ : Fin 4, christoffel4 h z σ 3 τ * christoffel4 h z τ σ 3 := by
      have h0 := hric_33 z hz
      unfold ricci4 riemann4 at h0
      simp only [Fin.sum_univ_four,
        (hp03_chris 0 3 3).1, (hp03_chris 3 3 3).2,
        (hp03_chris 0 0 3).2, (hp03_chris 1 1 3).2, (hp03_chris 2 2 3).2,
        hchris_033.1, hchris_033.2] at h0
      simp only [Fin.sum_univ_four, hchris_033.1, hchris_033.2]
      linarith
    rw [pderiv4_mul ((differentiableAt_const (-2)).fun_mul hS₄_d) (hchris_d 1 3 3) 1,
        pderiv4_mul ((differentiableAt_const (-2)).fun_mul hS₄_d) (hchris_d 2 3 3) 2,
        pderiv4_const_mul hS₄_d (-2) 1, pderiv4_const_mul hS₄_d (-2) 2,
        hpS_trace 1, hpS_trace 2]
    have hlap_eq :
        ((-2 * (S₄ z * ∑ σ : Fin 4, christoffel4 h z σ σ 1)) * christoffel4 h z 1 3 3 +
         (-2 * S₄ z) * pderiv4 1 (fun w => christoffel4 h w 1 3 3) z) +
        ((-2 * (S₄ z * ∑ σ : Fin 4, christoffel4 h z σ σ 2)) * christoffel4 h z 2 3 3 +
         (-2 * S₄ z) * pderiv4 2 (fun w => christoffel4 h w 2 3 3) z) =
        -2 * S₄ z * (∑ σ : Fin 4, ∑ τ : Fin 4,
          christoffel4 h z σ 3 τ * christoffel4 h z τ σ 3) := by
      linear_combination (-2 * S₄ z) * hric33
    rw [hlap_eq]
    have hX₄_dz : DifferentiableAt ℝ X₄ z :=
      ((hX₄_cd.contDiffAt (hB_open.mem_nhds hz)).of_le one_le_coe_top).differentiableAt one_ne_zero
    obtain ⟨hx_p0, hx_p1⟩ := pderiv2_comp_slice12 hX₄_dz
    have hω₄_dz : DifferentiableAt ℝ ω₄ z :=
      ((hω₄_cd.contDiffAt (hB_open.mem_nhds hz)).of_le one_le_coe_top).differentiableAt one_ne_zero
    obtain ⟨hω_p0, hω_p1⟩ := pderiv2_comp_slice12 hω₄_dz
    have h33_ne : h z 3 3 ≠ 0 := ne_of_gt (h33_pos z hz)
    have hp_ω4 : ∀ m : Fin 4,
        (h z 3 3) ^ 2 * pderiv4 m ω₄ z =
          h z 3 3 * pderiv4 m (fun w => h w 0 3) z -
          h z 0 3 * pderiv4 m (fun w => h w 3 3) z := by
      intro m
      have hev : (fun w => h w 3 3 * ω₄ w) =ᶠ[nhds z] fun w => h w 0 3 := by
        filter_upwards [hB_open.mem_nhds hz] with w hw
        dsimp [ω₄]; exact mul_div_cancel₀ _ (ne_of_gt (h33_pos w hw))
      have hd := pderiv4_eq_of_eventuallyEq hev m
      rw [pderiv4_mul (hh_diff z hz 3 3) hω₄_dz m] at hd
      dsimp only [ω₄] at hd; field_simp [h33_ne] at hd ⊢; linarith
    obtain ⟨hcr0, hcr1⟩ := hu_cr p hp
    change A_11 p * pderiv2_0 u_c p + A_12 p * pderiv2_1 u_c p =
      -ε_jac * (h z 3 3) ^ 2 * pderiv2_1 (fun y => ω₄ (slice12 y)) p at hcr0
    change A_12 p * pderiv2_0 u_c p + A_22 p * pderiv2_1 u_c p =
      ε_jac * (h z 3 3) ^ 2 * pderiv2_0 (fun y => ω₄ (slice12 y)) p at hcr1
    rw [hω_p1] at hcr0; rw [hω_p0] at hcr1
    have hcr0' : A_11 p * pderiv2_0 u_c p + A_12 p * pderiv2_1 u_c p =
        -ε_jac * (h z 3 3 * pderiv4 2 (fun w => h w 0 3) z -
                  h z 0 3 * pderiv4 2 (fun w => h w 3 3) z) := by
      linear_combination hcr0 - ε_jac * hp_ω4 2
    have hcr1' : A_12 p * pderiv2_0 u_c p + A_22 p * pderiv2_1 u_c p =
        ε_jac * (h z 3 3 * pderiv4 1 (fun w => h w 0 3) z -
                 h z 0 3 * pderiv4 1 (fun w => h w 3 3) z) := by
      linear_combination hcr1 + ε_jac * hp_ω4 1
    have hdet_A : A_11 p * A_22 p - (A_12 p) ^ 2 = W₄ z := by
      have hdetG := hdet_G p hp
      have hρ_sq : (ρ_c p) ^ 2 = W₄ z := Real.sq_sqrt (le_of_lt hWz_pos)
      calc A_11 p * A_22 p - (A_12 p) ^ 2
          = (ρ_c p) ^ 2 * (G_11 p * G_22 p - (G_12 p) ^ 2) := by dsimp [A_11, A_12, A_22]; ring
        _ = W₄ z := by rw [hdetG, mul_one, hρ_sq]
    have hu_quad_W :
        W₄ z * (A_11 p * (pderiv2_0 u_c p) ^ 2 +
                2 * A_12 p * pderiv2_0 u_c p * pderiv2_1 u_c p +
                A_22 p * (pderiv2_1 u_c p) ^ 2) =
        A_22 p * (h z 3 3 * pderiv4 2 (fun w => h w 0 3) z -
                  h z 0 3 * pderiv4 2 (fun w => h w 3 3) z) ^ 2 +
        2 * A_12 p *
          (h z 3 3 * pderiv4 2 (fun w => h w 0 3) z -
           h z 0 3 * pderiv4 2 (fun w => h w 3 3) z) *
          (h z 3 3 * pderiv4 1 (fun w => h w 0 3) z -
           h z 0 3 * pderiv4 1 (fun w => h w 3 3) z) +
        A_11 p * (h z 3 3 * pderiv4 1 (fun w => h w 0 3) z -
                  h z 0 3 * pderiv4 1 (fun w => h w 3 3) z) ^ 2 := by
      have halg :
          (A_11 p * A_22 p - (A_12 p) ^ 2) *
            (A_11 p * (pderiv2_0 u_c p) ^ 2 +
             2 * A_12 p * pderiv2_0 u_c p * pderiv2_1 u_c p +
             A_22 p * (pderiv2_1 u_c p) ^ 2) =
          A_22 p * (A_11 p * pderiv2_0 u_c p + A_12 p * pderiv2_1 u_c p) ^ 2 -
          2 * A_12 p * (A_11 p * pderiv2_0 u_c p + A_12 p * pderiv2_1 u_c p) *
            (A_12 p * pderiv2_0 u_c p + A_22 p * pderiv2_1 u_c p) +
          A_11 p * (A_12 p * pderiv2_0 u_c p + A_22 p * pderiv2_1 u_c p) ^ 2 := by ring
      rw [← hdet_A, halg, hcr0', hcr1']
      linear_combination
        (A_22 p * (h z 3 3 * pderiv4 2 (fun w => h w 0 3) z -
                   h z 0 3 * pderiv4 2 (fun w => h w 3 3) z) ^ 2 +
         2 * A_12 p *
           (h z 3 3 * pderiv4 2 (fun w => h w 0 3) z -
            h z 0 3 * pderiv4 2 (fun w => h w 3 3) z) *
           (h z 3 3 * pderiv4 1 (fun w => h w 0 3) z -
            h z 0 3 * pderiv4 1 (fun w => h w 3 3) z) +
         A_11 p * (h z 3 3 * pderiv4 1 (fun w => h w 0 3) z -
                   h z 0 3 * pderiv4 1 (fun w => h w 3 3) z) ^ 2) * hε_sq
    have hu_quad_eq :
        A_11 p * (pderiv2_0 u_c p) ^ 2 +
        2 * A_12 p * pderiv2_0 u_c p * pderiv2_1 u_c p +
        A_22 p * (pderiv2_1 u_c p) ^ 2 =
        (A_22 p * (h z 3 3 * pderiv4 2 (fun w => h w 0 3) z -
                   h z 0 3 * pderiv4 2 (fun w => h w 3 3) z) ^ 2 +
         2 * A_12 p *
           (h z 3 3 * pderiv4 2 (fun w => h w 0 3) z -
            h z 0 3 * pderiv4 2 (fun w => h w 3 3) z) *
           (h z 3 3 * pderiv4 1 (fun w => h w 0 3) z -
            h z 0 3 * pderiv4 1 (fun w => h w 3 3) z) +
         A_11 p * (h z 3 3 * pderiv4 1 (fun w => h w 0 3) z -
                   h z 0 3 * pderiv4 1 (fun w => h w 3 3) z) ^ 2) / W₄ z := by
      rw [eq_div_iff hWz_ne, mul_comm]; exact hu_quad_W
    rw [hu_quad_eq]
    change h z 3 3 * _ -
        (A_11 p * (pderiv2_0 (fun y => X₄ (slice12 y)) p) ^ 2 +
         2 * A_12 p * pderiv2_0 (fun y => X₄ (slice12 y)) p *
           pderiv2_1 (fun y => X₄ (slice12 y)) p +
         A_22 p * (pderiv2_1 (fun y => X₄ (slice12 y)) p) ^ 2) + _ = 0
    rw [hx_p0, hx_p1]
    dsimp only [A_11, A_12, A_22, G_11, G_12, G_22, ρ_c, q_det, X₄]
    change h z 3 3 * (-2 * S₄ z * ∑ σ : Fin 4, ∑ τ : Fin 4,
        christoffel4 h z σ 3 τ * christoffel4 h z τ σ 3) -
      (ρ₄ z * (h z 2 2 / Real.sqrt (q_det₄ z)) * (pderiv4 1 (fun v => h v 3 3) z) ^ 2 +
       2 * (ρ₄ z * (-h z 1 2 / Real.sqrt (q_det₄ z))) *
         pderiv4 1 (fun v => h v 3 3) z * pderiv4 2 (fun v => h v 3 3) z +
       ρ₄ z * (h z 1 1 / Real.sqrt (q_det₄ z)) * (pderiv4 2 (fun v => h v 3 3) z) ^ 2) +
      (ρ₄ z * (h z 1 1 / Real.sqrt (q_det₄ z)) *
         (h z 3 3 * pderiv4 2 (fun w => h w 0 3) z -
          h z 0 3 * pderiv4 2 (fun w => h w 3 3) z) ^ 2 +
       2 * (ρ₄ z * (-h z 1 2 / Real.sqrt (q_det₄ z))) *
         (h z 3 3 * pderiv4 2 (fun w => h w 0 3) z -
          h z 0 3 * pderiv4 2 (fun w => h w 3 3) z) *
         (h z 3 3 * pderiv4 1 (fun w => h w 0 3) z -
          h z 0 3 * pderiv4 1 (fun w => h w 3 3) z) +
       ρ₄ z * (h z 2 2 / Real.sqrt (q_det₄ z)) *
         (h z 3 3 * pderiv4 1 (fun w => h w 0 3) z -
          h z 0 3 * pderiv4 1 (fun w => h w 3 3) z) ^ 2) / W₄ z = 0
    unfold christoffel4
    rw [hh_inv_eq z hz, hS₄_eq z hz]
    have hp0_all : ∀ a b : Fin 4, pderiv4 0 (fun w => h w a b) z = 0 :=
      fun a b => (hp03_h z hz a b).1
    have hp3_all : ∀ a b : Fin 4, pderiv4 3 (fun w => h w a b) z = 0 :=
      fun a b => (hp03_h z hz a b).2
    simp only [invBlockDiagMat4, Fin.sum_univ_four, Matrix.of_apply, hp0_all, hp3_all,
      hp_sym 1 3 0, hp_sym 2 3 0,
      hp_sym 1 3 1, hp_sym 2 3 1, hp_sym 1 3 2, hp_sym 2 3 2,
      hp_blk 1 3 1 ⟨Or.inr rfl, Or.inl rfl⟩, hp_blk 1 3 2 ⟨Or.inr rfl, Or.inr rfl⟩,
      hp_blk 2 3 1 ⟨Or.inr rfl, Or.inl rfl⟩, hp_blk 2 3 2 ⟨Or.inr rfl, Or.inr rfl⟩]
    field_simp [hWz_ne, hqz_ne, hsq_qz_ne]
    rw [Real.sq_sqrt (le_of_lt hqz_pos), hW₄_eq z]; ring
  · rw [twistResidual_e_four_eq hU₂_open ρ₀ hp hA11_d hA12_d hA22_d hXc_d
          (ne_of_gt (h33_pos (slice12 p) (hsl_maps hp))) (huc_cd.of_le two_le_coe_top)]
    have hev0 : (fun y => (A_11 y * pderiv2_0 u_c y + A_12 y * pderiv2_1 u_c y) /
        (X_c y) ^ 2) =ᶠ[𝓝 p] fun y => (-ε_jac) * pderiv2_1 ω_c y := by
      filter_upwards [hU₂_open.mem_nhds hp] with y hy
      rw [(hu_cr y hy).1]
      have hne : X_c y ≠ 0 := ne_of_gt (h33_pos (slice12 y) (hsl_maps hy))
      field_simp [hne]
    have hev1 : (fun y => (A_12 y * pderiv2_0 u_c y + A_22 y * pderiv2_1 u_c y) /
        (X_c y) ^ 2) =ᶠ[𝓝 p] fun y => ε_jac * pderiv2_0 ω_c y := by
      filter_upwards [hU₂_open.mem_nhds hp] with y hy
      rw [(hu_cr y hy).2]
      have hne : X_c y ≠ 0 := ne_of_gt (h33_pos (slice12 y) (hsl_maps hy))
      field_simp [hne]
    have hc0 := directional_congr ((1 : ℝ), (0 : ℝ)) hev0
    have hc1 := directional_congr ((0 : ℝ), (1 : ℝ)) hev1
    have hω_ca : ContDiffAt ℝ 2 ω_c p :=
      (hωc_cd.of_le two_le_coe_top).contDiffAt (hU₂_open.mem_nhds hp)
    have hω0_d : DifferentiableAt ℝ (pderiv2_0 ω_c) p :=
      (directional_contDiffAt (n := 1) ((1 : ℝ), (0 : ℝ)) hω_ca).differentiableAt one_ne_zero
    have hω1_d : DifferentiableAt ℝ (pderiv2_1 ω_c) p :=
      (directional_contDiffAt (n := 1) ((0 : ℝ), (1 : ℝ)) hω_ca).differentiableAt one_ne_zero
    rw [directional_mul_real ((1 : ℝ), (0 : ℝ)) (differentiableAt_const (-ε_jac)) hω1_d,
        directional_const, zero_mul, zero_add] at hc0
    rw [directional_mul_real ((0 : ℝ), (1 : ℝ)) (differentiableAt_const ε_jac) hω0_d,
        directional_const, zero_mul, zero_add] at hc1
    change pderiv2_0 _ p = (-ε_jac) * pderiv2_0 (pderiv2_1 ω_c) p at hc0
    change pderiv2_1 _ p = ε_jac * pderiv2_1 (pderiv2_0 ω_c) p at hc1
    rw [hc0, hc1, ← pderiv2_comm hω_ca]; ring

/-- In a normalized `LocalCircularBlockChart4 S A q₀`, the meridional `(1, 2)` slice potentials
`ρ_c, z_c, X_c, u_c, ω_c` satisfy:
1. Conjugate Weyl equations linking `(ρ_c, z_c)` with sign `ε_s = D_out.ε_z * C.ε_jac`,
2. First-order frame-dragging Cauchy–Riemann equations linking `u_c` and `ω_c = h_{03} / h_{33}`,
3. Exact 4-direction Ernst matrix-current conservation
   `weightedDivergence e_four (w_four ρ₀ A_11 A_12 A_22) (current e_four X_c u_c) p = 0`. -/
theorem localCircular_slice_ernst_and_cauchy_riemann4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {q₀ : Vec3} (C : LocalCircularBlockChart4 S A q₀)
    (ρ₀ : ℝ) :
    let h : Sym2Field4 := pullbackSym2_4 C.Ψ S.toExterior.g
    let U₂ : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) C.δ
    let W_c : ℝ × ℝ → ℝ := fun p =>
      orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h (slice12 p)
    let ρ_c : ℝ × ℝ → ℝ := fun p => Real.sqrt (W_c p)
    let z_c : ℝ × ℝ → ℝ := fun p => W_pot.z_Weyl (spatialProj4 (C.Ψ (slice12 p)))
    let X_c : ℝ × ℝ → ℝ := fun p => h (slice12 p) 3 3
    let u_c : ℝ × ℝ → ℝ := fun p => G_tw.u₃ (spatialProj4 (C.Ψ (slice12 p)))
    let ω_c : ℝ × ℝ → ℝ := fun p => h (slice12 p) 0 3 / h (slice12 p) 3 3
    let q_det : ℝ × ℝ → ℝ := fun p =>
      h (slice12 p) 1 1 * h (slice12 p) 2 2 - (h (slice12 p) 1 2) ^ 2
    let G_11 : ℝ × ℝ → ℝ := fun p => h (slice12 p) 2 2 / Real.sqrt (q_det p)
    let G_12 : ℝ × ℝ → ℝ := fun p => -h (slice12 p) 1 2 / Real.sqrt (q_det p)
    let G_22 : ℝ × ℝ → ℝ := fun p => h (slice12 p) 1 1 / Real.sqrt (q_det p)
    let A_11 : ℝ × ℝ → ℝ := fun p => ρ_c p * G_11 p
    let A_12 : ℝ × ℝ → ℝ := fun p => ρ_c p * G_12 p
    let A_22 : ℝ × ℝ → ℝ := fun p => ρ_c p * G_22 p
    ContDiffOn ℝ (⊤ : ℕ∞) ρ_c U₂ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) z_c U₂ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) X_c U₂ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) u_c U₂ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) ω_c U₂ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) G_11 U₂ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) G_12 U₂ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) G_22 U₂ ∧
    (∀ p ∈ U₂, 0 < ρ_c p ∧ 0 < X_c p ∧ 0 < q_det p ∧ G_11 p * G_22 p - (G_12 p) ^ 2 = 1) ∧
    (∀ p ∈ U₂,
      pderiv2_0 z_c p =
        (D_out.ε_z * C.ε_jac) * (G_12 p * pderiv2_0 ρ_c p + G_22 p * pderiv2_1 ρ_c p) ∧
      pderiv2_1 z_c p =
        -(D_out.ε_z * C.ε_jac) * (G_11 p * pderiv2_0 ρ_c p + G_12 p * pderiv2_1 ρ_c p)) ∧
    (∀ p ∈ U₂,
      A_11 p * pderiv2_0 u_c p + A_12 p * pderiv2_1 u_c p =
        -C.ε_jac * (X_c p) ^ 2 * pderiv2_1 ω_c p ∧
      A_12 p * pderiv2_0 u_c p + A_22 p * pderiv2_1 u_c p =
        C.ε_jac * (X_c p) ^ 2 * pderiv2_0 ω_c p) ∧
    (∀ p ∈ U₂,
      weightedDivergence e_four (w_four ρ₀ A_11 A_12 A_22) (current e_four X_c u_c) p = 0) := by
  intro h U₂ W_c ρ_c z_c X_c u_c ω_c q_det G_11 G_12 G_22 A_11 A_12 A_22
  let S₀ := S.toExterior
  let B := openBox4 C.δ
  have hB_open : IsOpen B := isOpen_openBox4_chart C.δ
  have hU₂_open : IsOpen U₂ := Metric.isOpen_ball
  let e₀ : VecField4 := fun _ => basisVec4 0
  let e₃ : VecField4 := fun _ => basisVec4 3
  have hsl_maps : MapsTo slice12 U₂ B := fun p hp => slice12_mem_openBox4 C.δ_pos hp
  -- 1. `4D` smooth fields on `B = openBox4 C.δ`:
  let W₄ : Vec4 → ℝ := orbitAreaInvariant4 e₀ e₃ h
  have hW₄_eq : ∀ z : Vec4, W₄ z = (h z 0 3) ^ 2 - h z 0 0 * h z 3 3 := by
    intro z; unfold W₄ orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4 e₀ e₃
    simp [basisVec4_apply]
  have hW₄_pos : ∀ z ∈ B, 0 < W₄ z := C.orbit_area_pos
  have hW₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) W₄ B := by
    have hfn : W₄ = fun z => (h z 0 3) ^ 2 - h z 0 0 * h z 3 3 := funext hW₄_eq
    rw [hfn]; exact ((C.metric_lor.smooth 0 3).pow 2).sub
      ((C.metric_lor.smooth 0 0).mul (C.metric_lor.smooth 3 3))
  let ρ₄ : Vec4 → ℝ := fun z => Real.sqrt (W₄ z)
  have hρ₄_pos : ∀ z ∈ B, 0 < ρ₄ z := fun z hz => Real.sqrt_pos.mpr (hW₄_pos z hz)
  have hρ₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ₄ B := fun z hz =>
    ((Real.contDiffAt_sqrt (ne_of_gt (hW₄_pos z hz))).comp z
      ((hW₄_cd.contDiffAt (hB_open.mem_nhds hz)))).contDiffWithinAt
  let q_det₄ : Vec4 → ℝ := fun z => h z 1 1 * h z 2 2 - (h z 1 2) ^ 2
  have hq_det₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) q_det₄ B :=
    ((C.metric_lor.smooth 1 1).mul (C.metric_lor.smooth 2 2)).sub
      ((C.metric_lor.smooth 1 2).pow 2)
  have hq_det₄_pos : ∀ z ∈ B,
      (h z).det = -W₄ z * q_det₄ z ∧ 0 < q_det₄ z ∧ 0 < h z 1 1 := by
    intro z hz
    have hWz : 0 < (h z 0 3) ^ 2 - h z 0 0 * h z 3 3 := by
      rw [← hW₄_eq z]; exact hW₄_pos z hz
    obtain ⟨hd, hq_p, h11_p⟩ :=
      blockDiag_q_pos_of_lorentzian4 (C.metric_lor.lorentzian z hz) (C.metric_block z hz)
        hWz (C.axial_norm_pos z hz)
    refine ⟨?_, hq_p, h11_p⟩
    rw [hW₄_eq z]
    exact hd
  let S₄ : Vec4 → ℝ := fun z => Real.sqrt (-(h z).det)
  have hS₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) S₄ B := contDiffOn_sqrt_neg_det4 C.metric_lor
  have hS₄_eq : ∀ z ∈ B, S₄ z = ρ₄ z * Real.sqrt (q_det₄ z) := by
    intro z hz
    dsimp only [S₄, ρ₄]
    have hnd : -(h z).det = W₄ z * q_det₄ z := by
      rw [(hq_det₄_pos z hz).1]; ring
    rw [hnd, Real.sqrt_mul (le_of_lt (hW₄_pos z hz))]
  have hΨ_maps_Wball' : MapsTo (fun z => spatialProj4 (C.Ψ z)) B W_pot.W_ball' :=
    fun z hz => W_pot.Q_sub_W_ball' (C.Ψ_maps hz)
  have hΨ_maps_Wball : MapsTo (fun z => spatialProj4 (C.Ψ z)) B E_col.W_ball :=
    fun z hz => E_col.Q_sub_W_ball (C.Ψ_maps hz)
  let z₄ : Vec4 → ℝ := fun z => W_pot.z_Weyl (spatialProj4 (C.Ψ z))
  let u₄ : Vec4 → ℝ := fun z => G_tw.u₃ (spatialProj4 (C.Ψ z))
  let X₄ : Vec4 → ℝ := fun z => h z 3 3
  let ω₄ : Vec4 → ℝ := fun z => h z 0 3 / h z 3 3
  have hspΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => spatialProj4 (C.Ψ z)) B :=
    contDiff_spatialProj4.comp_contDiffOn C.Ψ_smooth
  have hz₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) z₄ B :=
    W_pot.z_Weyl_smooth.comp hspΨ_cd hΨ_maps_Wball'
  have hu₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) u₄ B :=
    G_tw.u₃_smooth.comp hspΨ_cd hΨ_maps_Wball
  have hX₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) X₄ B := C.metric_lor.smooth 3 3
  have hω₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) ω₄ B :=
    (C.metric_lor.smooth 0 3).div (C.metric_lor.smooth 3 3)
      fun z hz => ne_of_gt (C.axial_norm_pos z hz)
  -- 2. Smoothness and positivity on `U₂`:
  have hρc_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ_c U₂ := hρ₄_cd.comp contDiff_slice12.contDiffOn hsl_maps
  have hzc_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_c U₂ := hz₄_cd.comp contDiff_slice12.contDiffOn hsl_maps
  have hXc_cd : ContDiffOn ℝ (⊤ : ℕ∞) X_c U₂ := hX₄_cd.comp contDiff_slice12.contDiffOn hsl_maps
  have huc_cd : ContDiffOn ℝ (⊤ : ℕ∞) u_c U₂ := hu₄_cd.comp contDiff_slice12.contDiffOn hsl_maps
  have hωc_cd : ContDiffOn ℝ (⊤ : ℕ∞) ω_c U₂ := hω₄_cd.comp contDiff_slice12.contDiffOn hsl_maps
  have hsq_qdet_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => Real.sqrt (q_det p)) U₂ := by
    intro p hp
    have hpos : 0 < q_det₄ (slice12 p) := (hq_det₄_pos (slice12 p) (hsl_maps hp)).2.1
    exact ((Real.contDiffAt_sqrt (ne_of_gt hpos)).comp p
      ((hq_det₄_cd.comp contDiff_slice12.contDiffOn hsl_maps).contDiffAt
        (hU₂_open.mem_nhds hp))).contDiffWithinAt
  have hG11_cd : ContDiffOn ℝ (⊤ : ℕ∞) G_11 U₂ :=
    ((C.metric_lor.smooth 2 2).comp contDiff_slice12.contDiffOn hsl_maps).div hsq_qdet_cd
      fun p hp => ne_of_gt (Real.sqrt_pos.mpr (hq_det₄_pos (slice12 p) (hsl_maps hp)).2.1)
  have hG12_cd : ContDiffOn ℝ (⊤ : ℕ∞) G_12 U₂ :=
    (((C.metric_lor.smooth 1 2).comp contDiff_slice12.contDiffOn hsl_maps).neg).div hsq_qdet_cd
      fun p hp => ne_of_gt (Real.sqrt_pos.mpr (hq_det₄_pos (slice12 p) (hsl_maps hp)).2.1)
  have hG22_cd : ContDiffOn ℝ (⊤ : ℕ∞) G_22 U₂ :=
    ((C.metric_lor.smooth 1 1).comp contDiff_slice12.contDiffOn hsl_maps).div hsq_qdet_cd
      fun p hp => ne_of_gt (Real.sqrt_pos.mpr (hq_det₄_pos (slice12 p) (hsl_maps hp)).2.1)
  have hpos_props : ∀ p ∈ U₂,
      0 < ρ_c p ∧ 0 < X_c p ∧ 0 < q_det p ∧ G_11 p * G_22 p - (G_12 p) ^ 2 = 1 := by
    intro p hp
    have hz : slice12 p ∈ B := hsl_maps hp
    have hqp : 0 < q_det p := (hq_det₄_pos (slice12 p) hz).2.1
    have hsq_ne : Real.sqrt (q_det p) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqp)
    refine ⟨hρ₄_pos (slice12 p) hz, C.axial_norm_pos (slice12 p) hz, hqp, ?_⟩
    dsimp only [G_11, G_12, G_22]
    field_simp [hsq_ne]
    rw [Real.sq_sqrt (le_of_lt hqp)]
    dsimp only [q_det]; ring
  -- 3. Pullback of Weyl conjugate 1-form and axial twist 1-form on `B`:
  have hUext_open : IsOpen (stationaryCylinder4 E_col.W_ext) :=
    isOpen_stationaryCylinder4 E_col.W_ext_open
  have hUext_sub_Ω : stationaryCylinder4 E_col.W_ext ⊆ stationaryCylinder4 S₀.Ω₃ :=
    stationaryCylinder4_mono E_col.W_ext_sub_Ω₃
  have hg_Uext : IsSmoothLorentzianMetric4 S₀.g (stationaryCylinder4 E_col.W_ext) :=
    { open_domain := hUext_open
      smooth := fun μ ν => (S₀.vacuum.smooth μ ν).mono hUext_sub_Ω
      lorentzian := fun x hx => S₀.vacuum.lorentzian x (hUext_sub_Ω hx) }
  have hQ_sub_Wext : S₀.Q ⊆ E_col.W_ext := by
    rw [E_col.W_ext_eq]; exact Set.subset_union_right
  have hΨ_maps_Uext : MapsTo C.Ψ B (stationaryCylinder4 E_col.W_ext) :=
    fun z hz => hQ_sub_Wext (C.Ψ_maps hz)
  have hpush_Zext : ∀ z ∈ B, (jacobianMat4 C.Ψ z).mulVec (e₃ z) = E_col.Z_ext (C.Ψ z) := by
    intro z hz
    rw [E_col.agrees_Z_on_Q (C.Ψ z) (C.Ψ_maps hz)]
    exact C.push_axial z hz
  have hε_jac_sq : C.ε_jac ^ 2 = 1 := by rcases C.ε_jac_cases with h1 | h1 <;> simp [h1]
  have hzW_4d_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => W_pot.z_Weyl (spatialProj4 x)) (stationaryCylinder4 W_pot.W_ball') :=
    W_pot.z_Weyl_smooth.comp
      (s := stationaryCylinder4 W_pot.W_ball') (t := W_pot.W_ball')
      contDiff_spatialProj4.contDiffOn (fun _ hx => hx)
  have hp_z4 : ∀ z ∈ B, ∀ a : Fin 4,
      pderiv4 a z₄ z = D_out.ε_z * C.ε_jac * weylConjugateOneForm4 h e₀ e₃ z a := by
    intro z hz a
    have hΨ_d : DifferentiableAt ℝ C.Ψ z :=
      ((C.Ψ_smooth.contDiffAt (hB_open.mem_nhds hz)).of_le one_le_coe_top).differentiableAt
        one_ne_zero
    have hzW_4d_d : DifferentiableAt ℝ (fun x : Vec4 => W_pot.z_Weyl (spatialProj4 x)) (C.Ψ z) :=
      ((hzW_4d_cd.contDiffAt ((isOpen_stationaryCylinder4 W_pot.W_ball'_open).mem_nhds
        (hΨ_maps_Wball' hz))).of_le one_le_coe_top).differentiableAt one_ne_zero
    have hW_slice_pos : 0 < orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g
        (spacetimePoint4 0 (spatialProj4 (C.Ψ z))) := by
      have hx_E : C.Ψ z ∈ S₀.exteriorDomain := C.Ψ_maps hz
      have hx0_E : spacetimePoint4 0 (spatialProj4 (C.Ψ z)) ∈ S₀.exteriorDomain := hx_E
      have heq_Z : E_col.Z_ext (spacetimePoint4 0 (spatialProj4 (C.Ψ z))) =
          A.Z (spacetimePoint4 0 (spatialProj4 (C.Ψ z))) := E_col.agrees_Z_on_Q _ hx0_E
      have hst : C.Ψ z = stationaryFlow4 ((C.Ψ z) 0)
          (spacetimePoint4 0 (spatialProj4 (C.Ψ z))) := by
        ext μ; cases μ using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
      have hZ_ne_z : A.Z (C.Ψ z) ≠ 0 := by
        intro h0
        have h3 : (jacobianMat4 C.Ψ z).mulVec (basisVec4 3) = 0 := (C.push_axial z hz).trans h0
        have h1 := congr_arg ((jacobianMat4 C.Ψ z)⁻¹).mulVec h3
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (C.jac_unit z hz),
            Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        have := congr_fun h1 3; simp [basisVec4] at this
      have hZ0_ne : A.Z (spacetimePoint4 0 (spatialProj4 (C.Ψ z))) ≠ 0 := by
        intro h0; apply hZ_ne_z
        have hstat : A.Z (C.Ψ z) = A.Z (spacetimePoint4 0 (spatialProj4 (C.Ψ z))) := by
          ext μ
          rw [← A.periodic_flow.flow_generator _ hx_E μ,
              ← A.periodic_flow.flow_generator _ hx0_E μ]
          have hfl : (fun θ : ℝ => A.Φ θ (C.Ψ z) μ) =
              fun θ : ℝ => A.Φ θ (spacetimePoint4 0 (spatialProj4 (C.Ψ z))) μ +
                (((C.Ψ z) 0) • basisVec4 0 : Vec4) μ := by
            ext θ; conv_lhs => rw [hst]
            rw [A.periodic_flow.flow_stationary θ ((C.Ψ z) 0) _ hx0_E,
                stationaryFlow4_eq_add_smul]; rfl
          rw [hfl, deriv_add_const]
        exact hstat.trans h0
      unfold orbitAreaInvariant4 killingNorm4 quadForm4
      rw [heq_Z]
      exact ((A.spacelike_and_orbit_area_pos_off_axis _ hx0_E).2.2 hZ0_ne).2
    change pderiv4 a (fun w => (fun x : Vec4 => W_pot.z_Weyl (spatialProj4 x)) (C.Ψ w)) z = _
    rw [pderiv4_comp_vec4 hzW_4d_d hΨ_d a]
    have h1 : (∑ σ : Fin 4,
        pderiv4 σ (fun x => W_pot.z_Weyl (spatialProj4 x)) (C.Ψ z) * jacobianMat4 C.Ψ z σ a) =
        D_out.ε_z * ∑ σ : Fin 4, jacobianMat4 C.Ψ z σ a *
          weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext (C.Ψ z) σ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [W_pot.z_Weyl_pderiv4 (C.Ψ z) (hΨ_maps_Wball' hz) hW_slice_pos σ]; ring
    rw [h1]
    have hpb := pullback_weylConjugateOneForm4_on_open
      (T_src := e₀) (Z_src := e₃) (T_dst := stationaryVec4)
      hB_open hg_Uext (fun _ => contDiffOn_const) E_col.periodic_flow.killing.smooth
      C.Ψ_smooth hΨ_maps_Uext C.jac_unit C.push_stationary hpush_Zext hz a
    dsimp only [] at hpb
    rw [C.jac_sign z hz] at hpb
    have hcancel : ∑ σ : Fin 4, jacobianMat4 C.Ψ z σ a *
        weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext (C.Ψ z) σ =
        C.ε_jac * weylConjugateOneForm4 h e₀ e₃ z a := by
      calc _ = C.ε_jac ^ 2 * _ := by rw [hε_jac_sq, one_mul]
        _ = C.ε_jac * (C.ε_jac * _) := by ring
        _ = _ := congr_arg (C.ε_jac * ·) hpb
    rw [hcancel]; ring
  have hεs_ne : D_out.ε_z * C.ε_jac ≠ 0 :=
    mul_ne_zero (by rcases D_out.ε_z_cases with h1 | h1 <;> simp [h1])
      (by rcases C.ε_jac_cases with h1 | h1 <;> simp [h1])
  have hzc_pde : ∀ p ∈ U₂,
      pderiv2_0 z_c p =
        (D_out.ε_z * C.ε_jac) * (G_12 p * pderiv2_0 ρ_c p + G_22 p * pderiv2_1 ρ_c p) ∧
      pderiv2_1 z_c p =
        -(D_out.ε_z * C.ε_jac) * (G_11 p * pderiv2_0 ρ_c p + G_12 p * pderiv2_1 ρ_c p) :=
    blockDiag_weylConjugate_slice_pde C.δ_pos C.metric_lor C.metric_indep12 C.metric_block
      C.orbit_area_pos C.axial_norm_pos hz₄_cd hεs_ne hp_z4
  have he₃_kill : IsKillingField4 e₃ h B :=
    isKillingField4_pullback_on hB_open hg_Uext E_col.periodic_flow.killing C.Ψ_smooth
      hΨ_maps_Uext C.jac_unit (fun _ => contDiffOn_const) hpush_Zext
  have hu3_4d_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => G_tw.u₃ (spatialProj4 x)) (stationaryCylinder4 E_col.W_ball) :=
    G_tw.u₃_smooth.comp
      (s := stationaryCylinder4 E_col.W_ball) (t := E_col.W_ball)
      contDiff_spatialProj4.contDiffOn (fun _ hx => hx)
  have hp_u4 : ∀ z ∈ B, ∀ a : Fin 4, pderiv4 a u₄ z = C.ε_jac * twistOneForm4 h e₃ z a := by
    intro z hz a
    have hΨ_d : DifferentiableAt ℝ C.Ψ z :=
      ((C.Ψ_smooth.contDiffAt (hB_open.mem_nhds hz)).of_le one_le_coe_top).differentiableAt
        one_ne_zero
    have hu3_4d_d : DifferentiableAt ℝ (fun x : Vec4 => G_tw.u₃ (spatialProj4 x)) (C.Ψ z) :=
      ((hu3_4d_cd.contDiffAt ((isOpen_stationaryCylinder4 E_col.W_ball_open).mem_nhds
        (hΨ_maps_Wball hz))).of_le one_le_coe_top).differentiableAt one_ne_zero
    change pderiv4 a (fun w => (fun x : Vec4 => G_tw.u₃ (spatialProj4 x)) (C.Ψ w)) z = _
    rw [pderiv4_comp_vec4 hu3_4d_d hΨ_d a]
    have h1 : (∑ σ : Fin 4,
        pderiv4 σ (fun x => G_tw.u₃ (spatialProj4 x)) (C.Ψ z) * jacobianMat4 C.Ψ z σ a) =
        ∑ σ : Fin 4, jacobianMat4 C.Ψ z σ a * twistOneForm4 S₀.g E_col.Z_ext (C.Ψ z) σ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [G_tw.u₃_pderiv4 (C.Ψ z) (hΨ_maps_Wball hz) σ]; ring
    rw [h1]
    have hpb := pullback_twistOneForm4_on_open (X_src := e₃) hB_open hg_Uext
      E_col.periodic_flow.killing C.Ψ_smooth hΨ_maps_Uext C.jac_unit
      (fun _ => contDiffOn_const) hpush_Zext hz a
    dsimp only [] at hpb
    rw [C.jac_sign z hz] at hpb
    exact hpb
  have hu_cr : ∀ p ∈ U₂,
      A_11 p * pderiv2_0 u_c p + A_12 p * pderiv2_1 u_c p =
        -C.ε_jac * (X_c p) ^ 2 * pderiv2_1 ω_c p ∧
      A_12 p * pderiv2_0 u_c p + A_22 p * pderiv2_1 u_c p =
        C.ε_jac * (X_c p) ^ 2 * pderiv2_0 ω_c p :=
    blockDiag_twist_slice_cauchy_riemann C.δ_pos C.metric_lor C.metric_indep12 C.metric_block
      C.orbit_area_pos C.axial_norm_pos he₃_kill hu₄_cd C.ε_jac hp_u4
  -- 6. Ernst matrix-current conservation via `blockDiag_vacuum_slice_current_div_zero`:
  have hcur_div : ∀ p ∈ U₂,
      weightedDivergence e_four (w_four ρ₀ A_11 A_12 A_22) (current e_four X_c u_c) p = 0 :=
    blockDiag_vacuum_slice_current_div_zero C.δ_pos C.metric_lor C.metric_indep12 C.metric_block
      C.orbit_area_pos C.axial_norm_pos (fun z hz => C.ricci_zero z hz 3 3) huc_cd hε_jac_sq
      ρ₀ hu_cr
  exact ⟨hρc_cd, hzc_cd, hXc_cd, huc_cd, hωc_cd, hG11_cd, hG12_cd, hG22_cd,
         hpos_props, hzc_pde, hu_cr, hcur_div⟩

/-- **Local 3D Maximum-Constancy Principle for the Barrier-Perturbed Mazur Deviation**
`G_bar(q) = σ(q) + ε * log(W₃(q) / B_R)` around any off-axis exterior point `q₀ ∈ S.toExterior.Q`
(`A.Z (0, q₀) ≠ 0`, `0 ≤ ε`, `0 < B_R`): if `G_bar q ≤ G_bar q₀` across an open neighborhood
`V₀ ⊆ S.toExterior.Q` of `q₀`, then `G_bar` is identically equal to `G_bar q₀` on an open ball
`Metric.ball q₀ r₃ ⊆ V₀` (`r₃ > 0`). -/
theorem local_circular_max_constancy4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {ε B_R : ℝ} (_hε_nn : 0 ≤ ε) (hBR_pos : 0 < B_R)
    {q₀ : Vec3} (hq₀ : q₀ ∈ S.toExterior.Q)
    (hZ_ne : A.Z (spacetimePoint4 0 q₀) ≠ 0)
    {V₀ : Set Vec3} (hV₀_open : IsOpen V₀) (hq₀_V₀ : q₀ ∈ V₀)
    (hmax_V₀ :
      let X : Vec3 → ℝ := fun q => killingNorm4 A.Z S.toExterior.g (spacetimePoint4 0 q)
      let W₃ : Vec3 → ℝ := fun q =>
        orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q)
      let ρ : Vec3 → ℝ := fun q => Real.sqrt (W₃ q)
      let X_ek : Vec3 → ℝ := fun q => ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q)
      let u_ek : Vec3 → ℝ := fun q => ekErnstU G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)
      let G_bar : Vec3 → ℝ := fun q =>
        deviation X G_tw.u₃ X_ek u_ek q + ε * Real.log (W₃ q / B_R)
      ∀ q ∈ V₀, G_bar q ≤ G_bar q₀) :
    let X : Vec3 → ℝ := fun q => killingNorm4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let ρ : Vec3 → ℝ := fun q => Real.sqrt (W₃ q)
    let X_ek : Vec3 → ℝ := fun q => ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q)
    let u_ek : Vec3 → ℝ := fun q => ekErnstU G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)
    let G_bar : Vec3 → ℝ := fun q =>
      deviation X G_tw.u₃ X_ek u_ek q + ε * Real.log (W₃ q / B_R)
    ∃ r₃ > (0 : ℝ), Metric.ball q₀ r₃ ⊆ V₀ ∧ ∀ q ∈ Metric.ball q₀ r₃, G_bar q = G_bar q₀ := by
  intro X W₃ ρ X_ek u_ek G_bar
  let S₀ := S.toExterior
  obtain ⟨C⟩ := exists_local_circular_block_chart4 S A hq₀ hZ_ne
  let h : Sym2Field4 := pullbackSym2_4 C.Ψ S₀.g
  let U₂ : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) C.δ
  let W_c : ℝ × ℝ → ℝ := fun p =>
    orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h (slice12 p)
  let ρ_c : ℝ × ℝ → ℝ := fun p => Real.sqrt (W_c p)
  let z_c : ℝ × ℝ → ℝ := fun p => W_pot.z_Weyl (spatialProj4 (C.Ψ (slice12 p)))
  let X_c : ℝ × ℝ → ℝ := fun p => h (slice12 p) 3 3
  let u_c : ℝ × ℝ → ℝ := fun p => G_tw.u₃ (spatialProj4 (C.Ψ (slice12 p)))
  let q_det : ℝ × ℝ → ℝ := fun p =>
    h (slice12 p) 1 1 * h (slice12 p) 2 2 - (h (slice12 p) 1 2) ^ 2
  let G_11 : ℝ × ℝ → ℝ := fun p => h (slice12 p) 2 2 / Real.sqrt (q_det p)
  let G_12 : ℝ × ℝ → ℝ := fun p => -h (slice12 p) 1 2 / Real.sqrt (q_det p)
  let G_22 : ℝ × ℝ → ℝ := fun p => h (slice12 p) 1 1 / Real.sqrt (q_det p)
  let ρ₀ : ℝ := ρ_c 0
  let A_11 : ℝ × ℝ → ℝ := fun p => ρ_c p * G_11 p
  let A_12 : ℝ × ℝ → ℝ := fun p => ρ_c p * G_12 p
  let A_22 : ℝ × ℝ → ℝ := fun p => ρ_c p * G_22 p
  obtain ⟨hρc_cd, hzc_cd, hXc_cd, huc_cd, _, hG11_cd, hG12_cd, hG22_cd,
    hpos_props, hzc_pde, _, hcur_div⟩ :=
    localCircular_slice_ernst_and_cauchy_riemann4 S A E_col G_tw D_out W_pot C ρ₀
  have h0_U₂ : (0 : ℝ × ℝ) ∈ U₂ := Metric.mem_ball_self C.δ_pos
  have hρ₀_pos : 0 < ρ₀ := (hpos_props 0 h0_U₂).1
  -- 1. Identify `X_c p = X (φ p)` and `W_c p = W₃ (φ p)` for `φ p := spatialProj4 (C.Ψ (slice12 p))`:
  let φ : ℝ × ℝ → Vec3 := fun p => spatialProj4 (C.Ψ (slice12 p))
  have hφ_0 : φ 0 = q₀ := by
    dsimp [φ]; rw [slice12_zero, C.Ψ_zero, spatialProj4_spacetimePoint4]
  have hφ_Q : ∀ p ∈ U₂, φ p ∈ S₀.Q :=
    fun p hp => C.Ψ_maps (slice12_mem_openBox4 C.δ_pos hp)
  have hXc_eq : ∀ p ∈ U₂, X_c p = X (φ p) := by
    intro p hp
    let z := slice12 p
    have hz : z ∈ openBox4 C.δ := slice12_mem_openBox4 C.δ_pos hp
    have hpb := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g z (basisVec4 3) (basisVec4 3)
    rw [C.push_axial z hz] at hpb
    have hlhs : bilinForm4 (pullbackSym2_4 C.Ψ S₀.g z) (basisVec4 3) (basisVec4 3) = h z 3 3 := by
      unfold bilinForm4; simp [h, basisVec4_apply]
    rw [hlhs] at hpb
    -- Stationary invariance of `killingNorm4 A.Z S₀.g` along `stationaryFlow4`:
    have hx_E : C.Ψ z ∈ S₀.exteriorDomain := C.Ψ_maps hz
    have hx0_E : spacetimePoint4 0 (φ p) ∈ S₀.exteriorDomain := hx_E
    have hst : C.Ψ z = stationaryFlow4 ((C.Ψ z) 0) (spacetimePoint4 0 (φ p)) := by
      ext μ; cases μ using Fin.cases <;>
        simp [φ, z, stationaryFlow4, spacetimePoint4, spatialProj4]
    have hZ_stat : A.Z (C.Ψ z) = A.Z (spacetimePoint4 0 (φ p)) := by
      ext μ
      rw [← A.periodic_flow.flow_generator _ hx_E μ,
          ← A.periodic_flow.flow_generator _ hx0_E μ]
      have hfl : (fun θ : ℝ => A.Φ θ (C.Ψ z) μ) =
          fun θ : ℝ => A.Φ θ (spacetimePoint4 0 (φ p)) μ +
            (((C.Ψ z) 0) • basisVec4 0 : Vec4) μ := by
        ext θ; conv_lhs => rw [hst]
        rw [A.periodic_flow.flow_stationary θ ((C.Ψ z) 0) _ hx0_E,
            stationaryFlow4_eq_add_smul]; rfl
      rw [hfl, deriv_add_const]
    have hg_stat : S₀.g (C.Ψ z) = S₀.g (spacetimePoint4 0 (φ p)) := by
      conv_lhs => rw [hst]
      exact S₀.g_stationaryFlow4_eq ((C.Ψ z) 0) (S₀.Q_sub_Ω₃ (hφ_Q p hp))
    dsimp only [X_c, X]
    rw [hpb]; unfold killingNorm4 quadForm4
    rw [hZ_stat, hg_stat]
  have hWc_eq : ∀ p ∈ U₂, W_c p = W₃ (φ p) := by
    intro p hp
    let z := slice12 p
    have hz : z ∈ openBox4 C.δ := slice12_mem_openBox4 C.δ_pos hp
    have h1 := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g z (basisVec4 0) (basisVec4 3)
    have h2 := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g z (basisVec4 0) (basisVec4 0)
    have h3 := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g z (basisVec4 3) (basisVec4 3)
    rw [C.push_stationary z hz, C.push_axial z hz] at h1
    rw [C.push_stationary z hz] at h2
    rw [C.push_axial z hz] at h3
    have hx_E : C.Ψ z ∈ S₀.exteriorDomain := C.Ψ_maps hz
    have hx0_E : spacetimePoint4 0 (φ p) ∈ S₀.exteriorDomain := hx_E
    have hst : C.Ψ z = stationaryFlow4 ((C.Ψ z) 0) (spacetimePoint4 0 (φ p)) := by
      ext μ; cases μ using Fin.cases <;>
        simp [φ, z, stationaryFlow4, spacetimePoint4, spatialProj4]
    have hZ_stat : A.Z (C.Ψ z) = A.Z (spacetimePoint4 0 (φ p)) := by
      ext μ
      rw [← A.periodic_flow.flow_generator _ hx_E μ,
          ← A.periodic_flow.flow_generator _ hx0_E μ]
      have hfl : (fun θ : ℝ => A.Φ θ (C.Ψ z) μ) =
          fun θ : ℝ => A.Φ θ (spacetimePoint4 0 (φ p)) μ +
            (((C.Ψ z) 0) • basisVec4 0 : Vec4) μ := by
        ext θ; conv_lhs => rw [hst]
        rw [A.periodic_flow.flow_stationary θ ((C.Ψ z) 0) _ hx0_E,
            stationaryFlow4_eq_add_smul]; rfl
      rw [hfl, deriv_add_const]
    have hg_stat : S₀.g (C.Ψ z) = S₀.g (spacetimePoint4 0 (φ p)) := by
      conv_lhs => rw [hst]
      exact S₀.g_stationaryFlow4_eq ((C.Ψ z) 0) (S₀.Q_sub_Ω₃ (hφ_Q p hp))
    have hW_lhs : W_c p =
        (bilinForm4 (pullbackSym2_4 C.Ψ S₀.g z) (basisVec4 0) (basisVec4 3)) ^ 2 -
        bilinForm4 (pullbackSym2_4 C.Ψ S₀.g z) (basisVec4 0) (basisVec4 0) *
          bilinForm4 (pullbackSym2_4 C.Ψ S₀.g z) (basisVec4 3) (basisVec4 3) := by
      dsimp only [W_c, h]; unfold orbitAreaInvariant4 killingNorm4 quadForm4; rfl
    rw [hW_lhs, h1, h2, h3]
    dsimp only [W₃]
    unfold orbitAreaInvariant4 killingNorm4 quadForm4
    rw [hZ_stat, hg_stat]; rfl
  -- 2. Shrink `U₂` to `B_box = Metric.ball 0 r_b ⊆ U₂` so `φ '' B_box ⊆ V₀` and `w_four i ≥ ρ₀ / 8`:
  have hA_0 : A_11 0 = ρ₀ ∧ A_12 0 = 0 ∧ A_22 0 = ρ₀ := by
    obtain ⟨hn11, hn12, hn22⟩ := C.metric_norm_at_zero
    have h11_0 : h (slice12 0) 1 1 = 1 := by rw [slice12_zero]; exact hn11
    have h12_0 : h (slice12 0) 1 2 = 0 := by rw [slice12_zero]; exact hn12
    have h22_0 : h (slice12 0) 2 2 = 1 := by rw [slice12_zero]; exact hn22
    have hq0 : q_det 0 = 1 := by dsimp only [q_det]; rw [h11_0, h12_0, h22_0]; ring
    have hG0 : G_11 0 = 1 ∧ G_12 0 = 0 ∧ G_22 0 = 1 := by
      dsimp only [G_11, G_12, G_22]; rw [hq0, Real.sqrt_one, h11_0, h12_0, h22_0]; norm_num
    dsimp only [A_11, A_12, A_22, ρ₀]
    exact ⟨by rw [hG0.1, mul_one], by rw [hG0.2.1, mul_zero], by rw [hG0.2.2, mul_one]⟩
  let w := w_four ρ₀ A_11 A_12 A_22
  have hw_cd_U₂ : ∀ i : Fin 4, ContDiffOn ℝ 2 (w i) U₂ := by
    have hA11_cd2 : ContDiffOn ℝ 2 A_11 U₂ := (hρc_cd.mul hG11_cd).of_le two_le_coe_top
    have hA12_cd2 : ContDiffOn ℝ 2 A_12 U₂ := (hρc_cd.mul hG12_cd).of_le two_le_coe_top
    have hA22_cd2 : ContDiffOn ℝ 2 A_22 U₂ := (hρc_cd.mul hG22_cd).of_le two_le_coe_top
    intro i; fin_cases i
    · exact hA11_cd2.sub contDiffOn_const
    · exact hA22_cd2.sub contDiffOn_const
    · exact contDiffOn_const.add (contDiffOn_const.mul hA12_cd2)
    · exact contDiffOn_const.sub (contDiffOn_const.mul hA12_cd2)
  have hw_0_gt : ∀ i : Fin 4, ρ₀ / 8 < w i 0 := by
    intro i; fin_cases i
    · change ρ₀ / 8 < A_11 0 - 1 / 2 * ρ₀; rw [hA_0.1]; linarith [hρ₀_pos]
    · change ρ₀ / 8 < A_22 0 - 1 / 2 * ρ₀; rw [hA_0.2.2]; linarith [hρ₀_pos]
    · change ρ₀ / 8 < 1 / 4 * ρ₀ + 1 / 2 * A_12 0; rw [hA_0.2.1]; linarith [hρ₀_pos]
    · change ρ₀ / 8 < 1 / 4 * ρ₀ - 1 / 2 * A_12 0; rw [hA_0.2.1]; linarith [hρ₀_pos]
  have hφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) φ U₂ :=
    contDiff_spatialProj4.comp_contDiffOn
      (C.Ψ_smooth.comp contDiff_slice12.contDiffOn
        fun p hp => slice12_mem_openBox4 C.δ_pos hp)
  let U_good2 : Set (ℝ × ℝ) :=
    (U₂ ∩ φ ⁻¹' V₀) ∩ ⋂ i : Fin 4, {p ∈ U₂ | ρ₀ / 8 < w i p}
  have hU_good2_open : IsOpen U_good2 :=
    (hφ_cd.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hV₀_open).inter
      (isOpen_iInter_of_finite fun i =>
        (hw_cd_U₂ i).continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi)
  have h0_good2 : (0 : ℝ × ℝ) ∈ U_good2 :=
    ⟨⟨h0_U₂, by rwa [Set.mem_preimage, hφ_0]⟩,
     Set.mem_iInter.mpr fun i => ⟨h0_U₂, hw_0_gt i⟩⟩
  obtain ⟨r_g2, hr_g2_pos, hr_g2_sub⟩ := Metric.isOpen_iff.mp hU_good2_open 0 h0_good2
  let r_b : ℝ := min (C.δ / 2) (r_g2 / 2)
  have hr_b_pos : 0 < r_b := lt_min (half_pos C.δ_pos) (half_pos hr_g2_pos)
  have hr_b_le_δ : r_b ≤ C.δ := (min_le_left _ _).trans (le_of_lt (half_lt_self C.δ_pos))
  let B_box : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) r_b
  have hB_sub_good2 : B_box ⊆ U_good2 := fun p hp =>
    hr_g2_sub (lt_of_lt_of_le hp ((min_le_right _ _).trans (le_of_lt (half_lt_self hr_g2_pos))))
  have hB_sub_U₂ : B_box ⊆ U₂ := fun p hp => (hB_sub_good2 hp).1.1
  have hφ_maps_V₀ : MapsTo φ B_box V₀ := fun p hp => (hB_sub_good2 hp).1.2
  have hw_lo : ∀ i : Fin 4, ∀ p ∈ B_box, ρ₀ / 8 ≤ w i p := fun i p hp =>
    le_of_lt ((Set.mem_iInter.mp (hB_sub_good2 hp).2 i).2)
  -- 3. Verify `0 ≤ weightedLaplacian e_four w (G_bar ∘ φ)` on `B_box`:
  let X_ek_c : ℝ × ℝ → ℝ := fun p => ekErnstX G_tw.M (ρ_c p) (z_c p)
  let u_ek_c : ℝ × ℝ → ℝ := fun p => ekErnstU G_tw.M W_pot.a_W (ρ_c p) (z_c p)
  let dev_c : ℝ × ℝ → ℝ := deviation X_c u_c X_ek_c u_ek_c
  let L_c : ℝ × ℝ → ℝ := fun p => Real.log ((ρ_c p) ^ 2 / B_R)
  let G_c : ℝ × ℝ → ℝ := fun p => dev_c p + ε * L_c p
  have hGc_eq : ∀ p ∈ B_box, G_c p = G_bar (φ p) := by
    intro p hp
    have hp_U₂ : p ∈ U₂ := hB_sub_U₂ hp
    have hρ_eq : ρ_c p = ρ (φ p) := by dsimp [ρ_c, ρ]; rw [hWc_eq p hp_U₂]
    have hρ2_eq : (ρ_c p) ^ 2 = W₃ (φ p) := by
      rw [← hWc_eq p hp_U₂]; exact Real.sq_sqrt (le_of_lt (C.orbit_area_pos _
        (slice12_mem_openBox4 C.δ_pos hp_U₂)))
    have huc_φ : u_c p = G_tw.u₃ (φ p) := rfl
    have hzc_φ : z_c p = W_pot.z_Weyl (φ p) := rfl
    dsimp only [G_c, dev_c, L_c, G_bar, deviation, X_ek_c, u_ek_c, X_ek, u_ek]
    rw [hXc_eq p hp_U₂, huc_φ, hzc_φ, hρ2_eq, hρ_eq]
  have hε_s_sq : (D_out.ε_z * C.ε_jac) ^ 2 = 1 := by
    rcases D_out.ε_z_cases with h1 | h1 <;> rcases C.ε_jac_cases with h2 | h2 <;> simp [h1, h2]
  have hΨ_W_maps : MapsTo (fun p => (ρ_c p, z_c p)) U₂ weylHalfPlane :=
    fun p hp => (hpos_props p hp).1
  have hXek_cd2 : ContDiffOn ℝ 2 X_ek_c U₂ :=
    ((contDiffOn_ekErnstX G_tw.M_pos).of_le two_le_coe_top).comp
      ((hρc_cd.of_le two_le_coe_top).prodMk (hzc_cd.of_le two_le_coe_top)) hΨ_W_maps
  have huek_cd2 : ContDiffOn ℝ 2 u_ek_c U₂ :=
    ((contDiffOn_ekErnstU G_tw.M_pos W_pot.a_W).of_le two_le_coe_top).comp
      ((hρc_cd.of_le two_le_coe_top).prodMk (hzc_cd.of_le two_le_coe_top)) hΨ_W_maps
  have hdev_cd2 : ContDiffOn ℝ 2 dev_c U₂ := by
    have hrat_cd : ContDiffOn ℝ 2
        (fun p => ((X_ek_c p - X_c p) ^ 2 + (u_ek_c p - u_c p) ^ 2) / (X_c p * X_ek_c p)) U₂ :=
      (((hXek_cd2.sub (hXc_cd.of_le two_le_coe_top)).pow 2).add
        ((huek_cd2.sub (huc_cd.of_le two_le_coe_top)).pow 2)).div
        ((hXc_cd.of_le two_le_coe_top).mul hXek_cd2)
        fun p hp => ne_of_gt (mul_pos (hpos_props p hp).2.1
          (ekErnstX_pos G_tw.M_pos (hpos_props p hp).1 (z_c p)))
    exact hrat_cd.congr fun p hp =>
      relative_trace_eq (ne_of_gt (hpos_props p hp).2.1)
        (ne_of_gt (ekErnstX_pos G_tw.M_pos (hpos_props p hp).1 (z_c p))) (u_c p) (u_ek_c p)
  have hLc_cd2 : ContDiffOn ℝ 2 L_c U₂ := by
    intro p hp
    have harg_ca : ContDiffAt ℝ 2 (fun y => (ρ_c y) ^ 2 / B_R) p :=
      ((((hρc_cd.of_le two_le_coe_top).contDiffAt (Metric.isOpen_ball.mem_nhds hp)).pow 2)).div
        contDiffAt_const (ne_of_gt hBR_pos)
    have harg_ne : (ρ_c p) ^ 2 / B_R ≠ 0 :=
      ne_of_gt (div_pos (sq_pos_of_pos (hpos_props p hp).1) hBR_pos)
    exact (harg_ca.log harg_ne).contDiffWithinAt
  have hGc_cd2 : ContDiffOn ℝ 2 G_c B_box :=
    (hdev_cd2.add (contDiffOn_const.mul hLc_cd2)).mono hB_sub_U₂
  have hU₂_open : IsOpen U₂ := Metric.isOpen_ball
  have hB_open : IsOpen B_box := Metric.isOpen_ball
  have hGc_sub : ∀ p ∈ B_box, 0 ≤ weightedLaplacian e_four w G_c p := by
    intro p hp
    have hp_U₂ : p ∈ U₂ := hB_sub_U₂ hp
    have hw_d_p : ∀ i : Fin 4, DifferentiableAt ℝ (w i) p := fun i =>
      (((hw_cd_U₂ i).contDiffAt (hU₂_open.mem_nhds hp_U₂)).of_le
        one_le_two).differentiableAt one_ne_zero
    rw [weightedLaplacian_add_const_mul e_four w hB_open ε hp hw_d_p
        (hdev_cd2.mono hB_sub_U₂) (hLc_cd2.mono hB_sub_U₂)]
    obtain ⟨hlap_log, _⟩ := pullback_weyl_conjugate_div_and_log_harmonic
      hU₂_open ρ₀ (D_out.ε_z * C.ε_jac) hε_s_sq
      (hρc_cd.of_le two_le_coe_top) (hzc_cd.of_le two_le_coe_top)
      (hG11_cd.of_le one_le_coe_top) (hG12_cd.of_le one_le_coe_top) (hG22_cd.of_le one_le_coe_top)
      (fun y hy => (hpos_props y hy).1)
      (fun y hy => (hpos_props y hy).2.2.2)
      (fun y hy => (hzc_pde y hy).1)
      (fun y hy => (hzc_pde y hy).2)
    have hL0 : weightedLaplacian e_four w L_c p = 0 := hlap_log p hp_U₂ hBR_pos
    rw [hL0, mul_zero, add_zero]
    have hw_diff_U₂ : ∀ i : Fin 4, DifferentiableOn ℝ (w i) U₂ :=
      fun i => ((hw_cd_U₂ i).of_le one_le_two).differentiableOn one_ne_zero
    have hek_div : ∀ y ∈ U₂, weightedDivergence e_four w (current e_four X_ek_c u_ek_c) y = 0 :=
      fun y hy => ekErnst_pullback_current_div_zero hU₂_open ρ₀
        (D_out.ε_z * C.ε_jac) hε_s_sq G_tw.M_pos W_pot.a_W_sq_eq_M_sq
        (hρc_cd.of_le two_le_coe_top) (hzc_cd.of_le two_le_coe_top)
        (hG11_cd.of_le one_le_coe_top) (hG12_cd.of_le one_le_coe_top) (hG22_cd.of_le one_le_coe_top)
        (fun v hv => (hpos_props v hv).1)
        (fun v hv => (hpos_props v hv).2.2.2)
        (fun v hv => (hzc_pde v hv).1)
        (fun v hv => (hzc_pde v hv).2) hy
    exact mazur_subharmonic_on e_four w hU₂_open X_c u_c X_ek_c u_ek_c
      (hXc_cd.of_le two_le_coe_top) (huc_cd.of_le two_le_coe_top) hXek_cd2 huek_cd2
      (fun y hy => (hpos_props y hy).2.1)
      (fun y hy => ekErnstX_pos G_tw.M_pos (hpos_props y hy).1 (z_c y))
      hw_diff_U₂ hcur_div hek_div hp_U₂
      (fun i => le_trans (by positivity : (0 : ℝ) ≤ ρ₀ / 8) (hw_lo i p hp))
  have hGc_max0 : ∀ p ∈ B_box, G_c p ≤ G_c 0 := by
    intro p hp
    rw [hGc_eq p hp, hGc_eq 0 (Metric.mem_ball_self hr_b_pos), hφ_0]
    exact hmax_V₀ (φ p) (hφ_maps_V₀ hp)
  -- 4. Apply 2D Hopf strong maximum principle `strong_max_principle_e_four_ball2`:
  have hGc_const : ∀ p ∈ B_box, G_c p = G_c 0 :=
    strong_max_principle_e_four_ball2 hr_b_pos (by positivity : 0 < ρ₀ / 8)
      (fun i => ((hw_cd_U₂ i).of_le one_le_two).mono hB_sub_U₂) hw_lo hGc_cd2 hGc_sub hGc_max0
  -- 5. Push constancy to an open 3D ball `Metric.ball q₀ r₃ ⊆ V₀`:
  have hGbar_inv : ∀ θ : ℝ, ∀ y ∈ S₀.Q, G_bar (exteriorSpatialFlow3 S A θ y) = G_bar y := by
    intro θ y hy
    have hx_E : spacetimePoint4 0 y ∈ S₀.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 y).mpr hy
    have hsp_fl : exteriorSpatialFlow3 S A θ y = spatialProj4 (A.Φ θ (spacetimePoint4 0 y)) := by
      have h1 := spatialProj4_flow_eq_exteriorSpatialFlow3 S A θ hx_E
      rwa [spatialProj4_spacetimePoint4] at h1
    have hfl_eq : spacetimePoint4 0 (exteriorSpatialFlow3 S A θ y) =
        stationaryFlow4 (-(A.Φ θ (spacetimePoint4 0 y) 0)) (A.Φ θ (spacetimePoint4 0 y)) := by
      rw [hsp_fl]
      ext μ; cases μ using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    obtain ⟨_, _, _, hnorm_Z⟩ :=
      A.periodic_flow.toIsPeriodicKillingFlow4.pushforward_and_norm_const
        S₀.vacuum.toIsSmoothLorentzianMetric4 (isOpen_stationaryCylinder4 S₀.isOpen_Q)
        (stationaryCylinder4_mono S₀.Q_sub_Ω₃)
    have hX_inv : X (exteriorSpatialFlow3 S A θ y) = X y := by
      dsimp only [X]
      rw [hfl_eq]
      have hyθ_E : A.Φ θ (spacetimePoint4 0 y) ∈ S₀.exteriorDomain :=
        A.periodic_flow.flow_maps θ _ hx_E
      have hZ_st : A.Z (stationaryFlow4 (-(A.Φ θ (spacetimePoint4 0 y) 0))
          (A.Φ θ (spacetimePoint4 0 y))) = A.Z (A.Φ θ (spacetimePoint4 0 y)) := by
        let w := A.Φ θ (spacetimePoint4 0 y)
        let s := -(w 0)
        have hws_E : stationaryFlow4 s w ∈ S₀.exteriorDomain := hyθ_E
        ext μ
        rw [← A.periodic_flow.flow_generator _ hws_E μ,
            ← A.periodic_flow.flow_generator _ hyθ_E μ]
        have hfl : (fun τ : ℝ => A.Φ τ (stationaryFlow4 s w) μ) =
            fun τ : ℝ => A.Φ τ w μ + (s • basisVec4 0 : Vec4) μ := by
          ext τ
          rw [A.periodic_flow.flow_stationary τ s w hyθ_E, stationaryFlow4_eq_add_smul]; rfl
        rw [hfl, deriv_add_const]
      have hg_st : S₀.g (stationaryFlow4 (-(A.Φ θ (spacetimePoint4 0 y) 0))
          (A.Φ θ (spacetimePoint4 0 y))) = S₀.g (A.Φ θ (spacetimePoint4 0 y)) :=
        S₀.g_stationaryFlow4_eq _ (S₀.Q_sub_Ω₃ hyθ_E)
      unfold killingNorm4 quadForm4
      rw [hZ_st, hg_st]
      exact hnorm_Z θ (spacetimePoint4 0 y) hx_E
    have hW_inv : W₃ (exteriorSpatialFlow3 S A θ y) = W₃ y := by
      have hx_ext : spacetimePoint4 0 y ∈ stationaryCylinder4 E_col.W_ext := by
        change y ∈ E_col.W_ext; rw [E_col.W_ext_eq]; exact Or.inr hy
      have h1 := orbitAreaInvariant4_E_col_flow_eq S A E_col θ hx_ext
      rw [E_col.agrees_Φ_on_Q θ _ hx_E] at h1
      have hyθ_E : A.Φ θ (spacetimePoint4 0 y) ∈ S₀.exteriorDomain :=
        A.periodic_flow.flow_maps θ _ hx_E
      have hy'_E : spacetimePoint4 0 (exteriorSpatialFlow3 S A θ y) ∈ S₀.exteriorDomain := by
        rw [hsp_fl]; exact hyθ_E
      have hZ_ag1 : E_col.Z_ext (spacetimePoint4 0 y) = A.Z (spacetimePoint4 0 y) :=
        E_col.agrees_Z_on_Q _ hx_E
      have hZ_ag2 : E_col.Z_ext (A.Φ θ (spacetimePoint4 0 y)) = A.Z (A.Φ θ (spacetimePoint4 0 y)) :=
        E_col.agrees_Z_on_Q _ hyθ_E
      have hZ_st : A.Z (stationaryFlow4 (-(A.Φ θ (spacetimePoint4 0 y) 0))
          (A.Φ θ (spacetimePoint4 0 y))) = A.Z (A.Φ θ (spacetimePoint4 0 y)) := by
        let w := A.Φ θ (spacetimePoint4 0 y)
        let s := -(w 0)
        rw [← hfl_eq]
        ext μ
        rw [← A.periodic_flow.flow_generator _ hy'_E μ,
            ← A.periodic_flow.flow_generator _ hyθ_E μ]
        have hfl : (fun τ : ℝ => A.Φ τ (spacetimePoint4 0 (exteriorSpatialFlow3 S A θ y)) μ) =
            fun τ : ℝ => A.Φ τ w μ + (s • basisVec4 0 : Vec4) μ := by
          ext τ; rw [hfl_eq, A.periodic_flow.flow_stationary τ s w hyθ_E,
            stationaryFlow4_eq_add_smul]; rfl
        rw [hfl, deriv_add_const]
      have hg_st : S₀.g (stationaryFlow4 (-(A.Φ θ (spacetimePoint4 0 y) 0))
          (A.Φ θ (spacetimePoint4 0 y))) = S₀.g (A.Φ θ (spacetimePoint4 0 y)) :=
        S₀.g_stationaryFlow4_eq _ (S₀.Q_sub_Ω₃ hyθ_E)
      dsimp only [W₃]
      rw [hfl_eq]
      unfold orbitAreaInvariant4 killingNorm4 quadForm4 at h1 ⊢
      rw [hZ_st, hg_st, ← hZ_ag2, ← hZ_ag1]
      exact h1
    dsimp only [G_bar, deviation, X_ek, u_ek, ρ]
    rw [hX_inv, hW_inv, G_tw.u₃_invariant_Q θ y hy, W_pot.z_Weyl_invariant_Q θ y hy]
  obtain ⟨V_q, hVq_open, hq₀_Vq, _, hVq_slice⟩ :=
    C.exists_spatial_nhds_in_slice12 hr_b_pos hr_b_le_δ
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ :=
    Metric.isOpen_iff.mp (hV₀_open.inter hVq_open) q₀ ⟨hq₀_V₀, hq₀_Vq⟩
  refine ⟨r₃, hr₃_pos, fun q hq => (hr₃_sub hq).1, fun q hq => ?_⟩
  obtain ⟨p, hp_B, h_eq_p⟩ := hVq_slice q (hr₃_sub hq).2
  rw [h_eq_p hGbar_inv]
  change G_bar (φ p) = G_bar q₀
  rw [← hGc_eq p hp_B, hGc_const p hp_B,
      hGc_eq 0 (Metric.mem_ball_self hr_b_pos), hφ_0]

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
