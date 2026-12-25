module

public import TruthMines.DegenerateErgoregionKillingExtension.CollarTubularChart4
public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionPhotonBoundary4
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.BoostedCollarQuotients
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.BoostedCollarWaveCoeffs
public import TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension.NegativeBandExtension

/-!
# Boosted GNC Radial Convexity, Frontier Quasi-Horizon Exclusion, and Polygonal V-Valley Sweep

Completes the threshold ergoregion sweep-out input to
`nontrappingFreeErgoregionExtension_of_threshold_sweeps` without orthogonal non-trapping (`NT`):
1. **Horizon Pole Calibration & Boosted GNC Radial Strict `T`-Null Convexity**:
   synchronizes any `CalibratedHawkingCollar4 S` with the boosted Gaussian null collar witness
   `(Ψ₀, r_fn, Γ_DL)` via Killing horizon `1`-jet vanishing at the north horizon pole and proves
   strict `T`-null convexity of the exterior GNC radial coordinate on `{0 < r_ext ≤ r_conv(δ)} ∩ {X ≥ δ}`.
2. **Negative-Band Ernst Linear End Anchors**:
   constructs globally smooth strictly `T`-null-convex end-anchor functions pinching cleanly inside
   `{-δ_* < X ≤ δ₂} \ W₁` by combining `exists_uniform_ernst_gram_and_convex_band` with vacuous
   timelike convexity on `{X < 0}`.
3. **Frontier Orbit-Area Positivity & Polygonal V-Valley Sweep**:
   excludes `W[T, Z] → 0` degenerations outside an inner subcollar via `no_compact_invariant_quasi_horizon`
   and sweeps `{X > δ}` via `local_killing_extension_of_union_strict_T_null_convex` and
   `compact_slice_periodic_killing_extension_e4`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff Real Topology
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension

/-! ### 1. Horizon Pole Calibration and Synchronization with the Boosted GNC Collar -/

/-- Any `2 × 2` orthogonal involution (`Rᵀ * R = 1`, `R * R = 1`) with `det R = 1` is either `1` or `-1`. -/
lemma ortho2_involution_det_one_eq_pm_one
    {a b c d : ℝ}
    (h11 : a ^ 2 + c ^ 2 = 1)
    (h22 : b ^ 2 + d ^ 2 = 1)
    (_h12 : a * b + c * d = 0)
    (hdet : a * d - b * c = 1)
    (hsq00 : a ^ 2 + b * c = 1)
    (hsq01 : a * b + b * d = 0)
    (_hsq10 : c * a + d * c = 0)
    (_hsq11 : c * b + d ^ 2 = 1) :
    (a = 1 ∧ d = 1 ∧ b = 0 ∧ c = 0) ∨ (a = -1 ∧ d = -1 ∧ b = 0 ∧ c = 0) := by
  have hsum_zero : (a - d) ^ 2 + (b + c) ^ 2 = 0 := by
    nlinarith [h11, h22, hdet]
  have had : a = d := by
    have h0 : (a - d) ^ 2 = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c), hsum_zero]
    linarith [sq_eq_zero_iff.mp h0]
  have hbc : c = -b := by
    have h0 : (b + c) ^ 2 = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c), hsum_zero]
    linarith [sq_eq_zero_iff.mp h0]
  subst had
  subst hbc
  have hb0 : b = 0 := by
    have hb2 : b ^ 2 = 0 := by nlinarith [h11, hsq00]
    exact sq_eq_zero_iff.mp hb2
  subst hb0
  have ha2 : a ^ 2 = 1 := by linarith [h11]
  rcases sq_eq_one_iff.mp ha2 with rfl | rfl
  · exact Or.inl ⟨rfl, rfl, rfl, by norm_num⟩
  · exact Or.inr ⟨rfl, rfl, rfl, by norm_num⟩

/-- Transport of `isometry_eq_id_on_connected_of_fix_and_jacobian_one4` to `Vec4`. -/
lemma isometry_eq_id_on_connected_e4
    {g : Sym2Field4} {Ω U : Set Vec4} {Φ : Vec4 → Vec4}
    (hΩ_open : IsOpen Ω)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hg_lor : IsLorentzianMetric4 g Ω)
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hU_sub : U ⊆ Ω)
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ U)
    (hΦ_maps : MapsTo Φ U Ω)
    (hΦ_iso : ∀ x ∈ U, pullbackSym2_4 Φ g x = g x)
    {p₀ : Vec4} (hp₀ : p₀ ∈ U)
    (hfix₀ : Φ p₀ = p₀) (hjac₀ : jacobianMat4 Φ p₀ = 1) :
    ∀ x ∈ U, Φ x = x := by
  let ΩL : Set LegVec4 := toLeg4 '' Ω
  let UL : Set LegVec4 := toLeg4 '' U
  let ΦL : LegVec4 → LegVec4 := fun y => toLeg4 (Φ (toLeg4.symm y))
  have hOpenMap : IsOpenMap toLeg4 := toLeg4.toHomeomorph.isOpenMap
  have hgL : TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLorentzianMetric4
      (toLegMetric4 g) ΩL :=
    toLeg_isSmoothLorentzianMetric4 hΩ_open hg_sm hg_lor
  have hUL_open : IsOpen UL := hOpenMap U hU_open
  have hUL_conn : IsPreconnected UL := hU_conn.image toLeg4 toLeg4.continuous.continuousOn
  have hUL_sub : UL ⊆ ΩL := Set.image_mono hU_sub
  have hΦL_sm_all : ContDiffOn ℝ (⊤ : ℕ∞) ΦL UL :=
    toLeg4.contDiff.comp_contDiffOn
      (hΦ_sm.comp toLeg4.symm.contDiff.contDiffOn (by
        rintro _ ⟨x, hx, rfl⟩; rw [toLeg4.symm_apply_apply]; exact hx))
  have hΦL_cd2 : ∀ m : Fin 4, ContDiffOn ℝ 2 (fun y => ΦL y m) UL := fun m =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) m).contDiff.comp_contDiffOn
      hΦL_sm_all).of_le (by norm_num)
  have hΦL_maps : MapsTo ΦL UL ΩL := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [ΦL]; rw [toLeg4.symm_apply_apply]
    exact ⟨Φ x, hΦ_maps hx, rfl⟩
  have hjac_eq : ∀ x : Vec4,
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 ΦL (toLeg4 x) =
        jacobianMat4 Φ x := by
    intro x
    ext m b
    dsimp only [TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4, jacobianMat4, Matrix.of_apply]
    have hfn : (fun y : LegVec4 => ΦL y m) = fun y : LegVec4 => (Φ (toLeg4.symm y)) m := rfl
    rw [hfn, leg_pderiv4_comp b (fun z => Φ z m) x]
  have hΦL_iso : ∀ y ∈ UL,
      TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 ΦL (toLegMetric4 g) y =
        toLegMetric4 g y := by
    rintro _ ⟨x, hx, rfl⟩
    unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
    rw [hjac_eq x]
    dsimp only [ΦL, toLegMetric4]
    rw [toLeg4.symm_apply_apply, toLeg4.symm_apply_apply]
    exact hΦ_iso x hx
  have hp₀L : toLeg4 p₀ ∈ UL := ⟨p₀, hp₀, rfl⟩
  have hfixL : ΦL (toLeg4 p₀) = toLeg4 p₀ := by
    dsimp only [ΦL]; rw [toLeg4.symm_apply_apply, hfix₀]
  have hjacL : TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 ΦL (toLeg4 p₀) = 1 := by
    rw [hjac_eq p₀, hjac₀]
  have hall :=
    TruthMines.DegenerateErgoregionKillingExtension.isometry_eq_id_on_connected_of_fix_and_jacobian_one4
      hgL hUL_open hUL_conn hUL_sub hΦL_cd2 hΦL_maps hΦL_iso hp₀L hfixL hjacL
  intro x hx
  exact toLeg4.injective (by
    have h := hall (toLeg4 x) ⟨x, hx, rfl⟩
    dsimp only [ΦL] at h
    rwa [toLeg4.symm_apply_apply] at h)

/-- Contracting `christoffel4 g x σ γ δ` against `g x σ α` recovers the lowered Koszul symbol. -/
lemma sum_christoffel4_mul_metric_eq
    {g : Sym2Field4} {U : Set Vec4}
    (hg_lor : IsLorentzianMetric4 g U)
    {x : Vec4} (hx : x ∈ U) (γ δ α : Fin 4) :
    (∑ σ : Fin 4, christoffel4 g x σ γ δ * g x σ α) =
      (1 / 2 : ℝ) *
        (pderiv4 γ (fun z => g z δ α) x +
         pderiv4 δ (fun z => g z γ α) x -
         pderiv4 α (fun z => g z γ δ) x) := by
  have hlor := hg_lor x hx
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hlor.det_neg.ne
  have hmul : g x * (g x)⁻¹ = 1 := Matrix.mul_nonsing_inv (g x) hu
  have hgs : ∀ a b : Fin 4, g x b a = g x a b := fun a b => by
    have := congr_fun (congr_fun hlor.isSymm a) b
    simpa only [Matrix.transpose_apply] using this
  have hsum_inv : ∀ ρ : Fin 4,
      (∑ σ : Fin 4, g x α σ * (g x)⁻¹ σ ρ) = if ρ = α then 1 else 0 := by
    intro ρ
    have := congr_fun (congr_fun hmul α) ρ
    simpa only [Matrix.mul_apply, Matrix.one_apply, eq_comm] using this
  unfold christoffel4
  calc
    (∑ σ : Fin 4,
        ((1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ *
          (pderiv4 γ (fun z => g z δ ρ) x +
           pderiv4 δ (fun z => g z γ ρ) x -
           pderiv4 ρ (fun z => g z γ δ) x)) * g x σ α)
      = (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (∑ σ : Fin 4, g x α σ * (g x)⁻¹ σ ρ) *
            (pderiv4 γ (fun z => g z δ ρ) x +
             pderiv4 δ (fun z => g z γ ρ) x -
             pderiv4 ρ (fun z => g z γ δ) x) := by
          simp_rw [hgs _ α]
          simp only [Fin.sum_univ_four]
          ring
    _ = (1 / 2 : ℝ) *
          (pderiv4 γ (fun z => g z δ α) x +
           pderiv4 δ (fun z => g z γ α) x -
           pderiv4 α (fun z => g z γ δ) x) := by
          simp_rw [hsum_inv]
          fin_cases α <;>
            simp only [Fin.sum_univ_four, Fin.isValue, Fin.zero_eta, Fin.mk_one,
              Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
            ring

/-- Coordinate derivative of `covectorLower4 g K y δ` at `x ∈ U`. -/
lemma pderiv4_covectorLower4_eq
    {g : Sym2Field4} {K : VecField4} {U : Set Vec4}
    (hU_open : IsOpen U)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hK_sm : ContDiffOn ℝ (⊤ : ℕ∞) K U)
    {x : Vec4} (hx : x ∈ U) (γ δ : Fin 4) :
    pderiv4 γ (fun y => covectorLower4 g K y δ) x =
      ∑ α : Fin 4,
        (pderiv4 γ (fun z => g z δ α) x * K x α +
         g x δ α * pderiv4 γ (fun z => K z α) x) := by
  have hgd : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g z a b) x := fun a b =>
    (((hg_sm a b).contDiffAt (hU_open.mem_nhds hx)).of_le (by norm_num)).differentiableAt one_ne_zero
  have hKd : ∀ a : Fin 4, DifferentiableAt ℝ (fun z => K z a) x := fun a =>
    ((((EuclideanSpace.proj a : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hK_sm).contDiffAt
      (hU_open.mem_nhds hx)).of_le (by norm_num)).differentiableAt one_ne_zero
  unfold pderiv4 covectorLower4
  have hs := HasFDerivAt.fun_sum fun α (_ : α ∈ Finset.univ) =>
    (hgd δ α).hasFDerivAt.mul (hKd α).hasFDerivAt
  have hfn : (fun y : Vec4 => ∑ α : Fin 4, g y δ α * K y α) =
      (fun y : Vec4 => ∑ α : Fin 4, ((fun z => g z δ α) * fun z => K z α) y) := rfl
  rw [hfn, hs.fderiv, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- Symmetrizing `covDerivCovec4 g K` recovers `lieDerivMetric4 K g`. -/
lemma covDerivCovec4_add_swap_eq_lieDerivMetric4
    {g : Sym2Field4} {K : VecField4} {U : Set Vec4}
    (hU_open : IsOpen U)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hg_lor : IsLorentzianMetric4 g U)
    (hK_sm : ContDiffOn ℝ (⊤ : ℕ∞) K U)
    {x : Vec4} (hx : x ∈ U) (μ ν : Fin 4) :
    covDerivCovec4 g K x μ ν + covDerivCovec4 g K x ν μ = lieDerivMetric4 K g x μ ν := by
  have hgs_all : ∀ z ∈ U, ∀ a b : Fin 4, g z b a = g z a b := fun z hz a b => by
    have := congr_fun (congr_fun (hg_lor z hz).isSymm a) b
    simpa only [Matrix.transpose_apply] using this
  have hp_symm : ∀ c a b : Fin 4,
      pderiv4 c (fun z => g z b a) x = pderiv4 c (fun z => g z a b) x := by
    intro c a b
    have hev : (fun z => g z b a) =ᶠ[𝓝 x] fun z => g z a b := by
      filter_upwards [hU_open.mem_nhds hx] with z hz
      exact hgs_all z hz a b
    unfold pderiv4
    rw [hev.fderiv_eq]
  have hchr_contract : ∀ c d : Fin 4,
      (∑ σ : Fin 4, christoffel4 g x σ c d * covectorLower4 g K x σ) =
        ∑ α : Fin 4,
          ((1 / 2 : ℝ) *
            (pderiv4 c (fun z => g z d α) x +
             pderiv4 d (fun z => g z c α) x -
             pderiv4 α (fun z => g z c d) x)) * K x α := by
    intro c d
    unfold covectorLower4
    calc
      (∑ σ : Fin 4, christoffel4 g x σ c d * ∑ α : Fin 4, g x σ α * K x α)
        = ∑ α : Fin 4, (∑ σ : Fin 4, christoffel4 g x σ c d * g x σ α) * K x α := by
            simp only [Fin.sum_univ_four]
            ring
      _ = ∑ α : Fin 4,
            ((1 / 2 : ℝ) *
              (pderiv4 c (fun z => g z d α) x +
               pderiv4 d (fun z => g z c α) x -
               pderiv4 α (fun z => g z c d) x)) * K x α :=
            Finset.sum_congr rfl fun α _ => by
              rw [sum_christoffel4_mul_metric_eq hg_lor hx c d α]
  unfold covDerivCovec4 lieDerivMetric4
  rw [pderiv4_covectorLower4_eq hU_open hg_sm hK_sm hx μ ν,
      pderiv4_covectorLower4_eq hU_open hg_sm hK_sm hx ν μ,
      hchr_contract μ ν, hchr_contract ν μ]
  have hgs := hgs_all x hx
  simp only [Fin.sum_univ_four]
  simp_rw [hp_symm _ ν μ, hgs _ ν]
  ring

/-- For a Killing vector field `K`, `covDerivCovec4 g K` is skew-symmetric and equals `(1/2) d(K♭)`. -/
lemma covDerivCovec4_skew_and_half_curl_of_killing4
    {g : Sym2Field4} {K : VecField4} {U : Set Vec4}
    (hU_open : IsOpen U)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hg_lor : IsLorentzianMetric4 g U)
    (hK_sm : ContDiffOn ℝ (⊤ : ℕ∞) K U)
    (hK_kill : IsKillingField4 K g U)
    {x : Vec4} (hx : x ∈ U) (μ ν : Fin 4) :
    covDerivCovec4 g K x ν μ = -covDerivCovec4 g K x μ ν ∧
    covDerivCovec4 g K x μ ν =
      (1 / 2 : ℝ) *
        (pderiv4 μ (fun y => covectorLower4 g K y ν) x -
         pderiv4 ν (fun y => covectorLower4 g K y μ) x) := by
  have hsum := covDerivCovec4_add_swap_eq_lieDerivMetric4 hU_open hg_sm hg_lor hK_sm hx μ ν
  rw [hK_kill x hx μ ν] at hsum
  have hskew : covDerivCovec4 g K x ν μ = -covDerivCovec4 g K x μ ν := by linarith
  refine ⟨hskew, ?_⟩
  have hchr_symm : ∀ σ : Fin 4, christoffel4 g x σ ν μ = christoffel4 g x σ μ ν := by
    intro σ
    unfold christoffel4
    have hgs_all : ∀ z ∈ U, g z ν μ = g z μ ν := fun z hz => by
      have := congr_fun (congr_fun (hg_lor z hz).isSymm μ) ν
      simpa only [Matrix.transpose_apply] using this
    have hp_eq : ∀ ρ : Fin 4, pderiv4 ρ (fun z => g z ν μ) x = pderiv4 ρ (fun z => g z μ ν) x := by
      intro ρ
      have hev : (fun z => g z ν μ) =ᶠ[𝓝 x] fun z => g z μ ν := by
        filter_upwards [hU_open.mem_nhds hx] with z hz
        exact hgs_all z hz
      unfold pderiv4; rw [hev.fderiv_eq]
    simp_rw [hp_eq]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    ring
  have hdiff : covDerivCovec4 g K x μ ν - covDerivCovec4 g K x ν μ =
      pderiv4 μ (fun y => covectorLower4 g K y ν) x -
      pderiv4 ν (fun y => covectorLower4 g K y μ) x := by
    unfold covDerivCovec4
    simp_rw [hchr_symm]
    ring
  linarith

/-- Contracting `covDerivCovec4 g K x` with `K x` gives `(1/2) pderiv4 ν (killingNorm4 K g) x`. -/
lemma covDerivCovec4_mul_self_eq_half_pderiv_killingNorm4
    {g : Sym2Field4} {K : VecField4} {U : Set Vec4}
    (hU_open : IsOpen U)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hg_lor : IsLorentzianMetric4 g U)
    (hK_sm : ContDiffOn ℝ (⊤ : ℕ∞) K U)
    {x : Vec4} (hx : x ∈ U) (ν : Fin 4) :
    (∑ μ : Fin 4, covDerivCovec4 g K x ν μ * K x μ) =
      (1 / 2 : ℝ) * pderiv4 ν (killingNorm4 K g) x := by
  have hgs : ∀ a b : Fin 4, g x b a = g x a b := fun a b => by
    have := congr_fun (congr_fun (hg_lor x hx).isSymm a) b
    simpa only [Matrix.transpose_apply] using this
  have hgd : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g z a b) x := fun a b =>
    (((hg_sm a b).contDiffAt (hU_open.mem_nhds hx)).of_le (by norm_num)).differentiableAt one_ne_zero
  have hKd : ∀ a : Fin 4, DifferentiableAt ℝ (fun z => K z a) x := fun a =>
    ((((EuclideanSpace.proj a : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hK_sm).contDiffAt
      (hU_open.mem_nhds hx)).of_le (by norm_num)).differentiableAt one_ne_zero
  have hp_kn :
      pderiv4 ν (killingNorm4 K g) x =
        ∑ μ : Fin 4, ∑ α : Fin 4,
          (pderiv4 ν (fun z => g z μ α) x * K x μ * K x α +
           g x μ α * pderiv4 ν (fun z => K z μ) x * K x α +
           g x μ α * K x μ * pderiv4 ν (fun z => K z α) x) := by
    unfold pderiv4 killingNorm4 quadForm4 bilinForm4
    have hs := HasFDerivAt.fun_sum fun μ (_ : μ ∈ Finset.univ) =>
      HasFDerivAt.fun_sum fun α (_ : α ∈ Finset.univ) =>
        ((hgd μ α).hasFDerivAt.mul (hKd μ).hasFDerivAt).mul (hKd α).hasFDerivAt
    have hfn : (fun z : Vec4 => ∑ μ : Fin 4, ∑ α : Fin 4, g z μ α * K z μ * K z α) =
        (fun z : Vec4 => ∑ μ : Fin 4, ∑ α : Fin 4,
          (((fun y => g y μ α) * fun y => K y μ) * fun y => K y α) z) := rfl
    rw [hfn, hs.fderiv, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [_root_.add_apply, _root_.smul_apply,
      Pi.mul_apply, smul_eq_mul]
    ring
  have hchr_contract : ∀ μ : Fin 4,
      (∑ σ : Fin 4, christoffel4 g x σ ν μ * covectorLower4 g K x σ) =
        ∑ α : Fin 4,
          ((1 / 2 : ℝ) *
            (pderiv4 ν (fun z => g z μ α) x +
             pderiv4 μ (fun z => g z ν α) x -
             pderiv4 α (fun z => g z ν μ) x)) * K x α := by
    intro μ
    unfold covectorLower4
    calc
      (∑ σ : Fin 4, christoffel4 g x σ ν μ * ∑ α : Fin 4, g x σ α * K x α)
        = ∑ α : Fin 4, (∑ σ : Fin 4, christoffel4 g x σ ν μ * g x σ α) * K x α := by
            simp only [Fin.sum_univ_four]; ring
      _ = ∑ α : Fin 4,
            ((1 / 2 : ℝ) *
              (pderiv4 ν (fun z => g z μ α) x +
               pderiv4 μ (fun z => g z ν α) x -
               pderiv4 α (fun z => g z ν μ) x)) * K x α :=
            Finset.sum_congr rfl fun α _ => by
              rw [sum_christoffel4_mul_metric_eq hg_lor hx ν μ α]
  unfold covDerivCovec4
  simp_rw [pderiv4_covectorLower4_eq hU_open hg_sm hK_sm hx ν, hchr_contract]
  rw [hp_kn]
  have hp_symm : ∀ c a b : Fin 4,
      pderiv4 c (fun z => g z b a) x = pderiv4 c (fun z => g z a b) x := by
    intro c a b
    have hev : (fun z => g z b a) =ᶠ[𝓝 x] fun z => g z a b := by
      filter_upwards [hU_open.mem_nhds hx] with z hz
      have := congr_fun (congr_fun (hg_lor z hz).isSymm a) b
      simpa only [Matrix.transpose_apply] using this
    unfold pderiv4; rw [hev.fderiv_eq]
  simp only [Fin.sum_univ_four]
  simp_rw [hgs 1 0, hgs 2 0, hgs 3 0, hgs 2 1, hgs 3 1, hgs 3 2,
           hp_symm _ 1 0, hp_symm _ 2 0, hp_symm _ 3 0,
           hp_symm _ 2 1, hp_symm _ 3 1, hp_symm _ 3 2]
  ring

/-- If a `4 × 4` skew-symmetric bilinear form `F` vanishes when contracted on the left with `e₃`,
vanishes on `(e₀, e₁)`, and satisfies `F(J e_a, J e₂) = F(e_a, e₂)` for `a ∈ {0, 1}` where
`J e_a = -e_a + α_a • e₃` and `J e₂ = e₂ + β₀ • e₀ + β₁ • e₁ + β₃ • e₃`, while the `4 × 4` column
matrix `M = [e₀, e₁, e₂, e₃]` has `M.det ≠ 0`, then `F = 0`. -/
lemma skew4_eq_zero_of_pole_involution
    {F M : Matrix (Fin 4) (Fin 4) ℝ}
    (hskew : ∀ μ ν : Fin 4, F ν μ = -F μ ν)
    (hdet : M.det ≠ 0)
    (hker3 : ∀ μ : Fin 4, ∑ ν : Fin 4, F μ ν * M ν 3 = 0)
    (h01 : ∑ μ : Fin 4, ∑ ν : Fin 4, M μ 0 * F μ ν * M ν 1 = 0)
    (hneg02 : ∑ μ : Fin 4, ∑ ν : Fin 4, M μ 0 * F μ ν * M ν 2 =
      -(∑ μ : Fin 4, ∑ ν : Fin 4, M μ 0 * F μ ν * M ν 2))
    (hneg12 : ∑ μ : Fin 4, ∑ ν : Fin 4, M μ 1 * F μ ν * M ν 2 =
      -(∑ μ : Fin 4, ∑ ν : Fin 4, M μ 1 * F μ ν * M ν 2)) :
    ∀ μ ν : Fin 4, F μ ν = 0 := by
  let B : Matrix (Fin 4) (Fin 4) ℝ := M.transpose * F * M
  have hB_entry : ∀ a b : Fin 4,
      B a b = ∑ μ : Fin 4, ∑ ν : Fin 4, M μ a * F μ ν * M ν b := by
    intro a b
    dsimp only [B]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  have hdiagF : ∀ μ : Fin 4, F μ μ = 0 := fun μ => by linarith [hskew μ μ]
  have hB_skew : ∀ a b : Fin 4, B b a = -B a b := by
    intro a b
    rw [hB_entry b a, hB_entry a b]
    simp only [Fin.sum_univ_four]
    simp_rw [hdiagF, hskew 1 0, hskew 2 0, hskew 3 0, hskew 2 1, hskew 3 1, hskew 3 2]
    ring
  have hB_diag : ∀ a : Fin 4, B a a = 0 := fun a => by linarith [hB_skew a a]
  have hB_col3 : ∀ a : Fin 4, B a 3 = 0 := by
    intro a
    rw [hB_entry a 3]
    calc (∑ μ : Fin 4, ∑ ν : Fin 4, M μ a * F μ ν * M ν 3)
        = ∑ μ : Fin 4, M μ a * (∑ ν : Fin 4, F μ ν * M ν 3) := by
            simp only [Fin.sum_univ_four]; ring
      _ = 0 := by simp_rw [hker3, mul_zero, Finset.sum_const_zero]
  have hB01 : B 0 1 = 0 := by rw [hB_entry 0 1]; exact h01
  have hB02 : B 0 2 = 0 := by rw [hB_entry 0 2]; linarith [hneg02]
  have hB12 : B 1 2 = 0 := by rw [hB_entry 1 2]; linarith [hneg12]
  have hB_zero : B = 0 := by
    ext a b
    rw [Matrix.zero_apply]
    fin_cases a <;> fin_cases b <;> dsimp only
    · exact hB_diag 0
    · exact hB01
    · exact hB02
    · exact hB_col3 0
    · change B 1 0 = 0; linarith [hB_skew 0 1, hB01]
    · exact hB_diag 1
    · exact hB12
    · exact hB_col3 1
    · change B 2 0 = 0; linarith [hB_skew 0 2, hB02]
    · change B 2 1 = 0; linarith [hB_skew 1 2, hB12]
    · exact hB_diag 2
    · exact hB_col3 2
    · change B 3 0 = 0; linarith [hB_skew 0 3, hB_col3 0]
    · change B 3 1 = 0; linarith [hB_skew 1 3, hB_col3 1]
    · change B 3 2 = 0; linarith [hB_skew 2 3, hB_col3 2]
    · exact hB_diag 3
  have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have huMt : IsUnit M.transpose.det := by rw [Matrix.det_transpose]; exact huM
  have hF_eq : F = (M.transpose)⁻¹ * B * M⁻¹ := by
    dsimp only [B]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huMt,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huM, Matrix.mul_one]
  intro μ ν
  rw [hF_eq, hB_zero, Matrix.mul_zero, Matrix.zero_mul]
  rfl

/-- Pullback invariance of `covDerivCovec4` under a local `g`-isometry `Φ` fixing a vector field `K`
(`(dΦ_x) (K x) = K (Φ x)` near `x₀`): `Jᵀ * (covDerivCovec4 g K (Φ x₀)) * J = covDerivCovec4 g K x₀`. -/
lemma covDerivCovec4_pullback_isometry4
    {g : Sym2Field4} {K : VecField4} {U : Set Vec4} {Φ : Vec4 → Vec4}
    (hU_open : IsOpen U)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hg_lor : IsLorentzianMetric4 g U)
    (hK_sm : ContDiffOn ℝ (⊤ : ℕ∞) K U)
    (hK_kill : IsKillingField4 K g U)
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ U)
    (hΦ_maps : MapsTo Φ U U)
    (hΦ_iso : ∀ x ∈ U, pullbackSym2_4 Φ g x = g x)
    (hΦ_K : ∀ x ∈ U, fderiv ℝ Φ x (K x) = K (Φ x))
    {x₀ : Vec4} (hx₀ : x₀ ∈ U) :
    (jacobianMat4 Φ x₀).transpose *
      Matrix.of (fun μ ν => covDerivCovec4 g K (Φ x₀) μ ν) *
      jacobianMat4 Φ x₀ =
    Matrix.of (fun μ ν => covDerivCovec4 g K x₀ μ ν) := by
  have hjac_apply : ∀ (x : Vec4), x ∈ U → ∀ (v : Vec4) (σ : Fin 4),
      (fderiv ℝ Φ x v) σ = ∑ μ : Fin 4, jacobianMat4 Φ x σ μ * v μ := by
    intro x hx v σ
    have hΦ_d : DifferentiableAt ℝ Φ x :=
      ((hΦ_sm.contDiffAt (hU_open.mem_nhds hx)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hv : v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := by
      ext ν
      simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        basisVec4_coord_ite]
      fin_cases ν <;> norm_num [Fin.ext_iff]
    have hproj : ContinuousLinearMap.comp (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ) (fderiv ℝ Φ x) =
        fderiv ℝ (fun z => Φ z σ) x :=
      ((EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp x hΦ_d.hasFDerivAt).fderiv.symm
    change (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ) (fderiv ℝ Φ x v) = _
    rw [← ContinuousLinearMap.comp_apply, hproj]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have hω_pull : ∀ x ∈ U, ∀ ν : Fin 4,
      (∑ β : Fin 4, jacobianMat4 Φ x β ν * covectorLower4 g K (Φ x) β) =
        covectorLower4 g K x ν := by
    intro x hx ν
    have hiso := hΦ_iso x hx
    have hKx : ∀ β : Fin 4, K (Φ x) β = ∑ α : Fin 4, jacobianMat4 Φ x β α * K x α := by
      intro β; rw [← hΦ_K x hx, hjac_apply x hx (K x) β]
    unfold covectorLower4
    simp_rw [hKx]
    have hsum :
        (∑ β : Fin 4, jacobianMat4 Φ x β ν *
          ∑ α : Fin 4, g (Φ x) β α * ∑ μ : Fin 4, jacobianMat4 Φ x α μ * K x μ) =
        ∑ μ : Fin 4, (pullbackSym2_4 Φ g x ν μ) * K x μ := by
      unfold pullbackSym2_4
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      ring
    rw [hsum, hiso]
  have hω_sm : ∀ β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covectorLower4 g K y β) U :=
    fun β => ContDiffOn.sum fun α _ => (hg_sm β α).mul
      ((EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hK_sm)
  have hΦ_d₀ : DifferentiableAt ℝ Φ x₀ :=
    ((hΦ_sm.contDiffAt (hU_open.mem_nhds hx₀)).of_le (by norm_num)).differentiableAt one_ne_zero
  have hJ_cd : ∀ β ν : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => jacobianMat4 Φ x β ν) x₀ := by
    intro β ν
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => Φ x β) x₀ :=
      ((EuclideanSpace.proj β : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hΦ_sm).contDiffAt
        (hU_open.mem_nhds hx₀)
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 ν)).contDiff.contDiffAt.comp x₀
      (hc.fderiv_right (by norm_num)))
  have hp_comm : ∀ β μ ν : Fin 4,
      pderiv4 μ (fun x => jacobianMat4 Φ x β ν) x₀ =
        pderiv4 ν (fun x => jacobianMat4 Φ x β μ) x₀ := by
    intro β μ ν
    have hc2 : ContDiffAt ℝ 2 (fun x => Φ x β) x₀ :=
      (((EuclideanSpace.proj β : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hΦ_sm).contDiffAt
        (hU_open.mem_nhds hx₀)).of_le (by norm_num)
    have hfd_d : DifferentiableAt ℝ (fderiv ℝ (fun x => Φ x β)) x₀ :=
      (hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hev_app : ∀ a b : Fin 4,
        pderiv4 a (fun x => jacobianMat4 Φ x β b) x₀ =
          fderiv ℝ (fderiv ℝ (fun x => Φ x β)) x₀ (basisVec4 a) (basisVec4 b) := by
      intro a b
      let ev : (Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec4 b)
      have hd : HasFDerivAt (fun x => ev (fderiv ℝ (fun z => Φ z β) x))
          (ev.comp (fderiv ℝ (fderiv ℝ (fun z => Φ z β)) x₀)) x₀ :=
        ev.hasFDerivAt.comp x₀ hfd_d.hasFDerivAt
      unfold pderiv4 jacobianMat4
      change fderiv ℝ (fun x => ev (fderiv ℝ (fun z => Φ z β) x)) x₀ (basisVec4 a) = _
      rw [hd.fderiv]; rfl
    rw [hev_app μ ν, hev_app ν μ]
    exact (hc2.isSymmSndFDerivAt (by norm_num)).eq (basisVec4 μ) (basisVec4 ν)
  have hp_ω_comp : ∀ β μ : Fin 4,
      pderiv4 μ (fun x => covectorLower4 g K (Φ x) β) x₀ =
        ∑ α : Fin 4, jacobianMat4 Φ x₀ α μ *
          pderiv4 α (fun y => covectorLower4 g K y β) (Φ x₀) := by
    intro β μ
    have hωd : DifferentiableAt ℝ (fun y => covectorLower4 g K y β) (Φ x₀) :=
      (((hω_sm β).contDiffAt (hU_open.mem_nhds (hΦ_maps hx₀))).of_le
        (by norm_num)).differentiableAt one_ne_zero
    unfold pderiv4
    change fderiv ℝ ((fun y => covectorLower4 g K y β) ∘ Φ) x₀ (basisVec4 μ) = _
    rw [fderiv_comp x₀ hωd hΦ_d₀, ContinuousLinearMap.comp_apply]
    have hv : fderiv ℝ Φ x₀ (basisVec4 μ) =
        ∑ α : Fin 4, (jacobianMat4 Φ x₀ α μ) • basisVec4 α := by
      ext σ
      rw [hjac_apply x₀ hx₀ (basisVec4 μ) σ]
      simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        basisVec4_coord_ite]
      fin_cases σ <;> fin_cases μ <;> norm_num [Fin.ext_iff]
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, smul_eq_mul]
  have hp_pull : ∀ μ ν : Fin 4,
      pderiv4 μ (fun x => covectorLower4 g K x ν) x₀ =
        ∑ β : Fin 4,
          (pderiv4 μ (fun x => jacobianMat4 Φ x β ν) x₀ * covectorLower4 g K (Φ x₀) β +
           jacobianMat4 Φ x₀ β ν *
             ∑ α : Fin 4, jacobianMat4 Φ x₀ α μ *
               pderiv4 α (fun y => covectorLower4 g K y β) (Φ x₀)) := by
    intro μ ν
    have hev : (fun x => covectorLower4 g K x ν) =ᶠ[𝓝 x₀]
        fun x => ∑ β : Fin 4, jacobianMat4 Φ x β ν * covectorLower4 g K (Φ x) β := by
      filter_upwards [hU_open.mem_nhds hx₀] with x hx
      exact (hω_pull x hx ν).symm
    have hev_p : pderiv4 μ (fun x => covectorLower4 g K x ν) x₀ =
        fderiv ℝ (fun x => ∑ β : Fin 4, jacobianMat4 Φ x β ν * covectorLower4 g K (Φ x) β)
          x₀ (basisVec4 μ) := by
      unfold pderiv4
      rw [hev.fderiv_eq]
    rw [hev_p]
    let f1 : Fin 4 → Vec4 → ℝ := fun β z => jacobianMat4 Φ z β ν
    let f2 : Fin 4 → Vec4 → ℝ := fun β z => covectorLower4 g K (Φ z) β
    have hd1 : ∀ β : Fin 4, HasFDerivAt (f1 β) (fderiv ℝ (f1 β) x₀) x₀ := fun β =>
      (((hJ_cd β ν).of_le (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hd2 : ∀ β : Fin 4, HasFDerivAt (f2 β) (fderiv ℝ (f2 β) x₀) x₀ := fun β =>
      (((((hω_sm β).contDiffAt (hU_open.mem_nhds (hΦ_maps hx₀))).of_le
        (by norm_num)).differentiableAt one_ne_zero).comp x₀ hΦ_d₀).hasFDerivAt
    have hs : HasFDerivAt (fun x => ∑ β : Fin 4, f1 β x * f2 β x)
        (∑ β : Fin 4, (f1 β x₀ • fderiv ℝ (f2 β) x₀ + f2 β x₀ • fderiv ℝ (f1 β) x₀)) x₀ :=
      HasFDerivAt.fun_sum fun β _ => (hd1 β).mul (hd2 β)
    change fderiv ℝ (fun x => ∑ β : Fin 4, f1 β x * f2 β x) x₀ (basisVec4 μ) = _
    rw [hs.fderiv, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    have h1 : fderiv ℝ (f2 β) x₀ (basisVec4 μ) =
        pderiv4 μ (fun z => covectorLower4 g K (Φ z) β) x₀ := rfl
    have h2 : fderiv ℝ (f1 β) x₀ (basisVec4 μ) =
        pderiv4 μ (fun z => jacobianMat4 Φ z β ν) x₀ := rfl
    rw [h1, h2]
    dsimp only [f1, f2]
    rw [hp_ω_comp β μ]
    ring
  ext μ ν
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [(covDerivCovec4_skew_and_half_curl_of_killing4 hU_open hg_sm hg_lor hK_sm hK_kill hx₀ μ ν).2,
      hp_pull μ ν, hp_pull ν μ]
  have hcurl_Φ : ∀ α β : Fin 4,
      covDerivCovec4 g K (Φ x₀) α β =
        (1 / 2 : ℝ) *
          (pderiv4 α (fun y => covectorLower4 g K y β) (Φ x₀) -
           pderiv4 β (fun y => covectorLower4 g K y α) (Φ x₀)) :=
    fun α β => (covDerivCovec4_skew_and_half_curl_of_killing4 hU_open hg_sm hg_lor
      hK_sm hK_kill (hΦ_maps hx₀) α β).2
  simp_rw [hcurl_Φ, hp_comm _ ν μ]
  simp only [Fin.sum_univ_four]
  ring

/-- Derivative `d/dθ (ΦZ θ x) = Z (ΦZ θ x)` along a `IsStationaryEffectivePeriodicFlow4`. -/
lemma hasDerivAt_statPeriodicFlow4
    {Z : VecField4} {ΦZ : ℝ → Vec4 → Vec4} {g : Sym2Field4} {U : Set Vec4}
    (hStat : IsStationaryEffectivePeriodicFlow4 Z ΦZ g U)
    {x : Vec4} (hx : x ∈ U) (θ : ℝ) :
    HasDerivAt (fun τ : ℝ => ΦZ τ x) (Z (ΦZ θ x)) θ := by
  rw [vec4_hasDerivAt_iff_coords]
  intro σ
  have hgen := hStat.flow_generator (ΦZ θ x) (hStat.flow_maps θ hx) σ
  have hlin : HasDerivAt (fun u : ℝ => u - θ) (1 - 0) θ :=
    (hasDerivAt_id θ).fun_sub (hasDerivAt_const θ θ)
  have hat : HasDerivAt (fun τ : ℝ => ΦZ τ (ΦZ θ x) σ) (Z (ΦZ θ x) σ) ((fun u : ℝ => u - θ) θ) := by
    dsimp only
    rw [sub_self]
    exact hgen
  have hc := HasDerivAt.comp (h := fun u : ℝ => u - θ) θ hat hlin
  have hfn : ((fun τ : ℝ => ΦZ τ (ΦZ θ x) σ) ∘ fun u : ℝ => u - θ) = fun u : ℝ => ΦZ u x σ := by
    funext u
    dsimp only [Function.comp_def]
    rw [← hStat.flow_add (u - θ) θ x hx, sub_add_cancel]
  rw [hfn, sub_zero, mul_one] at hc
  exact hc

/-- At a calibrated NHEK north horizon pole `x_pole = Ψ₀ 0 (mkVec3 0 0 1) ∈ S.horizonCylinder`
where the frame `M = [e₀, e₁, L₀ x_pole, basisVec4 0]` is nonsingular with Gram matrix
`diag(2 a₀², 2 a₀²) ⊕ !![0, 1; 1, 0]`, any effective `2π`-periodic Killing flow `(Z, ΦZ)` on
`stationaryCylinder4 W_k` (`S.horizonSection3 ⊆ W_k ⊆ S.Ω₃`) whose horizon generator
`K = stationaryVec4 - Ω_rot • Z` (`Ω_rot ≠ 0`) makes `S.horizonCylinder` a degenerate Killing
horizon satisfies `Z x_pole = 0`, `K x_pole = basisVec4 0`, and `ΦZ θ x_pole = x_pole` for all `θ`. -/
lemma horizon_killing_pole_zero_and_fix
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {W_k : Set Vec3} (hWk_open : IsOpen W_k) (hWk_sub : W_k ⊆ S.Ω₃)
    (hH_Wk : S.horizonSection3 ⊆ W_k)
    {Z : VecField4} {ΦZ : ℝ → Vec4 → Vec4} {Ω_rot : ℝ} (hΩ_ne : Ω_rot ≠ 0)
    (hStat : IsStationaryEffectivePeriodicFlow4 Z ΦZ S.g (stationaryCylinder4 W_k))
    (hDeg : IsDegenerateKillingHorizon4 S.g
      (fun x => stationaryVec4 x - Ω_rot • Z x) (stationaryCylinder4 W_k) S.horizonCylinder)
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} {M : Matrix (Fin 4) (Fin 4) ℝ}
    {a₀ r₀ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ S.horizonCylinder)
    (hM_det : M.det ≠ 0)
    (hM_col0 : ∀ μ : Fin 4, M μ 0 = fderiv ℝ (Ψ₀ 0) (mkVec3 0 0 1) (basisVec3 0) μ)
    (hM_col1 : ∀ μ : Fin 4, M μ 1 = fderiv ℝ (Ψ₀ 0) (mkVec3 0 0 1) (basisVec3 1) μ)
    (hM_col3 : ∀ μ : Fin 4, M μ 3 = basisVec4 0 μ)
    (hGM : M.transpose * S.g (Ψ₀ 0 (mkVec3 0 0 1)) * M =
      !![2 * a₀ ^ 2, 0, 0, 0;
         0, 2 * a₀ ^ 2, 0, 0;
         0, 0, 0, 1;
         0, 0, 1, 0]) :
    let x_pole : Vec4 := Ψ₀ 0 (mkVec3 0 0 1)
    let K : VecField4 := fun x => stationaryVec4 x - Ω_rot • Z x
    Z x_pole = 0 ∧
    K x_pole = basisVec4 0 ∧
    (∀ θ : ℝ, ΦZ θ x_pole = x_pole) := by
  intro x_pole K
  let p_N : Vec3 := mkVec3 0 0 1
  let U_k : Set Vec4 := stationaryCylinder4 W_k
  have hUk_open : IsOpen U_k := isOpen_stationaryCylinder4_e4 hWk_open
  have hpN_S2 : p_N ∈ unitSphere2 := by
    change ‖p_N‖ = 1; rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, p_N, mkVec3, Real.norm_eq_abs]; norm_num
  have hpN_O : p_N ∈ O_S2 := hS2_O hpN_S2
  have hx_H : x_pole ∈ S.horizonCylinder := hΨ₀_H p_N hpN_O
  have hx_Uk : x_pole ∈ U_k := hH_Wk hx_H
  rcases hDeg.embedded_null_hypersurface with ⟨f_k, hfk_sm, hH_fk, _, _, hfk_norm⟩
  rcases hfk_norm x_pole hx_H with ⟨α_k, _, hK_fk⟩
  have hfk_d : DifferentiableAt ℝ f_k x_pole :=
    ((hfk_sm.contDiffAt (hUk_open.mem_nhds hx_Uk)).of_le (by norm_num)).differentiableAt one_ne_zero
  have hfd_fk : ∀ v : Vec4, fderiv ℝ f_k x_pole v = ∑ ν : Fin 4, v ν * pderiv4 ν f_k x_pole :=
    fderiv_apply_eq_sum_pderiv4_qh hfk_d
  have hK_orth_of_tan : ∀ v : Vec4, fderiv ℝ f_k x_pole v = 0 →
      (∑ μ : Fin 4, ∑ ν : Fin 4, S.g x_pole μ ν * K x_pole μ * v ν) = 0 := by
    intro v hv0
    calc (∑ μ : Fin 4, ∑ ν : Fin 4, S.g x_pole μ ν * K x_pole μ * v ν)
        = ∑ ν : Fin 4, (∑ μ : Fin 4, S.g x_pole μ ν * K x_pole μ) * v ν := by
            simp only [Fin.sum_univ_four]; ring
      _ = ∑ ν : Fin 4, (α_k * pderiv4 ν f_k x_pole) * v ν :=
            Finset.sum_congr rfl fun ν _ => by rw [hK_fk ν]
      _ = α_k * (∑ ν : Fin 4, v ν * pderiv4 ν f_k x_pole) := by
            simp only [Fin.sum_univ_four]; ring
      _ = 0 := by rw [← hfd_fk v, hv0, mul_zero]
  have h0_ioo : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
  have hΨ0_d : DifferentiableAt ℝ (Ψ₀ 0) p_N :=
    (((hΨ₀_sm.contDiffAt ((isOpen_Ioo.prod hOpen_O).mem_nhds ⟨h0_ioo, hpN_O⟩)).of_le
      (by norm_num)).differentiableAt one_ne_zero).comp p_N
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) p_N).differentiableAt
  have hfk_Ψ0 : ∀ i : Fin 3, fderiv ℝ f_k x_pole (fderiv ℝ (Ψ₀ 0) p_N (basisVec3 i)) = 0 := by
    intro i
    have hev : (f_k ∘ Ψ₀ 0) =ᶠ[𝓝 p_N] fun _ => (0 : ℝ) := by
      filter_upwards [hOpen_O.mem_nhds hpN_O] with q hq
      have hqH : Ψ₀ 0 q ∈ S.horizonCylinder := hΨ₀_H q hq
      rw [hH_fk] at hqH; exact hqH.2
    have hcomp : fderiv ℝ (f_k ∘ Ψ₀ 0) p_N (basisVec3 i) = 0 := by
      rw [hev.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
    rwa [fderiv_comp p_N hfk_d hΨ0_d, ContinuousLinearMap.comp_apply] at hcomp
  have hfk_T : fderiv ℝ f_k x_pole (basisVec4 0) = 0 := by
    have hγ : HasDerivAt (fun s : ℝ => stationaryFlow4 s x_pole) (basisVec4 0) 0 := by
      rw [vec4_hasDerivAt_iff_coords]
      intro μ; exact S.horizon_data.flow_generator x_pole (hWk_sub hx_Uk) μ
    have hat : HasFDerivAt f_k (fderiv ℝ f_k x_pole) (stationaryFlow4 0 x_pole) := by
      rw [S.horizon_data.flow_zero x_pole (hWk_sub hx_Uk)]; exact hfk_d.hasFDerivAt
    have hc := hat.comp_hasDerivAt (0 : ℝ) hγ
    have hfn : (f_k ∘ fun s : ℝ => stationaryFlow4 s x_pole) = fun _ => (0 : ℝ) := by
      funext s
      have hsH : stationaryFlow4 s x_pole ∈ S.horizonCylinder := by
        change spatialProj4 (stationaryFlow4 s x_pole) ∈ S.horizonSection3
        rw [spatialProj4_stationaryFlow4_e4]; exact hx_H
      rw [hH_fk] at hsH; exact hsH.2
    rw [hfn] at hc
    exact hc.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have horth0 : (∑ μ : Fin 4, ∑ ν : Fin 4, S.g x_pole μ ν * K x_pole μ * M ν 0) = 0 := by
    simp_rw [hM_col0]; exact hK_orth_of_tan _ (hfk_Ψ0 0)
  have horth1 : (∑ μ : Fin 4, ∑ ν : Fin 4, S.g x_pole μ ν * K x_pole μ * M ν 1) = 0 := by
    simp_rw [hM_col1]; exact hK_orth_of_tan _ (hfk_Ψ0 1)
  have horth3 : (∑ μ : Fin 4, ∑ ν : Fin 4, S.g x_pole μ ν * K x_pole μ * M ν 3) = 0 := by
    simp_rw [hM_col3]; exact hK_orth_of_tan _ hfk_T
  have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
  let c : Fin 4 → ℝ := M⁻¹.mulVec (fun μ => K x_pole μ)
  have hK_Mc : ∀ μ : Fin 4, K x_pole μ = ∑ a : Fin 4, M μ a * c a := by
    intro μ
    have h1 : (M * M⁻¹).mulVec (fun ν => K x_pole ν) μ = K x_pole μ := by
      rw [Matrix.mul_nonsing_inv M huM, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec] at h1
    simpa only [Matrix.mulVec, dotProduct, c] using h1.symm
  have hpair_GM : ∀ b : Fin 4,
      (∑ μ : Fin 4, ∑ ν : Fin 4, S.g x_pole μ ν * K x_pole μ * M ν b) =
        ∑ a : Fin 4, (M.transpose * S.g x_pole * M) a b * c a := by
    intro b
    simp_rw [hK_Mc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  rw [hpair_GM 0, hGM, Fin.sum_univ_four] at horth0
  rw [hpair_GM 1, hGM, Fin.sum_univ_four] at horth1
  rw [hpair_GM 3, hGM, Fin.sum_univ_four] at horth3
  change (2 * a₀ ^ 2) * c 0 + 0 * c 1 + 0 * c 2 + 0 * c 3 = 0 at horth0
  change 0 * c 0 + (2 * a₀ ^ 2) * c 1 + 0 * c 2 + 0 * c 3 = 0 at horth1
  change 0 * c 0 + 0 * c 1 + 1 * c 2 + 0 * c 3 = 0 at horth3
  have horth0' : (2 * a₀ ^ 2) * c 0 = 0 := by linarith
  have horth1' : (2 * a₀ ^ 2) * c 1 = 0 := by linarith
  have ha0_sq_pos : 0 < 2 * a₀ ^ 2 := by positivity
  have hc0 : c 0 = 0 := (mul_eq_zero.mp horth0').resolve_left ha0_sq_pos.ne'
  have hc1 : c 1 = 0 := (mul_eq_zero.mp horth1').resolve_left ha0_sq_pos.ne'
  have hc2 : c 2 = 0 := by linarith
  have hK_c3 : K x_pole = (c 3) • basisVec4 0 := by
    ext μ
    rw [hK_Mc μ, PiLp.smul_apply, smul_eq_mul, ← hM_col3 μ]
    simp only [Fin.sum_univ_four, hc0, hc1, hc2, mul_zero, zero_add]
    ring
  let μ_z : ℝ := (1 - c 3) / Ω_rot
  have hZ_pole_μ : Z x_pole = μ_z • basisVec4 0 := by
    ext σ
    have hKσ := congr_arg (fun v : Vec4 => v σ) hK_c3
    dsimp only [K, stationaryVec4] at hKσ
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hKσ ⊢
    dsimp only [μ_z]
    field_simp [hΩ_ne]
    linarith
  have hZ_time := stationaryEffectivePeriodicFlow4_time_indep hWk_open hStat
  have hZ_along_T : ∀ s : ℝ, Z (stationaryFlow4 s x_pole) = μ_z • basisVec4 0 := by
    intro s
    have hq_Wk : spatialProj4 x_pole ∈ W_k := hx_Uk
    have h1 : stationaryFlow4 s x_pole = spacetimePoint4 (x_pole 0 + s) (spatialProj4 x_pole) := by
      conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 x_pole, stationaryFlow4_spacetimePoint4_e4]
    have h2 : x_pole = spacetimePoint4 (x_pole 0) (spatialProj4 x_pole) :=
      (spacetimePoint4_spatialProj4_e4 x_pole).symm
    rw [h1, hZ_time _ hq_Wk (x_pole 0 + s), ← hZ_time _ hq_Wk (x_pole 0), ← h2, hZ_pole_μ]
  have hflow_eq_stat : ∀ θ : ℝ, ΦZ θ x_pole = stationaryFlow4 (μ_z * θ) x_pole := by
    intro θ
    let a := min (0 : ℝ) θ
    let b := max (0 : ℝ) θ
    have h0_ab : (0 : ℝ) ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
    have hθ_ab : θ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
    have heq := ode_unique_on_Icc_normed hUk_open (hStat.smooth_Z.of_le (by norm_num)) h0_ab
      (fun u _ => hStat.flow_maps u hx_Uk)
      (fun u _ => by
        change spatialProj4 (stationaryFlow4 (μ_z * u) x_pole) ∈ W_k
        rw [spatialProj4_stationaryFlow4_e4]; exact hx_Uk)
      (fun u _ => hasDerivAt_statPeriodicFlow4 hStat hx_Uk u)
      (fun u _ => by
        rw [hZ_along_T (μ_z * u)]
        rw [vec4_hasDerivAt_iff_coords]
        intro σ
        dsimp only [stationaryFlow4]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hd1 : HasDerivAt (fun w : ℝ => μ_z * w) (0 * u + μ_z * 1) u :=
          (hasDerivAt_const u μ_z).mul (hasDerivAt_id u)
        have hd2 : HasDerivAt (fun w : ℝ => (μ_z * w) * basisVec4 0 σ)
            ((0 * u + μ_z * 1) * basisVec4 0 σ + (μ_z * u) * 0) u :=
          hd1.mul (hasDerivAt_const u (basisVec4 0 σ))
        have hd3 : HasDerivAt (fun w : ℝ => x_pole σ + (μ_z * w) * basisVec4 0 σ)
            (0 + ((0 * u + μ_z * 1) * basisVec4 0 σ + (μ_z * u) * 0)) u :=
          (hasDerivAt_const u (x_pole σ)).fun_add hd2
        simpa only [zero_mul, mul_one, mul_zero, add_zero, zero_add] using hd3)
      (by rw [hStat.flow_zero x_pole hx_Uk, mul_zero]; unfold stationaryFlow4; simp only [zero_smul, add_zero])
    exact heq θ hθ_ab
  have hμ_zero : μ_z = 0 := by
    have hper := hflow_eq_stat (2 * Real.pi)
    rw [hStat.flow_period x_pole hx_Uk] at hper
    have h0 := congr_arg (fun v : Vec4 => v 0) hper
    dsimp only [stationaryFlow4] at h0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_coord_ite, ↓reduceIte,
      mul_one] at h0
    have hprod : μ_z * (2 * Real.pi) = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right (by positivity)
  have hZ0 : Z x_pole = 0 := by rw [hZ_pole_μ, hμ_zero, zero_smul]
  have hK0 : K x_pole = basisVec4 0 := by
    dsimp only [K, stationaryVec4]; rw [hZ0, smul_zero, sub_zero]
  refine ⟨hZ0, hK0, fun θ => ?_⟩
  rw [hflow_eq_stat θ, hμ_zero, zero_mul]
  unfold stationaryFlow4; simp only [zero_smul, add_zero]

/-- Under the hypotheses of `horizon_killing_pole_zero_and_fix` on a connected collar `W_k`,
the Killing horizon generator `K = stationaryVec4 - Ω_rot • Z` also has vanishing covariant `1`-jet
`covDerivCovec4 S.g K x_pole = 0` at the north pole `x_pole = Ψ₀ 0 (mkVec3 0 0 1)`. -/
lemma horizon_killing_pole_covDeriv_zero
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {W_k : Set Vec3} (hWk_open : IsOpen W_k) (hWk_conn : IsConnected W_k)
    (hWk_sub : W_k ⊆ S.Ω₃) (hH_Wk : S.horizonSection3 ⊆ W_k)
    {Z : VecField4} {ΦZ : ℝ → Vec4 → Vec4} {Ω_rot : ℝ}
    (hStat : IsStationaryEffectivePeriodicFlow4 Z ΦZ S.g (stationaryCylinder4 W_k))
    (hEff : IsEffectivePeriodicKillingFlow4 S.g stationaryVec4 stationaryFlow4
      Z ΦZ (stationaryCylinder4 W_k) S.horizonCylinder)
    (hDeg : IsDegenerateKillingHorizon4 S.g
      (fun x => stationaryVec4 x - Ω_rot • Z x) (stationaryCylinder4 W_k) S.horizonCylinder)
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} {M : Matrix (Fin 4) (Fin 4) ℝ}
    {a₀ r₀ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ S.horizonCylinder)
    (hM_det : M.det ≠ 0)
    (hM_col0 : ∀ μ : Fin 4, M μ 0 = fderiv ℝ (Ψ₀ 0) (mkVec3 0 0 1) (basisVec3 0) μ)
    (hM_col1 : ∀ μ : Fin 4, M μ 1 = fderiv ℝ (Ψ₀ 0) (mkVec3 0 0 1) (basisVec3 1) μ)
    (hM_col3 : ∀ μ : Fin 4, M μ 3 = basisVec4 0 μ)
    (hGM : M.transpose * S.g (Ψ₀ 0 (mkVec3 0 0 1)) * M =
      !![2 * a₀ ^ 2, 0, 0, 0;
         0, 2 * a₀ ^ 2, 0, 0;
         0, 0, 0, 1;
         0, 0, 1, 0])
    (hK_pole : (fun x => stationaryVec4 x - Ω_rot • Z x) (Ψ₀ 0 (mkVec3 0 0 1)) = basisVec4 0)
    (hΦZ_pole : ∀ θ : ℝ, ΦZ θ (Ψ₀ 0 (mkVec3 0 0 1)) = Ψ₀ 0 (mkVec3 0 0 1)) :
    ∀ μ ν : Fin 4,
      covDerivCovec4 S.g (fun x => stationaryVec4 x - Ω_rot • Z x)
        (Ψ₀ 0 (mkVec3 0 0 1)) μ ν = 0 := by
  let p_N : Vec3 := mkVec3 0 0 1
  let x_pole : Vec4 := Ψ₀ 0 p_N
  let K : VecField4 := fun x => stationaryVec4 x - Ω_rot • Z x
  have hKp : K x_pole = basisVec4 0 := hK_pole
  let U_k : Set Vec4 := stationaryCylinder4 W_k
  have hUk_open : IsOpen U_k := isOpen_stationaryCylinder4_e4 hWk_open
  have hUk_conn : IsConnected U_k := isConnected_stationaryCylinder4_e4 hWk_conn
  have hUk_sub : U_k ⊆ stationaryCylinder4 S.Ω₃ := fun _ hx => hWk_sub hx
  have hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.g z μ ν) U_k :=
    fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono hUk_sub
  have hg_lor : IsLorentzianMetric4 S.g U_k :=
    fun z hz => S.horizon_data.vacuum.lorentzian z (hUk_sub hz)
  have hpN_S2 : p_N ∈ unitSphere2 := by
    change ‖p_N‖ = 1; rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, p_N, mkVec3, Real.norm_eq_abs]; norm_num
  have hpN_O : p_N ∈ O_S2 := hS2_O hpN_S2
  have hx_H : x_pole ∈ S.horizonCylinder := hΨ₀_H p_N hpN_O
  have hx_Uk : x_pole ∈ U_k := hH_Wk hx_H
  let F : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν => covDerivCovec4 S.g K x_pole μ ν
  have hF_skew : ∀ μ ν : Fin 4, F ν μ = -F μ ν := fun μ ν =>
    (covDerivCovec4_skew_and_half_curl_of_killing4 hUk_open hg_sm hg_lor
      hDeg.smooth_K hDeg.killing_K hx_Uk μ ν).1
  have hF_curl : ∀ μ ν : Fin 4,
      F μ ν = (1 / 2 : ℝ) *
        (pderiv4 μ (fun y => covectorLower4 S.g K y ν) x_pole -
         pderiv4 ν (fun y => covectorLower4 S.g K y μ) x_pole) := fun μ ν =>
    (covDerivCovec4_skew_and_half_curl_of_killing4 hUk_open hg_sm hg_lor
      hDeg.smooth_K hDeg.killing_K hx_Uk μ ν).2
  have hker3 : ∀ μ : Fin 4, ∑ ν : Fin 4, F μ ν * M ν 3 = 0 := by
    intro μ
    have hM3 : ∀ ν : Fin 4, M ν 3 = K x_pole ν := fun ν => by rw [hM_col3 ν, hKp]
    simp_rw [hM3]
    change ∑ ν : Fin 4, covDerivCovec4 S.g K x_pole μ ν * K x_pole ν = 0
    rw [covDerivCovec4_mul_self_eq_half_pderiv_killingNorm4 hUk_open hg_sm hg_lor
      hDeg.smooth_K hx_Uk μ, hDeg.zero_surface_gravity x_pole hx_H μ, mul_zero]
  have h0_ioo : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
  have hΨ0_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Ψ₀ 0) O_S2 :=
    hΨ₀_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun q hq => ⟨h0_ioo, hq⟩
  have hω_cd : ∀ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covectorLower4 S.g K y ν) U_k :=
    fun ν => ContDiffOn.sum fun α _ => (hg_sm ν α).mul
      ((EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hDeg.smooth_K)
  rcases hDeg.embedded_null_hypersurface with ⟨f_k, hfk_sm, hH_fk, _, _, hfk_norm⟩
  have hpull_zero : ∀ q ∈ O_S2, ∀ i : Fin 3,
      (∑ ν : Fin 4, covectorLower4 S.g K (Ψ₀ 0 q) ν *
        (fderiv ℝ (Ψ₀ 0) q (basisVec3 i)) ν) = 0 := by
    intro q hq i
    have hqH : Ψ₀ 0 q ∈ S.horizonCylinder := hΨ₀_H q hq
    have hqUk : Ψ₀ 0 q ∈ U_k := hH_Wk hqH
    rcases hfk_norm (Ψ₀ 0 q) hqH with ⟨α_q, _, hK_fk⟩
    have hfk_d : DifferentiableAt ℝ f_k (Ψ₀ 0 q) :=
      ((hfk_sm.contDiffAt (hUk_open.mem_nhds hqUk)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hΨ_d : DifferentiableAt ℝ (Ψ₀ 0) q :=
      ((hΨ0_cd.contDiffAt (hOpen_O.mem_nhds hq)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hev : (f_k ∘ Ψ₀ 0) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [hOpen_O.mem_nhds hq] with z hz
      have hzH : Ψ₀ 0 z ∈ S.horizonCylinder := hΨ₀_H z hz
      rw [hH_fk] at hzH; exact hzH.2
    have hcomp0 : fderiv ℝ (f_k ∘ Ψ₀ 0) q (basisVec3 i) = 0 := by
      rw [hev.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
    rw [fderiv_comp q hfk_d hΨ_d, ContinuousLinearMap.comp_apply,
        fderiv_apply_eq_sum_pderiv4_qh hfk_d] at hcomp0
    have hω_eq : ∀ ν : Fin 4, covectorLower4 S.g K (Ψ₀ 0 q) ν = α_q * pderiv4 ν f_k (Ψ₀ 0 q) := by
      intro ν
      have hlor_q := hg_lor (Ψ₀ 0 q) hqUk
      have hgs_q : ∀ a b : Fin 4, S.g (Ψ₀ 0 q) b a = S.g (Ψ₀ 0 q) a b := fun a b => by
        have := congr_fun (congr_fun hlor_q.isSymm a) b
        simpa only [Matrix.transpose_apply] using this
      unfold covectorLower4
      rw [← hK_fk ν]
      exact Finset.sum_congr rfl fun μ _ => by rw [hgs_q μ ν]
    simp_rw [hω_eq]
    calc (∑ ν : Fin 4, α_q * pderiv4 ν f_k (Ψ₀ 0 q) * (fderiv ℝ (Ψ₀ 0) q (basisVec3 i)) ν)
        = α_q * (∑ ν : Fin 4, (fderiv ℝ (Ψ₀ 0) q (basisVec3 i)) ν * pderiv4 ν f_k (Ψ₀ 0 q)) := by
            simp only [Fin.sum_univ_four]; ring
      _ = 0 := by rw [hcomp0, mul_zero]
  have h01 : (∑ μ : Fin 4, ∑ ν : Fin 4, M μ 0 * F μ ν * M ν 1) = 0 := by
    let g_i : Fin 3 → Vec3 → ℝ := fun i q =>
      ∑ ν : Fin 4, covectorLower4 S.g K (Ψ₀ 0 q) ν * (fderiv ℝ (Ψ₀ 0) q (basisVec3 i)) ν
    have hΨ0_d : DifferentiableAt ℝ (Ψ₀ 0) p_N :=
      ((hΨ0_cd.contDiffAt (hOpen_O.mem_nhds hpN_O)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hω_comp_d : ∀ ν : Fin 4,
        HasFDerivAt (fun q => covectorLower4 S.g K (Ψ₀ 0 q) ν)
          ((fderiv ℝ (fun y => covectorLower4 S.g K y ν) x_pole).comp (fderiv ℝ (Ψ₀ 0) p_N)) p_N := by
      intro ν
      have hωd : DifferentiableAt ℝ (fun y => covectorLower4 S.g K y ν) x_pole :=
        (((hω_cd ν).contDiffAt (hUk_open.mem_nhds hx_Uk)).of_le
          (by norm_num)).differentiableAt one_ne_zero
      exact hωd.hasFDerivAt.comp p_N hΨ0_d.hasFDerivAt
    have hdΨ_d : ∀ (i : Fin 3) (ν : Fin 4),
        HasFDerivAt (fun q => (fderiv ℝ (Ψ₀ 0) q (basisVec3 i)) ν)
          (((EuclideanSpace.proj ν : Vec4 →L[ℝ] ℝ).comp
            (ContinuousLinearMap.apply ℝ Vec4 (basisVec3 i))).comp
            (fderiv ℝ (fderiv ℝ (Ψ₀ 0)) p_N)) p_N := by
      intro i ν
      let L_ev : (Vec3 →L[ℝ] Vec4) →L[ℝ] ℝ :=
        (EuclideanSpace.proj ν : Vec4 →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ Vec4 (basisVec3 i))
      have hc2 : ContDiffAt ℝ 2 (Ψ₀ 0) p_N :=
        (hΨ0_cd.contDiffAt (hOpen_O.mem_nhds hpN_O)).of_le (by norm_num)
      have hfd_d : DifferentiableAt ℝ (fderiv ℝ (Ψ₀ 0)) p_N :=
        (hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact L_ev.hasFDerivAt.comp p_N hfd_d.hasFDerivAt
    have hgi_zero : ∀ i j : Fin 3, fderiv ℝ (g_i i) p_N (basisVec3 j) = 0 := by
      intro i j
      have hev : g_i i =ᶠ[𝓝 p_N] fun _ => (0 : ℝ) := by
        filter_upwards [hOpen_O.mem_nhds hpN_O] with q hq
        exact hpull_zero q hq i
      rw [hev.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
    have hgi_exp : ∀ i j : Fin 3,
        fderiv ℝ (g_i i) p_N (basisVec3 j) =
          ∑ ν : Fin 4,
            ((∑ μ : Fin 4, (fderiv ℝ (Ψ₀ 0) p_N (basisVec3 j)) μ *
                pderiv4 μ (fun y => covectorLower4 S.g K y ν) x_pole) *
              (fderiv ℝ (Ψ₀ 0) p_N (basisVec3 i)) ν +
             covectorLower4 S.g K x_pole ν *
              (fderiv ℝ (fderiv ℝ (Ψ₀ 0)) p_N (basisVec3 j) (basisVec3 i)) ν) := by
      intro i j
      let f1 : Fin 4 → Vec3 → ℝ := fun ν q => covectorLower4 S.g K (Ψ₀ 0 q) ν
      let f2 : Fin 4 → Vec3 → ℝ := fun ν q => (fderiv ℝ (Ψ₀ 0) q (basisVec3 i)) ν
      have hs : HasFDerivAt (fun q => ∑ ν : Fin 4, f1 ν q * f2 ν q)
          (∑ ν : Fin 4,
            (f1 ν p_N •
              (((EuclideanSpace.proj ν : Vec4 →L[ℝ] ℝ).comp
                (ContinuousLinearMap.apply ℝ Vec4 (basisVec3 i))).comp
                (fderiv ℝ (fderiv ℝ (Ψ₀ 0)) p_N)) +
             f2 ν p_N •
              ((fderiv ℝ (fun y => covectorLower4 S.g K y ν) x_pole).comp
                (fderiv ℝ (Ψ₀ 0) p_N)))) p_N :=
        HasFDerivAt.fun_sum fun ν _ => (hω_comp_d ν).mul (hdΨ_d i ν)
      change fderiv ℝ (fun q => ∑ ν : Fin 4, f1 ν q * f2 ν q) p_N (basisVec3 j) = _
      rw [hs.fderiv, FunLike.coe_sum, Finset.sum_apply]
      have hpr : ∀ (α : Fin 4) (w : Vec4), (EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ) w = w α :=
        fun _ _ => rfl
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, hpr]
      dsimp only [f1, f2, x_pole]
      have hωd : DifferentiableAt ℝ (fun y => covectorLower4 S.g K y ν) (Ψ₀ 0 p_N) :=
        (((hω_cd ν).contDiffAt (hUk_open.mem_nhds hx_Uk)).of_le
          (by norm_num)).differentiableAt one_ne_zero
      rw [fderiv_apply_eq_sum_pderiv4_qh hωd]
      ring
    have hsymm2 : fderiv ℝ (fderiv ℝ (Ψ₀ 0)) p_N (basisVec3 0) (basisVec3 1) =
        fderiv ℝ (fderiv ℝ (Ψ₀ 0)) p_N (basisVec3 1) (basisVec3 0) :=
      (((hΨ0_cd.contDiffAt (hOpen_O.mem_nhds hpN_O)).of_le (m := 2)
        (by norm_num)).isSymmSndFDerivAt (by norm_num)).eq (basisVec3 0) (basisVec3 1)
    have hdiff := sub_eq_zero.mpr ((hgi_zero 1 0).trans (hgi_zero 0 1).symm)
    rw [hgi_exp 1 0, hgi_exp 0 1, hsymm2] at hdiff
    simp_rw [hM_col0, hM_col1, hF_curl]
    simp only [Fin.sum_univ_four] at hdiff ⊢
    linarith
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ U_k) := isOpen_univ.prod hUk_open
  have hΦ_sm : ∀ θ : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (ΦZ θ) U_k := fun θ =>
    hEff.smooth_flow_Z.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun x hx => ⟨trivial, hx⟩
  have hΦ_K : ∀ θ : ℝ, ∀ x ∈ U_k, fderiv ℝ (ΦZ θ) x (K x) = K (ΦZ θ x) := by
    intro θ x hx
    have hΦ_d : DifferentiableAt ℝ (ΦZ θ) x :=
      (((hΦ_sm θ).contDiffAt (hUk_open.mem_nhds hx)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hT_d : fderiv ℝ (ΦZ θ) x (stationaryVec4 x) = stationaryVec4 (ΦZ θ x) := by
      have hd1 : HasDerivAt (fun s : ℝ => stationaryFlow4 s x) (stationaryVec4 x) 0 := by
        rw [vec4_hasDerivAt_iff_coords]
        exact S.horizon_data.flow_generator x (hUk_sub hx)
      have hd2 : HasDerivAt (fun s : ℝ => stationaryFlow4 s (ΦZ θ x))
          (stationaryVec4 (ΦZ θ x)) 0 := by
        rw [vec4_hasDerivAt_iff_coords]
        exact S.horizon_data.flow_generator (ΦZ θ x) (hUk_sub (hEff.flow_mapsTo θ hx))
      have hat : HasFDerivAt (ΦZ θ) (fderiv ℝ (ΦZ θ) x) (stationaryFlow4 0 x) := by
        rw [S.horizon_data.flow_zero x (hUk_sub hx)]; exact hΦ_d.hasFDerivAt
      have hc := hat.comp_hasDerivAt (0 : ℝ) hd1
      rw [show ((ΦZ θ) ∘ fun s : ℝ => stationaryFlow4 s x) =
        fun s : ℝ => stationaryFlow4 s (ΦZ θ x) from
        funext fun s => (hEff.flows_commute s θ x hx).symm] at hc
      exact hc.unique hd2
    have hZ_d : fderiv ℝ (ΦZ θ) x (Z x) = Z (ΦZ θ x) := by
      have hd1_raw : HasDerivAt (fun τ : ℝ => ΦZ τ x) (Z (ΦZ 0 x)) 0 :=
        hasDerivAt_statPeriodicFlow4 hStat hx 0
      have hd1 : HasDerivAt (fun τ : ℝ => ΦZ τ x) (Z x) 0 := by
        rwa [hStat.flow_zero x hx] at hd1_raw
      have hat : HasFDerivAt (ΦZ θ) (fderiv ℝ (ΦZ θ) x) (ΦZ 0 x) := by
        rw [hStat.flow_zero x hx]; exact hΦ_d.hasFDerivAt
      have hc := hat.comp_hasDerivAt (0 : ℝ) hd1
      rw [show ((ΦZ θ) ∘ fun τ : ℝ => ΦZ τ x) = fun τ : ℝ => ΦZ (θ + τ) x from
        funext fun τ => (hStat.flow_add θ τ x hx).symm] at hc
      have hd2 : HasDerivAt (fun τ : ℝ => ΦZ (θ + τ) x) (Z (ΦZ θ x)) 0 := by
        rw [vec4_hasDerivAt_iff_coords]
        intro σ
        have h0 : HasDerivAt (fun u : ℝ => ΦZ u x σ) (Z (ΦZ (θ + 0) x) σ) (θ + 0) := by
          have := hasDerivAt_statPeriodicFlow4 hStat hx (θ + 0)
          rw [vec4_hasDerivAt_iff_coords] at this
          exact this σ
        have hlin : HasDerivAt (fun τ : ℝ => θ + τ) (0 + 1) 0 :=
          (hasDerivAt_const (0 : ℝ) θ).fun_add (hasDerivAt_id (0 : ℝ))
        have hcomp := h0.comp (0 : ℝ) hlin
        have hfn : ((fun u : ℝ => ΦZ u x σ) ∘ fun τ : ℝ => θ + τ) =
            fun τ : ℝ => ΦZ (θ + τ) x σ := rfl
        rw [hfn, add_zero, zero_add, mul_one] at hcomp
        exact hcomp
      exact hc.unique hd2
    dsimp only [K]
    rw [map_sub, map_smul, hT_d, hZ_d]
  have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
  let J : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun θ => jacobianMat4 (ΦZ θ) x_pole
  let A : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun θ => M⁻¹ * J θ * M
  let GM : Matrix (Fin 4) (Fin 4) ℝ := M.transpose * S.g x_pole * M
  have hJA : ∀ θ : ℝ, J θ * M = M * A θ := fun θ => by
    dsimp only [A]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M huM, Matrix.one_mul]
  have hA_iso : ∀ θ : ℝ, (A θ).transpose * GM * A θ = GM := by
    intro θ
    have hiso := hEff.flow_isometry θ x_pole hx_Uk
    unfold pullbackSym2_4 at hiso
    rw [hΦZ_pole θ] at hiso
    dsimp only [GM]
    calc (A θ).transpose * (M.transpose * S.g x_pole * M) * A θ
        = (M * A θ).transpose * S.g x_pole * (M * A θ) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (J θ * M).transpose * S.g x_pole * (J θ * M) := by rw [hJA θ]
      _ = M.transpose * ((J θ).transpose * S.g x_pole * J θ) * M := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M.transpose * S.g x_pole * M := by rw [hiso]
  have hA_col3 : ∀ θ : ℝ, ∀ a : Fin 4, A θ a 3 = if a = 3 then 1 else 0 := by
    intro θ a
    have hΦ_d : DifferentiableAt ℝ (ΦZ θ) x_pole :=
      (((hΦ_sm θ).contDiffAt (hUk_open.mem_nhds hx_Uk)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hJ_e3 : ∀ μ : Fin 4, (J θ * M) μ 3 = M μ 3 := by
      intro μ
      rw [Matrix.mul_apply, hM_col3 μ]
      simp_rw [hM_col3]
      have h1 := fderiv_vec4_coord_eq_sum_pderiv4 hΦ_d (basisVec4 0) μ
      have h2 := hΦ_K θ x_pole hx_Uk
      have hΦp : ΦZ θ x_pole = x_pole := hΦZ_pole θ
      rw [hKp, hΦp, hKp] at h2
      rw [h2] at h1
      exact h1.symm
    have hMA3 : ∀ μ : Fin 4, (M * A θ) μ 3 = (M * (1 : Matrix (Fin 4) (Fin 4) ℝ)) μ 3 := by
      intro μ; rw [← hJA θ, Matrix.mul_one, hJ_e3 μ]
    have hinv_eq : (M⁻¹ * (M * A θ)) a 3 = (M⁻¹ * (M * (1 : Matrix (Fin 4) (Fin 4) ℝ))) a 3 := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun μ _ => by rw [hMA3 μ]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M huM, Matrix.one_mul,
        ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M huM, Matrix.one_mul] at hinv_eq
    rw [hinv_eq, Matrix.one_apply]
  have hA_row2 : ∀ θ : ℝ, A θ 2 0 = 0 ∧ A θ 2 1 = 0 ∧ A θ 2 2 = 1 := by
    intro θ
    have h3 : ∀ c : Fin 4, ((A θ).transpose * GM * A θ) c 3 = A θ 2 c := by
      intro c
      dsimp only [GM]
      rw [hGM]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hA_col3 θ, Fin.sum_univ_four]
      change (A θ 0 c * (2 * a₀ ^ 2) + A θ 1 c * 0 + A θ 2 c * 0 + A θ 3 c * 0) * 0 +
        (A θ 0 c * 0 + A θ 1 c * (2 * a₀ ^ 2) + A θ 2 c * 0 + A θ 3 c * 0) * 0 +
        (A θ 0 c * 0 + A θ 1 c * 0 + A θ 2 c * 0 + A θ 3 c * 1) * 0 +
        (A θ 0 c * 0 + A θ 1 c * 0 + A θ 2 c * 1 + A θ 3 c * 0) * 1 = A θ 2 c
      ring
    have hrhs : ∀ c : Fin 4, GM c 3 = if c = 2 then 1 else 0 := by
      intro c; dsimp only [GM]; rw [hGM]; fin_cases c <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · have h := congr_fun (congr_fun (hA_iso θ) 0) 3; rw [h3 0, hrhs 0] at h; exact h
    · have h := congr_fun (congr_fun (hA_iso θ) 1) 3; rw [h3 1, hrhs 1] at h; exact h
    · have h := congr_fun (congr_fun (hA_iso θ) 2) 3; rw [h3 2, hrhs 2] at h; exact h
  have ha0_ne : 2 * a₀ ^ 2 ≠ 0 := by positivity
  have hA_ortho2 : ∀ θ : ℝ,
      A θ 0 0 ^ 2 + A θ 1 0 ^ 2 = 1 ∧
      A θ 0 1 ^ 2 + A θ 1 1 ^ 2 = 1 ∧
      A θ 0 0 * A θ 0 1 + A θ 1 0 * A θ 1 1 = 0 := by
    intro θ
    obtain ⟨h20, h21, _⟩ := hA_row2 θ
    have h00 := congr_fun (congr_fun (hA_iso θ) 0) 0
    have h11 := congr_fun (congr_fun (hA_iso θ) 1) 1
    have h01' := congr_fun (congr_fun (hA_iso θ) 0) 1
    dsimp only [GM] at h00 h11 h01'
    rw [hGM] at h00 h11 h01'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at h00 h11 h01'
    change (A θ 0 0 * (2 * a₀ ^ 2) + A θ 1 0 * 0 + A θ 2 0 * 0 + A θ 3 0 * 0) * A θ 0 0 +
      (A θ 0 0 * 0 + A θ 1 0 * (2 * a₀ ^ 2) + A θ 2 0 * 0 + A θ 3 0 * 0) * A θ 1 0 +
      (A θ 0 0 * 0 + A θ 1 0 * 0 + A θ 2 0 * 0 + A θ 3 0 * 1) * A θ 2 0 +
      (A θ 0 0 * 0 + A θ 1 0 * 0 + A θ 2 0 * 1 + A θ 3 0 * 0) * A θ 3 0 = 2 * a₀ ^ 2 at h00
    change (A θ 0 1 * (2 * a₀ ^ 2) + A θ 1 1 * 0 + A θ 2 1 * 0 + A θ 3 1 * 0) * A θ 0 1 +
      (A θ 0 1 * 0 + A θ 1 1 * (2 * a₀ ^ 2) + A θ 2 1 * 0 + A θ 3 1 * 0) * A θ 1 1 +
      (A θ 0 1 * 0 + A θ 1 1 * 0 + A θ 2 1 * 0 + A θ 3 1 * 1) * A θ 2 1 +
      (A θ 0 1 * 0 + A θ 1 1 * 0 + A θ 2 1 * 1 + A θ 3 1 * 0) * A θ 3 1 = 2 * a₀ ^ 2 at h11
    change (A θ 0 0 * (2 * a₀ ^ 2) + A θ 1 0 * 0 + A θ 2 0 * 0 + A θ 3 0 * 0) * A θ 0 1 +
      (A θ 0 0 * 0 + A θ 1 0 * (2 * a₀ ^ 2) + A θ 2 0 * 0 + A θ 3 0 * 0) * A θ 1 1 +
      (A θ 0 0 * 0 + A θ 1 0 * 0 + A θ 2 0 * 0 + A θ 3 0 * 1) * A θ 2 1 +
      (A θ 0 0 * 0 + A θ 1 0 * 0 + A θ 2 0 * 1 + A θ 3 0 * 0) * A θ 3 1 = 0 at h01'
    rw [h20] at h00
    rw [h21] at h11
    rw [h20, h21] at h01'
    have h00' : (2 * a₀ ^ 2) * (A θ 0 0 ^ 2 + A θ 1 0 ^ 2) = (2 * a₀ ^ 2) * 1 := by linarith
    have h11' : (2 * a₀ ^ 2) * (A θ 0 1 ^ 2 + A θ 1 1 ^ 2) = (2 * a₀ ^ 2) * 1 := by linarith
    have h01'' : (2 * a₀ ^ 2) * (A θ 0 0 * A θ 0 1 + A θ 1 0 * A θ 1 1) = 0 := by linarith
    exact ⟨mul_left_cancel₀ ha0_ne h00', mul_left_cancel₀ ha0_ne h11',
      (mul_eq_zero.mp h01'').resolve_left ha0_ne⟩
  have hJ_cont : ∀ μ ν : Fin 4, Continuous (fun θ : ℝ => J θ μ ν) := by
    intro μ ν
    let f_μ : ℝ × Vec4 → ℝ := fun p => ΦZ p.1 p.2 μ
    have hf_cd : ContDiffOn ℝ 2 f_μ ((Set.univ : Set ℝ) ×ˢ U_k) :=
      ((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hEff.smooth_flow_Z).of_le
        (by norm_num)
    have hdf_cont : ContinuousOn (fun p : ℝ × Vec4 => fderiv ℝ f_μ p (0, basisVec4 ν))
        ((Set.univ : Set ℝ) ×ˢ U_k) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec4 ν)).contDiff.comp_contDiffOn
        (hf_cd.fderiv_of_isOpen hOpenP (m := 1) (by norm_num))).continuousOn
    have heq : (fun θ : ℝ => J θ μ ν) =
        fun θ : ℝ => fderiv ℝ f_μ (θ, x_pole) (0, basisVec4 ν) := by
      funext θ
      have hfd_at : DifferentiableAt ℝ f_μ (θ, x_pole) :=
        ((hf_cd.contDiffAt (hOpenP.mem_nhds ⟨trivial, hx_Uk⟩)).of_le
          (by norm_num)).differentiableAt one_ne_zero
      have hcomp := hfd_at.hasFDerivAt.comp x_pole (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ x_pole)
      dsimp only [J, jacobianMat4, pderiv4]
      change fderiv ℝ (f_μ ∘ Prod.mk θ) x_pole (basisVec4 ν) = _
      rw [hcomp.fderiv]; rfl
    rw [heq]
    exact hdf_cont.comp_continuous (continuous_id.prodMk continuous_const) fun θ => ⟨trivial, hx_Uk⟩
  have hA_cont : ∀ a b : Fin 4, Continuous (fun θ : ℝ => A θ a b) := fun a b => by
    dsimp only [A]
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun c _ =>
      (continuous_finsetSum _ fun d _ => continuous_const.mul (hJ_cont d c)).mul continuous_const
  let det2 : ℝ → ℝ := fun θ => A θ 0 0 * A θ 1 1 - A θ 0 1 * A θ 1 0
  have hdet2_cont : Continuous det2 :=
    ((hA_cont 0 0).mul (hA_cont 1 1)).sub ((hA_cont 0 1).mul (hA_cont 1 0))
  have hdet2_sq : ∀ θ : ℝ, det2 θ ^ 2 = 1 := fun θ => by
    obtain ⟨h1, h2, h3⟩ := hA_ortho2 θ
    dsimp only [det2]
    calc (A θ 0 0 * A θ 1 1 - A θ 0 1 * A θ 1 0) ^ 2
        = (A θ 0 0 ^ 2 + A θ 1 0 ^ 2) * (A θ 0 1 ^ 2 + A θ 1 1 ^ 2) -
          (A θ 0 0 * A θ 0 1 + A θ 1 0 * A θ 1 1) ^ 2 := by ring
      _ = 1 := by rw [h1, h2, h3]; ring
  have hJ0 : J 0 = 1 := by
    ext μ ν
    have hev : ΦZ 0 =ᶠ[𝓝 x_pole] id := by
      filter_upwards [hUk_open.mem_nhds hx_Uk] with x hx
      exact hEff.flow_zero x hx
    dsimp only [J, jacobianMat4, pderiv4]
    have hev_μ : (fun x : Vec4 => ΦZ 0 x μ) =ᶠ[𝓝 x_pole] fun x : Vec4 => x μ :=
      hev.mono fun x hx => congr_arg (fun v : Vec4 => v μ) hx
    rw [hev_μ.fderiv_eq,
        show (fun x : Vec4 => x μ) = ⇑(EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ) from rfl,
        ContinuousLinearMap.fderiv]
    change (basisVec4 ν) μ = (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν
    simp only [basisVec4_coord_ite, Matrix.one_apply]
  have hA0 : A 0 = 1 := by
    dsimp only [A]; rw [hJ0, Matrix.mul_one, Matrix.nonsing_inv_mul M huM]
  have hdet2_0 : det2 0 = 1 := by
    dsimp only [det2]; rw [hA0]; simp only [Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  have hdet2_pi : det2 Real.pi = 1 := by
    rcases sq_eq_one_iff.mp (hdet2_sq Real.pi) with h1 | hm1
    · exact h1
    · exfalso
      have himg_conn : IsPreconnected (det2 '' Set.univ) :=
        isPreconnected_univ.image det2 hdet2_cont.continuousOn
      have h0_mem : (0 : ℝ) ∈ det2 '' Set.univ :=
        himg_conn.Icc_subset ⟨Real.pi, trivial, rfl⟩ ⟨0, trivial, rfl⟩
          ⟨by linarith, by linarith⟩
      rcases h0_mem with ⟨θ₀, _, h0⟩
      have hsq := hdet2_sq θ₀
      rw [h0] at hsq; norm_num at hsq
  have hJpi_sq : J Real.pi * J Real.pi = 1 := by
    have hΦ_d : DifferentiableAt ℝ (ΦZ Real.pi) x_pole :=
      (((hΦ_sm Real.pi).contDiffAt (hUk_open.mem_nhds hx_Uk)).of_le
        (by norm_num)).differentiableAt one_ne_zero
    have hev : ((ΦZ Real.pi) ∘ (ΦZ Real.pi)) =ᶠ[𝓝 x_pole] id := by
      filter_upwards [hUk_open.mem_nhds hx_Uk] with x hx
      change ΦZ Real.pi (ΦZ Real.pi x) = x
      rw [← hEff.flow_add Real.pi Real.pi x hx,
          show Real.pi + Real.pi = 2 * Real.pi by ring,
          hEff.flow_period_two_pi x hx]
    have hcomp_id : (fderiv ℝ (ΦZ Real.pi) x_pole).comp (fderiv ℝ (ΦZ Real.pi) x_pole) =
        ContinuousLinearMap.id ℝ Vec4 := by
      have hat : HasFDerivAt (ΦZ Real.pi) (fderiv ℝ (ΦZ Real.pi) x_pole) (ΦZ Real.pi x_pole) := by
        rw [hΦZ_pole Real.pi]; exact hΦ_d.hasFDerivAt
      exact (hat.comp x_pole hΦ_d.hasFDerivAt).unique
        ((hasFDerivAt_id x_pole).congr_of_eventuallyEq hev)
    ext μ ν
    rw [Matrix.mul_apply, Matrix.one_apply]
    have happ := congr_arg (fun L : Vec4 →L[ℝ] Vec4 => L (basisVec4 ν) μ) hcomp_id
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      basisVec4_coord_ite] at happ
    rw [fderiv_vec4_coord_eq_sum_pderiv4 hΦ_d _ μ] at happ
    have hinner : ∀ a : Fin 4,
        (fderiv ℝ (ΦZ Real.pi) x_pole (basisVec4 ν)) a = J Real.pi a ν := by
      intro a
      rw [fderiv_vec4_coord_eq_sum_pderiv4 hΦ_d (basisVec4 ν) a]
      simp only [Fin.sum_univ_four, basisVec4_coord_ite, J]
      fin_cases ν <;> norm_num [Fin.ext_iff]
    simp_rw [hinner] at happ
    exact happ
  have hApi_sq : A Real.pi * A Real.pi = 1 := by
    dsimp only [A]
    have hmul_assoc : (M⁻¹ * J Real.pi * M) * (M⁻¹ * J Real.pi * M) =
        M⁻¹ * J Real.pi * (M * M⁻¹) * J Real.pi * M := by
      simp only [Matrix.mul_assoc]
    rw [hmul_assoc, Matrix.mul_nonsing_inv M huM, Matrix.mul_one]
    have hmul_assoc2 : M⁻¹ * J Real.pi * J Real.pi * M =
        M⁻¹ * (J Real.pi * J Real.pi) * M := by
      simp only [Matrix.mul_assoc]
    rw [hmul_assoc2, hJpi_sq, Matrix.mul_one, Matrix.nonsing_inv_mul M huM]
  obtain ⟨h20_pi, h21_pi, h22_pi⟩ := hA_row2 Real.pi
  have hsq00 : A Real.pi 0 0 ^ 2 + A Real.pi 0 1 * A Real.pi 1 0 = 1 := by
    have h := congr_fun (congr_fun hApi_sq 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] at h
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, h20_pi, hA_col3 Real.pi] at h
    linarith
  have hsq01 : A Real.pi 0 0 * A Real.pi 0 1 + A Real.pi 0 1 * A Real.pi 1 1 = 0 := by
    have h := congr_fun (congr_fun hApi_sq 0) 1
    rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] at h
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, h21_pi, hA_col3 Real.pi] at h
    linarith
  have hsq10 : A Real.pi 1 0 * A Real.pi 0 0 + A Real.pi 1 1 * A Real.pi 1 0 = 0 := by
    have h := congr_fun (congr_fun hApi_sq 1) 0
    rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] at h
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, h20_pi, hA_col3 Real.pi] at h
    linarith
  have hsq11 : A Real.pi 1 0 * A Real.pi 0 1 + A Real.pi 1 1 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hApi_sq 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] at h
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, h21_pi, hA_col3 Real.pi] at h
    linarith
  obtain ⟨ho1, ho2, ho3⟩ := hA_ortho2 Real.pi
  rcases ortho2_involution_det_one_eq_pm_one ho1 ho2 ho3 hdet2_pi
      hsq00 hsq01 hsq10 hsq11 with
    ⟨ha00, ha11, ha01, ha10⟩ | ⟨ha00, ha11, ha01, ha10⟩
  · exfalso
    have ha30 : A Real.pi 3 0 = 0 := by
      have h := congr_fun (congr_fun hApi_sq 3) 0
      rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] at h
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, ha00, ha10, h20_pi, hA_col3 Real.pi] at h
      linarith
    have ha31 : A Real.pi 3 1 = 0 := by
      have h := congr_fun (congr_fun hApi_sq 3) 1
      rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] at h
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, ha01, ha11, h21_pi, hA_col3 Real.pi] at h
      linarith
    have ha02 : A Real.pi 0 2 = 0 := by
      have h := congr_fun (congr_fun (hA_iso Real.pi) 0) 2
      dsimp only [GM] at h; rw [hGM] at h
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at h
      change (A Real.pi 0 0 * (2 * a₀ ^ 2) + A Real.pi 1 0 * 0 + A Real.pi 2 0 * 0 + A Real.pi 3 0 * 0) * A Real.pi 0 2 +
        (A Real.pi 0 0 * 0 + A Real.pi 1 0 * (2 * a₀ ^ 2) + A Real.pi 2 0 * 0 + A Real.pi 3 0 * 0) * A Real.pi 1 2 +
        (A Real.pi 0 0 * 0 + A Real.pi 1 0 * 0 + A Real.pi 2 0 * 0 + A Real.pi 3 0 * 1) * A Real.pi 2 2 +
        (A Real.pi 0 0 * 0 + A Real.pi 1 0 * 0 + A Real.pi 2 0 * 1 + A Real.pi 3 0 * 0) * A Real.pi 3 2 = 0 at h
      rw [ha00, ha10, h20_pi, ha30] at h
      have h' : (2 * a₀ ^ 2) * A Real.pi 0 2 = 0 := by linarith
      exact (mul_eq_zero.mp h').resolve_left ha0_ne
    have ha12 : A Real.pi 1 2 = 0 := by
      have h := congr_fun (congr_fun (hA_iso Real.pi) 1) 2
      dsimp only [GM] at h; rw [hGM] at h
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at h
      change (A Real.pi 0 1 * (2 * a₀ ^ 2) + A Real.pi 1 1 * 0 + A Real.pi 2 1 * 0 + A Real.pi 3 1 * 0) * A Real.pi 0 2 +
        (A Real.pi 0 1 * 0 + A Real.pi 1 1 * (2 * a₀ ^ 2) + A Real.pi 2 1 * 0 + A Real.pi 3 1 * 0) * A Real.pi 1 2 +
        (A Real.pi 0 1 * 0 + A Real.pi 1 1 * 0 + A Real.pi 2 1 * 0 + A Real.pi 3 1 * 1) * A Real.pi 2 2 +
        (A Real.pi 0 1 * 0 + A Real.pi 1 1 * 0 + A Real.pi 2 1 * 1 + A Real.pi 3 1 * 0) * A Real.pi 3 2 = 0 at h
      rw [ha01, ha11, h21_pi, ha31] at h
      have h' : (2 * a₀ ^ 2) * A Real.pi 1 2 = 0 := by linarith
      exact (mul_eq_zero.mp h').resolve_left ha0_ne
    have ha32 : A Real.pi 3 2 = 0 := by
      have h := congr_fun (congr_fun (hA_iso Real.pi) 2) 2
      dsimp only [GM] at h; rw [hGM] at h
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at h
      change (A Real.pi 0 2 * (2 * a₀ ^ 2) + A Real.pi 1 2 * 0 + A Real.pi 2 2 * 0 + A Real.pi 3 2 * 0) * A Real.pi 0 2 +
        (A Real.pi 0 2 * 0 + A Real.pi 1 2 * (2 * a₀ ^ 2) + A Real.pi 2 2 * 0 + A Real.pi 3 2 * 0) * A Real.pi 1 2 +
        (A Real.pi 0 2 * 0 + A Real.pi 1 2 * 0 + A Real.pi 2 2 * 0 + A Real.pi 3 2 * 1) * A Real.pi 2 2 +
        (A Real.pi 0 2 * 0 + A Real.pi 1 2 * 0 + A Real.pi 2 2 * 1 + A Real.pi 3 2 * 0) * A Real.pi 3 2 = 0 at h
      rw [ha02, ha12, h22_pi] at h
      linarith
    have hApi_one : A Real.pi = 1 := by
      ext c d
      rw [Matrix.one_apply]
      fin_cases c <;> fin_cases d <;> dsimp only
      · exact ha00
      · exact ha01
      · exact ha02
      · exact hA_col3 Real.pi 0
      · exact ha10
      · exact ha11
      · exact ha12
      · exact hA_col3 Real.pi 1
      · exact h20_pi
      · exact h21_pi
      · exact h22_pi
      · exact hA_col3 Real.pi 2
      · exact ha30
      · exact ha31
      · exact ha32
      · exact hA_col3 Real.pi 3
    have hJpi_one : J Real.pi = 1 := by
      calc J Real.pi = J Real.pi * (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv M huM, Matrix.mul_one]
        _ = (J Real.pi * M) * M⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = (M * A Real.pi) * M⁻¹ := by rw [hJA Real.pi]
        _ = 1 := by rw [hApi_one, Matrix.mul_one, Matrix.mul_nonsing_inv M huM]
    have hid := isometry_eq_id_on_connected_e4
      S.horizon_data.vacuum.isOpen_domain S.horizon_data.vacuum.smooth S.horizon_data.vacuum.lorentzian
      hUk_open hUk_conn.isPreconnected hUk_sub (hΦ_sm Real.pi)
      (fun x hx => hUk_sub (hEff.flow_mapsTo Real.pi hx))
      (fun x hx => hEff.flow_isometry Real.pi x hx)
      hx_Uk (hΦZ_pole Real.pi) hJpi_one
    obtain ⟨x_eff, hx_eff_H, hne⟩ :=
      hEff.flow_effective_on_horizon Real.pi ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
    exact hne (hid x_eff (hH_Wk hx_eff_H))
  · have hF_pull := covDerivCovec4_pullback_isometry4 hUk_open hg_sm hg_lor
      hDeg.smooth_K hDeg.killing_K (hΦ_sm Real.pi) (hEff.flow_mapsTo Real.pi)
      (hEff.flow_isometry Real.pi) (hΦ_K Real.pi) hx_Uk
    rw [hΦZ_pole Real.pi] at hF_pull
    change (J Real.pi).transpose * F * J Real.pi = F at hF_pull
    let B : Matrix (Fin 4) (Fin 4) ℝ := M.transpose * F * M
    have hB_pull : (A Real.pi).transpose * B * A Real.pi = B := by
      dsimp only [B]
      calc (A Real.pi).transpose * (M.transpose * F * M) * A Real.pi
          = (M * A Real.pi).transpose * F * (M * A Real.pi) := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (J Real.pi * M).transpose * F * (J Real.pi * M) := by rw [hJA Real.pi]
        _ = M.transpose * ((J Real.pi).transpose * F * J Real.pi) * M := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = M.transpose * F * M := by rw [hF_pull]
    have hB_entry : ∀ c d : Fin 4, B c d = ∑ μ : Fin 4, ∑ ν : Fin 4, M μ c * F μ ν * M ν d := by
      intro c d; dsimp only [B]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
    have hdiagF : ∀ μ : Fin 4, F μ μ = 0 := fun μ => by linarith [hF_skew μ μ]
    have hB_skew : ∀ c d : Fin 4, B d c = -B c d := by
      intro c d; rw [hB_entry d c, hB_entry c d]
      simp only [Fin.sum_univ_four]
      simp_rw [hdiagF, hF_skew 1 0, hF_skew 2 0, hF_skew 3 0, hF_skew 2 1, hF_skew 3 1, hF_skew 3 2]
      ring
    have hB_diag : ∀ c : Fin 4, B c c = 0 := fun c => by linarith [hB_skew c c]
    have hB_col3 : ∀ c : Fin 4, B c 3 = 0 := by
      intro c; rw [hB_entry c 3]
      calc (∑ μ : Fin 4, ∑ ν : Fin 4, M μ c * F μ ν * M ν 3)
          = ∑ μ : Fin 4, M μ c * (∑ ν : Fin 4, F μ ν * M ν 3) := by simp only [Fin.sum_univ_four]; ring
        _ = 0 := by simp_rw [hker3, mul_zero, Finset.sum_const_zero]
    have hB_row3 : ∀ c : Fin 4, B 3 c = 0 := fun c => by linarith [hB_skew c 3, hB_col3 c]
    have hB01 : B 0 1 = 0 := by rw [hB_entry 0 1]; exact h01
    have hB10 : B 1 0 = 0 := by linarith [hB_skew 0 1, hB01]
    have hneg02 : (∑ μ : Fin 4, ∑ ν : Fin 4, M μ 0 * F μ ν * M ν 2) =
        -(∑ μ : Fin 4, ∑ ν : Fin 4, M μ 0 * F μ ν * M ν 2) := by
      rw [← hB_entry 0 2]
      have h := congr_fun (congr_fun hB_pull 0) 2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at h
      rw [ha00, ha10, h20_pi, h22_pi,
          hB_diag 0, hB_diag 1, hB_diag 2, hB01, hB10,
          hB_col3 0, hB_col3 1, hB_col3 2, hB_col3 3,
          hB_row3 0, hB_row3 1, hB_row3 2] at h
      linarith
    have hneg12 : (∑ μ : Fin 4, ∑ ν : Fin 4, M μ 1 * F μ ν * M ν 2) =
        -(∑ μ : Fin 4, ∑ ν : Fin 4, M μ 1 * F μ ν * M ν 2) := by
      rw [← hB_entry 1 2]
      have h := congr_fun (congr_fun hB_pull 1) 2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at h
      rw [ha01, ha11, h21_pi, h22_pi,
          hB_diag 0, hB_diag 1, hB_diag 2, hB01, hB10,
          hB_col3 0, hB_col3 1, hB_col3 2, hB_col3 3,
          hB_row3 0, hB_row3 1, hB_row3 2] at h
      linarith
    exact skew4_eq_zero_of_pole_involution hF_skew hM_det hker3 h01 hneg02 hneg12

/-- Evaluates the columns, determinant, and Gram matrix of `collarRegFrameMat4` at the north
horizon pole `(0, mkVec3 0 0 1)` for a `StationaryGaussianNullCollar4` witness. -/
lemma northPoleFrame_gram_and_cols
    {U H : Set Vec4} (hOpenU : IsOpen U)
    {g : Sym2Field4} {Z L₀ : VecField4} {ΦZ : ℝ → Vec4 → Vec4} {r_fn : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    {Ω_rot a₀ r₀ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hSymm : ∀ x ∈ U, (g x).IsSymm)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ H)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hL₀_null : ∀ x ∈ U, quadForm4 (g x) (L₀ x) = 0)
    (hK_null : ∀ x ∈ H, quadForm4 (g x) (stationaryVec4 x - Ω_rot • Z x) = 0)
    (hKL₀ : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      bilinForm4 (g (Ψ₀ r q)) (collarHorizonGen4 stationaryVec4 Z Ω_rot (Ψ₀ r q)) (L₀ (Ψ₀ r q)) = 1)
    (hL₀_orth : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (g (Ψ₀ r q)) (L₀ (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u) = 0)
    (hK_norm : ∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * (stationaryVec4 x - Ω_rot • Z x) μ) = α * pderiv4 ν r_fn x)
    (hNHEK : ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0)) :
    let p_N : Vec3 := mkVec3 0 0 1
    let M : Matrix (Fin 4) (Fin 4) ℝ := collarRegFrameMat4 stationaryVec4 Z L₀ Ω_rot Ψ₀ 0 p_N
    Z (Ψ₀ 0 p_N) = 0 ∧
    M.det ≠ 0 ∧
    (∀ μ : Fin 4, M μ 0 = fderiv ℝ (Ψ₀ 0) p_N (basisVec3 0) μ) ∧
    (∀ μ : Fin 4, M μ 1 = fderiv ℝ (Ψ₀ 0) p_N (basisVec3 1) μ) ∧
    (∀ μ : Fin 4, M μ 2 = L₀ (Ψ₀ 0 p_N) μ) ∧
    (∀ μ : Fin 4, M μ 3 = basisVec4 0 μ) ∧
    M.transpose * g (Ψ₀ 0 p_N) * M =
      !![2 * a₀ ^ 2, 0, 0, 0;
         0, 2 * a₀ ^ 2, 0, 0;
         0, 0, 0, 1;
         0, 0, 1, 0] := by
  intro p_N M
  have hpN_S2 : p_N ∈ unitSphere2 := by
    change ‖p_N‖ = 1; rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, p_N, mkVec3, Real.norm_eq_abs]; norm_num
  have hpN_O : p_N ∈ O_S2 := hS2_O hpN_S2
  have h0_mem : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
  have hxU : Ψ₀ 0 p_N ∈ U := hΨ₀_U 0 h0_mem p_N hpN_O
  have hxH : Ψ₀ 0 p_N ∈ H := hΨ₀_H p_N hpN_O
  have hrot_pN : ∀ θ : ℝ, rotZ3 θ p_N = p_N := fun θ => by
    ext i; fin_cases i <;>
      simp only [rotZ3, p_N, mkVec3_zero, mkVec3_one, mkVec3_two, mul_zero, sub_self, add_zero]
  have hZ_pole : Z (Ψ₀ 0 p_N) = 0 := by
    ext σ
    have hfn : (fun θ : ℝ => ΦZ θ (Ψ₀ 0 p_N) σ) = fun _ => Ψ₀ 0 p_N σ := by
      funext θ; rw [hΨ₀_eq θ 0 h0_mem p_N hpN_O, hrot_pN θ]
    have hd := hΦZ_gen (Ψ₀ 0 p_N) hxU σ
    rw [hfn] at hd
    exact hd.unique (hasDerivAt_const (0 : ℝ) (Ψ₀ 0 p_N σ))
  have hdet : M.det ≠ 0 :=
    collarRegFrameMat4_det_ne_zero_of_nhek_horizon hOpenU hOpen_O hS2_O ha₀ hr₀
      hSymm hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hL₀_null hK_null hKL₀ hL₀_orth hK_norm hNHEK hpN_S2
  have hb3 : ∀ i j : Fin 3, (basisVec3 i : Vec3) j = if j = i then 1 else 0 := fun i j => by
    change (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j = _
    simp only [Pi.single_apply]
  have horth0 : @inner ℝ Vec3 _ p_N (basisVec3 0) = 0 := by
    rw [vec3_inner_eq_sum, Fin.sum_univ_three]
    simp only [p_N, mkVec3_zero, mkVec3_one, mkVec3_two, hb3, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, mul_one, mul_zero, add_zero]
  have horth1 : @inner ℝ Vec3 _ p_N (basisVec3 1) = 0 := by
    rw [vec3_inner_eq_sum, Fin.sum_univ_three]
    simp only [p_N, mkVec3_zero, mkVec3_one, mkVec3_two, hb3, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, mul_one, mul_zero, add_zero]
  have hproj0 : sphereTangentProj3 p_N (basisVec3 0) = basisVec3 0 := by
    unfold sphereTangentProj3; rw [horth0, zero_smul, sub_zero]
  have hproj1 : sphereTangentProj3 p_N (basisVec3 1) = basisVec3 1 := by
    unfold sphereTangentProj3; rw [horth1, zero_smul, sub_zero]
  have hproj2 : sphereTangentProj3 p_N (basisVec3 2) = 0 := by
    unfold sphereTangentProj3
    have hin : @inner ℝ Vec3 _ p_N (basisVec3 2) = 1 := by
      rw [vec3_inner_eq_sum, Fin.sum_univ_three]
      simp only [p_N, mkVec3_zero, mkVec3_one, mkVec3_two, hb3, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, mul_one, mul_zero, zero_add]
    rw [hin, one_smul]
    ext i; fin_cases i
    · change (basisVec3 2 : Vec3) 0 - p_N 0 = 0
      rw [hb3 2 0]; norm_num [p_N]
    · change (basisVec3 2 : Vec3) 1 - p_N 1 = 0
      rw [hb3 2 1]; norm_num [p_N]
    · change (basisVec3 2 : Vec3) 2 - p_N 2 = 0
      rw [hb3 2 2]; norm_num [p_N]
  have hcol0 : ∀ μ : Fin 4, M μ 0 = fderiv ℝ (Ψ₀ 0) p_N (basisVec3 0) μ := fun μ => by
    dsimp only [M, collarRegFrameMat4, collarRegVec4, collarTanVec4]
    rw [hproj0, show p_N 0 = 0 from rfl, zero_smul, add_zero]
  have hcol1 : ∀ μ : Fin 4, M μ 1 = fderiv ℝ (Ψ₀ 0) p_N (basisVec3 1) μ := fun μ => by
    dsimp only [M, collarRegFrameMat4, collarRegVec4, collarTanVec4]
    rw [hproj1, show p_N 1 = 0 from rfl, zero_smul, add_zero]
  have hcol2 : ∀ μ : Fin 4, M μ 2 = L₀ (Ψ₀ 0 p_N) μ := fun μ => by
    dsimp only [M, collarRegFrameMat4, collarRegVec4, collarTanVec4]
    rw [hproj2, ContinuousLinearMap.map_zero, zero_add, show p_N 2 = 1 from rfl, one_smul]
  have hK_pole : collarHorizonGen4 stationaryVec4 Z Ω_rot (Ψ₀ 0 p_N) = basisVec4 0 := by
    unfold collarHorizonGen4 stationaryVec4
    rw [hZ_pole, smul_zero, sub_zero]
  have hcol3 : ∀ μ : Fin 4, M μ 3 = basisVec4 0 μ := fun μ => by
    dsimp only [M, collarRegFrameMat4, collarRegVec4]
    rw [hK_pole]
  have hsymm0 := hSymm (Ψ₀ 0 p_N) hxU
  have hgs : ∀ μ ν : Fin 4, g (Ψ₀ 0 p_N) ν μ = g (Ψ₀ 0 p_N) μ ν := fun μ ν => by
    have := congr_fun (congr_fun hsymm0 μ) ν
    simpa only [Matrix.transpose_apply] using this
  have hbil_symm : ∀ u v : Vec4,
      bilinForm4 (g (Ψ₀ 0 p_N)) v u = bilinForm4 (g (Ψ₀ 0 p_N)) u v := fun u v => by
    unfold bilinForm4
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [hgs μ ν]; ring
  let colVec : Fin 4 → Vec4 := fun a => collarRegVec4 stationaryVec4 Z L₀ Ω_rot Ψ₀ a 0 p_N
  have hentry' : ∀ a b : Fin 4,
      (M.transpose * g (Ψ₀ 0 p_N) * M) a b =
        bilinForm4 (g (Ψ₀ 0 p_N)) (colVec a) (colVec b) := by
    intro a b
    unfold bilinForm4
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, M, collarRegFrameMat4,
      colVec]
    ring
  have he0_eq : colVec 0 = fderiv ℝ (Ψ₀ 0) p_N (basisVec3 0) := by
    ext μ; exact hcol0 μ
  have he1_eq : colVec 1 = fderiv ℝ (Ψ₀ 0) p_N (basisVec3 1) := by
    ext μ; exact hcol1 μ
  have he2_eq : colVec 2 = L₀ (Ψ₀ 0 p_N) := by
    ext μ; exact hcol2 μ
  have he3_eq : colVec 3 = collarHorizonGen4 stationaryVec4 Z Ω_rot (Ψ₀ 0 p_N) := by
    ext μ; rw [show (colVec 3) μ = M μ 3 from rfl, hcol3 μ, hK_pole]
  have h00 : bilinForm4 (g (Ψ₀ 0 p_N))
      (fderiv ℝ (Ψ₀ 0) p_N (basisVec3 0)) (fderiv ℝ (Ψ₀ 0) p_N (basisVec3 0)) = 2 * a₀ ^ 2 := by
    rw [hNHEK p_N hpN_S2 (basisVec3 0) (basisVec3 0) horth0 horth0, vec3_inner_eq_sum,
        Fin.sum_univ_three]
    simp only [p_N, mkVec3_zero, mkVec3_one, mkVec3_two, hb3, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have h11 : bilinForm4 (g (Ψ₀ 0 p_N))
      (fderiv ℝ (Ψ₀ 0) p_N (basisVec3 1)) (fderiv ℝ (Ψ₀ 0) p_N (basisVec3 1)) = 2 * a₀ ^ 2 := by
    rw [hNHEK p_N hpN_S2 (basisVec3 1) (basisVec3 1) horth1 horth1, vec3_inner_eq_sum,
        Fin.sum_univ_three]
    simp only [p_N, mkVec3_zero, mkVec3_one, mkVec3_two, hb3, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have h01 : bilinForm4 (g (Ψ₀ 0 p_N))
      (fderiv ℝ (Ψ₀ 0) p_N (basisVec3 0)) (fderiv ℝ (Ψ₀ 0) p_N (basisVec3 1)) = 0 := by
    rw [hNHEK p_N hpN_S2 (basisVec3 0) (basisVec3 1) horth0 horth1, vec3_inner_eq_sum,
        Fin.sum_univ_three]
    simp only [p_N, mkVec3_zero, mkVec3_one, mkVec3_two, hb3, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have hK0 := horizon_gen_orth_psi0 hOpenU hOpen_O hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf
    hK_norm hpN_O (basisVec3 0)
  have hK1 := horizon_gen_orth_psi0 hOpenU hOpen_O hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf
    hK_norm hpN_O (basisVec3 1)
  have hL0 := hL₀_orth 0 h0_mem p_N hpN_O (basisVec3 0) horth0
  have hL1 := hL₀_orth 0 h0_mem p_N hpN_O (basisVec3 1) horth1
  have hLL : bilinForm4 (g (Ψ₀ 0 p_N)) (L₀ (Ψ₀ 0 p_N)) (L₀ (Ψ₀ 0 p_N)) = 0 :=
    hL₀_null (Ψ₀ 0 p_N) hxU
  have hKK : bilinForm4 (g (Ψ₀ 0 p_N))
      (collarHorizonGen4 stationaryVec4 Z Ω_rot (Ψ₀ 0 p_N))
      (collarHorizonGen4 stationaryVec4 Z Ω_rot (Ψ₀ 0 p_N)) = 0 :=
    hK_null (Ψ₀ 0 p_N) hxH
  have hKL := hKL₀ 0 h0_mem p_N hpN_O
  refine ⟨hZ_pole, hdet, hcol0, hcol1, hcol2, hcol3, ?_⟩
  let G₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    !![2 * a₀ ^ 2, 0, 0, 0;
       0, 2 * a₀ ^ 2, 0, 0;
       0, 0, 0, 1;
       0, 0, 1, 0]
  change M.transpose * g (Ψ₀ 0 p_N) * M = G₀
  ext a b
  rw [hentry' a b]
  fin_cases a <;> fin_cases b
  · change bilinForm4 (g (Ψ₀ 0 p_N)) (colVec 0) (colVec 0) = 2 * a₀ ^ 2
    rw [he0_eq]; exact h00
  · change bilinForm4 (g (Ψ₀ 0 p_N)) (colVec 0) (colVec 1) = 0
    rw [he0_eq, he1_eq]; exact h01
  · change bilinForm4 (g (Ψ₀ 0 p_N)) (colVec 0) (colVec 2) = 0
    rw [he0_eq, he2_eq, hbil_symm]; exact hL0
  · change bilinForm4 (g (Ψ₀ 0 p_N)) (colVec 0) (colVec 3) = 0
    rw [he0_eq, he3_eq, hbil_symm]; exact hK0
  · change bilinForm4 (g (Ψ₀ 0 p_N)) (colVec 1) (colVec 0) = 0
    rw [he1_eq, he0_eq, hbil_symm]; exact h01
  · change bilinForm4 (g (Ψ₀ 0 p_N)) (colVec 1) (colVec 1) = 2 * a₀ ^ 2
    rw [he1_eq]; exact h11
  · change bilinForm4 (g (Ψ₀ 0 p_N)) (colVec 1) (colVec 2) = 0
    rw [he1_eq, he2_eq, hbil_symm]; exact hL1
  · change bilinForm4 (g (Ψ₀ 0 p_N)) (colVec 1) (colVec 3) = 0
    rw [he1_eq, he3_eq, hbil_symm]; exact hK1
  · change bilinForm4 (g (Ψ₀ 0 p_N)) (colVec 2) (colVec 0) = 0
    rw [he2_eq, he0_eq]; exact hL0
  · change bilinForm4 (g (Ψ₀ 0 p_N)) (colVec 2) (colVec 1) = 0
    rw [he2_eq, he1_eq]; exact hL1
  · change bilinForm4 (g (Ψ₀ 0 p_N)) (colVec 2) (colVec 2) = 0
    rw [he2_eq]; exact hLL
  · change bilinForm4 (g (Ψ₀ 0 p_N)) (colVec 2) (colVec 3) = 1
    rw [he2_eq, he3_eq, hbil_symm]; exact hKL
  · change bilinForm4 (g (Ψ₀ 0 p_N)) (colVec 3) (colVec 0) = 0
    rw [he3_eq, he0_eq]; exact hK0
  · change bilinForm4 (g (Ψ₀ 0 p_N)) (colVec 3) (colVec 1) = 0
    rw [he3_eq, he1_eq]; exact hK1
  · change bilinForm4 (g (Ψ₀ 0 p_N)) (colVec 3) (colVec 2) = 1
    rw [he3_eq, he2_eq]; exact hKL
  · change bilinForm4 (g (Ψ₀ 0 p_N)) (colVec 3) (colVec 3) = 0
    rw [he3_eq]; exact hKK

/-- Linearity of `covDerivCovec4` under vector-field subtraction on an open domain. -/
lemma covDerivCovec4_sub_eq
    {g : Sym2Field4} {X Y : VecField4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hX_sm : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hY_sm : ContDiffOn ℝ (⊤ : ℕ∞) Y U)
    {x : Vec4} (hx : x ∈ U) (γ δ : Fin 4) :
    covDerivCovec4 g (fun z => X z - Y z) x γ δ =
      covDerivCovec4 g X x γ δ - covDerivCovec4 g Y x γ δ := by
  have hlow_diff : ∀ {W : VecField4}, ContDiffOn ℝ (⊤ : ℕ∞) W U →
      DifferentiableAt ℝ (fun z => covectorLower4 g W z δ) x := fun {W} hW => by
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covectorLower4 g W z δ) U := by
      unfold covectorLower4
      exact ContDiffOn.sum fun μ _ => (hg_sm δ μ).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hW)
    exact ((hcd.contDiffAt (hOpen.mem_nhds hx)).of_le (by norm_num)).differentiableAt one_ne_zero
  have hlow_sub : ∀ α : Fin 4,
      (fun z => covectorLower4 g (fun w => X w - Y w) z α) =
        fun z => covectorLower4 g X z α - covectorLower4 g Y z α := by
    intro α; ext z; unfold covectorLower4
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    change g z α μ * (X z μ - Y z μ) = g z α μ * X z μ - g z α μ * Y z μ
    ring
  have hpd_sub :
      pderiv4 γ (fun z => covectorLower4 g (fun w => X w - Y w) z δ) x =
        pderiv4 γ (fun z => covectorLower4 g X z δ) x -
          pderiv4 γ (fun z => covectorLower4 g Y z δ) x := by
    rw [hlow_sub δ]
    unfold pderiv4
    have hfd := ((hlow_diff hX_sm).hasFDerivAt.sub (hlow_diff hY_sm).hasFDerivAt).fderiv
    change (fderiv ℝ ((fun z => covectorLower4 g X z δ) - fun z => covectorLower4 g Y z δ) x)
        (basisVec4 γ) = _
    rw [hfd, _root_.sub_apply]
  unfold covDerivCovec4
  rw [hpd_sub]
  have hchr_sub :
      (∑ σ : Fin 4, christoffel4 g x σ γ δ * covectorLower4 g (fun w => X w - Y w) x σ) =
        (∑ σ : Fin 4, christoffel4 g x σ γ δ * covectorLower4 g X x σ) -
          (∑ σ : Fin 4, christoffel4 g x σ γ δ * covectorLower4 g Y x σ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hs := congr_fun (hlow_sub σ) x
    rw [hs]
    ring
  rw [hchr_sub]
  ring

/-- Linearity of `covDerivCovec4` under constant scalar multiplication on an open domain. -/
lemma covDerivCovec4_smul_eq
    {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hX_sm : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (c : ℝ) {x : Vec4} (hx : x ∈ U) (γ δ : Fin 4) :
    covDerivCovec4 g (fun z => c • X z) x γ δ =
      c * covDerivCovec4 g X x γ δ := by
  have hlow_diff : DifferentiableAt ℝ (fun z => covectorLower4 g X z δ) x := by
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covectorLower4 g X z δ) U := by
      unfold covectorLower4
      exact ContDiffOn.sum fun μ _ => (hg_sm δ μ).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hX_sm)
    exact ((hcd.contDiffAt (hOpen.mem_nhds hx)).of_le (by norm_num)).differentiableAt one_ne_zero
  have hlow_smul : ∀ α : Fin 4,
      (fun z => covectorLower4 g (fun w => c • X w) z α) =
        fun z => c * covectorLower4 g X z α := by
    intro α; ext z; unfold covectorLower4
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    change g z α μ * (c * X z μ) = c * (g z α μ * X z μ)
    ring
  have hpd_smul :
      pderiv4 γ (fun z => covectorLower4 g (fun w => c • X w) z δ) x =
        c * pderiv4 γ (fun z => covectorLower4 g X z δ) x := by
    rw [hlow_smul δ]
    unfold pderiv4
    rw [fderiv_const_mul hlow_diff c, _root_.smul_apply, smul_eq_mul]
  unfold covDerivCovec4
  rw [hpd_smul]
  have hchr_smul :
      (∑ σ : Fin 4, christoffel4 g x σ γ δ * covectorLower4 g (fun w => c • X w) x σ) =
        c * (∑ σ : Fin 4, christoffel4 g x σ γ δ * covectorLower4 g X x σ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hs := congr_fun (hlow_smul σ) x
    rw [hs]
    ring
  rw [hchr_smul]
  ring

/-- Constant scalar multiples of a smooth Killing field on an open domain are Killing. -/
lemma isKillingField4_smul_of_open
    {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hX_sm : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hX_kill : IsKillingField4 X g U) (c : ℝ) :
    IsKillingField4 (fun z => c • X z) g U := by
  intro x hx μ ν
  have hX_diff : ∀ σ : Fin 4, DifferentiableAt ℝ (fun z => X z σ) x := fun σ =>
    ((((EuclideanSpace.proj (𝕜 := ℝ) σ).contDiff.comp_contDiffOn hX_sm).contDiffAt
      (hOpen.mem_nhds hx)).of_le (by norm_num)).differentiableAt one_ne_zero
  have hpd_c : ∀ α σ : Fin 4,
      pderiv4 α (fun z => (c • X z) σ) x = c * pderiv4 α (fun z => X z σ) x := by
    intro α σ
    have hfn : (fun z : Vec4 => (c • X z) σ) = fun z => c * X z σ := by ext z; rfl
    rw [hfn]; unfold pderiv4
    rw [fderiv_const_mul (hX_diff σ) c, _root_.smul_apply, smul_eq_mul]
  have hkill := hX_kill x hx μ ν
  unfold lieDerivMetric4 at hkill ⊢
  simp_rw [hpd_c]
  have hs1 : (∑ σ : Fin 4, (c • X x) σ * pderiv4 σ (fun z => g z μ ν) x) =
      c * ∑ σ : Fin 4, X x σ * pderiv4 σ (fun z => g z μ ν) x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
    change (c * X x σ) * pderiv4 σ (fun z => g z μ ν) x = _
    ring
  have hs2 : (∑ σ : Fin 4, g x σ ν * (c * pderiv4 μ (fun z => X z σ) x)) =
      c * ∑ σ : Fin 4, g x σ ν * pderiv4 μ (fun z => X z σ) x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
  have hs3 : (∑ σ : Fin 4, g x μ σ * (c * pderiv4 ν (fun z => X z σ) x)) =
      c * ∑ σ : Fin 4, g x μ σ * pderiv4 ν (fun z => X z σ) x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hs1, hs2, hs3]
  linear_combination c * hkill

/-- Compact-rectangle collar containment helper: finds `r_sync ∈ (0, r₁ / 2]` such that
`boostedSubcollar4 U r_fn r_sync ⊆ stationaryCylinder4 C.W_col`. -/
lemma exists_gnc_subcollar_subset_collar
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    (C : S.CalibratedHawkingCollar4)
    {U : Set Vec4} {r_fn : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3}
    {r₀ r₁ : ℝ} (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ r₀)
    (hS2_O : unitSphere2 ⊆ O_S2)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ S.horizonCylinder)
    (hΨ₀_cov : ∀ x ∈ U, ∃ v : ℝ, ∃ q ∈ unitSphere2, stationaryFlow4 v (Ψ₀ (r_fn x) q) = x) :
    ∃ r_sync : ℝ, 0 < r_sync ∧ r_sync ≤ r₁ / 2 ∧
      boostedSubcollar4 U r_fn r_sync ⊆ stationaryCylinder4 C.W_col := by
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hr₁_pos hr₁_le
  let r_half : ℝ := r₁ / 2
  have hrh_pos : 0 < r_half := half_pos hr₁_pos
  have hrh_lt_r0 : r_half < r₀ := lt_of_lt_of_le (half_lt_self hr₁_pos) hr₁_le
  have hS2_cpt : IsCompact unitSphere2 := by
    have heq : unitSphere2 = Metric.sphere (0 : Vec3) 1 := by
      ext z
      change ‖z‖ = 1 ↔ z ∈ Metric.sphere (0 : Vec3) 1
      rw [Metric.mem_sphere, dist_zero_right]
    rw [heq]; exact isCompact_sphere (0 : Vec3) 1
  let K_rect : Set (ℝ × Vec3) := Icc (-r_half) r_half ×ˢ unitSphere2
  have hK_cpt : IsCompact K_rect := isCompact_Icc.prod hS2_cpt
  have hK_cl : IsClosed K_rect := isClosed_Icc.prod hS2_cpt.isClosed
  let g_proj : ℝ × Vec3 → Vec3 := fun p => spatialProj4 (Ψ₀ p.1 p.2)
  have hg_cont : ContinuousOn g_proj K_rect :=
    continuous_spatialProj4_e4.comp_continuousOn
      (hΨ₀_sm.continuousOn.mono (Set.prod_mono
        (fun r hr => ⟨lt_of_lt_of_le (neg_lt_neg hrh_lt_r0) hr.1, lt_of_le_of_lt hr.2 hrh_lt_r0⟩)
        hS2_O))
  let B_bad : Set (ℝ × Vec3) := {p ∈ K_rect | g_proj p ∉ C.W_col}
  have hB_cl : IsClosed B_bad := by
    rw [← closure_subset_iff_isClosed]
    intro p hp_cl
    have hp_K : p ∈ K_rect := hK_cl.closure_subset_iff.mpr (fun _ hz => hz.1) hp_cl
    refine ⟨hp_K, fun hp_in => ?_⟩
    have hca : ContinuousWithinAt g_proj K_rect p := hg_cont p hp_K
    have hpre : g_proj ⁻¹' C.W_col ∈ 𝓝[K_rect] p := hca.preimage_mem_nhdsWithin (C.W_col_open.mem_nhds hp_in)
    rw [mem_nhdsWithin] at hpre
    rcases hpre with ⟨V_o, hVo_open, hp_Vo, hVo_sub⟩
    rcases mem_closure_iff.mp hp_cl V_o hVo_open hp_Vo with ⟨z, hz_Vo, hz_B⟩
    exact hz_B.2 (hVo_sub ⟨hz_Vo, hz_B.1⟩)
  have hB_cpt : IsCompact B_bad := hK_cpt.of_isClosed_subset hB_cl fun _ hz => hz.1
  have h0_not_bad : ∀ q ∈ unitSphere2, (0, q) ∉ B_bad := by
    intro q hq hb
    have hxH : Ψ₀ 0 q ∈ S.horizonCylinder := hΨ₀_H q (hS2_O hq)
    exact hb.2 (C.horizon_sub_W_col hxH)
  have hr_ex : ∃ r_sync : ℝ, 0 < r_sync ∧ r_sync ≤ r_half ∧
      ∀ r : ℝ, |r| < r_sync → ∀ q ∈ unitSphere2, g_proj (r, q) ∈ C.W_col := by
    by_cases hne : B_bad.Nonempty
    · obtain ⟨p_min, hp_min_B, hp_min_le⟩ :=
        hB_cpt.exists_isMinOn hne (continuous_abs.comp continuous_fst).continuousOn
      have hp_abs_pos : 0 < |p_min.1| := by
        refine abs_pos.mpr fun h0 => h0_not_bad p_min.2 hp_min_B.1.2 ?_
        have hpeq : (0, p_min.2) = p_min := Prod.ext h0.symm rfl
        rw [hpeq]; exact hp_min_B
      refine ⟨min (|p_min.1| / 2) r_half, lt_min (half_pos hp_abs_pos) hrh_pos,
        min_le_right _ _, fun r hr_lt q hq => ?_⟩
      by_contra hnot
      have hr_K : (r, q) ∈ K_rect := by
        refine ⟨abs_le.mp (le_trans hr_lt.le (min_le_right _ _)), hq⟩
      have hle : |p_min.1| ≤ |r| := hp_min_le ⟨hr_K, hnot⟩
      have hlt2 : |r| < |p_min.1| / 2 := lt_of_lt_of_le hr_lt (min_le_left _ _)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨r_half, hrh_pos, le_rfl, fun r hr_lt q hq => ?_⟩
      by_contra hnot
      have hmem : (r, q) ∈ B_bad := ⟨⟨abs_le.mp hr_lt.le, hq⟩, hnot⟩
      rw [hne] at hmem; exact Set.notMem_empty _ hmem
  rcases hr_ex with ⟨r_sync, hrs_pos, hrs_le, hrs_in⟩
  refine ⟨r_sync, hrs_pos, hrs_le, fun x hx => ?_⟩
  rcases hΨ₀_cov x hx.1 with ⟨v, q, hq_S2, hvq⟩
  have hproj : spatialProj4 x = g_proj (r_fn x, q) := by
    conv_lhs => rw [← hvq]
    exact spatialProj4_stationaryFlow4_e4 v (Ψ₀ (r_fn x) q)
  change spatialProj4 x ∈ C.W_col
  rw [hproj]
  exact hrs_in (r_fn x) hx.2 q hq_S2

/-- Synchronizes any `CalibratedHawkingCollar4 S` with a `StationaryGaussianNullCollar4` witness
on a shared open connected subcollar `W_sync ⊆ C.W_col` (`stationaryCylinder4 W_sync =
boostedSubcollar4 U r_fn r_sync`), proving `C.Z_col x_pole = 0` at `x_pole = Ψ₀ 0 (mkVec3 0 0 1)`,
`C.Ω_rot • C.Z_col = Ω_gnc • Z_gnc` and `r_fn (C.ΦZ_col θ x) = r_fn x` across `stationaryCylinder4 W_sync`,
and calibrating the exterior sign `ε_ext ∈ {1, -1}` (`0 < ε_ext * r_fn x ↔ x ∈ S.exteriorDomain`). -/
lemma synchronize_collar_with_gnc_witness
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    (C : S.CalibratedHawkingCollar4)
    {U : Set Vec4} {Z_gnc L₀ : VecField4} {ΦZ_gnc : ℝ → Vec4 → Vec4}
    {r_fn : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3}
    {Ω_gnc a₀ r₀ r₁ : ℝ}
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ stationaryCylinder4 S.Ω₃)
    (hΩ_ne : Ω_gnc ≠ 0) (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ r₀)
    (hΦT_U : ∀ s : ℝ, MapsTo (stationaryFlow4 s) U U)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_gnc U)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hH_rf : S.horizonCylinder = {x ∈ U | r_fn x = 0})
    (hrf_reg : ∀ x ∈ S.horizonCylinder, ∃ μ : Fin 4, pderiv4 μ r_fn x ≠ 0)
    (hrf_null : ∀ x ∈ S.horizonCylinder, gradNormSq4 S.g r_fn x = 0)
    (hrf_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_fn (stationaryFlow4 s x) = r_fn x)
    (hrf_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_fn (ΦZ_gnc θ x) = r_fn x)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ_gnc) (Set.univ ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ_gnc θ) U U)
    (hΦZ_H : ∀ θ : ℝ, MapsTo (ΦZ_gnc θ) S.horizonCylinder S.horizonCylinder)
    (hΦZ_zero : ∀ x ∈ U, ΦZ_gnc 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ_gnc (θ₁ + θ₂) x = ΦZ_gnc θ₁ (ΦZ_gnc θ₂ x))
    (hΦZ_per : ∀ x ∈ U, ΦZ_gnc (2 * Real.pi) x = x)
    (hΦZ_eff : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ S.horizonCylinder, ΦZ_gnc θ x ≠ x)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ_gnc θ x σ) (Z_gnc x σ) 0)
    (hTZ : ∀ x ∈ U, lieBracket4 stationaryVec4 Z_gnc x = 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, stationaryFlow4 s (ΦZ_gnc θ x) = ΦZ_gnc θ (stationaryFlow4 s x))
    (hL₀_null : ∀ x ∈ U, quadForm4 (S.g x) (L₀ x) = 0)
    (hK_ne : ∀ x ∈ S.horizonCylinder, (stationaryVec4 x - Ω_gnc • Z_gnc x) ≠ 0)
    (hK_null : ∀ x ∈ S.horizonCylinder, quadForm4 (S.g x) (stationaryVec4 x - Ω_gnc • Z_gnc x) = 0)
    (hK_norm : ∀ x ∈ S.horizonCylinder, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, S.g x μ ν * (stationaryVec4 x - Ω_gnc • Z_gnc x) μ) = α * pderiv4 ν r_fn x)
    (hK_geod : ∀ x ∈ S.horizonCylinder,
      covDerivVec4 S.g (fun z => stationaryVec4 z - Ω_gnc • Z_gnc z)
        (fun z => stationaryVec4 z - Ω_gnc • Z_gnc z) x = 0)
    (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ S.horizonCylinder)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ_gnc θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hΨ₀_cov : ∀ x ∈ U, ∃ v : ℝ, ∃ q ∈ unitSphere2, stationaryFlow4 v (Ψ₀ (r_fn x) q) = x)
    (hKL₀ : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      bilinForm4 (S.g (Ψ₀ r q)) (collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc (Ψ₀ r q)) (L₀ (Ψ₀ r q)) = 1)
    (hL₀_orth : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (S.g (Ψ₀ r q)) (L₀ (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u) = 0)
    (hNHEK : ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (S.g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0))
    (hKill₁ : IsKillingField4 Z_gnc S.g (boostedSubcollar4 U r_fn r₁)) :
    ∃ (r_sync ε_ext : ℝ) (W_sync : Set Vec3),
      0 < r_sync ∧ r_sync ≤ r₁ / 2 ∧
      (ε_ext = 1 ∨ ε_ext = -1) ∧
      IsOpen W_sync ∧ IsConnected W_sync ∧
      W_sync ⊆ C.W_col ∧ S.horizonSection3 ⊆ W_sync ∧
      stationaryCylinder4 W_sync = boostedSubcollar4 U r_fn r_sync ∧
      Ψ₀ 0 (mkVec3 0 0 1) ∈ S.horizonCylinder ∧
      C.Z_col (Ψ₀ 0 (mkVec3 0 0 1)) = 0 ∧
      (∀ x ∈ stationaryCylinder4 W_sync, C.Ω_rot • C.Z_col x = Ω_gnc • Z_gnc x) ∧
      (∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_sync, r_fn (C.ΦZ_col θ x) = r_fn x) ∧
      (∀ x ∈ stationaryCylinder4 W_sync, x ∈ S.horizonCylinder ↔ ε_ext * r_fn x = 0) ∧
      (∀ x ∈ stationaryCylinder4 W_sync, x ∈ S.exteriorDomain ↔ 0 < ε_ext * r_fn x) := by
  obtain ⟨r_sync, hrs_pos, hrs_le_half, hUs_sub_C⟩ :=
    exists_gnc_subcollar_subset_collar S C hr₁_pos hr₁_le hS2_O hΨ₀_sm hΨ₀_H hΨ₀_cov
  have hrs_le_r1 : r_sync ≤ r₁ := le_trans hrs_le_half (half_le_self hr₁_pos.le)
  have hrs_le_r0 : r_sync ≤ r₀ := le_trans hrs_le_r1 hr₁_le
  let U_sub : ℝ → Set Vec4 := fun r_s => boostedSubcollar4 U r_fn r_s
  let W_sub : ℝ → Set Vec3 := fun r_s => {q ∈ S.Ω₃ | spacetimePoint4 0 q ∈ U_sub r_s}
  have hSub_s := subcollar_open_and_equivariant_of_boosted_collar
    hOpenU hrs_pos hrf_sm.continuousOn hH_rf hΦT_U hΦZ_U hrf_ΦT hrf_ΦZ
  let W_sync : Set Vec3 := W_sub r_sync
  have hUs_cyl : U_sub r_sync = stationaryCylinder4 W_sync := by
    ext x; constructor
    · intro hx
      refine ⟨hU_Ω hx.1, ?_⟩
      have hfl : stationaryFlow4 (-x 0) x = spacetimePoint4 0 (spatialProj4 x) := by
        have hfl0 : stationaryFlow4 (-x 0) (spacetimePoint4 (x 0) (spatialProj4 x)) =
            spacetimePoint4 0 (spatialProj4 x) := by
          rw [stationaryFlow4_spacetimePoint4_e4, add_neg_cancel]
        rwa [spacetimePoint4_spatialProj4_e4] at hfl0
      rw [← hfl]; exact hSub_s.2.2.2.1 (-x 0) hx
    · rintro ⟨_, hx0⟩
      have hfl : stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) = x := by
        rw [stationaryFlow4_spacetimePoint4_e4, zero_add, spacetimePoint4_spatialProj4_e4]
      rw [← hfl]; exact hSub_s.2.2.2.1 (x 0) hx0
  have hWs_open : IsOpen W_sync := by
    apply isOpen_of_isOpen_stationaryCylinder4_e4
    rw [← hUs_cyl]; exact hSub_s.1
  have hWs_sub_C : W_sync ⊆ C.W_col := by
    intro q hq
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 C.W_col := hUs_sub_C hq.2
    change spatialProj4 (spacetimePoint4 0 q) ∈ C.W_col at hx0
    rwa [spatialProj4_spacetimePoint4_e4] at hx0
  have hH_Ws : S.horizonSection3 ⊆ W_sync := by
    intro q hq
    refine ⟨S.horizonSection3_sub_Ω₃ hq, hSub_s.2.2.1 ?_⟩
    change spatialProj4 (spacetimePoint4 0 q) ∈ S.horizonSection3
    rwa [spatialProj4_spacetimePoint4_e4]
  let map_gnc : ℝ × ℝ × Vec3 → Vec4 := fun p => stationaryFlow4 p.1 (Ψ₀ p.2.1 p.2.2)
  have hmap_cont : ContinuousOn map_gnc (Set.univ ×ˢ (Ioo (-r_sync) r_sync ×ˢ unitSphere2)) := by
    have hψ_c : ContinuousOn (fun p : ℝ × ℝ × Vec3 => Ψ₀ p.2.1 p.2.2)
        (Set.univ ×ˢ (Ioo (-r_sync) r_sync ×ˢ unitSphere2)) :=
      hΨ₀_sm.continuousOn.comp continuous_snd.continuousOn fun p hp =>
        ⟨⟨lt_of_le_of_lt (neg_le_neg hrs_le_r0) hp.2.1.1,
          lt_of_lt_of_le hp.2.1.2 hrs_le_r0⟩, hS2_O hp.2.2⟩
    unfold map_gnc stationaryFlow4
    exact hψ_c.add (continuous_fst.continuousOn.smul continuousOn_const)
  have hUs_img : U_sub r_sync = map_gnc '' (Set.univ ×ˢ (Ioo (-r_sync) r_sync ×ˢ unitSphere2)) := by
    ext x; constructor
    · rintro ⟨hxU, hr_lt⟩
      obtain ⟨v, q, hq_S2, hvq⟩ := hΨ₀_cov x hxU
      exact ⟨(v, r_fn x, q), ⟨trivial, abs_lt.mp hr_lt, hq_S2⟩, hvq⟩
    · rintro ⟨⟨v, r, q⟩, ⟨_, hr_ioo, hq_S2⟩, rfl⟩
      have hr0_mem : r ∈ Ioo (-r₀) r₀ :=
        ⟨lt_of_le_of_lt (neg_le_neg hrs_le_r0) hr_ioo.1, lt_of_lt_of_le hr_ioo.2 hrs_le_r0⟩
      have hx0_U : Ψ₀ r q ∈ U := hΨ₀_U r hr0_mem q (hS2_O hq_S2)
      refine ⟨hΦT_U v hx0_U, ?_⟩
      dsimp only [map_gnc]
      rw [hrf_ΦT v (Ψ₀ r q) hx0_U, hΨ₀_rf r hr0_mem q (hS2_O hq_S2)]
      exact abs_lt.mpr hr_ioo
  have hUs_conn : IsConnected (U_sub r_sync) := by
    rw [hUs_img]
    exact (isConnected_univ.prod
      ((isConnected_Ioo (by linarith : -r_sync < r_sync)).prod isConnected_unitSphere2_ci)).image _
      hmap_cont
  have hWs_conn : IsConnected W_sync := by
    have hW_img : W_sync = spatialProj4 '' U_sub r_sync := by
      ext q; constructor
      · intro hq; exact ⟨spacetimePoint4 0 q, hq.2, spatialProj4_spacetimePoint4_e4 0 q⟩
      · rintro ⟨x, hx, rfl⟩; rw [hUs_cyl] at hx; exact hx
    rw [hW_img]
    exact hUs_conn.image _ continuous_spatialProj4_e4.continuousOn
  have hUs_sub_U1 : U_sub r_sync ⊆ U_sub r₁ :=
    fun _ hx => ⟨hx.1, lt_of_lt_of_le hx.2 hrs_le_r1⟩
  obtain ⟨hEff_s, hDeg_s⟩ := periodicFlow_and_degenerateHorizon_of_subcollar_killing S.horizon_data
    hSub_s.1 hSub_s.2.1 hU_Ω hSub_s.2.2.1 hSub_s.2.2.2.1 hSub_s.2.2.2.2
    hZ_sm hrf_sm hH_rf hrf_reg hrf_null
    hΦZ_sm hΦZ_H hΦZ_zero hΦZ_add hΦZ_per hΦZ_eff hΦZ_gen hTZ hFlows
    hK_ne hK_null hK_norm hK_geod (fun x hx => hKill₁ x (hUs_sub_U1 hx))
  have hUs_raw : boostedSubcollar4 U r_fn r_sync = stationaryCylinder4 W_sync := hUs_cyl
  rw [hUs_raw] at hEff_s hDeg_s
  have hStat_s : IsStationaryEffectivePeriodicFlow4 Z_gnc ΦZ_gnc S.g (stationaryCylinder4 W_sync) :=
    { smooth_Z := hEff_s.smooth_Z
      killing_Z := hEff_s.killing_Z
      commutes_stationary := hEff_s.commutes_with_T
      smooth_flow := hEff_s.smooth_flow_Z
      flow_maps := hEff_s.flow_mapsTo
      flow_zero := hEff_s.flow_zero
      flow_add := hEff_s.flow_add
      flow_stationary := fun θ s x hx => (hEff_s.flows_commute s θ x hx).symm
      flow_generator := hEff_s.flow_generator
      flow_period := hEff_s.flow_period_two_pi
      effective_period := fun θ hθ => by
        obtain ⟨x, hxH, hne⟩ := hEff_s.flow_effective_on_horizon θ hθ
        exact ⟨x, hEff_s.horizon_subset hxH, hne⟩ }
  -- Synchronize `C.Ω_rot • C.Z_col = Ω_gnc • Z_gnc` at the north pole `x_pole`
  have hSymmU : ∀ x ∈ U, (S.g x).IsSymm :=
    fun x hx => (S.horizon_data.vacuum.lorentzian x (hU_Ω hx)).1
  obtain ⟨hZgnc_pole, hM_det, hcol0, hcol1, _hcol2, hcol3, hGM⟩ :=
    northPoleFrame_gram_and_cols hOpenU hOpen_O hS2_O ha₀ hr₀ hSymmU hrf_sm hΦZ_gen
      hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hΨ₀_eq hL₀_null hK_null hKL₀ hL₀_orth hK_norm hNHEK
  let p_N : Vec3 := mkVec3 0 0 1
  let x_pole : Vec4 := Ψ₀ 0 p_N
  have hpN_S2 : p_N ∈ unitSphere2 := by
    change ‖p_N‖ = 1; rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, p_N, mkVec3, Real.norm_eq_abs]; norm_num
  have hx_pole_H : x_pole ∈ S.horizonCylinder := hΨ₀_H p_N (hS2_O hpN_S2)
  have hx_pole_Ws : x_pole ∈ stationaryCylinder4 W_sync := hH_Ws hx_pole_H
  obtain ⟨hZC_pole, hKC_pole, hΦZC_pole⟩ :=
    horizon_killing_pole_zero_and_fix S C.W_col_open C.W_col_sub C.horizon_sub_W_col
      C.Ω_rot_ne_zero C.stationary_periodic_flow C.degenerate_killing_horizon
      ha₀ hr₀ hOpen_O hS2_O hΨ₀_sm hΨ₀_H hM_det hcol0 hcol1 hcol3 hGM
  have hcov_KC :=
    horizon_killing_pole_covDeriv_zero S C.W_col_open C.W_col_connected C.W_col_sub
      C.horizon_sub_W_col C.stationary_periodic_flow C.effective_periodic_flow
      C.degenerate_killing_horizon ha₀ hr₀ hOpen_O hS2_O hΨ₀_sm hΨ₀_H
      hM_det hcol0 hcol1 hcol3 hGM hKC_pole hΦZC_pole
  obtain ⟨_, hKgnc_pole, hΦZgnc_pole⟩ :=
    horizon_killing_pole_zero_and_fix S hWs_open (hWs_sub_C.trans C.W_col_sub) hH_Ws
      hΩ_ne hStat_s hDeg_s ha₀ hr₀ hOpen_O hS2_O hΨ₀_sm hΨ₀_H hM_det hcol0 hcol1 hcol3 hGM
  have hcov_Kgnc :=
    horizon_killing_pole_covDeriv_zero S hWs_open hWs_conn (hWs_sub_C.trans C.W_col_sub)
      hH_Ws hStat_s hEff_s hDeg_s ha₀ hr₀ hOpen_O hS2_O hΨ₀_sm hΨ₀_H
      hM_det hcol0 hcol1 hcol3 hGM hKgnc_pole hΦZgnc_pole
  let U_s : Set Vec4 := stationaryCylinder4 W_sync
  have hUs_open : IsOpen U_s := isOpen_stationaryCylinder4_e4 hWs_open
  have hUs_sub_Ω : U_s ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => C.W_col_sub (hWs_sub_C hx)
  have hg_sm_s : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.g z μ ν) U_s :=
    fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono hUs_sub_Ω
  have hg_lor_s : IsLorentzianMetric4 S.g U_s :=
    fun z hz => S.horizon_data.vacuum.lorentzian z (hUs_sub_Ω hz)
  have hZC_sm_s : ContDiffOn ℝ (⊤ : ℕ∞) C.Z_col U_s :=
    C.stationary_periodic_flow.smooth_Z.mono fun _ hx => hWs_sub_C hx
  have hZC_kill_s : IsKillingField4 C.Z_col S.g U_s :=
    fun z hz => C.stationary_periodic_flow.killing_Z z (hWs_sub_C hz)
  have hωZC_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => C.Ω_rot • C.Z_col z) U_s :=
    (contDiffOn_const (c := C.Ω_rot)).smul hZC_sm_s
  have hωZg_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ω_gnc • Z_gnc z) U_s :=
    (contDiffOn_const (c := Ω_gnc)).smul hStat_s.smooth_Z
  have hT_sm_s : ContDiffOn ℝ (⊤ : ℕ∞) stationaryVec4 U_s := contDiffOn_const (c := basisVec4 0)
  have hωZ_eq : ∀ x ∈ U_s, C.Ω_rot • C.Z_col x = Ω_gnc • Z_gnc x := by
    apply killing_eq_on_connected_of_jet_eq_e4 hUs_open hg_sm_s hg_lor_s
      (isConnected_stationaryCylinder4_e4 hWs_conn).isPreconnected
      hωZC_sm (isKillingField4_smul_of_open hUs_open hZC_sm_s hZC_kill_s C.Ω_rot)
      hωZg_sm (isKillingField4_smul_of_open hUs_open hStat_s.smooth_Z hStat_s.killing_Z Ω_gnc)
      hx_pole_Ws
    · rw [hZC_pole, hZgnc_pole, smul_zero, smul_zero]
    · intro a b
      have h1 := covDerivCovec4_sub_eq hUs_open hg_sm_s hT_sm_s hωZC_sm hx_pole_Ws a b
      have h2 := covDerivCovec4_sub_eq hUs_open hg_sm_s hT_sm_s hωZg_sm hx_pole_Ws a b
      linarith [hcov_KC a b, hcov_Kgnc a b, h1, h2]
  have hrf_ΦZC : ∀ θ : ℝ, ∀ x ∈ U_s, r_fn (C.ΦZ_col θ x) = r_fn x := by
    intro θ x hx
    let c_ω : ℝ := Ω_gnc / C.Ω_rot
    let a_i : ℝ := min 0 θ
    let b_i : ℝ := max 0 θ
    have h0_ab : (0 : ℝ) ∈ Icc a_i b_i := ⟨min_le_left _ _, le_max_left _ _⟩
    have hθ_ab : θ ∈ Icc a_i b_i := ⟨min_le_right _ _, le_max_right _ _⟩
    have hUcol_open : IsOpen (stationaryCylinder4 C.W_col) :=
      isOpen_stationaryCylinder4_e4 C.W_col_open
    have hη_eq : ∀ u ∈ Icc a_i b_i, C.ΦZ_col u x = ΦZ_gnc (c_ω * u) x := by
      refine ode_unique_on_Icc_normed hUcol_open
        (C.stationary_periodic_flow.smooth_Z.of_le (by norm_num)) h0_ab
        (fun u _ => C.stationary_periodic_flow.flow_maps u (hWs_sub_C hx))
        (fun u _ => hWs_sub_C (hStat_s.flow_maps (c_ω * u) hx))
        (fun u _ => hasDerivAt_statPeriodicFlow4 C.stationary_periodic_flow (hWs_sub_C hx) u)
        (fun u _ => ?_)
        (by rw [C.stationary_periodic_flow.flow_zero x (hWs_sub_C hx),
                mul_zero, hStat_s.flow_zero x hx])
      have hy_s : ΦZ_gnc (c_ω * u) x ∈ U_s := hStat_s.flow_maps (c_ω * u) hx
      have hZ_rel : C.Z_col (ΦZ_gnc (c_ω * u) x) = c_ω • Z_gnc (ΦZ_gnc (c_ω * u) x) := by
        have hmul := hωZ_eq _ hy_s
        calc C.Z_col (ΦZ_gnc (c_ω * u) x)
            = C.Ω_rot⁻¹ • (C.Ω_rot • C.Z_col (ΦZ_gnc (c_ω * u) x)) := by
                rw [inv_smul_smul₀ C.Ω_rot_ne_zero]
          _ = C.Ω_rot⁻¹ • (Ω_gnc • Z_gnc (ΦZ_gnc (c_ω * u) x)) := by rw [hmul]
          _ = c_ω • Z_gnc (ΦZ_gnc (c_ω * u) x) := by
                rw [smul_smul]; congr 1; dsimp only [c_ω]; ring
      rw [hZ_rel]
      have hd1 := hasDerivAt_statPeriodicFlow4 hStat_s hx (c_ω * u)
      have hd2 : HasDerivAt (fun τ : ℝ => c_ω * τ) (c_ω * 1) u := (hasDerivAt_id u).const_mul c_ω
      have hc := hd1.scomp u hd2
      rw [mul_one] at hc
      exact hc
    rw [hη_eq θ hθ_ab]
    have hx_U : x ∈ U := by
      have : x ∈ U_sub r_sync := by rwa [hUs_cyl]
      exact this.1
    exact hrf_ΦZ (c_ω * θ) x hx_U
  -- Exterior sign calibration `ε_ext ∈ {1, -1}` on `U_s ⊆ stationaryCylinder4 C.W_col`
  let U_pos : Set Vec4 := {x ∈ U_s | 0 < r_fn x}
  let U_neg : Set Vec4 := {x ∈ U_s | r_fn x < 0}
  have hU_pos_conn : IsConnected U_pos := by
    have himg : U_pos = map_gnc '' (Set.univ ×ˢ (Ioo (0 : ℝ) r_sync ×ˢ unitSphere2)) := by
      ext x; constructor
      · rintro ⟨hx_s, hpos⟩
        have hx_sub : x ∈ U_sub r_sync := by rwa [hUs_cyl]
        obtain ⟨v, q, hq_S2, hvq⟩ := hΨ₀_cov x hx_sub.1
        exact ⟨(v, r_fn x, q), ⟨trivial, ⟨hpos, (abs_lt.mp hx_sub.2).2⟩, hq_S2⟩, hvq⟩
      · rintro ⟨⟨v, r, q⟩, ⟨_, hr_ioo, hq_S2⟩, rfl⟩
        have hr0_mem : r ∈ Ioo (-r₀) r₀ :=
          ⟨by linarith [hr_ioo.1, hr₀], lt_of_lt_of_le hr_ioo.2 hrs_le_r0⟩
        have hx0_U : Ψ₀ r q ∈ U := hΨ₀_U r hr0_mem q (hS2_O hq_S2)
        have hmem_sub : map_gnc (v, r, q) ∈ U_sub r_sync := by
          refine ⟨hΦT_U v hx0_U, ?_⟩
          dsimp only [map_gnc]
          rw [hrf_ΦT v (Ψ₀ r q) hx0_U, hΨ₀_rf r hr0_mem q (hS2_O hq_S2), abs_of_pos hr_ioo.1]
          exact hr_ioo.2
        rw [hUs_cyl] at hmem_sub
        refine ⟨hmem_sub, ?_⟩
        dsimp only [map_gnc]
        rw [hrf_ΦT v (Ψ₀ r q) hx0_U, hΨ₀_rf r hr0_mem q (hS2_O hq_S2)]
        exact hr_ioo.1
    rw [himg]
    exact (isConnected_univ.prod ((isConnected_Ioo hrs_pos).prod isConnected_unitSphere2_ci)).image _
      (hmap_cont.mono (Set.prod_mono Subset.rfl
        (Set.prod_mono (fun r hr => ⟨by linarith [hr.1], hr.2⟩) Subset.rfl)))
  have hU_neg_conn : IsConnected U_neg := by
    have himg : U_neg = map_gnc '' (Set.univ ×ˢ (Ioo (-r_sync) (0 : ℝ) ×ˢ unitSphere2)) := by
      ext x; constructor
      · rintro ⟨hx_s, hneg⟩
        have hx_sub : x ∈ U_sub r_sync := by rwa [hUs_cyl]
        obtain ⟨v, q, hq_S2, hvq⟩ := hΨ₀_cov x hx_sub.1
        exact ⟨(v, r_fn x, q), ⟨trivial, ⟨(abs_lt.mp hx_sub.2).1, hneg⟩, hq_S2⟩, hvq⟩
      · rintro ⟨⟨v, r, q⟩, ⟨_, hr_ioo, hq_S2⟩, rfl⟩
        have hr0_mem : r ∈ Ioo (-r₀) r₀ :=
          ⟨lt_of_le_of_lt (neg_le_neg hrs_le_r0) hr_ioo.1, by linarith [hr_ioo.2, hr₀]⟩
        have hx0_U : Ψ₀ r q ∈ U := hΨ₀_U r hr0_mem q (hS2_O hq_S2)
        have hmem_sub : map_gnc (v, r, q) ∈ U_sub r_sync := by
          refine ⟨hΦT_U v hx0_U, ?_⟩
          dsimp only [map_gnc]
          rw [hrf_ΦT v (Ψ₀ r q) hx0_U, hΨ₀_rf r hr0_mem q (hS2_O hq_S2), abs_of_neg hr_ioo.2]
          linarith [hr_ioo.1]
        rw [hUs_cyl] at hmem_sub
        refine ⟨hmem_sub, ?_⟩
        dsimp only [map_gnc]
        rw [hrf_ΦT v (Ψ₀ r q) hx0_U, hΨ₀_rf r hr0_mem q (hS2_O hq_S2)]
        exact hr_ioo.2
    rw [himg]
    exact (isConnected_univ.prod
      ((isConnected_Ioo (by linarith : -r_sync < 0)).prod isConnected_unitSphere2_ci)).image _
      (hmap_cont.mono (Set.prod_mono Subset.rfl
        (Set.prod_mono (fun r hr => ⟨hr.1, by linarith [hr.2]⟩) Subset.rfl)))
  have hrf_zero_iff_H : ∀ x ∈ U_s, r_fn x = 0 ↔ x ∈ S.horizonCylinder := by
    intro x hx
    have hx_sub : x ∈ U_sub r_sync := by rwa [hUs_cyl]
    rw [hH_rf]
    exact ⟨fun h0 => ⟨hx_sub.1, h0⟩, fun h => h.2⟩
  have hrext_ne0 : ∀ x ∈ U_s, r_fn x ≠ 0 → C.r_ext x ≠ 0 := by
    intro x hx hnz h0
    have hxH : x ∈ S.horizonCylinder := by
      rw [C.horizon_eq_zero]; exact ⟨hWs_sub_C hx, h0⟩
    exact hnz ((hrf_zero_iff_H x hx).mpr hxH)
  have hsign_dich : ∀ {V : Set Vec4}, IsConnected V → V ⊆ U_s → (∀ x ∈ V, r_fn x ≠ 0) →
      (∀ x ∈ V, x ∈ S.exteriorDomain) ∨ (∀ x ∈ V, x ∉ S.exteriorDomain) := by
    intro V hV_conn hV_sub hV_nz
    have hrc : ContinuousOn C.r_ext V :=
      C.r_ext_smooth.continuousOn.mono fun x hx => hWs_sub_C (hV_sub hx)
    have himg : IsPreconnected (C.r_ext '' V) := hV_conn.isPreconnected.image C.r_ext hrc
    by_cases hex : ∃ x₀ ∈ V, 0 < C.r_ext x₀
    · left
      rcases hex with ⟨x₀, hx₀V, h0_pos⟩
      intro x hxV
      have hx_pos : 0 < C.r_ext x := by
        by_contra hle; push Not at hle
        have hlt : C.r_ext x < 0 := lt_of_le_of_ne hle (hrext_ne0 x (hV_sub hxV) (hV_nz x hxV))
        rcases himg.Icc_subset ⟨x, hxV, rfl⟩ ⟨x₀, hx₀V, rfl⟩ ⟨hlt.le, h0_pos.le⟩ with ⟨z, hzV, hz0⟩
        exact hrext_ne0 z (hV_sub hzV) (hV_nz z hzV) hz0
      have hx_mem : x ∈ stationaryCylinder4 C.W_col ∩ S.exteriorDomain := by
        rw [C.exterior_eq_pos]; exact ⟨hWs_sub_C (hV_sub hxV), hx_pos⟩
      exact hx_mem.2
    · right
      push Not at hex
      intro x hxV hE
      have hx_mem : x ∈ {z ∈ stationaryCylinder4 C.W_col | 0 < C.r_ext z} := by
        rw [← C.exterior_eq_pos]; exact ⟨hWs_sub_C (hV_sub hxV), hE⟩
      linarith [hex x hxV, hx_mem.2]
  -- Probe `(1 ± δ) • p_N` across `∂Q` inside `W_sync`
  have hΨpN_Ws : S.Ψ₃ p_N ∈ W_sync := hH_Ws ⟨p_N, hpN_S2, rfl⟩
  let ray3 : ℝ → Vec3 := fun s => S.Ψ₃ (s • p_N)
  have hray_contAt : ContinuousAt ray3 1 := by
    have hpN_in : (1 : ℝ) • p_N ∈ exteriorBall3 S.r_in := by
      change S.r_in < ‖(1 : ℝ) • p_N‖; rw [one_smul, show ‖p_N‖ = 1 from hpN_S2]; exact S.r_in_lt_one
    exact ContinuousAt.comp (g := S.Ψ₃) (f := fun s : ℝ => s • p_N)
      (S.Ψ₃_smooth.continuousOn.continuousAt ((isOpen_exteriorBall3_e3 S.r_in).mem_nhds hpN_in))
      (continuousAt_id.smul continuousAt_const)
  rcases Metric.mem_nhds_iff.mp
      (hray_contAt.preimage_mem_nhds (hWs_open.mem_nhds
        (by dsimp only [ray3]; rwa [one_smul] : ray3 1 ∈ W_sync)))
    with ⟨δ₀, hδ₀_pos, hδ₀_sub⟩
  let δ : ℝ := min (δ₀ / 2) ((1 - S.r_in) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by linarith [S.r_in_lt_one])
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  let p_plus : Vec4 := spacetimePoint4 0 (ray3 (1 + δ))
  let p_minus : Vec4 := spacetimePoint4 0 (ray3 (1 - δ))
  have hp_plus_Ws : p_plus ∈ U_s := by
    change spatialProj4 p_plus ∈ W_sync
    rw [spatialProj4_spacetimePoint4_e4]
    apply hδ₀_sub
    rw [Metric.mem_ball, Real.dist_eq, show (1 + δ) - 1 = δ by ring, abs_of_pos hδ_pos]
    exact hδ_lt
  have hp_minus_Ws : p_minus ∈ U_s := by
    change spatialProj4 p_minus ∈ W_sync
    rw [spatialProj4_spacetimePoint4_e4]
    apply hδ₀_sub
    rw [Metric.mem_ball, Real.dist_eq, show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    exact hδ_lt
  have hp_plus_ball : (1 + δ) • p_N ∈ exteriorBall3 S.r_in := by
    change S.r_in < ‖(1 + δ) • p_N‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), show ‖p_N‖ = 1 from hpN_S2, mul_one]
    linarith [S.r_in_lt_one]
  have h1m_pos : 0 < 1 - δ := by
    have : δ ≤ (1 - S.r_in) / 2 := min_le_right _ _
    linarith [S.r_in_pos, S.r_in_lt_one]
  have hp_minus_ball : (1 - δ) • p_N ∈ exteriorBall3 S.r_in := by
    change S.r_in < ‖(1 - δ) • p_N‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1m_pos, show ‖p_N‖ = 1 from hpN_S2, mul_one]
    have : δ ≤ (1 - S.r_in) / 2 := min_le_right _ _
    linarith [S.r_in_lt_one]
  have hp_plus_E : p_plus ∈ S.exteriorDomain := by
    change spatialProj4 p_plus ∈ S.Q
    rw [spatialProj4_spacetimePoint4_e4, S.mem_Q_iff]
    refine ⟨C.W_col_sub (hWs_sub_C hp_plus_Ws), ?_⟩
    dsimp only [ray3]
    rw [S.Ψ₃_left_inv _ hp_plus_ball, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        show ‖p_N‖ = 1 from hpN_S2, mul_one]
    linarith
  have hp_minus_notE : p_minus ∉ S.exteriorDomain := by
    intro hE
    change spatialProj4 p_minus ∈ S.Q at hE
    rw [spatialProj4_spacetimePoint4_e4] at hE
    have hgt := ((S.mem_Q_iff (ray3 (1 - δ))).mp hE).2
    dsimp only [ray3] at hgt
    rw [S.Ψ₃_left_inv _ hp_minus_ball, norm_smul, Real.norm_eq_abs, abs_of_pos h1m_pos,
        show ‖p_N‖ = 1 from hpN_S2, mul_one] at hgt
    linarith
  have hp_plus_nz : r_fn p_plus ≠ 0 := by
    intro h0
    have hH := (hrf_zero_iff_H p_plus hp_plus_Ws).mp h0
    change spatialProj4 p_plus ∈ S.horizonSection3 at hH
    rw [spatialProj4_spacetimePoint4_e4] at hH
    have h1 := ((S.mem_horizonSection3_iff (ray3 (1 + δ))).mp hH).2
    change spatialProj4 p_plus ∈ S.Q at hp_plus_E
    rw [spatialProj4_spacetimePoint4_e4] at hp_plus_E
    have hgt := ((S.mem_Q_iff (ray3 (1 + δ))).mp hp_plus_E).2
    linarith
  have hp_minus_nz : r_fn p_minus ≠ 0 := by
    intro h0
    have hH := (hrf_zero_iff_H p_minus hp_minus_Ws).mp h0
    change spatialProj4 p_minus ∈ S.horizonSection3 at hH
    rw [spatialProj4_spacetimePoint4_e4] at hH
    have h1 := ((S.mem_horizonSection3_iff (ray3 (1 - δ))).mp hH).2
    dsimp only [ray3] at h1
    rw [S.Ψ₃_left_inv _ hp_minus_ball, norm_smul, Real.norm_eq_abs, abs_of_pos h1m_pos,
        show ‖p_N‖ = 1 from hpN_S2, mul_one] at h1
    linarith
  let ε_ext : ℝ := if 0 < r_fn p_plus then 1 else -1
  have hε_cases : ε_ext = 1 ∨ ε_ext = -1 := by
    dsimp only [ε_ext]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hε_ne : ε_ext ≠ 0 := by rcases hε_cases with h | h <;> linarith
  have hd_pos := hsign_dich hU_pos_conn (fun _ hx => hx.1) (fun _ hx => hx.2.ne')
  have hd_neg := hsign_dich hU_neg_conn (fun _ hx => hx.1) (fun _ hx => hx.2.ne)
  have hext_iff : ∀ x ∈ U_s, x ∈ S.exteriorDomain ↔ 0 < ε_ext * r_fn x := by
    by_cases hp_pos : 0 < r_fn p_plus
    · have hε1 : ε_ext = 1 := by dsimp only [ε_ext]; simp only [hp_pos, ↓reduceIte]
      have hpos_E : ∀ z ∈ U_pos, z ∈ S.exteriorDomain :=
        hd_pos.resolve_right fun h => h p_plus ⟨hp_plus_Ws, hp_pos⟩ hp_plus_E
      have hpm_neg : r_fn p_minus < 0 := by
        rcases lt_trichotomy (r_fn p_minus) 0 with hlt | h0 | hgt
        · exact hlt
        · exact False.elim (hp_minus_nz h0)
        · exact False.elim (hp_minus_notE (hpos_E p_minus ⟨hp_minus_Ws, hgt⟩))
      have hneg_notE : ∀ z ∈ U_neg, z ∉ S.exteriorDomain :=
        hd_neg.resolve_left fun h => hp_minus_notE (h p_minus ⟨hp_minus_Ws, hpm_neg⟩)
      intro x hx; rw [hε1, one_mul]
      rcases lt_trichotomy (r_fn x) 0 with hlt | h0 | hgt
      · exact ⟨fun hE => False.elim (hneg_notE x ⟨hx, hlt⟩ hE), fun h => by linarith⟩
      · refine ⟨fun hE => ?_, fun h => by linarith⟩
        have hH := (hrf_zero_iff_H x hx).mp h0
        have h1 := ((S.mem_horizonSection3_iff (spatialProj4 x)).mp hH).2
        have hgt := ((S.mem_Q_iff (spatialProj4 x)).mp hE).2
        linarith
      · exact ⟨fun _ => hgt, fun _ => hpos_E x ⟨hx, hgt⟩⟩
    · have hεm1 : ε_ext = -1 := by dsimp only [ε_ext]; simp only [hp_pos, ↓reduceIte]
      have hp_neg : r_fn p_plus < 0 := lt_of_le_of_ne (not_lt.mp hp_pos) hp_plus_nz
      have hneg_E : ∀ z ∈ U_neg, z ∈ S.exteriorDomain :=
        hd_neg.resolve_right fun h => h p_plus ⟨hp_plus_Ws, hp_neg⟩ hp_plus_E
      have hpm_pos : 0 < r_fn p_minus := by
        rcases lt_trichotomy (r_fn p_minus) 0 with hlt | h0 | hgt
        · exact False.elim (hp_minus_notE (hneg_E p_minus ⟨hp_minus_Ws, hlt⟩))
        · exact False.elim (hp_minus_nz h0)
        · exact hgt
      have hpos_notE : ∀ z ∈ U_pos, z ∉ S.exteriorDomain :=
        hd_pos.resolve_left fun h => hp_minus_notE (h p_minus ⟨hp_minus_Ws, hpm_pos⟩)
      intro x hx; rw [hεm1]
      rcases lt_trichotomy (r_fn x) 0 with hlt | h0 | hgt
      · exact ⟨fun _ => by linarith, fun _ => hneg_E x ⟨hx, hlt⟩⟩
      · refine ⟨fun hE => ?_, fun h => by linarith⟩
        have hH := (hrf_zero_iff_H x hx).mp h0
        have h1 := ((S.mem_horizonSection3_iff (spatialProj4 x)).mp hH).2
        have hgt := ((S.mem_Q_iff (spatialProj4 x)).mp hE).2
        linarith
      · exact ⟨fun hE => False.elim (hpos_notE x ⟨hx, hgt⟩ hE), fun h => by linarith⟩
  refine ⟨r_sync, ε_ext, W_sync, hrs_pos, hrs_le_half, hε_cases, hWs_open, hWs_conn,
    hWs_sub_C, hH_Ws, hUs_cyl.symm, hx_pole_H, hZC_pole, hωZ_eq, hrf_ΦZC, ?_, hext_iff⟩
  intro x hx
  rw [← hrf_zero_iff_H x hx]
  exact ⟨fun h0 => by rw [h0, mul_zero], fun h0 => (mul_eq_zero.mp h0).resolve_left hε_ne⟩

/-! ### 1b. Exact Boosted GNC Cubic Covariant Hessian Factorization and Global Radial `T`-Null Convexity -/

/-- Exact coordinate partial derivative `pderiv4 μ (fun w => w ν) z` on `LegVec4 = Fin 4 → ℝ`. -/
lemma leg_pderiv4_coord (μ ν : Fin 4) (z : LegVec4) :
    TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun w : LegVec4 => w ν) z =
      if μ = ν then 1 else 0 := by
  unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
  have hfd : HasFDerivAt (fun w : LegVec4 => w ν)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν).hasFDerivAt
  rw [hfd.fderiv]
  change (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 μ) ν = _
  unfold TruthMines.DegenerateErgoregionKillingExtension.basisVec4
  simp only [eq_comm]

/-- Closed-form `O(r³)` coefficient of `covHessian4 g_L (ε_ext * z₁) z ![c, 0, r U₂, r U₃]` for a
stationary `boostedGncMat4` metric `g_L`. Each of the four `ρ ∈ {0, 1, 2, 3}` contractions carries
an explicit algebraic factor of `r³` with zero remainder division. -/
def boostedGncHessCubicCoeff
    (r G G₂ G₃ F F_r F₂ F₃ h₁ h₁_r h₁_2 h₁_3 h₂ h₂_r h₂_2 h₂_3
     g₁₁ g₁₁_r g₁₁_2 g₁₁_3 g₁₂ g₁₂_r g₁₂_2 g₁₂_3 g₂₂ g₂₂_r g₂₂_2 g₂₂_3
     c U₂ U₃ : ℝ) : ℝ :=
  let Δ := g₁₁ * g₂₂ - g₁₂ ^ 2
  let hNormSq := (g₂₂ * h₁ ^ 2 - 2 * g₁₂ * h₁ * h₂ + g₁₁ * h₂ ^ 2) / Δ
  let T₀ := -(1 / G) *
    (F₂ * U₂ * c + F₃ * U₃ * c + U₂ ^ 2 * h₁_2 + U₂ * U₃ * (h₁_3 + h₂_2) + U₃ ^ 2 * h₂_3)
  let T₁ := ((hNormSq - F) / G ^ 2) *
    (F * c ^ 2 - G₂ * U₂ * c - G₃ * U₃ * c + U₂ * c * h₁ + U₃ * c * h₂ +
      (r / 2) * (F_r * c ^ 2 + 2 * U₂ * c * h₁_r + 2 * U₃ * c * h₂_r +
        U₂ ^ 2 * g₁₁_r + 2 * U₂ * U₃ * g₁₂_r + U₃ ^ 2 * g₂₂_r))
  let T₂ := ((g₁₂ * h₂ - g₂₂ * h₁) / (2 * G * Δ)) *
    (F₂ * c ^ 2 - U₂ ^ 2 * g₁₁_2 - 2 * U₂ * U₃ * g₁₁_3 - 2 * U₃ ^ 2 * g₁₂_3 +
      U₃ ^ 2 * g₂₂_2 - 2 * U₃ * c * (h₁_3 - h₂_2))
  let T₃ := -((g₁₁ * h₂ - g₁₂ * h₁) / (2 * G * Δ)) *
    (F₃ * c ^ 2 + U₂ ^ 2 * g₁₁_3 - 2 * U₂ ^ 2 * g₁₂_2 - 2 * U₂ * U₃ * g₂₂_2 +
      2 * U₂ * c * (h₁_3 - h₂_2) - U₃ ^ 2 * g₂₂_3)
  T₀ + T₁ + T₂ + T₃

/-- Exact algebraic cubic factorization of `covHessian4 g_L (fun w => ε_ext * w 1) z u u` for
`g_L w = boostedGncMat4 (w 1) (G w) (F w) (h₁ w) (h₂ w) (g₁₁ w) (g₁₂ w) (g₂₂ w)` and
`u = ![c, 0, z 1 * U₂, z 1 * U₃]`. -/
lemma leg_covHessian4_boostedGnc_cubic
    {D : Set LegVec4} (hD_open : IsOpen D)
    {G F h₁ h₂ g₁₁ g₁₂ g₂₂ : LegVec4 → ℝ}
    (_hG_cd : ContDiffOn ℝ 1 G D) (hF_cd : ContDiffOn ℝ 1 F D)
    (hh₁_cd : ContDiffOn ℝ 1 h₁ D) (hh₂_cd : ContDiffOn ℝ 1 h₂ D)
    (_hg₁₁_cd : ContDiffOn ℝ 1 g₁₁ D) (_hg₁₂_cd : ContDiffOn ℝ 1 g₁₂ D)
    (_hg₂₂_cd : ContDiffOn ℝ 1 g₂₂ D)
    (h0_G : ∀ w ∈ D, TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 G w = 0)
    (h1_G : ∀ w ∈ D, TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 G w = 0)
    (h0_F : ∀ w ∈ D, TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 F w = 0)
    (h0_h₁ : ∀ w ∈ D, TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 h₁ w = 0)
    (h0_h₂ : ∀ w ∈ D, TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 h₂ w = 0)
    (h0_g₁₁ : ∀ w ∈ D, TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 g₁₁ w = 0)
    (h0_g₁₂ : ∀ w ∈ D, TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 g₁₂ w = 0)
    (h0_g₂₂ : ∀ w ∈ D, TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 g₂₂ w = 0)
    {g_L : TruthMines.DegenerateErgoregionKillingExtension.Sym2Field4}
    (hg_eq : ∀ w ∈ D,
      g_L w = boostedGncMat4 (w 1) (G w) (F w) (h₁ w) (h₂ w) (g₁₁ w) (g₁₂ w) (g₂₂ w))
    {z : LegVec4} (hz : z ∈ D)
    (hG_ne : G z ≠ 0) (hΔ_ne : g₁₁ z * g₂₂ z - (g₁₂ z) ^ 2 ≠ 0)
    (ε_ext c U₂ U₃ : ℝ) :
    TruthMines.DegenerateErgoregionKillingExtension.covHessian4
        g_L (fun w => ε_ext * w 1) z ![c, 0, z 1 * U₂, z 1 * U₃] ![c, 0, z 1 * U₂, z 1 * U₃] =
      (ε_ext * (z 1) ^ 3) *
        boostedGncHessCubicCoeff
          (z 1) (G z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 G z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 G z)
          (F z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 F z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 F z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 F z)
          (h₁ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 h₁ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₁ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₁ z)
          (h₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 h₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₂ z)
          (g₁₁ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₁₁ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₁ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₁ z)
          (g₁₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₁₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₂ z)
          (g₂₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₂₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₂₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₂₂ z)
          c U₂ U₃ := by
  have hnhds : D ∈ 𝓝 z := hD_open.mem_nhds hz
  have hdiff : ∀ {φ : LegVec4 → ℝ}, ContDiffOn ℝ 1 φ D → DifferentiableAt ℝ φ z :=
    fun hcd => (hcd.contDiffAt hnhds).differentiableAt one_ne_zero
  have hr_diff : DifferentiableAt ℝ (fun w : LegVec4 => w 1) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).differentiableAt
  have hr2_diff : DifferentiableAt ℝ (fun w : LegVec4 => (w 1) ^ 2) z := by
    have h : (fun w : LegVec4 => (w 1) ^ 2) = (fun w : LegVec4 => w 1) ^ 2 := rfl
    rw [h]; exact hr_diff.pow 2
  have hpd_mul : ∀ (α : Fin 4) {φ ψ : LegVec4 → ℝ},
      DifferentiableAt ℝ φ z → DifferentiableAt ℝ ψ z →
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α (fun w => φ w * ψ w) z =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α φ z * ψ z +
          φ z * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α ψ z := by
    intro α φ ψ hφ hψ
    change (fderiv ℝ (φ * ψ) z)
        (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 α) = _
    rw [(hφ.hasFDerivAt.mul hψ.hasFDerivAt).fderiv, _root_.add_apply,
        _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp only [TruthMines.DegenerateErgoregionKillingExtension.pderiv4]
    ring
  have hpd_const : ∀ (α : Fin 4) (k : ℝ),
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α (fun _ : LegVec4 => k) z = 0 := by
    intro α k
    unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
    rw [fderiv_const_apply, _root_.zero_apply]
  have hpd_r2 : ∀ α : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α (fun w : LegVec4 => (w 1) ^ 2) z =
        if α = 1 then 2 * z 1 else 0 := by
    intro α
    have hfn : (fun w : LegVec4 => (w 1) ^ 2) = fun w => w 1 * w 1 := by ext w; ring
    rw [hfn, hpd_mul α hr_diff hr_diff, leg_pderiv4_coord α 1 z]
    split_ifs <;> ring
  have hpd_f : ∀ σ : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 σ (fun w : LegVec4 => ε_ext * w 1) z =
        if σ = 1 then ε_ext else 0 := by
    intro σ
    rw [hpd_mul σ (differentiableAt_const ε_ext) hr_diff, hpd_const σ ε_ext,
        leg_pderiv4_coord σ 1 z]
    split_ifs <;> ring
  have hpd2_f : ∀ μ ν : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ν (fun w : LegVec4 => ε_ext * w 1)) z = 0 := by
    intro μ ν
    have hfn : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ν (fun w : LegVec4 => ε_ext * w 1) =
        fun _ : LegVec4 => if ν = 1 then ε_ext else 0 := by
      ext w
      have hw_r : DifferentiableAt ℝ (fun y : LegVec4 => y 1) w :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).differentiableAt
      change (fderiv ℝ (fun y : LegVec4 => ε_ext * y 1) w)
          (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 ν) = _
      rw [fderiv_const_mul hw_r ε_ext, _root_.smul_apply, smul_eq_mul]
      change ε_ext * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ν
          (fun y : LegVec4 => y 1) w = _
      rw [leg_pderiv4_coord ν 1 w]
      split_ifs <;> ring
    rw [hfn, hpd_const μ _]
  have hinv : ∀ a b : Fin 4,
      (g_L z)⁻¹ a b =
        boostedGncInvMat4 (z 1) (G z) (F z) (h₁ z) (h₂ z) (g₁₁ z) (g₁₂ z) (g₂₂ z) a b := by
    intro a b
    rw [hg_eq z hz, boostedGncMat4_inv_eq hG_ne hΔ_ne]
  have hpd_g : ∀ α a b : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α (fun w => g_L w a b) z =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α
          (fun w => boostedGncMat4 (w 1) (G w) (F w) (h₁ w) (h₂ w) (g₁₁ w) (g₁₂ w) (g₂₂ w) a b) z := by
    intro α a b
    have hev : (fun w => g_L w a b) =ᶠ[𝓝 z]
        fun w => boostedGncMat4 (w 1) (G w) (F w) (h₁ w) (h₂ w) (g₁₁ w) (g₁₂ w) (g₂₂ w) a b := by
      filter_upwards [hnhds] with w hw
      rw [hg_eq w hw]
    unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
    rw [hev.fderiv_eq]
  have hpd_zero : ∀ α : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α (fun _ : LegVec4 => (0 : ℝ)) z = 0 :=
    fun α => hpd_const α 0
  have hpd_r2F : ∀ α : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α (fun w : LegVec4 => (w 1) ^ 2 * F w) z =
        (if α = 1 then 2 * z 1 else 0) * F z +
          (z 1) ^ 2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α F z := by
    intro α
    rw [hpd_mul α hr2_diff (hdiff hF_cd), hpd_r2 α]
  have hpd_rh₁ : ∀ α : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α (fun w : LegVec4 => w 1 * h₁ w) z =
        (if α = 1 then 1 else 0) * h₁ z +
          z 1 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α h₁ z := by
    intro α
    rw [hpd_mul α hr_diff (hdiff hh₁_cd), leg_pderiv4_coord α 1 z]
  have hpd_rh₂ : ∀ α : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α (fun w : LegVec4 => w 1 * h₂ w) z =
        (if α = 1 then 1 else 0) * h₂ z +
          z 1 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α h₂ z := by
    intro α
    rw [hpd_mul α hr_diff (hdiff hh₂_cd), leg_pderiv4_coord α 1 z]
  have heta : (fun w => g₁₁ w) = g₁₁ ∧ (fun w => g₁₂ w) = g₁₂ ∧ (fun w => g₂₂ w) = g₂₂ ∧
      (fun w => G w) = G := ⟨rfl, rfl, rfl, rfl⟩
  let u_vec : LegVec4 := ![c, 0, z 1 * U₂, z 1 * U₃]
  let S_inner : Fin 4 → ℝ := fun ρ =>
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun w => g_L w ν ρ) z +
       TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ν (fun w => g_L w μ ρ) z -
       TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ρ (fun w => g_L w μ ν) z) *
        u_vec μ * u_vec ν
  have hcov_split :
      TruthMines.DegenerateErgoregionKillingExtension.covHessian4
        g_L (fun w => ε_ext * w 1) z u_vec u_vec =
        -(ε_ext / 2) * ∑ ρ : Fin 4, (g_L z)⁻¹ 1 ρ * S_inner ρ := by
    dsimp only [TruthMines.DegenerateErgoregionKillingExtension.covHessian4,
      TruthMines.DegenerateErgoregionKillingExtension.christoffel4, S_inner]
    simp_rw [hpd2_f, hpd_f]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have hS0 : S_inner 0 = 2 * (z 1) ^ 3 *
      (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 F z * U₂ * c +
       TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 F z * U₃ * c +
       U₂ ^ 2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₁ z +
       U₂ * U₃ * (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₁ z +
                  TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z) +
       U₃ ^ 2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₂ z) := by
    dsimp only [S_inner, u_vec]
    simp_rw [hpd_g]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val', Matrix.of_apply,
      boostedGncMat4, hpd_r2F, hpd_rh₁, hpd_rh₂, hpd_zero,
      heta.1, heta.2.1, heta.2.2.1, heta.2.2.2,
      h0_G z hz, h1_G z hz, h0_F z hz, h0_h₁ z hz, h0_h₂ z hz,
      h0_g₁₁ z hz, h0_g₁₂ z hz, h0_g₂₂ z hz]
    ring
  have hS1 : S_inner 1 = -(z 1) *
      (2 * F z * c ^ 2 -
       2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 G z * U₂ * c -
       2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 G z * U₃ * c +
       2 * U₂ * c * h₁ z + 2 * U₃ * c * h₂ z +
       z 1 * (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 F z * c ^ 2 +
              2 * U₂ * c * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 h₁ z +
              2 * U₃ * c * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 h₂ z +
              U₂ ^ 2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₁₁ z +
              2 * U₂ * U₃ * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₁₂ z +
              U₃ ^ 2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₂₂ z)) := by
    dsimp only [S_inner, u_vec]
    simp_rw [hpd_g]
    simp only [Fin.sum_univ_four, Fin.isValue, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val', Matrix.of_apply,
      boostedGncMat4, hpd_r2F, hpd_rh₁, hpd_rh₂, hpd_zero,
      heta.1, heta.2.1, heta.2.2.1, heta.2.2.2,
      h0_G z hz, h1_G z hz]
    ring
  have hS2 : S_inner 2 = -(z 1) ^ 2 *
      (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 F z * c ^ 2 -
       U₂ ^ 2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₁ z -
       2 * U₂ * U₃ * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₁ z -
       2 * U₃ ^ 2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₂ z +
       U₃ ^ 2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₂₂ z -
       2 * U₃ * c * (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₁ z -
                     TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z)) := by
    dsimp only [S_inner, u_vec]
    simp_rw [hpd_g]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val', Matrix.of_apply,
      boostedGncMat4, hpd_r2F, hpd_rh₁, hpd_rh₂, hpd_zero,
      heta.1, heta.2.1, heta.2.2.1, heta.2.2.2,
      h0_h₁ z hz, h0_g₁₁ z hz, h0_g₁₂ z hz]
    ring
  have hS3 : S_inner 3 = -(z 1) ^ 2 *
      (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 F z * c ^ 2 +
       U₂ ^ 2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₁ z -
       2 * U₂ ^ 2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₂ z -
       2 * U₂ * U₃ * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₂₂ z +
       2 * U₂ * c * (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₁ z -
                     TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z) -
       U₃ ^ 2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₂₂ z) := by
    dsimp only [S_inner, u_vec]
    simp_rw [hpd_g]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val', Matrix.of_apply,
      boostedGncMat4, hpd_r2F, hpd_rh₁, hpd_rh₂, hpd_zero,
      heta.1, heta.2.1, heta.2.2.1, heta.2.2.2,
      h0_h₂ z hz, h0_g₁₂ z hz, h0_g₂₂ z hz]
    ring
  change TruthMines.DegenerateErgoregionKillingExtension.covHessian4
      g_L (fun w => ε_ext * w 1) z u_vec u_vec = _
  rw [hcov_split, Fin.sum_univ_four, hS0, hS1, hS2, hS3,
      hinv 1 0, hinv 1 1, hinv 1 2, hinv 1 3]
  dsimp only [boostedGncInvMat4, boostedGncHessCubicCoeff]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.cons_val', Matrix.of_apply, div_eq_mul_inv, mul_inv]
  have htwo_inv : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  simp only [htwo_inv]
  ring

/-- Smooth Hadamard quotients `F_K` (`g(K, K) = r² F_K(r, q)`) and `h_V` (`g(K, d(Ψ₀ r)_q (V q)) = r h_V(r, q)`)
along the boosted Gaussian null collar `Ψ₀ : (-r₁, r₁) × O_S2 → boostedSubcollar4 U r_fn r₁`. -/
lemma gnc_horizon_gen_hadamard_quotients
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {U : Set Vec4} {Z_gnc : VecField4} {r_fn : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} {Ω_gnc r₀ r₁ : ℝ}
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ stationaryCylinder4 S.Ω₃)
    (hr₀ : 0 < r₀) (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ r₀)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_gnc U)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hK_null : ∀ x ∈ S.horizonCylinder,
      quadForm4 (S.g x) (stationaryVec4 x - Ω_gnc • Z_gnc x) = 0)
    (hK_norm : ∀ x ∈ S.horizonCylinder, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, S.g x μ ν * (stationaryVec4 x - Ω_gnc • Z_gnc x) μ) = α * pderiv4 ν r_fn x)
    (hDegH₁ : IsDegenerateKillingHorizon4 S.g (fun x => stationaryVec4 x - Ω_gnc • Z_gnc x)
      (boostedSubcollar4 U r_fn r₁) S.horizonCylinder)
    (hOpen_O : IsOpen O_S2)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ S.horizonCylinder)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r) :
    let K : VecField4 := collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc
    ∃ F_K : ℝ × Vec3 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) F_K (Ioo (-(r₁ / 9)) (r₁ / 9) ×ˢ O_S2) ∧
      (∀ r ∈ Ioo (-(r₁ / 9)) (r₁ / 9), ∀ q ∈ O_S2,
        quadForm4 (S.g (Ψ₀ r q)) (K (Ψ₀ r q)) = r ^ 2 * F_K (r, q)) ∧
      (∀ {O_χ : Set Vec3} {V : Vec3 → Vec3},
        IsOpen O_χ → O_χ ⊆ O_S2 → ContDiffOn ℝ (⊤ : ℕ∞) V O_χ →
        ∃ h_V : ℝ × Vec3 → ℝ,
          ContDiffOn ℝ (⊤ : ℕ∞) h_V (Ioo (-(r₁ / 3)) (r₁ / 3) ×ˢ O_χ) ∧
          (∀ r ∈ Ioo (-(r₁ / 3)) (r₁ / 3), ∀ q ∈ O_χ,
            bilinForm4 (S.g (Ψ₀ r q)) (K (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q (V q)) =
              r * h_V (r, q)) ∧
          (∀ q ∈ O_χ,
            HasDerivAt
              (fun r => bilinForm4 (S.g (Ψ₀ r q)) (K (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q (V q)))
              (h_V (0, q)) 0)) := by
  intro K
  have hSub1 : Ioo (-r₁) r₁ ×ˢ O_S2 ⊆ Ioo (-r₀) r₀ ×ˢ O_S2 :=
    Set.prod_mono (fun r hr => ⟨lt_of_le_of_lt (neg_le_neg hr₁_le) hr.1,
      lt_of_lt_of_le hr.2 hr₁_le⟩) Subset.rfl
  have hΨ_sub1 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₁) r₁ ×ˢ O_S2) :=
    hΨ₀_sm.mono hSub1
  have hΨ_maps_U : MapsTo (Function.uncurry Ψ₀) (Ioo (-r₁) r₁ ×ˢ O_S2) U :=
    fun p hp => hΨ₀_U p.1 (hSub1 hp).1 p.2 hp.2
  have hK_sm_U : ContDiffOn ℝ (⊤ : ℕ∞) K U :=
    (contDiffOn_const (c := basisVec4 0)).sub ((contDiffOn_const (c := Ω_gnc)).smul hZ_sm)
  let F_raw : ℝ × Vec3 → ℝ := fun p => quadForm4 (S.g (Ψ₀ p.1 p.2)) (K (Ψ₀ p.1 p.2))
  have hF_raw_sm : ContDiffOn ℝ (⊤ : ℕ∞) F_raw (Ioo (-r₁) r₁ ×ˢ O_S2) := by
    unfold F_raw quadForm4 bilinForm4
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    have hg_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => S.g (Ψ₀ p.1 p.2) μ ν)
        (Ioo (-r₁) r₁ ×ˢ O_S2) :=
      ((S.horizon_data.vacuum.smooth μ ν).mono hU_Ω).comp hΨ_sub1 hΨ_maps_U
    have hKμ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => K (Ψ₀ p.1 p.2) μ)
        (Ioo (-r₁) r₁ ×ˢ O_S2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hK_sm_U).comp hΨ_sub1 hΨ_maps_U
    have hKν : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => K (Ψ₀ p.1 p.2) ν)
        (Ioo (-r₁) r₁ ×ˢ O_S2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn hK_sm_U).comp hΨ_sub1 hΨ_maps_U
    exact (hg_c.mul hKμ).mul hKν
  have hF_raw_0 : ∀ q ∈ O_S2, F_raw (0, q) = 0 :=
    fun q hq => hK_null (Ψ₀ 0 q) (hΨ₀_H q hq)
  have hQ1 := hadamardQuotR_properties hr₁_pos hOpen_O hF_raw_sm
  have hOpenP1 : IsOpen (Ioo (-r₁) r₁ ×ˢ O_S2) := isOpen_Ioo.prod hOpen_O
  have h0_r1 : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁_pos⟩
  have hQ1_0 : ∀ q ∈ O_S2, hadamardQuotR F_raw (0, q) = 0 := by
    intro q hq
    rw [hQ1.2.2.1 0 h0_r1 q hq]
    have h0_r0 : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
    have hx₀_H : Ψ₀ 0 q ∈ S.horizonCylinder := hΨ₀_H q hq
    have hx₀_U1 : Ψ₀ 0 q ∈ boostedSubcollar4 U r_fn r₁ := by
      refine ⟨hΨ₀_U 0 h0_r0 q hq, ?_⟩
      rw [hΨ₀_rf 0 h0_r0 q hq, abs_zero]; exact hr₁_pos
    have hkn_sm : ContDiffOn ℝ (⊤ : ℕ∞) (killingNorm4 K S.g) U := by
      unfold killingNorm4 quadForm4 bilinForm4
      refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        (((S.horizon_data.vacuum.smooth μ ν).mono hU_Ω).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hK_sm_U)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn hK_sm_U)
    have hkn_d : DifferentiableAt ℝ (killingNorm4 K S.g) (Ψ₀ 0 q) :=
      ((hkn_sm.contDiffAt (hOpenU.mem_nhds hx₀_U1.1)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hΨ_d : DifferentiableAt ℝ (Function.uncurry Ψ₀) (0, q) :=
      ((hΨ_sub1.contDiffAt (hOpenP1.mem_nhds ⟨h0_r1, hq⟩)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hfn : F_raw = (killingNorm4 K S.g) ∘ (Function.uncurry Ψ₀) := rfl
    rw [hfn, fderiv_comp (0, q) hkn_d hΨ_d, ContinuousLinearMap.comp_apply]
    dsimp only [Function.uncurry]
    rw [fderiv_apply_eq_sum_pderiv4_qh hkn_d]
    have hzero_sg : ∀ ν : Fin 4, pderiv4 ν (killingNorm4 K S.g) (Ψ₀ 0 q) = 0 :=
      hDegH₁.zero_surface_gravity (Ψ₀ 0 q) hx₀_H
    simp_rw [hzero_sg, mul_zero, Finset.sum_const_zero]
  have hr3_pos : 0 < r₁ / 3 := by linarith
  have hQ2 := hadamardQuotR_properties hr3_pos hOpen_O hQ1.1
  let F_K : ℝ × Vec3 → ℝ := hadamardQuotR (hadamardQuotR F_raw)
  have hdiv9 : (r₁ / 3) / 3 = r₁ / 9 := by ring
  have hFK_sm : ContDiffOn ℝ (⊤ : ℕ∞) F_K (Ioo (-(r₁ / 9)) (r₁ / 9) ×ˢ O_S2) := by
    simpa only [F_K, hdiv9] using hQ2.1
  have hFK_eq : ∀ r ∈ Ioo (-(r₁ / 9)) (r₁ / 9), ∀ q ∈ O_S2,
      F_raw (r, q) = r ^ 2 * F_K (r, q) := by
    intro r hr q hq
    by_cases hr0 : r = 0
    · subst hr0; rw [hF_raw_0 q hq, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
    · have hr_r3 : r ∈ Ioo (-(r₁ / 3)) (r₁ / 3) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hr_r1 : r ∈ Ioo (-r₁) r₁ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have h2 := hQ2.2.1 r hr_r3 q hq (hQ1_0 q hq) hr0
      have h1 := hQ1.2.1 r hr_r1 q hq (hF_raw_0 q hq) hr0
      dsimp only [F_K]
      rw [h2, h1]
      field_simp [hr0]
  refine ⟨F_K, hFK_sm, hFK_eq, ?_⟩
  intro O_χ V hOχ_open hOχ_sub hV_sm
  let H_raw : ℝ × Vec3 → ℝ := fun p =>
    bilinForm4 (S.g (Ψ₀ p.1 p.2)) (K (Ψ₀ p.1 p.2)) (fderiv ℝ (Ψ₀ p.1) p.2 (V p.2))
  have hOpenPχ : IsOpen (Ioo (-r₁) r₁ ×ˢ O_χ) := isOpen_Ioo.prod hOχ_open
  have hSubχ : Ioo (-r₁) r₁ ×ˢ O_χ ⊆ Ioo (-r₁) r₁ ×ˢ O_S2 := Set.prod_mono Subset.rfl hOχ_sub
  have hH_raw_sm : ContDiffOn ℝ (⊤ : ℕ∞) H_raw (Ioo (-r₁) r₁ ×ˢ O_χ) := by
    have hfdΨ_eq : ∀ p ∈ Ioo (-r₁) r₁ ×ˢ O_χ,
        fderiv ℝ (Ψ₀ p.1) p.2 (V p.2) = fderiv ℝ (Function.uncurry Ψ₀) p (0, V p.2) := by
      intro p hp
      have hd : DifferentiableAt ℝ (Function.uncurry Ψ₀) p :=
        ((hΨ_sub1.contDiffAt (hOpenP1.mem_nhds (hSubχ hp))).of_le (by norm_num)).differentiableAt
          one_ne_zero
      have hinj : HasFDerivAt (fun q : Vec3 => (p.1, q))
          (ContinuousLinearMap.inr ℝ ℝ Vec3) p.2 :=
        hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2
      have hc := HasFDerivAt.comp (g := Function.uncurry Ψ₀) (f := fun q : Vec3 => (p.1, q))
        p.2 hd.hasFDerivAt hinj
      have hfn_p : ((Function.uncurry Ψ₀) ∘ fun q : Vec3 => (p.1, q)) = Ψ₀ p.1 := rfl
      rw [hfn_p] at hc
      rw [hc.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have hV_vec : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => fderiv ℝ (Function.uncurry Ψ₀) p (0, V p.2))
        (Ioo (-r₁) r₁ ×ˢ O_χ) :=
      ((hΨ_sub1.mono hSubχ).fderiv_of_isOpen hOpenPχ (by norm_num)).clm_apply
        (contDiffOn_const.prodMk (hV_sm.comp contDiff_snd.contDiffOn fun _ hp => hp.2))
    have hH_alt_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 =>
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            S.g (Ψ₀ p.1 p.2) μ ν * K (Ψ₀ p.1 p.2) μ *
              (fderiv ℝ (Function.uncurry Ψ₀) p (0, V p.2)) ν)
        (Ioo (-r₁) r₁ ×ˢ O_χ) := by
      refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
      have hg_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => S.g (Ψ₀ p.1 p.2) μ ν)
          (Ioo (-r₁) r₁ ×ˢ O_χ) :=
        (((S.horizon_data.vacuum.smooth μ ν).mono hU_Ω).comp hΨ_sub1 hΨ_maps_U).mono hSubχ
      have hKμ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => K (Ψ₀ p.1 p.2) μ)
          (Ioo (-r₁) r₁ ×ˢ O_χ) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hK_sm_U).comp hΨ_sub1 hΨ_maps_U).mono hSubχ
      have hWν : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ℝ × Vec3 => (fderiv ℝ (Function.uncurry Ψ₀) p (0, V p.2)) ν)
          (Ioo (-r₁) r₁ ×ˢ O_χ) :=
        (EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn hV_vec
      exact (hg_c.mul hKμ).mul hWν
    exact hH_alt_sm.congr fun p hp => by
      dsimp only [H_raw, bilinForm4]
      simp_rw [hfdΨ_eq p hp]
  have hH_raw_0 : ∀ q ∈ O_χ, H_raw (0, q) = 0 := fun q hq =>
    horizon_gen_orth_psi0 hOpenU hOpen_O hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf
      hK_norm (hOχ_sub hq) (V q)
  have hQH := hadamardQuotR_properties hr₁_pos hOχ_open hH_raw_sm
  refine ⟨hadamardQuotR H_raw, hQH.1, ?_, ?_⟩
  · intro r hr q hq
    change H_raw (r, q) = r * hadamardQuotR H_raw (r, q)
    by_cases hr0 : r = 0
    · subst hr0; rw [hH_raw_0 q hq, zero_mul]
    · have hr_r1 : r ∈ Ioo (-r₁) r₁ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      rw [hQH.2.1 r hr_r1 q hq (hH_raw_0 q hq) hr0]
      field_simp [hr0]
  · intro q hq
    rw [hQH.2.2.1 0 h0_r1 q hq]
    have hd : DifferentiableAt ℝ H_raw (0, q) :=
      ((hH_raw_sm.contDiffAt (hOpenPχ.mem_nhds ⟨h0_r1, hq⟩)).of_le (by norm_num)).differentiableAt
        one_ne_zero
    have hγ : HasDerivAt (fun r : ℝ => (r, q)) (1, 0) (0 : ℝ) := by
      have h1 := ((hasDerivAt_id' (0 : ℝ)).hasFDerivAt.prodMk
        (hasDerivAt_const (0 : ℝ) q).hasFDerivAt).hasDerivAt
      simpa only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul] using h1
    exact hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ

/-- Smooth 1D Hadamard division by `r` on `Ioo (-r₁) r₁ ×ˢ U₂` (`U₂ ⊆ ℝ × ℝ` open) obtained by
lifting `(s₁, s₂) ∈ U₂` to `{q : Vec3 | (q 0, q 1) ∈ U₂}` and invoking `hadamardQuotR_properties`. -/
lemma hadamardQuotR_2d
    {r₁ : ℝ} (hr₁_pos : 0 < r₁) {U₂ : Set (ℝ × ℝ)} (hU₂_open : IsOpen U₂)
    {H : ℝ × (ℝ × ℝ) → ℝ}
    (hH_sm : ContDiffOn ℝ (⊤ : ℕ∞) H (Ioo (-r₁) r₁ ×ˢ U₂))
    (hH_zero : ∀ s ∈ U₂, H (0, s) = 0) :
    ∃ h_q : ℝ × (ℝ × ℝ) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) h_q (Ioo (-(r₁ / 3)) (r₁ / 3) ×ˢ U₂) ∧
      (∀ r ∈ Ioo (-(r₁ / 3)) (r₁ / 3), ∀ s ∈ U₂, H (r, s) = r * h_q (r, s)) ∧
      (∀ s ∈ U₂, HasDerivAt (fun r => H (r, s)) (h_q (0, s)) 0) := by
  let π₂ : Vec3 → ℝ × ℝ := fun q => (q 0, q 1)
  have hπ₂_sm : ContDiff ℝ (⊤ : ℕ∞) π₂ :=
    ((EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ).contDiff).prodMk
      ((EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ).contDiff)
  let O_lift : Set Vec3 := π₂ ⁻¹' U₂
  have hOl_open : IsOpen O_lift := hU₂_open.preimage hπ₂_sm.continuous
  let H_lift : ℝ × Vec3 → ℝ := fun p => H (p.1, π₂ p.2)
  have hHl_sm : ContDiffOn ℝ (⊤ : ℕ∞) H_lift (Ioo (-r₁) r₁ ×ˢ O_lift) :=
    hH_sm.comp (contDiff_fst.prodMk (hπ₂_sm.comp contDiff_snd)).contDiffOn
      fun p hp => ⟨hp.1, hp.2⟩
  have hHl_0 : ∀ q ∈ O_lift, H_lift (0, q) = 0 := fun q hq => hH_zero (π₂ q) hq
  have hQ := hadamardQuotR_properties hr₁_pos hOl_open hHl_sm
  let ι₂ : ℝ × ℝ → Vec3 := fun s => mkVec3 s.1 s.2 0
  have hι₂_sm : ContDiff ℝ (⊤ : ℕ∞) ι₂ := by
    have hfn : ι₂ = fun s : ℝ × ℝ =>
        s.1 • basisVec3 0 + s.2 • basisVec3 1 := by
      ext s i; fin_cases i
      · change mkVec3 s.1 s.2 0 0 = (s.1 • basisVec3 0 + s.2 • basisVec3 1) 0
        rw [mkVec3_zero]
        simp only [basisVec3, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply,
          PiLp.single_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          mul_one, mul_zero, add_zero]
      · change mkVec3 s.1 s.2 0 1 = (s.1 • basisVec3 0 + s.2 • basisVec3 1) 1
        rw [mkVec3_one]
        simp only [basisVec3, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply,
          PiLp.single_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          mul_one, mul_zero, zero_add]
      · change mkVec3 s.1 s.2 0 2 = (s.1 • basisVec3 0 + s.2 • basisVec3 1) 2
        rw [mkVec3_two]
        simp only [basisVec3, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply,
          PiLp.single_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          mul_zero, add_zero]
    rw [hfn]
    exact (contDiff_fst.smul (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ => basisVec3 0))).add
      (contDiff_snd.smul (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ => basisVec3 1)))
  have hπ_ι : ∀ s : ℝ × ℝ, π₂ (ι₂ s) = s := fun s => by
    dsimp only [π₂, ι₂]; rw [mkVec3_zero, mkVec3_one]
  have hι_maps : MapsTo ι₂ U₂ O_lift := fun s hs => by
    change π₂ (ι₂ s) ∈ U₂; rwa [hπ_ι]
  let h_q : ℝ × (ℝ × ℝ) → ℝ := fun rs => hadamardQuotR H_lift (rs.1, ι₂ rs.2)
  have hhq_sm : ContDiffOn ℝ (⊤ : ℕ∞) h_q (Ioo (-(r₁ / 3)) (r₁ / 3) ×ˢ U₂) :=
    hQ.1.comp (contDiff_fst.prodMk (hι₂_sm.comp contDiff_snd)).contDiffOn
      fun rs hrs => ⟨hrs.1, hι_maps hrs.2⟩
  refine ⟨h_q, hhq_sm, ?_, ?_⟩
  · intro r hr s hs
    by_cases hr0 : r = 0
    · subst hr0; rw [hH_zero s hs, zero_mul]
    · have hr1 : r ∈ Ioo (-r₁) r₁ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      dsimp only [h_q]
      have hdiv := hQ.2.1 r hr1 (ι₂ s) (hι_maps hs) (hHl_0 (ι₂ s) (hι_maps hs)) hr0
      rw [hdiv]; dsimp only [H_lift]; rw [hπ_ι]; field_simp [hr0]
  · intro s hs
    have h0_r1 : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁_pos⟩
    dsimp only [h_q]
    rw [hQ.2.2.1 0 h0_r1 (ι₂ s) (hι_maps hs)]
    have hOpenPl : IsOpen (Ioo (-r₁) r₁ ×ˢ O_lift) := isOpen_Ioo.prod hOl_open
    have hd : DifferentiableAt ℝ H_lift (0, ι₂ s) :=
      ((hHl_sm.contDiffAt (hOpenPl.mem_nhds ⟨h0_r1, hι_maps hs⟩)).of_le (by norm_num)).differentiableAt
        one_ne_zero
    have hγ : HasDerivAt (fun r : ℝ => (r, ι₂ s)) (1, 0) (0 : ℝ) := by
      have h1 := ((hasDerivAt_id' (0 : ℝ)).hasFDerivAt.prodMk
        (hasDerivAt_const (0 : ℝ) (ι₂ s)).hasFDerivAt).hasDerivAt
      simpa only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul] using h1
    have hc := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    have hfn : (fun r : ℝ => H_lift (r, ι₂ s)) = fun r => H (r, s) := by
      ext r; dsimp only [H_lift]; rw [hπ_ι]
    rwa [← hfn]

/-- Matrix inverse and `gradNormSq4` pullback identity when `Jᵀ * M * J = B` is nonsingular:
`det J ≠ 0`, `det M ≠ 0`, `M⁻¹ = J * B⁻¹ * Jᵀ`, and if `Jᵀ *ᵥ grad_f = e₁` then
`∑ μ ν, M⁻¹ μ ν (grad_f μ) (grad_f ν) = B⁻¹ 1 1`. -/
lemma matrix_gram_inv_and_e1_normSq4
    {J M B : Matrix (Fin 4) (Fin 4) ℝ} {df : Fin 4 → ℝ}
    (hgram : J.transpose * M * J = B)
    (hB_det : B.det ≠ 0)
    (hdf : ∀ a : Fin 4, (∑ μ : Fin 4, J μ a * df μ) = if a = 1 then 1 else 0) :
    J.det ≠ 0 ∧ M.det ≠ 0 ∧
    (∑ μ : Fin 4, ∑ ν : Fin 4, M⁻¹ μ ν * df μ * df ν) = B⁻¹ 1 1 := by
  have hdet_eq : J.det * M.det * J.det = B.det := by
    have h := congr_arg Matrix.det hgram
    rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  have hJ_det : J.det ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at hdet_eq; exact hB_det hdet_eq.symm
  have hM_det : M.det ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hdet_eq; exact hB_det hdet_eq.symm
  have hMinv : M⁻¹ = J * B⁻¹ * J.transpose := by
    have hJt_det : J.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hMJ_det : (M * J).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hM_det hJ_det
    have h1 : (J.transpose * (M * J))⁻¹ = (M * J)⁻¹ * (J.transpose)⁻¹ :=
      Matrix.mul_inv_rev J.transpose (M * J)
    have h2 : (M * J)⁻¹ = J⁻¹ * M⁻¹ := Matrix.mul_inv_rev M J
    have hB_inv : B⁻¹ = J⁻¹ * M⁻¹ * (J.transpose)⁻¹ := by
      rw [← hgram, Matrix.mul_assoc, h1, h2, Matrix.mul_assoc]
    rw [hB_inv]
    have hJJ : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ_det)
    have hJtJt : (J.transpose)⁻¹ * J.transpose = 1 :=
      Matrix.nonsing_inv_mul J.transpose (isUnit_iff_ne_zero.mpr hJt_det)
    calc M⁻¹ = 1 * M⁻¹ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (J * J⁻¹) * M⁻¹ * ((J.transpose)⁻¹ * J.transpose) := by rw [hJJ, hJtJt]
      _ = J * (J⁻¹ * M⁻¹ * (J.transpose)⁻¹) * J.transpose := by
            simp only [Matrix.mul_assoc]
  refine ⟨hJ_det, hM_det, ?_⟩
  rw [hMinv]
  have hquad :
      (∑ μ : Fin 4, ∑ ν : Fin 4, (J * B⁻¹ * J.transpose) μ ν * df μ * df ν) =
        ∑ a : Fin 4, ∑ b : Fin 4,
          B⁻¹ a b * (∑ μ : Fin 4, J μ a * df μ) * (∑ ν : Fin 4, J ν b * df ν) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  rw [hquad]
  simp_rw [hdf]
  simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

/-- Corotating 4D Gaussian null coordinate map `z ↦ ΦT (z 0) (Ψ₀ (z 1) (rotZ3 (-Ω z 0) (χ (z 2, z 3))))`
associated with a 2D horizon chart `χ : ℝ × ℝ → Vec3`. -/
def corotChartMap4 (Ψ₀ : ℝ → Vec3 → Vec4) (χ : ℝ × ℝ → Vec3) (Ω_gnc : ℝ) (z : LegVec4) : Vec4 :=
  stationaryFlow4 (z 0) (Ψ₀ (z 1) (rotZ3 (-Ω_gnc * z 0) (χ (z 2, z 3))))

/-- Vanishing of `Leg.pderiv4 μ φ z` when `φ` is constant along `t ↦ z + t • Leg.basisVec4 μ`. -/
lemma leg_pderiv4_eq_zero_of_const_along
    {φ : LegVec4 → ℝ} {z : LegVec4} {μ : Fin 4}
    (hc : ∀ t : ℝ,
      φ (z + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 μ) = φ z) :
    TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ φ z = 0 := by
  unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
  by_cases hd : DifferentiableAt ℝ φ z
  · have hγ : HasDerivAt
        (fun t : ℝ => z + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 μ)
        (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 μ) 0 := by
      have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const
        (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 μ)).const_add z
      simpa only [one_smul] using h1
    have h0 : z + (0 : ℝ) • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 μ = z := by
      rw [zero_smul, add_zero]
    have hAt : HasFDerivAt φ (fderiv ℝ φ z)
        (z + (0 : ℝ) • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 μ) := by
      rw [h0]; exact hd.hasFDerivAt
    have hcomp := hAt.comp_hasDerivAt (0 : ℝ) hγ
    have hfn : (φ ∘ fun t : ℝ =>
        z + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 μ) =
        fun _ : ℝ => φ z := funext hc
    rw [hfn] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) (φ z))
  · rw [fderiv_zero_of_not_differentiableAt hd, _root_.zero_apply]

/-- Chain rule for `TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4`. -/
lemma leg_jacobianMat4_comp
    {Ψ Φ : LegVec4 → LegVec4} {z : LegVec4}
    (hΨ : DifferentiableAt ℝ Ψ (Φ z)) (hΦ : DifferentiableAt ℝ Φ z) :
    TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (Ψ ∘ Φ) z =
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Ψ (Φ z) *
        TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ z := by
  ext m a
  have hΨm : DifferentiableAt ℝ (fun y : LegVec4 => Ψ y m) (Φ z) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) m).differentiableAt).comp (Φ z) hΨ
  change TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a (fun w => Ψ (Φ w) m) z = _
  rw [TruthMines.DegenerateErgoregionKillingExtension.pderiv4_comp_vec4 hΨm hΦ a, Matrix.mul_apply]
  rfl

/-- Pullback composition rule for `TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4`. -/
lemma leg_pullbackSym2_4_comp
    {Ψ Φ : LegVec4 → LegVec4} {g_L : TruthMines.DegenerateErgoregionKillingExtension.Sym2Field4}
    {z : LegVec4}
    (hΨ : DifferentiableAt ℝ Ψ (Φ z)) (hΦ : DifferentiableAt ℝ Φ z) :
    TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 (Ψ ∘ Φ) g_L z =
      TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ
        (TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Ψ g_L) z := by
  unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
  rw [Function.comp_apply, leg_jacobianMat4_comp hΨ hΦ, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Transport of `jacobianMat4` and `pullbackSym2_4` across `toLeg4`. -/
lemma leg_jacobianMat4_toLeg_conj (A : Vec4 → Vec4) (x : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4
      (toLeg4 ∘ A ∘ toLeg4.symm) (toLeg4 x) = jacobianMat4 A x := by
  ext m a
  change TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a
      (fun y : LegVec4 => (toLeg4 (A (toLeg4.symm y))) m) (toLeg4 x) =
    pderiv4 a (fun z : Vec4 => A z m) x
  have hfn : (fun y : LegVec4 => (toLeg4 (A (toLeg4.symm y))) m) =
      fun y : LegVec4 => A (toLeg4.symm y) m := by
    ext y; exact toLeg4_apply _ m
  rw [hfn]
  exact leg_pderiv4_comp a (fun z : Vec4 => A z m) x

lemma leg_pullbackSym2_4_toLeg_conj (A : Vec4 → Vec4) (g : Sym2Field4) (x : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
      (toLeg4 ∘ A ∘ toLeg4.symm) (toLegMetric4 g) (toLeg4 x) =
      pullbackSym2_4 A g x := by
  unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 pullbackSym2_4
  rw [leg_jacobianMat4_toLeg_conj]
  dsimp only [Function.comp_apply, toLegMetric4]
  rw [toLeg4.symm_apply_apply, toLeg4.symm_apply_apply]

/-- `stationaryFlow4 s` is an `S.g`-isometry on `stationaryCylinder4 S.Ω₃` with unit Jacobian. -/
lemma stationaryFlow4_jacobian_and_pullback
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4) (s : ℝ) :
    (∀ x : Vec4, jacobianMat4 (stationaryFlow4 s) x = 1) ∧
    (∀ x ∈ stationaryCylinder4 S.Ω₃, pullbackSym2_4 (stationaryFlow4 s) S.g x = S.g x) := by
  have hJ : ∀ x : Vec4, jacobianMat4 (stationaryFlow4 s) x = 1 := by
    intro x
    ext m a
    change pderiv4 a (fun z : Vec4 => (z + s • basisVec4 0) m) x = (1 : Matrix (Fin 4) (Fin 4) ℝ) m a
    have hcoord : (fun z : Vec4 => (z + s • basisVec4 0) m) =
        fun z : Vec4 => (EuclideanSpace.proj m : Vec4 →L[ℝ] ℝ) z + s * (basisVec4 0 m) := by
      ext z; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rfl
    rw [hcoord]
    unfold pderiv4
    have hd := (((EuclideanSpace.proj m : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := x)).add_const
      (s * (basisVec4 0 m))).fderiv
    rw [hd]
    change (basisVec4 a) m = _
    rw [basisVec4_coord_ite]
    simp only [Matrix.one_apply]
  refine ⟨hJ, fun x hx => ?_⟩
  unfold pullbackSym2_4
  rw [hJ x, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hq : spatialProj4 x ∈ S.Ω₃ := hx
  have hx_eq : x = spacetimePoint4 (x 0) (spatialProj4 x) :=
    (spacetimePoint4_spatialProj4_e4 x).symm
  conv_lhs => rw [hx_eq, stationaryFlow4_spacetimePoint4_e4, S.g_spacetimePoint4_eq hq (x 0 + s)]
  conv_rhs => rw [hx_eq, S.g_spacetimePoint4_eq hq (x 0)]

/-- Isometry invariance of `IsStrictlyTNullConvexAt4 S.g stationaryVec4 f` on an open subset
`U₁ ⊆ stationaryCylinder4 S.Ω₃` under an `S.g`-isometric diffeomorphism `A` commuting with
`stationaryFlow4` and preserving `f`. -/
lemma isStrictlyTNullConvexAt4_of_isometry_on
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {U₁ : Set Vec4} (hU₁_open : IsOpen U₁) (hU₁_Ω : U₁ ⊆ stationaryCylinder4 S.Ω₃)
    {A A_inv : Vec4 → Vec4}
    (hA_maps : MapsTo A U₁ U₁)
    (hA_sm : ContDiffOn ℝ 2 A U₁)
    (hAinv_sm : ContDiffOn ℝ 2 A_inv U₁)
    (hleft_inv : ∀ y ∈ U₁, A_inv (A y) = y)
    (hiso : ∀ y ∈ U₁, pullbackSym2_4 A S.g y = S.g y)
    (hcomm : ∀ s : ℝ, ∀ y ∈ U₁, A (stationaryFlow4 s y) = stationaryFlow4 s (A y))
    {f : Vec4 → ℝ} (hf_sm : ContDiffOn ℝ 2 f U₁)
    (hf_inv : ∀ y ∈ U₁, f (A y) = f y)
    {x : Vec4} (hx : x ∈ U₁) :
    IsStrictlyTNullConvexAt4 S.g stationaryVec4 f (A x) →
      IsStrictlyTNullConvexAt4 S.g stationaryVec4 f x := by
  intro hAx
  rw [← leg_isStrictlyTNullConvexAt4_iff] at hAx ⊢
  let V_L : Set LegVec4 := toLeg4 '' U₁
  have hVL_open : IsOpen V_L := toLeg4.toHomeomorph.isOpenMap U₁ hU₁_open
  have hpre : toLeg4.symm ⁻¹' U₁ = V_L := by
    ext w
    refine ⟨fun hw => ⟨toLeg4.symm w, hw, toLeg4.apply_symm_apply w⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    change toLeg4.symm (toLeg4 y) ∈ U₁
    rwa [toLeg4.symm_apply_apply]
  let A_L : LegVec4 → LegVec4 := toLeg4 ∘ A ∘ toLeg4.symm
  let Ainv_L : LegVec4 → LegVec4 := toLeg4 ∘ A_inv ∘ toLeg4.symm
  let g_L := toLegMetric4 S.g
  let f_L : LegVec4 → ℝ := fun w => f (toLeg4.symm w)
  have hAL_maps : MapsTo A_L V_L V_L := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨A y, hA_maps hy, ?_⟩
    dsimp only [A_L, Function.comp_apply]; rw [toLeg4.symm_apply_apply]
  have hAL_sm : ContDiffOn ℝ 2 A_L V_L :=
    toLeg4.contDiff.comp_contDiffOn (hA_sm.comp toLeg4.symm.contDiff.contDiffOn
      fun w hw => by rwa [← hpre] at hw)
  have hAinvL_sm : ContDiffOn ℝ 2 Ainv_L V_L :=
    toLeg4.contDiff.comp_contDiffOn (hAinv_sm.comp toLeg4.symm.contDiff.contDiffOn
      fun w hw => by rwa [← hpre] at hw)
  have hfL_sm : ContDiffOn ℝ 2 f_L V_L :=
    hf_sm.comp toLeg4.symm.contDiff.contDiffOn fun w hw => by rwa [← hpre] at hw
  have hgL_sm : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun w => g_L w p q) V_L := fun p q =>
    (((S.horizon_data.vacuum.smooth p q).mono hU₁_Ω).of_le (by norm_num)).comp
      toLeg4.symm.contDiff.contDiffOn fun w hw => by rwa [← hpre] at hw
  have hgL_symm : ∀ w ∈ V_L, (g_L w).IsSymm := by
    rintro _ ⟨y, hy, rfl⟩
    dsimp only [g_L, toLegMetric4]; rw [toLeg4.symm_apply_apply]
    exact (S.horizon_data.vacuum.lorentzian y (hU₁_Ω hy)).isSymm
  have hxL : toLeg4 x ∈ V_L := ⟨x, hx, rfl⟩
  have hAxL_eq : A_L (toLeg4 x) = toLeg4 (A x) := by
    dsimp only [A_L, Function.comp_apply]; rw [toLeg4.symm_apply_apply]
  have hAL_diff : DifferentiableAt ℝ A_L (toLeg4 x) :=
    ((hAL_sm.contDiffAt (hVL_open.mem_nhds hxL)).of_le one_le_two).differentiableAt one_ne_zero
  have hAinvL_diff : DifferentiableAt ℝ Ainv_L (A_L (toLeg4 x)) :=
    ((hAinvL_sm.contDiffAt (hVL_open.mem_nhds (hAL_maps hxL))).of_le one_le_two).differentiableAt
      one_ne_zero
  have hfL_diff_Ax : DifferentiableAt ℝ f_L (A_L (toLeg4 x)) :=
    ((hfL_sm.contDiffAt (hVL_open.mem_nhds (hAL_maps hxL))).of_le one_le_two).differentiableAt
      one_ne_zero
  have hcomp_id : Ainv_L ∘ A_L =ᶠ[𝓝 (toLeg4 x)] id := by
    filter_upwards [hVL_open.mem_nhds hxL] with w hw
    rcases hw with ⟨y, hy, rfl⟩
    dsimp only [Ainv_L, A_L, Function.comp_apply, id_eq]
    rw [toLeg4.symm_apply_apply, toLeg4.symm_apply_apply, hleft_inv y hy]
  have hJ_inv : TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Ainv_L (A_L (toLeg4 x)) *
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 A_L (toLeg4 x) = 1 := by
    rw [← leg_jacobianMat4_comp hAinvL_diff hAL_diff]
    ext m a
    change TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a
        (fun w => (Ainv_L ∘ A_L) w m) (toLeg4 x) = (1 : Matrix (Fin 4) (Fin 4) ℝ) m a
    have hev_m : (fun w => (Ainv_L ∘ A_L) w m) =ᶠ[𝓝 (toLeg4 x)] fun w => w m :=
      hcomp_id.mono fun _ hw => congr_arg (fun v : LegVec4 => v m) hw
    unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
    rw [hev_m.fderiv_eq]
    change TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a (fun w => w m) (toLeg4 x) = _
    rw [leg_pderiv4_coord a m (toLeg4 x)]
    simp only [Matrix.one_apply, eq_comm]
  have hJ_unit : IsUnit (TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 A_L (toLeg4 x)).det := by
    have hd := congr_arg Matrix.det hJ_inv
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hd; exact zero_ne_one hd
  have hG_unit : IsUnit (g_L (A_L (toLeg4 x))).det := by
    rw [hAxL_eq]; dsimp only [g_L, toLegMetric4]; rw [toLeg4.symm_apply_apply]
    exact isUnit_iff_ne_zero.mpr
      (S.horizon_data.vacuum.lorentzian (A x) (hU₁_Ω (hA_maps hx))).det_neg.ne
  have hpb_g_ev : TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 A_L g_L =ᶠ[𝓝 (toLeg4 x)] g_L := by
    filter_upwards [hVL_open.mem_nhds hxL] with w hw
    rcases hw with ⟨y, hy, rfl⟩
    rw [leg_pullbackSym2_4_toLeg_conj, hiso y hy]
    dsimp only [g_L, toLegMetric4]; rw [toLeg4.symm_apply_apply]
  have hpb_f_ev : (fun w => f_L (A_L w)) =ᶠ[𝓝 (toLeg4 x)] f_L := by
    filter_upwards [hVL_open.mem_nhds hxL] with w hw
    rcases hw with ⟨y, hy, rfl⟩
    dsimp only [f_L, A_L, Function.comp_apply]
    rw [toLeg4.symm_apply_apply, toLeg4.symm_apply_apply, hf_inv y hy]
  have hJ_e0 : ∀ k : Fin 4,
      (∑ a : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 A_L (toLeg4 x) k a *
          (toLegVecField4 stationaryVec4 (toLeg4 x)) a) =
        (toLegVecField4 stationaryVec4 (A_L (toLeg4 x))) k := by
    intro k
    rw [toLegVecField4_stationaryVec4]
    change (∑ a : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 A_L (toLeg4 x) k a *
          TruthMines.DegenerateErgoregionKillingExtension.basisVec4 0 a) =
      TruthMines.DegenerateErgoregionKillingExtension.basisVec4 0 k
    have hb0 : ∀ a : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.basisVec4 0 a = if a = 0 then 1 else 0 := by
      intro a; unfold TruthMines.DegenerateErgoregionKillingExtension.basisVec4; rfl
    simp_rw [hb0]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
    rw [leg_jacobianMat4_toLeg_conj]
    change pderiv4 0 (fun z => A z k) x = if k = 0 then 1 else 0
    have hA_d : DifferentiableAt ℝ (fun z => A z k) x :=
      ((((EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hA_sm).contDiffAt
        (hU₁_open.mem_nhds hx)).of_le one_le_two).differentiableAt one_ne_zero
    have hγ : HasDerivAt (fun s : ℝ => stationaryFlow4 s x) (basisVec4 0) 0 := by
      have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const (basisVec4 0)).const_add x
      simpa only [stationaryFlow4, one_smul] using h1
    have h0s : stationaryFlow4 0 x = x := by simp only [stationaryFlow4, zero_smul, add_zero]
    have hAt : HasFDerivAt (fun z => A z k) (fderiv ℝ (fun z => A z k) x) (stationaryFlow4 0 x) := by
      rw [h0s]; exact hA_d.hasFDerivAt
    have hc1 := hAt.comp_hasDerivAt (0 : ℝ) hγ
    have hfn : ((fun z => A z k) ∘ fun s : ℝ => stationaryFlow4 s x) =
        fun s : ℝ => A x k + s * (basisVec4 0 k) := by
      ext s
      change (A (stationaryFlow4 s x)) k = _
      rw [hcomm s x hx]
      simp only [stationaryFlow4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hfn] at hc1
    have hc2 : HasDerivAt (fun s : ℝ => A x k + s * (basisVec4 0 k)) (basisVec4 0 k) 0 := by
      have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const (basisVec4 0 k)).const_add (A x k)
      simpa only [one_mul] using h1
    have heq := hc1.unique hc2
    change fderiv ℝ (fun z => A z k) x (basisVec4 0) = _
    rw [heq, basisVec4_coord_ite]
  rw [← hAxL_eq] at hAx
  rcases hAx with ⟨hTf_Ax, ⟨μ₀, hdf_Ax⟩, hconv_Ax⟩
  have hdd_eq : ∀ u : LegVec4,
      TruthMines.DegenerateErgoregionKillingExtension.dirDeriv4 f_L (toLeg4 x) u =
        TruthMines.DegenerateErgoregionKillingExtension.dirDeriv4 (fun w => f_L (A_L w)) (toLeg4 x) u := by
    intro u
    unfold TruthMines.DegenerateErgoregionKillingExtension.dirDeriv4
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4
    simp_rw [hpb_f_ev.fderiv_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdd_eq, TruthMines.DegenerateErgoregionKillingExtension.dirDeriv4_pullback hfL_diff_Ax hAL_diff]
    convert hTf_Ax using 2
    ext k; exact hJ_e0 k
  · by_contra hall
    push Not at hall
    apply hdf_Ax
    let J_L := TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 A_L (toLeg4 x)
    have hmul_inv := Matrix.mul_nonsing_inv J_L hJ_unit
    have h0_a : ∀ a : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a (fun w => f_L (A_L w)) (toLeg4 x) = 0 := by
      intro a
      unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
      rw [hpb_f_ev.fderiv_eq]
      exact hall a
    have hsum0 :
        (∑ a : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a (fun w => f_L (A_L w)) (toLeg4 x) *
            J_L⁻¹ a μ₀) = 0 := by
      simp_rw [h0_a, zero_mul, Finset.sum_const_zero]
    simp_rw [TruthMines.DegenerateErgoregionKillingExtension.pderiv4_comp_vec4 hfL_diff_Ax hAL_diff] at hsum0
    have hrew :
        (∑ a : Fin 4,
          (∑ m : Fin 4,
            TruthMines.DegenerateErgoregionKillingExtension.pderiv4 m f_L (A_L (toLeg4 x)) * J_L m a) *
          J_L⁻¹ a μ₀) =
        ∑ m : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 m f_L (A_L (toLeg4 x)) *
            (J_L * J_L⁻¹) m μ₀ := by
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      ring
    rw [hrew, hmul_inv] at hsum0
    fin_cases μ₀ <;>
      simpa only [Matrix.one_apply, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_one, mul_zero, add_zero, zero_add] using hsum0
  · intro u hu hdf hq hb
    let J_L := TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 A_L (toLeg4 x)
    let Ju : LegVec4 := fun k => ∑ a : Fin 4, J_L k a * u a
    have hJu_ne : Ju ≠ 0 := by
      intro h0
      apply hu
      ext b
      have hinv_m := Matrix.nonsing_inv_mul J_L hJ_unit
      have hb_eq : (∑ k : Fin 4, J_L⁻¹ b k * Ju k) = u b := by
        dsimp only [Ju]
        have hr : (∑ k : Fin 4, J_L⁻¹ b k * ∑ a : Fin 4, J_L k a * u a) =
            ∑ a : Fin 4, (J_L⁻¹ * J_L) b a * u a := by
          simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
        rw [hr, hinv_m]
        fin_cases b <;>
          simp only [Matrix.one_apply, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            one_mul, zero_mul, add_zero, zero_add]
      rw [← hb_eq, h0]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    have hdf_Ju :
        TruthMines.DegenerateErgoregionKillingExtension.dirDeriv4 f_L (A_L (toLeg4 x)) Ju = 0 := by
      rw [← TruthMines.DegenerateErgoregionKillingExtension.dirDeriv4_pullback hfL_diff_Ax hAL_diff,
          ← hdd_eq]
      exact hdf
    have hq_Ju :
        TruthMines.DegenerateErgoregionKillingExtension.quadForm4 (g_L (A_L (toLeg4 x))) Ju = 0 := by
      rw [← TruthMines.DegenerateErgoregionKillingExtension.quadForm4_pullbackSym2_4 A_L g_L (toLeg4 x) u,
          hpb_g_ev.eq_of_nhds]
      exact hq
    have hb_Ju :
        TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 (g_L (A_L (toLeg4 x)))
          (toLegVecField4 stationaryVec4 (A_L (toLeg4 x))) Ju = 0 := by
      have hTeq : toLegVecField4 stationaryVec4 (A_L (toLeg4 x)) =
          fun k => ∑ a : Fin 4, J_L k a * (toLegVecField4 stationaryVec4 (toLeg4 x)) a := by
        ext k; exact (hJ_e0 k).symm
      rw [hTeq,
          ← TruthMines.DegenerateErgoregionKillingExtension.bilinForm4_pullbackSym2_4
            A_L g_L (toLeg4 x) (toLegVecField4 stationaryVec4 (toLeg4 x)) u,
          hpb_g_ev.eq_of_nhds]
      exact hb
    have hcov_eq :
        TruthMines.DegenerateErgoregionKillingExtension.covHessian4 g_L f_L (toLeg4 x) u u =
          TruthMines.DegenerateErgoregionKillingExtension.covHessian4
            (TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 A_L g_L)
            (fun w => f_L (A_L w)) (toLeg4 x) u u := by
      have hpd2_eq : ∀ a b : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a
            (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b (fun w => f_L (A_L w))) (toLeg4 x) =
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a
            (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b f_L) (toLeg4 x) := by
        intro a b
        have hev1 : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b (fun w => f_L (A_L w)) =ᶠ[𝓝 (toLeg4 x)]
            TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b f_L := by
          rw [EventuallyEq, _root_.eventually_nhds_iff] at hpb_f_ev ⊢
          rcases hpb_f_ev with ⟨W_o, hWo_eq, hWo_open, hx_Wo⟩
          refine ⟨W_o, fun y hy => ?_, hWo_open, hx_Wo⟩
          have hy_ev : (fun w => f_L (A_L w)) =ᶠ[𝓝 y] f_L :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨W_o, hWo_open.mem_nhds hy, hWo_eq⟩
          unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
          rw [hy_ev.fderiv_eq]
        change fderiv ℝ (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b (fun w => f_L (A_L w)))
            (toLeg4 x) (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 a) =
          fderiv ℝ (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b f_L)
            (toLeg4 x) (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 a)
        rw [hev1.fderiv_eq]
      have hchr_eq : ∀ c a b : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.christoffel4
            (TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 A_L g_L) (toLeg4 x) c a b =
          TruthMines.DegenerateErgoregionKillingExtension.christoffel4 g_L (toLeg4 x) c a b := by
        intro c a b
        unfold TruthMines.DegenerateErgoregionKillingExtension.christoffel4
        rw [hpb_g_ev.eq_of_nhds]
        congr 1
        refine Finset.sum_congr rfl fun ρ _ => ?_
        have hev_entry : ∀ p q : Fin 4,
            (fun w => TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 A_L g_L w p q) =ᶠ[𝓝 (toLeg4 x)]
              fun w => g_L w p q :=
          fun p q => hpb_g_ev.mono fun _ hw => congr_fun (congr_fun hw p) q
        unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
        rw [(hev_entry a b).fderiv_eq, (hev_entry b ρ).fderiv_eq, (hev_entry a ρ).fderiv_eq]
      have hpd1_eq : ∀ c : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 c (fun w => f_L (A_L w)) (toLeg4 x) =
            TruthMines.DegenerateErgoregionKillingExtension.pderiv4 c f_L (toLeg4 x) := by
        intro c
        unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
        rw [hpb_f_ev.fderiv_eq]
      unfold TruthMines.DegenerateErgoregionKillingExtension.covHessian4
      simp_rw [hpd2_eq, hchr_eq, hpd1_eq]
    rw [hcov_eq,
        TruthMines.DegenerateErgoregionKillingExtension.covHessian4_pullback_on
          hVL_open hVL_open hAL_maps hAL_sm hgL_sm hgL_symm hfL_sm hxL hJ_unit hG_unit u u]
    exact hconv_Ax Ju hJu_ne hdf_Ju hq_Ju hb_Ju

/-- Any `C¹` map `χ : ℝ × ℝ → Vec3` on an open set `U₂ ⊆ ℝ × ℝ` taking values in `unitSphere2`
has tangent vectors `fderiv ℝ χ s w` orthogonal to `χ s`. -/
lemma unitSphere2_chart_orth
    {U₂ : Set (ℝ × ℝ)} (hU₂_open : IsOpen U₂)
    {χ : ℝ × ℝ → Vec3} (hχ_sm : ContDiffOn ℝ 1 χ U₂)
    (hχ_S2 : ∀ s ∈ U₂, χ s ∈ unitSphere2) :
    ∀ s ∈ U₂, ∀ w : ℝ × ℝ, @inner ℝ Vec3 _ (χ s) (fderiv ℝ χ s w) = 0 := by
  intro s hs w
  have hχ_d : DifferentiableAt ℝ χ s :=
    (hχ_sm.contDiffAt (hU₂_open.mem_nhds hs)).differentiableAt one_ne_zero
  rcases Metric.isOpen_iff.mp hU₂_open s hs with ⟨δ, hδ_pos, hball⟩
  let γ : ℝ → ℝ × ℝ := fun t => s + t • w
  have hγ_d : HasDerivAt γ w 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add s
    simpa only [γ, one_smul] using h1
  have h0 : γ 0 = s := by simp only [γ, zero_smul, add_zero]
  have hχγ_d : HasDerivAt (χ ∘ γ) (fderiv ℝ χ s w) 0 := by
    have hAt : HasFDerivAt χ (fderiv ℝ χ s) (γ 0) := by rw [h0]; exact hχ_d.hasFDerivAt
    exact hAt.comp_hasDerivAt 0 hγ_d
  have hnorm_d : HasDerivAt (fun t : ℝ => @inner ℝ Vec3 _ (χ (γ t)) (χ (γ t)))
      (@inner ℝ Vec3 _ (χ s) (fderiv ℝ χ s w) + @inner ℝ Vec3 _ (fderiv ℝ χ s w) (χ s)) 0 := by
    have hAt : HasDerivAt (χ ∘ γ) (fderiv ℝ χ s w) 0 := hχγ_d
    have h1 := hAt.inner ℝ hAt
    simpa only [Function.comp_apply, h0] using h1
  have hγ_cont : ContinuousAt γ 0 := hγ_d.continuousAt
  have hev_one : (fun t : ℝ => @inner ℝ Vec3 _ (χ (γ t)) (χ (γ t))) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
    have hnhds_γ0 : Metric.ball s δ ∈ 𝓝 (γ 0) := by
      rw [h0]; exact Metric.ball_mem_nhds s hδ_pos
    filter_upwards [hγ_cont.preimage_mem_nhds hnhds_γ0] with t ht
    have hmem : χ (γ t) ∈ unitSphere2 := hχ_S2 (γ t) (hball ht)
    change ‖χ (γ t)‖ = 1 at hmem
    rw [real_inner_self_eq_norm_sq, hmem, one_pow]
  have hzero : @inner ℝ Vec3 _ (χ s) (fderiv ℝ χ s w) +
      @inner ℝ Vec3 _ (fderiv ℝ χ s w) (χ s) = 0 :=
    hnorm_d.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev_one)
  rw [real_inner_comm (χ s) (fderiv ℝ χ s w)] at hzero
  linarith

/-- Smoothness of `rotZ3` on `ℝ × Vec3`. -/
lemma contDiff_rotZ3_uncurry :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => rotZ3 p.1 p.2) := by
  have hfn : (fun p : ℝ × Vec3 => rotZ3 p.1 p.2) =
      fun p : ℝ × Vec3 =>
        (Real.cos p.1 * ((EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ) p.2) -
          Real.sin p.1 * ((EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ) p.2)) • basisVec3 0 +
        (Real.sin p.1 * ((EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ) p.2) +
          Real.cos p.1 * ((EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ) p.2)) • basisVec3 1 +
        ((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ) p.2) • basisVec3 2 := by
    ext p i; fin_cases i
    · change rotZ3 p.1 p.2 0 =
        (((Real.cos p.1 * ((EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ) p.2) -
            Real.sin p.1 * ((EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ) p.2)) • basisVec3 0 +
          (Real.sin p.1 * ((EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ) p.2) +
            Real.cos p.1 * ((EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ) p.2)) • basisVec3 1) +
          ((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ) p.2) • basisVec3 2) 0
      unfold rotZ3; rw [mkVec3_zero]
      simp only [basisVec3, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_one, mul_zero, add_zero]
      rfl
    · change rotZ3 p.1 p.2 1 =
        (((Real.cos p.1 * ((EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ) p.2) -
            Real.sin p.1 * ((EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ) p.2)) • basisVec3 0 +
          (Real.sin p.1 * ((EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ) p.2) +
            Real.cos p.1 * ((EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ) p.2)) • basisVec3 1) +
          ((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ) p.2) • basisVec3 2) 1
      unfold rotZ3; rw [mkVec3_one]
      simp only [basisVec3, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_one, mul_zero, zero_add, add_zero]
      rfl
    · change rotZ3 p.1 p.2 2 =
        (((Real.cos p.1 * ((EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ) p.2) -
            Real.sin p.1 * ((EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ) p.2)) • basisVec3 0 +
          (Real.sin p.1 * ((EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ) p.2) +
            Real.cos p.1 * ((EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ) p.2)) • basisVec3 1) +
          ((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ) p.2) • basisVec3 2) 2
      unfold rotZ3; rw [mkVec3_two]
      simp only [basisVec3, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_one, mul_zero, zero_add]
      rfl
  rw [hfn]
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ) p.2) :=
    (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => (EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ) p.2) :=
    (EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ) p.2) :=
    (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hcos : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => Real.cos p.1) :=
    Real.contDiff_cos.comp contDiff_fst
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => Real.sin p.1) :=
    Real.contDiff_sin.comp contDiff_fst
  exact ((((hcos.mul hc0).sub (hsin.mul hc1)).smul
      (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × Vec3 => basisVec3 0))).add
    (((hsin.mul hc0).add (hcos.mul hc1)).smul
      (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × Vec3 => basisVec3 1)))).add
    (hc2.smul (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × Vec3 => basisVec3 2)))

/-- Exact `boostedGncMat4` pullback package for `corotChartMap4 Ψ₀ χ Ω_gnc` on
`D_χ = {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂}` for any `C^∞` local horizon chart
`χ : ℝ × ℝ → Vec3` mapping `U₂` into `unitSphere2`. -/
lemma corotChart_jacobian_and_pullback_boostedGnc
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {U : Set Vec4} {Z_gnc L₀ : VecField4} {ΦZ_gnc : ℝ → Vec4 → Vec4}
    {r_fn Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3}
    {Ω_gnc a₀ r₀ r₁ C_collar : ℝ}
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ stationaryCylinder4 S.Ω₃)
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hCcol : 0 < C_collar)
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ r₀)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_gnc U)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hΓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Γ_DL U)
    (hboost_norm : ∀ x ∈ U, |Γ_DL x * gradNormSq4 S.g r_fn x - (r_fn x) ^ 2| ≤ C_collar * |r_fn x| ^ 3)
    (hrf_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_fn (stationaryFlow4 s x) = r_fn x)
    (hrf_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_fn (ΦZ_gnc θ x) = r_fn x)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ_gnc θ x σ) (Z_gnc x σ) 0)
    (hL₀_null : ∀ x ∈ U, quadForm4 (S.g x) (L₀ x) = 0)
    (hK_null : ∀ x ∈ S.horizonCylinder, quadForm4 (S.g x) (stationaryVec4 x - Ω_gnc • Z_gnc x) = 0)
    (hK_norm : ∀ x ∈ S.horizonCylinder, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, S.g x μ ν * (stationaryVec4 x - Ω_gnc • Z_gnc x) μ) = α * pderiv4 ν r_fn x)
    (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ S.horizonCylinder)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ_gnc θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hKL₀ : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      bilinForm4 (S.g (Ψ₀ r q)) (collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc (Ψ₀ r q)) (L₀ (Ψ₀ r q)) = 1)
    (hL₀_orth : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (S.g (Ψ₀ r q)) (L₀ (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u) = 0)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hFlow₁ : IsEffectivePeriodicKillingFlow4 S.g stationaryVec4 stationaryFlow4 Z_gnc ΦZ_gnc
      (boostedSubcollar4 U r_fn r₁) S.horizonCylinder)
    (hDegH₁ : IsDegenerateKillingHorizon4 S.g (fun x => stationaryVec4 x - Ω_gnc • Z_gnc x)
      (boostedSubcollar4 U r_fn r₁) S.horizonCylinder)
    {U₂ : Set (ℝ × ℝ)} (hU₂_open : IsOpen U₂)
    {χ : ℝ × ℝ → Vec3} (hχ_sm : ContDiffOn ℝ (⊤ : ℕ∞) χ U₂)
    (hχ_S2 : ∀ s ∈ U₂, χ s ∈ unitSphere2) :
    let D_χ : Set LegVec4 := {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂}
    let Φ_leg : LegVec4 → LegVec4 := toLeg4 ∘ corotChartMap4 Ψ₀ χ Ω_gnc
    let K : VecField4 := collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc
    ∃ (G F h₁ h₂ g₁₁ g₁₂ g₂₂ : LegVec4 → ℝ),
      IsOpen D_χ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Φ_leg D_χ ∧
      (∀ z ∈ D_χ, corotChartMap4 Ψ₀ χ Ω_gnc z ∈ boostedSubcollar4 U r_fn r₁ ∧
        r_fn (corotChartMap4 Ψ₀ χ Ω_gnc z) = z 1) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) G D_χ ∧ ContDiffOn ℝ (⊤ : ℕ∞) F D_χ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) h₁ D_χ ∧ ContDiffOn ℝ (⊤ : ℕ∞) h₂ D_χ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g₁₁ D_χ ∧ ContDiffOn ℝ (⊤ : ℕ∞) g₁₂ D_χ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g₂₂ D_χ ∧
      (∀ w ∈ D_χ, G w = a₀ ^ 2 * (1 + (χ (w 2, w 3) 2) ^ 2)) ∧
      (∀ w ∈ D_χ, TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 G w = 0 ∧
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 G w = 0 ∧
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 F w = 0 ∧
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 h₁ w = 0 ∧
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 h₂ w = 0 ∧
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 g₁₁ w = 0 ∧
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 g₁₂ w = 0 ∧
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 g₂₂ w = 0) ∧
      (∀ r s₁ s₂ : ℝ, ![0, r, s₁, s₂] ∈ D_χ → ∀ μ : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg ![0, r, s₁, s₂] μ 0 =
          K (Ψ₀ r (χ (s₁, s₂))) μ ∧
        TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg ![0, r, s₁, s₂] μ 1 =
          Γ_DL (Ψ₀ 0 (χ (s₁, s₂))) * L₀ (Ψ₀ r (χ (s₁, s₂))) μ ∧
        TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg ![0, r, s₁, s₂] μ 2 =
          (fderiv ℝ (Ψ₀ r) (χ (s₁, s₂)) (fderiv ℝ χ (s₁, s₂) (1, 0))) μ ∧
        TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg ![0, r, s₁, s₂] μ 3 =
          (fderiv ℝ (Ψ₀ r) (χ (s₁, s₂)) (fderiv ℝ χ (s₁, s₂) (0, 1))) μ) ∧
      (∀ z ∈ D_χ,
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg (toLegMetric4 S.g) z =
          boostedGncMat4 (z 1) (G z) (F z) (h₁ z) (h₂ z) (g₁₁ z) (g₁₂ z) (g₂₂ z)) ∧
      (∀ r s₁ s₂ : ℝ, ![0, r, s₁, s₂] ∈ D_χ →
        F ![0, r, s₁, s₂] = F ![0, r, s₁, s₂] ∧
        r ^ 2 * F ![0, r, s₁, s₂] = quadForm4 (S.g (Ψ₀ r (χ (s₁, s₂)))) (K (Ψ₀ r (χ (s₁, s₂)))) ∧
        r * h₁ ![0, r, s₁, s₂] =
          bilinForm4 (S.g (Ψ₀ r (χ (s₁, s₂)))) (K (Ψ₀ r (χ (s₁, s₂))))
            (fderiv ℝ (Ψ₀ r) (χ (s₁, s₂)) (fderiv ℝ χ (s₁, s₂) (1, 0))) ∧
        r * h₂ ![0, r, s₁, s₂] =
          bilinForm4 (S.g (Ψ₀ r (χ (s₁, s₂)))) (K (Ψ₀ r (χ (s₁, s₂))))
            (fderiv ℝ (Ψ₀ r) (χ (s₁, s₂)) (fderiv ℝ χ (s₁, s₂) (0, 1))) ∧
        g₁₁ ![0, r, s₁, s₂] =
          quadForm4 (S.g (Ψ₀ r (χ (s₁, s₂))))
            (fderiv ℝ (Ψ₀ r) (χ (s₁, s₂)) (fderiv ℝ χ (s₁, s₂) (1, 0))) ∧
        g₁₂ ![0, r, s₁, s₂] =
          bilinForm4 (S.g (Ψ₀ r (χ (s₁, s₂))))
            (fderiv ℝ (Ψ₀ r) (χ (s₁, s₂)) (fderiv ℝ χ (s₁, s₂) (1, 0)))
            (fderiv ℝ (Ψ₀ r) (χ (s₁, s₂)) (fderiv ℝ χ (s₁, s₂) (0, 1))) ∧
        g₂₂ ![0, r, s₁, s₂] =
          quadForm4 (S.g (Ψ₀ r (χ (s₁, s₂))))
            (fderiv ℝ (Ψ₀ r) (χ (s₁, s₂)) (fderiv ℝ χ (s₁, s₂) (0, 1)))) ∧
      (∀ s ∈ U₂,
        HasDerivAt
          (fun r => bilinForm4 (S.g (Ψ₀ r (χ s))) (K (Ψ₀ r (χ s)))
            (fderiv ℝ (Ψ₀ r) (χ s) (fderiv ℝ χ s (1, 0))))
          (h₁ ![0, 0, s.1, s.2]) 0 ∧
        HasDerivAt
          (fun r => bilinForm4 (S.g (Ψ₀ r (χ s))) (K (Ψ₀ r (χ s)))
            (fderiv ℝ (Ψ₀ r) (χ s) (fderiv ℝ χ s (0, 1))))
          (h₂ ![0, 0, s.1, s.2]) 0) ∧
      (∀ s ∈ U₂,
        0 < g₁₁ ![0, 0, s.1, s.2] * g₂₂ ![0, 0, s.1, s.2] - (g₁₂ ![0, 0, s.1, s.2]) ^ 2 →
        F ![0, 0, s.1, s.2] =
          ((g₂₂ ![0, 0, s.1, s.2] * (h₁ ![0, 0, s.1, s.2]) ^ 2 -
            2 * g₁₂ ![0, 0, s.1, s.2] * h₁ ![0, 0, s.1, s.2] * h₂ ![0, 0, s.1, s.2] +
            g₁₁ ![0, 0, s.1, s.2] * (h₂ ![0, 0, s.1, s.2]) ^ 2) /
           (g₁₁ ![0, 0, s.1, s.2] * g₂₂ ![0, 0, s.1, s.2] - (g₁₂ ![0, 0, s.1, s.2]) ^ 2)) -
          G ![0, 0, s.1, s.2]) := by
  intro D_χ Φ_leg K
  have hD_open : IsOpen D_χ :=
    (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const).inter
      (hU₂_open.preimage ((continuous_apply 2).prodMk (continuous_apply 3)))
  have hχ_O : ∀ s ∈ U₂, χ s ∈ O_S2 := fun s hs => hS2_O (hχ_S2 s hs)
  have hχ_orth := unitSphere2_chart_orth hU₂_open (hχ_sm.of_le (by norm_num)) hχ_S2
  obtain ⟨F_K, hFK_sm, hFK_eq, _⟩ :=
    gnc_horizon_gen_hadamard_quotients S hOpenU hU_Ω hr₀ hr₁_pos hr₁_le hZ_sm hrf_sm
      hK_null hK_norm hDegH₁ hOpen_O hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf
  -- Tangential vector fields `V_w(r, s) = d(Ψ₀ r)_{χ s} (dχ_s w)` on `Ioo (-r₁) r₁ ×ˢ U₂`
  have hOpenP0 : IsOpen (Ioo (-r₀) r₀ ×ˢ O_S2) := isOpen_Ioo.prod hOpen_O
  have hSub_r1_r0 : Ioo (-r₁) r₁ ×ˢ O_S2 ⊆ Ioo (-r₀) r₀ ×ˢ O_S2 :=
    Set.prod_mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩) Subset.rfl
  have hVw_sm : ∀ w₀ : ℝ × ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun rs : ℝ × (ℝ × ℝ) => fderiv ℝ (Ψ₀ rs.1) (χ rs.2) (fderiv ℝ χ rs.2 w₀))
        (Ioo (-r₁) r₁ ×ˢ U₂) := by
    intro w₀
    have hfd_χ : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ × ℝ => fderiv ℝ χ s w₀) U₂ :=
      (hχ_sm.fderiv_of_isOpen hU₂_open (by norm_num)).clm_apply contDiffOn_const
    have hfd_Ψ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun rs : ℝ × (ℝ × ℝ) =>
          fderiv ℝ (Function.uncurry Ψ₀) (rs.1, χ rs.2) (0, fderiv ℝ χ rs.2 w₀))
        (Ioo (-r₁) r₁ ×ˢ U₂) := by
      have harg : ContDiffOn ℝ (⊤ : ℕ∞) (fun rs : ℝ × (ℝ × ℝ) => (rs.1, χ rs.2))
          (Ioo (-r₁) r₁ ×ˢ U₂) :=
        contDiff_fst.contDiffOn.prodMk (hχ_sm.comp contDiff_snd.contDiffOn fun _ hp => hp.2)
      have hmaps : MapsTo (fun rs : ℝ × (ℝ × ℝ) => (rs.1, χ rs.2))
          (Ioo (-r₁) r₁ ×ˢ U₂) (Ioo (-r₀) r₀ ×ˢ O_S2) :=
        fun rs hrs => ⟨⟨by linarith [hrs.1.1], by linarith [hrs.1.2]⟩, hχ_O rs.2 hrs.2⟩
      exact ((hΨ₀_sm.fderiv_of_isOpen hOpenP0 (by norm_num)).comp harg hmaps).clm_apply
        (contDiffOn_const.prodMk (hfd_χ.comp contDiff_snd.contDiffOn fun _ hp => hp.2))
    refine hfd_Ψ.congr fun rs hrs => ?_
    have hp_mem : (rs.1, χ rs.2) ∈ Ioo (-r₀) r₀ ×ˢ O_S2 :=
      ⟨⟨by linarith [hrs.1.1], by linarith [hrs.1.2]⟩, hχ_O rs.2 hrs.2⟩
    have hd : DifferentiableAt ℝ (Function.uncurry Ψ₀) (rs.1, χ rs.2) :=
      ((hΨ₀_sm.contDiffAt (hOpenP0.mem_nhds hp_mem)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hinj : HasFDerivAt (fun q : Vec3 => (rs.1, q))
        (ContinuousLinearMap.inr ℝ ℝ Vec3) (χ rs.2) :=
      hasFDerivAt_prodMk_right (𝕜 := ℝ) rs.1 (χ rs.2)
    have hc := HasFDerivAt.comp (g := Function.uncurry Ψ₀) (f := fun q : Vec3 => (rs.1, q))
      (χ rs.2) hd.hasFDerivAt hinj
    have hfn : ((Function.uncurry Ψ₀) ∘ fun q : Vec3 => (rs.1, q)) = Ψ₀ rs.1 := rfl
    rw [hfn] at hc
    rw [hc.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have hK_sm_U : ContDiffOn ℝ (⊤ : ℕ∞) K U :=
    (contDiffOn_const (c := basisVec4 0)).sub ((contDiffOn_const (c := Ω_gnc)).smul hZ_sm)
  have hHw_sm : ∀ w₀ : ℝ × ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun rs : ℝ × (ℝ × ℝ) =>
          bilinForm4 (S.g (Ψ₀ rs.1 (χ rs.2))) (K (Ψ₀ rs.1 (χ rs.2)))
            (fderiv ℝ (Ψ₀ rs.1) (χ rs.2) (fderiv ℝ χ rs.2 w₀)))
        (Ioo (-r₁) r₁ ×ˢ U₂) := by
    intro w₀
    have hpt_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun rs : ℝ × (ℝ × ℝ) => Ψ₀ rs.1 (χ rs.2))
        (Ioo (-r₁) r₁ ×ˢ U₂) :=
      hΨ₀_sm.comp (contDiff_fst.contDiffOn.prodMk
        (hχ_sm.comp contDiff_snd.contDiffOn fun _ hp => hp.2))
        fun rs hrs => ⟨⟨by linarith [hrs.1.1], by linarith [hrs.1.2]⟩, hχ_O rs.2 hrs.2⟩
    have hpt_U : MapsTo (fun rs : ℝ × (ℝ × ℝ) => Ψ₀ rs.1 (χ rs.2)) (Ioo (-r₁) r₁ ×ˢ U₂) U :=
      fun rs hrs => hΨ₀_U rs.1 ⟨by linarith [hrs.1.1], by linarith [hrs.1.2]⟩ (χ rs.2) (hχ_O rs.2 hrs.2)
    unfold bilinForm4
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    exact ((((S.horizon_data.vacuum.smooth μ ν).mono hU_Ω).comp hpt_sm hpt_U).mul
      (((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hK_sm_U).comp hpt_sm hpt_U)).mul
      ((EuclideanSpace.proj ν : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hVw_sm w₀))
  have hHw_0 : ∀ (w₀ : ℝ × ℝ), ∀ s ∈ U₂,
      bilinForm4 (S.g (Ψ₀ 0 (χ s))) (K (Ψ₀ 0 (χ s)))
        (fderiv ℝ (Ψ₀ 0) (χ s) (fderiv ℝ χ s w₀)) = 0 :=
    fun w₀ s hs => horizon_gen_orth_psi0 hOpenU hOpen_O hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf
      hK_norm (hχ_O s hs) (fderiv ℝ χ s w₀)
  obtain ⟨h₁_q, hh₁q_sm, hh₁q_eq, hh₁q_d0⟩ :=
    hadamardQuotR_2d hr₁_pos hU₂_open (hHw_sm (1, 0)) (hHw_0 (1, 0))
  obtain ⟨h₂_q, hh₂q_sm, hh₂q_eq, hh₂q_d0⟩ :=
    hadamardQuotR_2d hr₁_pos hU₂_open (hHw_sm (0, 1)) (hHw_0 (0, 1))
  let π_s : LegVec4 → ℝ × ℝ := fun w => (w 2, w 3)
  have hπs_sm : ContDiff ℝ (⊤ : ℕ∞) π_s :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).contDiff).prodMk
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).contDiff)
  let π_rs : LegVec4 → ℝ × (ℝ × ℝ) := fun w => (w 1, (w 2, w 3))
  have hπrs_sm : ContDiff ℝ (⊤ : ℕ∞) π_rs :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).contDiff).prodMk hπs_sm
  let G : LegVec4 → ℝ := fun w => a₀ ^ 2 * (1 + (χ (w 2, w 3) 2) ^ 2)
  let F : LegVec4 → ℝ := fun w => F_K (w 1, χ (w 2, w 3))
  let h₁ : LegVec4 → ℝ := fun w => h₁_q (w 1, (w 2, w 3))
  let h₂ : LegVec4 → ℝ := fun w => h₂_q (w 1, (w 2, w 3))
  let g_bil_rs : (ℝ × ℝ) → (ℝ × ℝ) → ℝ × (ℝ × ℝ) → ℝ := fun w₁ w₂ rs =>
    bilinForm4 (S.g (Ψ₀ rs.1 (χ rs.2)))
      (fderiv ℝ (Ψ₀ rs.1) (χ rs.2) (fderiv ℝ χ rs.2 w₁))
      (fderiv ℝ (Ψ₀ rs.1) (χ rs.2) (fderiv ℝ χ rs.2 w₂))
  let g_bil : (ℝ × ℝ) → (ℝ × ℝ) → LegVec4 → ℝ := fun w₁ w₂ => (g_bil_rs w₁ w₂) ∘ π_rs
  let g₁₁ : LegVec4 → ℝ := g_bil (1, 0) (1, 0)
  let g₁₂ : LegVec4 → ℝ := g_bil (1, 0) (0, 1)
  let g₂₂ : LegVec4 → ℝ := g_bil (0, 1) (0, 1)
  have hG_sm : ContDiffOn ℝ (⊤ : ℕ∞) G D_χ := by
    have hχ2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : LegVec4 => χ (w 2, w 3) 2) D_χ :=
      (((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hχ_sm).comp
        hπs_sm.contDiffOn fun _ hz => hz.2).congr fun _ _ => rfl
    exact (contDiffOn_const (c := a₀ ^ 2)).mul ((contDiffOn_const (c := (1 : ℝ))).add (hχ2.pow 2))
  have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F D_χ :=
    (hFK_sm.comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).contDiff.contDiffOn).prodMk
        (hχ_sm.comp hπs_sm.contDiffOn fun _ hz => hz.2))
      fun z hz => ⟨abs_lt.mp hz.1, hχ_O (z 2, z 3) hz.2⟩).congr fun _ _ => rfl
  have hh₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) h₁ D_χ :=
    hh₁q_sm.comp hπrs_sm.contDiffOn fun z hz =>
      ⟨⟨by linarith [(abs_lt.mp hz.1).1], by linarith [(abs_lt.mp hz.1).2]⟩, hz.2⟩
  have hh₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) h₂ D_χ :=
    hh₂q_sm.comp hπrs_sm.contDiffOn fun z hz =>
      ⟨⟨by linarith [(abs_lt.mp hz.1).1], by linarith [(abs_lt.mp hz.1).2]⟩, hz.2⟩
  have hgbil_sm : ∀ w₁ w₂ : ℝ × ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (g_bil w₁ w₂) D_χ := by
    intro w₁ w₂
    have hgb_rs : ContDiffOn ℝ (⊤ : ℕ∞) (g_bil_rs w₁ w₂) (Ioo (-r₁) r₁ ×ˢ U₂) := by
      have hpt_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun rs : ℝ × (ℝ × ℝ) => Ψ₀ rs.1 (χ rs.2))
          (Ioo (-r₁) r₁ ×ˢ U₂) :=
        (hΨ₀_sm.comp (contDiff_fst.contDiffOn.prodMk
          (hχ_sm.comp contDiff_snd.contDiffOn fun _ hp => hp.2))
          fun rs hrs => ⟨⟨by linarith [hrs.1.1], by linarith [hrs.1.2]⟩, hχ_O rs.2 hrs.2⟩).congr
          fun _ _ => rfl
      have hpt_U : MapsTo (fun rs : ℝ × (ℝ × ℝ) => Ψ₀ rs.1 (χ rs.2)) (Ioo (-r₁) r₁ ×ˢ U₂) U :=
        fun rs hrs => hΨ₀_U rs.1 ⟨by linarith [hrs.1.1], by linarith [hrs.1.2]⟩ (χ rs.2) (hχ_O rs.2 hrs.2)
      unfold g_bil_rs bilinForm4
      refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
      have hg_c : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun rs : ℝ × (ℝ × ℝ) => S.g (Ψ₀ rs.1 (χ rs.2)) μ ν) (Ioo (-r₁) r₁ ×ˢ U₂) :=
        (((S.horizon_data.vacuum.smooth μ ν).mono hU_Ω).comp hpt_sm hpt_U).congr fun _ _ => rfl
      have h1_c : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun rs : ℝ × (ℝ × ℝ) => (fderiv ℝ (Ψ₀ rs.1) (χ rs.2) (fderiv ℝ χ rs.2 w₁)) μ)
          (Ioo (-r₁) r₁ ×ˢ U₂) :=
        ((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hVw_sm w₁)).congr fun _ _ => rfl
      have h2_c : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun rs : ℝ × (ℝ × ℝ) => (fderiv ℝ (Ψ₀ rs.1) (χ rs.2) (fderiv ℝ χ rs.2 w₂)) ν)
          (Ioo (-r₁) r₁ ×ˢ U₂) :=
        ((EuclideanSpace.proj ν : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hVw_sm w₂)).congr fun _ _ => rfl
      exact (hg_c.mul h1_c).mul h2_c
    exact hgb_rs.comp hπrs_sm.contDiffOn fun z hz =>
      ⟨⟨by linarith [(abs_lt.mp hz.1).1], by linarith [(abs_lt.mp hz.1).2]⟩, hz.2⟩
  have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ_leg D_χ := by
    have hcor_sm : ContDiffOn ℝ (⊤ : ℕ∞) (corotChartMap4 Ψ₀ χ Ω_gnc) D_χ := by
      unfold corotChartMap4 stationaryFlow4
      have hθ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : LegVec4 => -Ω_gnc * z 0) D_χ :=
        (contDiffOn_const (c := -Ω_gnc)).mul
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff.contDiffOn)
      have hrot_sm : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z : LegVec4 => rotZ3 (-Ω_gnc * z 0) (χ (z 2, z 3))) D_χ :=
        (contDiff_rotZ3_uncurry.comp_contDiffOn
          (hθ.prodMk (hχ_sm.comp hπs_sm.contDiffOn fun _ hz => hz.2))).congr fun _ _ => rfl
      have hψ_sm : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z : LegVec4 => Ψ₀ (z 1) (rotZ3 (-Ω_gnc * z 0) (χ (z 2, z 3)))) D_χ :=
        (hΨ₀_sm.comp
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).contDiff.contDiffOn).prodMk hrot_sm)
          fun z hz =>
            ⟨⟨by dsimp only [ContinuousLinearMap.proj_apply]
                 linarith [(abs_lt.mp hz.1).1, hr₁_pos, hr₁_le],
              by dsimp only [ContinuousLinearMap.proj_apply]
                 linarith [(abs_lt.mp hz.1).2, hr₁_pos, hr₁_le]⟩,
              hrot_O (-Ω_gnc * z 0) (hχ_O (z 2, z 3) hz.2)⟩).congr fun _ _ => rfl
      exact hψ_sm.add
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff.contDiffOn).smul
          (contDiffOn_const (c := basisVec4 0)))
    exact toLeg4.contDiff.comp_contDiffOn hcor_sm
  have hcor_eq_flow : ∀ z ∈ D_χ,
      corotChartMap4 Ψ₀ χ Ω_gnc z =
        stationaryFlow4 (z 0) (ΦZ_gnc (-Ω_gnc * z 0) (Ψ₀ (z 1) (χ (z 2, z 3)))) := by
    intro z hz
    unfold corotChartMap4
    rw [hΨ₀_eq (-Ω_gnc * z 0) (z 1)
      ⟨by linarith [(abs_lt.mp hz.1).1, hr₁_pos, hr₁_le],
       by linarith [(abs_lt.mp hz.1).2, hr₁_pos, hr₁_le]⟩
      (χ (z 2, z 3)) (hχ_O (z 2, z 3) hz.2)]
  have hcor_maps : ∀ z ∈ D_χ,
      corotChartMap4 Ψ₀ χ Ω_gnc z ∈ boostedSubcollar4 U r_fn r₁ ∧
      r_fn (corotChartMap4 Ψ₀ χ Ω_gnc z) = z 1 := by
    intro z hz
    have hr0_z : z 1 ∈ Ioo (-r₀) r₀ :=
      ⟨by linarith [(abs_lt.mp hz.1).1, hr₁_pos, hr₁_le],
       by linarith [(abs_lt.mp hz.1).2, hr₁_pos, hr₁_le]⟩
    have hx0_U1 : Ψ₀ (z 1) (χ (z 2, z 3)) ∈ boostedSubcollar4 U r_fn r₁ := by
      refine ⟨hΨ₀_U (z 1) hr0_z (χ (z 2, z 3)) (hχ_O (z 2, z 3) hz.2), ?_⟩
      rw [hΨ₀_rf (z 1) hr0_z (χ (z 2, z 3)) (hχ_O (z 2, z 3) hz.2)]
      exact lt_trans hz.1 (by linarith)
    rw [hcor_eq_flow z hz]
    have hx1_U1 : ΦZ_gnc (-Ω_gnc * z 0) (Ψ₀ (z 1) (χ (z 2, z 3))) ∈ boostedSubcollar4 U r_fn r₁ :=
      hFlow₁.flow_mapsTo (-Ω_gnc * z 0) hx0_U1
    refine ⟨hFlow₁.stationary_invariant (z 0) hx1_U1, ?_⟩
    rw [hrf_ΦT (z 0) _ hx1_U1.1, hrf_ΦZ (-Ω_gnc * z 0) _ hx0_U1.1,
        hΨ₀_rf (z 1) hr0_z (χ (z 2, z 3)) (hχ_O (z 2, z 3) hz.2)]
  have hpd_zeros : ∀ w ∈ D_χ,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 G w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 G w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 F w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 h₁ w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 h₂ w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 g₁₁ w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 g₁₂ w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 g₂₂ w = 0 := by
    intro w _
    have hb0 : ∀ t : ℝ, ∀ i : Fin 4, i ≠ 0 →
        (w + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 0) i = w i := by
      intro t i hi
      change w i + t * (if i = 0 then (1 : ℝ) else 0) = w i
      simp only [hi, ↓reduceIte, mul_zero, add_zero]
    have hb1 : ∀ t : ℝ, ∀ i : Fin 4, i ≠ 1 →
        (w + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 1) i = w i := by
      intro t i hi
      change w i + t * (if i = 1 then (1 : ℝ) else 0) = w i
      simp only [hi, ↓reduceIte, mul_zero, add_zero]
    refine ⟨leg_pderiv4_eq_zero_of_const_along fun t => by
        dsimp only [G]; rw [hb0 t 2 (by decide), hb0 t 3 (by decide)],
      leg_pderiv4_eq_zero_of_const_along fun t => by
        dsimp only [G]; rw [hb1 t 2 (by decide), hb1 t 3 (by decide)],
      leg_pderiv4_eq_zero_of_const_along fun t => by
        dsimp only [F]; rw [hb0 t 1 (by decide), hb0 t 2 (by decide), hb0 t 3 (by decide)],
      leg_pderiv4_eq_zero_of_const_along fun t => by
        dsimp only [h₁]; rw [hb0 t 1 (by decide), hb0 t 2 (by decide), hb0 t 3 (by decide)],
      leg_pderiv4_eq_zero_of_const_along fun t => by
        dsimp only [h₂]; rw [hb0 t 1 (by decide), hb0 t 2 (by decide), hb0 t 3 (by decide)],
      leg_pderiv4_eq_zero_of_const_along fun t => by
        dsimp only [g₁₁, g_bil, Function.comp_apply, π_rs]
        rw [hb0 t 1 (by decide), hb0 t 2 (by decide), hb0 t 3 (by decide)],
      leg_pderiv4_eq_zero_of_const_along fun t => by
        dsimp only [g₁₂, g_bil, Function.comp_apply, π_rs]
        rw [hb0 t 1 (by decide), hb0 t 2 (by decide), hb0 t 3 (by decide)],
      leg_pderiv4_eq_zero_of_const_along fun t => by
        dsimp only [g₂₂, g_bil, Function.comp_apply, π_rs]
        rw [hb0 t 1 (by decide), hb0 t 2 (by decide), hb0 t 3 (by decide)]⟩
  -- Columns of `jacobianMat4 Φ_leg ![0, r, s₁, s₂]`
  have hJ_cols : ∀ r s₁ s₂ : ℝ, ![0, r, s₁, s₂] ∈ D_χ → ∀ μ : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg ![0, r, s₁, s₂] μ 0 =
        K (Ψ₀ r (χ (s₁, s₂))) μ ∧
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg ![0, r, s₁, s₂] μ 1 =
        Γ_DL (Ψ₀ 0 (χ (s₁, s₂))) * L₀ (Ψ₀ r (χ (s₁, s₂))) μ ∧
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg ![0, r, s₁, s₂] μ 2 =
        (fderiv ℝ (Ψ₀ r) (χ (s₁, s₂)) (fderiv ℝ χ (s₁, s₂) (1, 0))) μ ∧
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg ![0, r, s₁, s₂] μ 3 =
        (fderiv ℝ (Ψ₀ r) (χ (s₁, s₂)) (fderiv ℝ χ (s₁, s₂) (0, 1))) μ := by
    intro r s₁ s₂ hz μ
    let z₀ : LegVec4 := ![0, r, s₁, s₂]
    let q : Vec3 := χ (s₁, s₂)
    have hq_O : q ∈ O_S2 := hχ_O (s₁, s₂) hz.2
    have hr9 : r ∈ Ioo (-(r₁ / 9)) (r₁ / 9) := abs_lt.mp hz.1
    have hr0_m : r ∈ Ioo (-r₀) r₀ :=
      ⟨by linarith [hr9.1, hr₁_pos, hr₁_le],
       by linarith [hr9.2, hr₁_pos, hr₁_le]⟩
    have hxU : Ψ₀ r q ∈ U := hΨ₀_U r hr0_m q hq_O
    have hΦμ_d : DifferentiableAt ℝ (fun w : LegVec4 => Φ_leg w μ) z₀ :=
      ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff.comp_contDiffOn hΦ_sm).contDiffAt
        (hD_open.mem_nhds hz)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hcol_via_curve : ∀ (a : Fin 4) {d : ℝ},
        HasDerivAt (fun t : ℝ => Φ_leg (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 a) μ)
          d 0 →
        TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg z₀ μ a = d := by
      intro a d hcd
      have hγ : HasDerivAt
          (fun t : ℝ => z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 a)
          (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 a) 0 := by
        have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const
          (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 a)).const_add z₀
        simpa only [one_smul] using h1
      have h0 : z₀ + (0 : ℝ) • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 a = z₀ := by
        rw [zero_smul, add_zero]
      have hAt : HasFDerivAt (fun w => Φ_leg w μ) (fderiv ℝ (fun w => Φ_leg w μ) z₀)
          (z₀ + (0 : ℝ) • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 a) := by
        rw [h0]; exact hΦμ_d.hasFDerivAt
      change HasDerivAt
        ((fun w => Φ_leg w μ) ∘
          (fun t : ℝ => z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 a)) d 0 at hcd
      exact (hAt.comp_hasDerivAt 0 hγ).unique hcd
    have hΨr_d : DifferentiableAt ℝ (Ψ₀ r) q :=
      (((hΨ₀_sm.contDiffAt (hOpenP0.mem_nhds ⟨hr0_m, hq_O⟩)).of_le (by norm_num)).differentiableAt
        one_ne_zero).comp q (hasFDerivAt_prodMk_right (𝕜 := ℝ) r q).differentiableAt
    have hχ_d : DifferentiableAt ℝ χ (s₁, s₂) :=
      ((hχ_sm.contDiffAt (hU₂_open.mem_nhds hz.2)).of_le (by norm_num)).differentiableAt one_ne_zero
    refine ⟨hcol_via_curve 0 ?_, hcol_via_curve 1 ?_, hcol_via_curve 2 ?_, hcol_via_curve 3 ?_⟩
    · have hfn : (fun t : ℝ =>
          Φ_leg (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 0) μ) =
          fun t : ℝ => ΦZ_gnc (-Ω_gnc * t) (Ψ₀ r q) μ + t * (basisVec4 0 μ) := by
        ext t
        have hc0 : (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 0) 0 = t := by
          change (0 : ℝ) + t * 1 = t; ring
        have hc1 : (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 0) 1 = r := by
          change r + t * 0 = r; ring
        have hc2 : (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 0) 2 = s₁ := by
          change s₁ + t * 0 = s₁; ring
        have hc3 : (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 0) 3 = s₂ := by
          change s₂ + t * 0 = s₂; ring
        dsimp only [Φ_leg, Function.comp_apply, corotChartMap4, stationaryFlow4]
        rw [toLeg4_apply, hc0, hc1, hc2, hc3]
        change (Ψ₀ r (rotZ3 (-Ω_gnc * t) q) + t • basisVec4 0) μ = _
        rw [← hΨ₀_eq (-Ω_gnc * t) r hr0_m q hq_O]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hfn]
      have hdZ : HasDerivAt (fun t : ℝ => ΦZ_gnc (-Ω_gnc * t) (Ψ₀ r q) μ)
          (Z_gnc (Ψ₀ r q) μ * (-Ω_gnc)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => -Ω_gnc * t) (-Ω_gnc) 0 := by
          have h1 := (hasDerivAt_id' (0 : ℝ)).const_mul (-Ω_gnc)
          simpa only [mul_one] using h1
        have h00 : -Ω_gnc * (0 : ℝ) = 0 := mul_zero _
        have hAt : HasDerivAt (fun θ => ΦZ_gnc θ (Ψ₀ r q) μ) (Z_gnc (Ψ₀ r q) μ) (-Ω_gnc * 0) := by
          rw [h00]; exact hΦZ_gen (Ψ₀ r q) hxU μ
        exact hAt.comp 0 hlin
      have hdT : HasDerivAt (fun t : ℝ => t * (basisVec4 0 μ)) (basisVec4 0 μ) 0 := by
        have h1 := (hasDerivAt_id' (0 : ℝ)).mul_const (basisVec4 0 μ)
        simpa only [one_mul] using h1
      convert hdZ.add hdT using 1
      dsimp only [K, collarHorizonGen4, stationaryVec4]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · have hfn : (fun t : ℝ =>
          Φ_leg (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 1) μ) =
          fun t : ℝ => Ψ₀ (r + t) q μ := by
        ext t
        have hc0 : (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 1) 0 = 0 := by
          change (0 : ℝ) + t * 0 = 0; ring
        have hc1 : (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 1) 1 = r + t := by
          change r + t * 1 = r + t; ring
        have hc2 : (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 1) 2 = s₁ := by
          change s₁ + t * 0 = s₁; ring
        have hc3 : (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 1) 3 = s₂ := by
          change s₂ + t * 0 = s₂; ring
        dsimp only [Φ_leg, Function.comp_apply, corotChartMap4, stationaryFlow4]
        rw [toLeg4_apply, hc0, hc1, hc2, hc3, mul_zero, rotZ3_zero, zero_smul, add_zero]
      rw [hfn]
      have hdΨ := hΨ₀_deriv r hr0_m q hq_O
      have hd_μ : HasDerivAt (fun s : ℝ => (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ) (Ψ₀ s q))
          (Γ_DL (Ψ₀ 0 q) * L₀ (Ψ₀ r q) μ) r := by
        have h1 := (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r hdΨ
        have hval : (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) =
            Γ_DL (Ψ₀ 0 q) * L₀ (Ψ₀ r q) μ := by
          change (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) μ = _
          simp only [PiLp.smul_apply, smul_eq_mul]
        rwa [hval] at h1
      have hlin : HasDerivAt (fun t : ℝ => r + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add r
      have hr0_add : r + (0 : ℝ) = r := add_zero r
      have hAt : HasDerivAt (fun s : ℝ => (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ) (Ψ₀ s q))
          (Γ_DL (Ψ₀ 0 q) * L₀ (Ψ₀ r q) μ) (r + 0) := by
        rw [hr0_add]; exact hd_μ
      convert hAt.comp 0 hlin using 1
      · rfl
      · dsimp only [q]; ring
    · have hfn : (fun t : ℝ =>
          Φ_leg (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 2) μ) =
          fun t : ℝ => Ψ₀ r (χ (s₁ + t, s₂)) μ := by
        ext t
        have hc0 : (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 2) 0 = 0 := by
          change (0 : ℝ) + t * 0 = 0; ring
        have hc1 : (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 2) 1 = r := by
          change r + t * 0 = r; ring
        have hc2 : (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 2) 2 = s₁ + t := by
          change s₁ + t * 1 = s₁ + t; ring
        have hc3 : (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 2) 3 = s₂ := by
          change s₂ + t * 0 = s₂; ring
        dsimp only [Φ_leg, Function.comp_apply, corotChartMap4, stationaryFlow4]
        rw [toLeg4_apply, hc0, hc1, hc2, hc3, mul_zero, rotZ3_zero, zero_smul, add_zero]
      rw [hfn]
      have hγ2 : HasDerivAt (fun t : ℝ => (s₁ + t, s₂)) (1, 0) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).const_add s₁).prodMk (hasDerivAt_const (0 : ℝ) s₂)
      have hs0 : (s₁ + (0 : ℝ), s₂) = (s₁, s₂) := by simp only [add_zero]
      have hAtχ : HasFDerivAt χ (fderiv ℝ χ (s₁, s₂)) (s₁ + 0, s₂) := by
        rw [hs0]; exact hχ_d.hasFDerivAt
      have hAtΨ : HasFDerivAt (Ψ₀ r) (fderiv ℝ (Ψ₀ r) q) (χ (s₁ + 0, s₂)) := by
        rw [hs0]; exact hΨr_d.hasFDerivAt
      exact (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hAtΨ.comp_hasDerivAt 0 (hAtχ.comp_hasDerivAt 0 hγ2))
    · have hfn : (fun t : ℝ =>
          Φ_leg (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 3) μ) =
          fun t : ℝ => Ψ₀ r (χ (s₁, s₂ + t)) μ := by
        ext t
        have hc0 : (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 3) 0 = 0 := by
          change (0 : ℝ) + t * 0 = 0; ring
        have hc1 : (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 3) 1 = r := by
          change r + t * 0 = r; ring
        have hc2 : (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 3) 2 = s₁ := by
          change s₁ + t * 0 = s₁; ring
        have hc3 : (z₀ + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 3) 3 = s₂ + t := by
          change s₂ + t * 1 = s₂ + t; ring
        dsimp only [Φ_leg, Function.comp_apply, corotChartMap4, stationaryFlow4]
        rw [toLeg4_apply, hc0, hc1, hc2, hc3, mul_zero, rotZ3_zero, zero_smul, add_zero]
      rw [hfn]
      have hγ3 : HasDerivAt (fun t : ℝ => (s₁, s₂ + t)) (0, 1) 0 :=
        (hasDerivAt_const (0 : ℝ) s₁).prodMk ((hasDerivAt_id' (0 : ℝ)).const_add s₂)
      have hs0 : (s₁, s₂ + (0 : ℝ)) = (s₁, s₂) := by simp only [add_zero]
      have hAtχ : HasFDerivAt χ (fderiv ℝ χ (s₁, s₂)) (s₁, s₂ + 0) := by
        rw [hs0]; exact hχ_d.hasFDerivAt
      have hAtΨ : HasFDerivAt (Ψ₀ r) (fderiv ℝ (Ψ₀ r) q) (χ (s₁, s₂ + 0)) := by
        rw [hs0]; exact hΨr_d.hasFDerivAt
      exact (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hAtΨ.comp_hasDerivAt 0 (hAtχ.comp_hasDerivAt 0 hγ3))
  -- Pullback metric at `![0, r, s₁, s₂] ∈ D_χ`
  have hpb_at_v0 : ∀ r s₁ s₂ : ℝ, ![0, r, s₁, s₂] ∈ D_χ →
      TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg (toLegMetric4 S.g) ![0, r, s₁, s₂] =
        boostedGncMat4 r (G ![0, r, s₁, s₂]) (F ![0, r, s₁, s₂])
          (h₁ ![0, r, s₁, s₂]) (h₂ ![0, r, s₁, s₂])
          (g₁₁ ![0, r, s₁, s₂]) (g₁₂ ![0, r, s₁, s₂]) (g₂₂ ![0, r, s₁, s₂]) := by
    intro r s₁ s₂ hz
    let z₀ : LegVec4 := ![0, r, s₁, s₂]
    let q : Vec3 := χ (s₁, s₂)
    have hq_S2 : q ∈ unitSphere2 := hχ_S2 (s₁, s₂) hz.2
    have hq_O : q ∈ O_S2 := hS2_O hq_S2
    have hr9 : r ∈ Ioo (-(r₁ / 9)) (r₁ / 9) := abs_lt.mp hz.1
    have hr3 : r ∈ Ioo (-(r₁ / 3)) (r₁ / 3) := ⟨by linarith [hr9.1], by linarith [hr9.2]⟩
    have hr0_m : r ∈ Ioo (-r₀) r₀ :=
      ⟨by linarith [hr9.1, hr₁_pos, hr₁_le], by linarith [hr9.2, hr₁_pos, hr₁_le]⟩
    let x : Vec4 := Ψ₀ r q
    have hΦ_z0 : toLeg4.symm (Φ_leg z₀) = x := by
      dsimp only [Φ_leg, Function.comp_apply, z₀, corotChartMap4, stationaryFlow4]
      rw [toLeg4.symm_apply_apply]
      rw [Matrix.cons_val_zero, mul_zero, rotZ3_zero, zero_smul, add_zero]
      rfl
    have hSymm : (S.g x).IsSymm :=
      (S.horizon_data.vacuum.lorentzian x (hU_Ω (hΨ₀_U r hr0_m q hq_O))).isSymm
    have hΓ_eq : Γ_DL (Ψ₀ 0 (χ (s₁, s₂))) = G z₀ := hΓ_nhek q hq_S2
    let V₁ : Vec4 := fderiv ℝ (Ψ₀ r) q (fderiv ℝ χ (s₁, s₂) (1, 0))
    let V₂ : Vec4 := fderiv ℝ (Ψ₀ r) q (fderiv ℝ χ (s₁, s₂) (0, 1))
    have hLV₁ : bilinForm4 (S.g x) (L₀ x) V₁ = 0 :=
      hL₀_orth r hr0_m q hq_O _ (hχ_orth (s₁, s₂) hz.2 (1, 0))
    have hLV₂ : bilinForm4 (S.g x) (L₀ x) V₂ = 0 :=
      hL₀_orth r hr0_m q hq_O _ (hχ_orth (s₁, s₂) hz.2 (0, 1))
    have hKK : quadForm4 (S.g x) (K x) = r ^ 2 * F z₀ := hFK_eq r hr9 q hq_O
    have hKV₁ : bilinForm4 (S.g x) (K x) V₁ = r * h₁ z₀ := hh₁q_eq r hr3 (s₁, s₂) hz.2
    have hKV₂ : bilinForm4 (S.g x) (K x) V₂ = r * h₂ z₀ := hh₂q_eq r hr3 (s₁, s₂) hz.2
    have hsum_bilin : ∀ u v : Vec4,
        (∑ m : Fin 4, ∑ n : Fin 4, u m * S.g x m n * v n) = bilinForm4 (S.g x) u v := by
      intro u v; unfold bilinForm4; simp only [Fin.sum_univ_four]; ring
    ext a b
    rw [TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4_apply]
    dsimp only [toLegMetric4]
    rw [hΦ_z0]
    have hJc := fun μ => hJ_cols r s₁ s₂ hz μ
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        boostedGncMat4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    · simp_rw [fun μ => (hJc μ).1]; rw [hsum_bilin]; exact hKK
    · simp_rw [fun μ => (hJc μ).1, fun ν => (hJc ν).2.1, hΓ_eq]
      have h1 : (∑ m : Fin 4, ∑ n : Fin 4, K x m * S.g x m n * (G z₀ * L₀ x n)) =
          G z₀ * bilinForm4 (S.g x) (K x) (L₀ x) := by
        unfold bilinForm4; simp only [Fin.sum_univ_four]; ring
      rw [h1, hKL₀ r hr0_m q hq_O, mul_one]
    · simp_rw [fun μ => (hJc μ).1, fun ν => (hJc ν).2.2.1]; rw [hsum_bilin]; exact hKV₁
    · simp_rw [fun μ => (hJc μ).1, fun ν => (hJc ν).2.2.2]; rw [hsum_bilin]; exact hKV₂
    · simp_rw [fun μ => (hJc μ).2.1, fun ν => (hJc ν).1, hΓ_eq]
      have h1 : (∑ m : Fin 4, ∑ n : Fin 4, (G z₀ * L₀ x m) * S.g x m n * K x n) =
          G z₀ * bilinForm4 (S.g x) (L₀ x) (K x) := by
        unfold bilinForm4; simp only [Fin.sum_univ_four]; ring
      rw [h1, bilinForm4_symm hSymm, hKL₀ r hr0_m q hq_O, mul_one]
    · simp_rw [fun μ => (hJc μ).2.1, hΓ_eq]
      have h1 : (∑ m : Fin 4, ∑ n : Fin 4, (G z₀ * L₀ x m) * S.g x m n * (G z₀ * L₀ x n)) =
          (G z₀) ^ 2 * quadForm4 (S.g x) (L₀ x) := by
        unfold quadForm4 bilinForm4; simp only [Fin.sum_univ_four]; ring
      rw [h1, hL₀_null x (hΨ₀_U r hr0_m q hq_O), mul_zero]
    · simp_rw [fun μ => (hJc μ).2.1, fun ν => (hJc ν).2.2.1, hΓ_eq]
      have h1 : (∑ m : Fin 4, ∑ n : Fin 4, (G z₀ * L₀ x m) * S.g x m n * V₁ n) =
          G z₀ * bilinForm4 (S.g x) (L₀ x) V₁ := by
        unfold bilinForm4; simp only [Fin.sum_univ_four]; ring
      rw [h1, hLV₁, mul_zero]
    · simp_rw [fun μ => (hJc μ).2.1, fun ν => (hJc ν).2.2.2, hΓ_eq]
      have h1 : (∑ m : Fin 4, ∑ n : Fin 4, (G z₀ * L₀ x m) * S.g x m n * V₂ n) =
          G z₀ * bilinForm4 (S.g x) (L₀ x) V₂ := by
        unfold bilinForm4; simp only [Fin.sum_univ_four]; ring
      rw [h1, hLV₂, mul_zero]
    · simp_rw [fun μ => (hJc μ).2.2.1, fun ν => (hJc ν).1]
      rw [hsum_bilin, bilinForm4_symm hSymm]; exact hKV₁
    · simp_rw [fun μ => (hJc μ).2.2.1, fun ν => (hJc ν).2.1, hΓ_eq]
      have h1 : (∑ m : Fin 4, ∑ n : Fin 4, V₁ m * S.g x m n * (G z₀ * L₀ x n)) =
          G z₀ * bilinForm4 (S.g x) V₁ (L₀ x) := by
        unfold bilinForm4; simp only [Fin.sum_univ_four]; ring
      rw [h1, bilinForm4_symm hSymm, hLV₁, mul_zero]
    · simp_rw [fun μ => (hJc μ).2.2.1]; rw [hsum_bilin]; rfl
    · simp_rw [fun μ => (hJc μ).2.2.1, fun ν => (hJc ν).2.2.2]; rw [hsum_bilin]; rfl
    · simp_rw [fun μ => (hJc μ).2.2.2, fun ν => (hJc ν).1]
      rw [hsum_bilin, bilinForm4_symm hSymm]; exact hKV₂
    · simp_rw [fun μ => (hJc μ).2.2.2, fun ν => (hJc ν).2.1, hΓ_eq]
      have h1 : (∑ m : Fin 4, ∑ n : Fin 4, V₂ m * S.g x m n * (G z₀ * L₀ x n)) =
          G z₀ * bilinForm4 (S.g x) V₂ (L₀ x) := by
        unfold bilinForm4; simp only [Fin.sum_univ_four]; ring
      rw [h1, bilinForm4_symm hSymm, hLV₂, mul_zero]
    · simp_rw [fun μ => (hJc μ).2.2.2, fun ν => (hJc ν).2.2.1]
      rw [hsum_bilin, bilinForm4_symm hSymm]; rfl
    · simp_rw [fun μ => (hJc μ).2.2.2]; rw [hsum_bilin]; rfl
  -- Stationarity `g_L z = g_L ![0, z 1, z 2, z 3]` across all `z ∈ D_χ` via corotating Killing isometry
  have hpb_all : ∀ z ∈ D_χ,
      TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg (toLegMetric4 S.g) z =
        boostedGncMat4 (z 1) (G z) (F z) (h₁ z) (h₂ z) (g₁₁ z) (g₁₂ z) (g₂₂ z) := by
    intro z hz
    let v₀ : ℝ := z 0
    let z_b : LegVec4 := ![0, z 1, z 2, z 3]
    have hzb_D : z_b ∈ D_χ := hz
    let shift0 : LegVec4 → LegVec4 :=
      fun w => w + v₀ • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 0
    have hshift_zb : shift0 z_b = z := by
      ext i; fin_cases i
      · change (0 : ℝ) + v₀ * 1 = z 0; dsimp only [v₀]; ring
      · change z 1 + v₀ * 0 = z 1; ring
      · change z 2 + v₀ * 0 = z 2; ring
      · change z 3 + v₀ * 0 = z 3; ring
    have hshift_d : DifferentiableAt ℝ shift0 z_b :=
      differentiableAt_id.add (differentiableAt_const _)
    have hJ_shift : TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 shift0 z_b = 1 := by
      ext m a
      change (fderiv ℝ
          (fun x : LegVec4 =>
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) m) x +
              (v₀ * TruthMines.DegenerateErgoregionKillingExtension.basisVec4 0 m)) z_b)
          (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 a) =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) m a
      have hd := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) m).hasFDerivAt (x := z_b)).add_const
        (v₀ * TruthMines.DegenerateErgoregionKillingExtension.basisVec4 0 m)).fderiv
      rw [hd]
      change (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 a) m = _
      unfold TruthMines.DegenerateErgoregionKillingExtension.basisVec4
      simp only [Matrix.one_apply]
    let A_corot : Vec4 → Vec4 := fun y => stationaryFlow4 v₀ (ΦZ_gnc (-Ω_gnc * v₀) y)
    let A_L : LegVec4 → LegVec4 := toLeg4 ∘ A_corot ∘ toLeg4.symm
    have hOpenP1 : IsOpen ((Set.univ : Set ℝ) ×ˢ boostedSubcollar4 U r_fn r₁) :=
      isOpen_univ.prod hFlow₁.isOpen_domain
    have hAcor_sm : ContDiffOn ℝ (⊤ : ℕ∞) A_corot (boostedSubcollar4 U r_fn r₁) := by
      have hfl : ContDiffOn ℝ (⊤ : ℕ∞) (ΦZ_gnc (-Ω_gnc * v₀)) (boostedSubcollar4 U r_fn r₁) :=
        hFlow₁.smooth_flow_Z.comp (contDiffOn_const.prodMk contDiffOn_id)
          fun _ hy => ⟨trivial, hy⟩
      unfold A_corot stationaryFlow4
      exact hfl.add contDiffOn_const
    have hzb_U1 : corotChartMap4 Ψ₀ χ Ω_gnc z_b ∈ boostedSubcollar4 U r_fn r₁ :=
      (hcor_maps z_b hzb_D).1
    have hAL_d : DifferentiableAt ℝ A_L (Φ_leg z_b) := by
      have hV1_open : IsOpen (toLeg4 '' boostedSubcollar4 U r_fn r₁) :=
        toLeg4.toHomeomorph.isOpenMap _ hFlow₁.isOpen_domain
      have hpre : toLeg4.symm ⁻¹' boostedSubcollar4 U r_fn r₁ =
          toLeg4 '' boostedSubcollar4 U r_fn r₁ := by
        ext w
        refine ⟨fun hw => ⟨toLeg4.symm w, hw, toLeg4.apply_symm_apply w⟩, ?_⟩
        rintro ⟨y, hy, rfl⟩
        change toLeg4.symm (toLeg4 y) ∈ boostedSubcollar4 U r_fn r₁
        rwa [toLeg4.symm_apply_apply]
      have hAL_cd : ContDiffOn ℝ (⊤ : ℕ∞) A_L (toLeg4 '' boostedSubcollar4 U r_fn r₁) :=
        toLeg4.contDiff.comp_contDiffOn (hAcor_sm.comp toLeg4.symm.contDiff.contDiffOn
          fun w hw => by rwa [← hpre] at hw)
      exact ((hAL_cd.contDiffAt (hV1_open.mem_nhds ⟨_, hzb_U1, rfl⟩)).of_le
        (by norm_num)).differentiableAt one_ne_zero
    have hΦ_d_zb : DifferentiableAt ℝ Φ_leg z_b :=
      ((hΦ_sm.contDiffAt (hD_open.mem_nhds hzb_D)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hΦ_d_z : DifferentiableAt ℝ Φ_leg z :=
      ((hΦ_sm.contDiffAt (hD_open.mem_nhds hz)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hcomp_ev : Φ_leg ∘ shift0 =ᶠ[𝓝 z_b] A_L ∘ Φ_leg := by
      filter_upwards [hD_open.mem_nhds hzb_D] with w hw
      have hsw_D : shift0 w ∈ D_χ := by
        refine ⟨?_, ?_⟩
        · change |w 1 + v₀ * 0| < r₁ / 9; rw [mul_zero, add_zero]; exact hw.1
        · change (w 2 + v₀ * 0, w 3 + v₀ * 0) ∈ U₂; simp only [mul_zero, add_zero]; exact hw.2
      dsimp only [Φ_leg, A_L, Function.comp_apply]
      rw [toLeg4.symm_apply_apply]
      congr 1
      rw [hcor_eq_flow (shift0 w) hsw_D, hcor_eq_flow w hw]
      have hc0 : (shift0 w) 0 = w 0 + v₀ := by change w 0 + v₀ * 1 = w 0 + v₀; ring
      have hc1 : (shift0 w) 1 = w 1 := by change w 1 + v₀ * 0 = w 1; ring
      have hc2 : (shift0 w) 2 = w 2 := by change w 2 + v₀ * 0 = w 2; ring
      have hc3 : (shift0 w) 3 = w 3 := by change w 3 + v₀ * 0 = w 3; ring
      rw [hc0, hc1, hc2, hc3]
      let x₀ := Ψ₀ (w 1) (χ (w 2, w 3))
      have hr0_w : w 1 ∈ Ioo (-r₀) r₀ :=
        ⟨by linarith [(abs_lt.mp hw.1).1, hr₁_pos, hr₁_le],
         by linarith [(abs_lt.mp hw.1).2, hr₁_pos, hr₁_le]⟩
      have hx₀_U1 : x₀ ∈ boostedSubcollar4 U r_fn r₁ := by
        refine ⟨hΨ₀_U (w 1) hr0_w (χ (w 2, w 3)) (hχ_O (w 2, w 3) hw.2), ?_⟩
        rw [hΨ₀_rf (w 1) hr0_w (χ (w 2, w 3)) (hχ_O (w 2, w 3) hw.2)]
        exact lt_trans hw.1 (by linarith)
      have hx₀_U : x₀ ∈ U := hx₀_U1.1
      have hmul_add : -Ω_gnc * (w 0 + v₀) = (-Ω_gnc * v₀) + (-Ω_gnc * w 0) := by ring
      rw [hmul_add, hFlow₁.flow_add (-Ω_gnc * v₀) (-Ω_gnc * w 0) x₀ hx₀_U1]
      have hy₁_U1 : ΦZ_gnc (-Ω_gnc * w 0) x₀ ∈ boostedSubcollar4 U r_fn r₁ :=
        hFlow₁.flow_mapsTo (-Ω_gnc * w 0) hx₀_U1
      have hsf_add : ∀ y : Vec4, stationaryFlow4 (w 0 + v₀) y =
          stationaryFlow4 v₀ (stationaryFlow4 (w 0) y) := fun y => by
        unfold stationaryFlow4; rw [add_smul, add_assoc]
      rw [hsf_add, hFlow₁.flows_commute (w 0) (-Ω_gnc * v₀) _ hy₁_U1]
    have hJ_comp_eq :
        TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (Φ_leg ∘ shift0) z_b =
          TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (A_L ∘ Φ_leg) z_b := by
      ext m a
      change TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a
          (fun w => (Φ_leg ∘ shift0) w m) z_b =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a
          (fun w => (A_L ∘ Φ_leg) w m) z_b
      unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
      have hev_m : (fun w => (Φ_leg ∘ shift0) w m) =ᶠ[𝓝 z_b] fun w => (A_L ∘ Φ_leg) w m :=
        hcomp_ev.mono fun _ hw => congr_arg (fun u : LegVec4 => u m) hw
      rw [hev_m.fderiv_eq]
    have hAcor_iso : ∀ y ∈ boostedSubcollar4 U r_fn r₁,
        pullbackSym2_4 A_corot S.g y = S.g y := by
      intro y hy
      have hy1 : ΦZ_gnc (-Ω_gnc * v₀) y ∈ boostedSubcollar4 U r_fn r₁ :=
        hFlow₁.flow_mapsTo (-Ω_gnc * v₀) hy
      have hΦZ_d : DifferentiableAt ℝ (ΦZ_gnc (-Ω_gnc * v₀)) y :=
        (((hFlow₁.smooth_flow_Z.contDiffAt (hOpenP1.mem_nhds ⟨trivial, hy⟩)).of_le
          (by norm_num)).differentiableAt one_ne_zero).comp y
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) (-Ω_gnc * v₀) y).differentiableAt
      have hsf_d : DifferentiableAt ℝ (stationaryFlow4 v₀) (ΦZ_gnc (-Ω_gnc * v₀) y) :=
        differentiableAt_id.add (differentiableAt_const _)
      have hJ_A : jacobianMat4 A_corot y = jacobianMat4 (ΦZ_gnc (-Ω_gnc * v₀)) y := by
        change jacobianMat4 (stationaryFlow4 v₀ ∘ ΦZ_gnc (-Ω_gnc * v₀)) y = _
        rw [jacobianMat4_comp hsf_d hΦZ_d, (stationaryFlow4_jacobian_and_pullback S v₀).1 _,
            Matrix.one_mul]
      have hg_sf : S.g (A_corot y) = S.g (ΦZ_gnc (-Ω_gnc * v₀) y) := by
        have hpb := (stationaryFlow4_jacobian_and_pullback S v₀).2 _ (hU_Ω hy1.1)
        unfold pullbackSym2_4 at hpb
        rw [(stationaryFlow4_jacobian_and_pullback S v₀).1 _, Matrix.transpose_one,
            Matrix.one_mul, Matrix.mul_one] at hpb
        exact hpb
      unfold pullbackSym2_4
      rw [hJ_A, hg_sf]
      exact hFlow₁.flow_isometry (-Ω_gnc * v₀) y hy
    have hpb_lhs :
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 (Φ_leg ∘ shift0)
          (toLegMetric4 S.g) z_b =
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg (toLegMetric4 S.g) z := by
      have h1 := leg_pullbackSym2_4_comp (g_L := toLegMetric4 S.g)
        (by rwa [hshift_zb]) hshift_d
      rw [h1]
      unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
      rw [hJ_shift, hshift_zb, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hpb_rhs :
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 (A_L ∘ Φ_leg)
          (toLegMetric4 S.g) z_b =
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg (toLegMetric4 S.g) z_b := by
      rw [leg_pullbackSym2_4_comp hAL_d hΦ_d_zb]
      unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
      have hiso_zb :
          TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 A_L (toLegMetric4 S.g)
            (Φ_leg z_b) = toLegMetric4 S.g (Φ_leg z_b) := by
        dsimp only [Φ_leg, Function.comp_apply]
        rw [leg_pullbackSym2_4_toLeg_conj, hAcor_iso _ hzb_U1]
        dsimp only [toLegMetric4]; rw [toLeg4.symm_apply_apply]
      unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 at hiso_zb
      rw [hiso_zb]
    have hpb_eq_mid :
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 (Φ_leg ∘ shift0)
          (toLegMetric4 S.g) z_b =
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 (A_L ∘ Φ_leg)
          (toLegMetric4 S.g) z_b := by
      unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
      rw [hJ_comp_eq, hcomp_ev.eq_of_nhds]
    have hgL_eq :
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg (toLegMetric4 S.g) z =
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg (toLegMetric4 S.g) z_b := by
      rw [← hpb_lhs, hpb_eq_mid, hpb_rhs]
    rw [hgL_eq, hpb_at_v0 (z 1) (z 2) (z 3) hzb_D]
    rfl
  -- Horizon identity `F(0, s) = hNormSq(0, s) - G(0, s)` from `hboost_norm`
  have hF_horizon : ∀ s ∈ U₂,
      0 < g₁₁ ![0, 0, s.1, s.2] * g₂₂ ![0, 0, s.1, s.2] - (g₁₂ ![0, 0, s.1, s.2]) ^ 2 →
      F ![0, 0, s.1, s.2] =
        ((g₂₂ ![0, 0, s.1, s.2] * (h₁ ![0, 0, s.1, s.2]) ^ 2 -
          2 * g₁₂ ![0, 0, s.1, s.2] * h₁ ![0, 0, s.1, s.2] * h₂ ![0, 0, s.1, s.2] +
          g₁₁ ![0, 0, s.1, s.2] * (h₂ ![0, 0, s.1, s.2]) ^ 2) /
         (g₁₁ ![0, 0, s.1, s.2] * g₂₂ ![0, 0, s.1, s.2] - (g₁₂ ![0, 0, s.1, s.2]) ^ 2)) -
        G ![0, 0, s.1, s.2] := by
    intro s hs hΔ0_pos
    let γ : ℝ → LegVec4 := fun r => ![0, r, s.1, s.2]
    have hγ_cont : Continuous γ := by
      rw [continuous_pi_iff]
      intro i; fin_cases i
      · exact continuous_const
      · exact continuous_id'
      · exact continuous_const
      · exact continuous_const
    have hγ0_D : γ 0 ∈ D_χ := by
      refine ⟨?_, hs⟩
      change |(0 : ℝ)| < r₁ / 9; rw [abs_zero]; linarith
    let Δ_fn : ℝ → ℝ := fun r => g₁₁ (γ r) * g₂₂ (γ r) - (g₁₂ (γ r)) ^ 2
    let hN_fn : ℝ → ℝ := fun r =>
      (g₂₂ (γ r) * (h₁ (γ r)) ^ 2 - 2 * g₁₂ (γ r) * h₁ (γ r) * h₂ (γ r) +
        g₁₁ (γ r) * (h₂ (γ r)) ^ 2) / Δ_fn r
    have hca : ∀ {φ : LegVec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) φ D_χ →
        ContinuousAt (fun r => φ (γ r)) 0 := fun hcd =>
      (hcd.continuousOn.continuousAt (hD_open.mem_nhds hγ0_D)).comp hγ_cont.continuousAt
    have hΔ_ca : ContinuousAt Δ_fn 0 :=
      ((hca (hgbil_sm (1, 0) (1, 0))).mul (hca (hgbil_sm (0, 1) (0, 1)))).sub
        ((hca (hgbil_sm (1, 0) (0, 1))).pow 2)
    have hhN_ca : ContinuousAt hN_fn 0 :=
      ((((hca (hgbil_sm (0, 1) (0, 1))).mul ((hca hh₁_sm).pow 2)).sub
        (((continuousAt_const.mul (hca (hgbil_sm (1, 0) (0, 1)))).mul (hca hh₁_sm)).mul (hca hh₂_sm))).add
        ((hca (hgbil_sm (1, 0) (1, 0))).mul ((hca hh₂_sm).pow 2))).div hΔ_ca hΔ0_pos.ne'
    have hΓr_ca : ContinuousAt (fun r : ℝ => Γ_DL (Ψ₀ r (χ s))) 0 := by
      have h0_P : ((0 : ℝ), χ s) ∈ Ioo (-r₀) r₀ ×ˢ O_S2 := ⟨⟨by linarith, hr₀⟩, hχ_O s hs⟩
      have hΨ_ca : ContinuousAt (fun r : ℝ => Ψ₀ r (χ s)) 0 :=
        ContinuousAt.comp (g := Function.uncurry Ψ₀) (f := fun r : ℝ => (r, χ s))
          (hΨ₀_sm.continuousOn.continuousAt (hOpenP0.mem_nhds h0_P))
          (continuousAt_id.prodMk continuousAt_const)
      exact ContinuousAt.comp (g := Γ_DL) (f := fun r : ℝ => Ψ₀ r (χ s))
        (hΓ_sm.continuousOn.continuousAt
          (hOpenU.mem_nhds (hΨ₀_U 0 ⟨by linarith, hr₀⟩ (χ s) (hχ_O s hs)))) hΨ_ca
    have hG0_pos : 0 < G (γ 0) := by dsimp only [G]; positivity
    have hG0_ne : G (γ 0) ≠ 0 := hG0_pos.ne'
    let Q_fn : ℝ → ℝ := fun r =>
      Γ_DL (Ψ₀ r (χ s)) * ((hN_fn r - F (γ r)) / (G (γ 0)) ^ 2) - 1
    have hQ_ca : ContinuousAt Q_fn 0 :=
      (hΓr_ca.mul ((hhN_ca.sub (hca hF_sm)).div_const _)).sub continuousAt_const
    -- Use `Metric.continuousAt_iff` directly on `Δ_fn` and `Q_fn`
    have hQ0 : Q_fn 0 = 0 := by
      by_contra hQ_ne
      have hε_pos : 0 < |Q_fn 0| := abs_pos.mpr hQ_ne
      rcases Metric.continuousAt_iff.mp hΔ_ca (Δ_fn 0 / 2) (half_pos hΔ0_pos) with ⟨δ_Δ, hδΔ_pos, hδΔ⟩
      rcases Metric.continuousAt_iff.mp hQ_ca (|Q_fn 0| / 2) (half_pos hε_pos) with ⟨δ_Q, hδQ_pos, hδQ⟩
      let r_p : ℝ := min (r₁ / 18) (min (δ_Δ / 2) (min (δ_Q / 2) (|Q_fn 0| / (4 * (C_collar + 1)))))
      have hrp_pos : 0 < r_p :=
        lt_min (by linarith) (lt_min (half_pos hδΔ_pos)
          (lt_min (half_pos hδQ_pos) (div_pos hε_pos (by positivity))))
      have hrp_ne : r_p ≠ 0 := hrp_pos.ne'
      have hγr_D : γ r_p ∈ D_χ := by
        refine ⟨?_, hs⟩
        change |r_p| < r₁ / 9
        rw [abs_of_pos hrp_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hdr_Δ : dist r_p 0 < δ_Δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hrp_pos]
        exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hδΔ_pos)
      have hdr_Q : dist r_p 0 < δ_Q := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hrp_pos]
        exact lt_of_le_of_lt (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_left _ _))) (half_lt_self hδQ_pos)
      have hΔr_pos : 0 < Δ_fn r_p := by
        have hd := hδΔ hdr_Δ
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).1]
      have hQr_dist : |Q_fn r_p - Q_fn 0| < |Q_fn 0| / 2 := by
        simpa only [Real.dist_eq] using hδQ hdr_Q
      -- Relate `Q_fn r_p` to `hboost_norm` at `x_p = Ψ₀ r_p (χ s)`
      let x_p : Vec4 := Ψ₀ r_p (χ s)
      have hcor_rp : corotChartMap4 Ψ₀ χ Ω_gnc (γ r_p) = x_p := by
        dsimp only [corotChartMap4, stationaryFlow4, γ, x_p]
        rw [Matrix.cons_val_zero, mul_zero, rotZ3_zero, zero_smul, add_zero]
        rfl
      have hxp_U : x_p ∈ U := by rw [← hcor_rp]; exact (hcor_maps (γ r_p) hγr_D).1.1
      let J_p := TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg (γ r_p)
      let B_p := boostedGncMat4 r_p (G (γ 0)) (F (γ r_p)) (h₁ (γ r_p)) (h₂ (γ r_p))
        (g₁₁ (γ r_p)) (g₁₂ (γ r_p)) (g₂₂ (γ r_p))
      have hG_rp : G (γ r_p) = G (γ 0) := rfl
      have hgram_p : J_p.transpose * S.g x_p * J_p = B_p := by
        have hpb := hpb_all (γ r_p) hγr_D
        unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 toLegMetric4 at hpb
        dsimp only [Φ_leg, Function.comp_apply] at hpb
        rw [toLeg4.symm_apply_apply, hcor_rp, hG_rp] at hpb
        exact hpb
      have hBp_det : B_p.det ≠ 0 := by
        dsimp only [B_p]; rw [boostedGncMat4_det]
        exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hG0_ne)) hΔr_pos.ne'
      have hdf_p : ∀ a : Fin 4, (∑ μ : Fin 4, J_p μ a * pderiv4 μ r_fn x_p) =
          if a = 1 then 1 else 0 := by
        intro a
        have hΦ_d : DifferentiableAt ℝ Φ_leg (γ r_p) :=
          ((hΦ_sm.contDiffAt (hD_open.mem_nhds hγr_D)).of_le (by norm_num)).differentiableAt one_ne_zero
        have hrfL_d : DifferentiableAt ℝ (fun y : LegVec4 => r_fn (toLeg4.symm y)) (Φ_leg (γ r_p)) := by
          have hx_L : Φ_leg (γ r_p) = toLeg4 x_p := by
            dsimp only [Φ_leg, Function.comp_apply]; rw [hcor_rp]
          rw [hx_L]
          exact (((hrf_sm.contDiffAt (hOpenU.mem_nhds hxp_U)).of_le (by norm_num)).differentiableAt
            one_ne_zero).comp (toLeg4 x_p) toLeg4.symm.differentiableAt
        have hcomp := TruthMines.DegenerateErgoregionKillingExtension.pderiv4_comp_vec4 hrfL_d hΦ_d a
        have hev_r1 : (fun w : LegVec4 => r_fn (toLeg4.symm (Φ_leg w))) =ᶠ[𝓝 (γ r_p)]
            fun w : LegVec4 => w 1 := by
          filter_upwards [hD_open.mem_nhds hγr_D] with w hw
          dsimp only [Φ_leg, Function.comp_apply]
          rw [toLeg4.symm_apply_apply]
          exact (hcor_maps w hw).2
        have hp1 : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a
            (fun w : LegVec4 => r_fn (toLeg4.symm (Φ_leg w))) (γ r_p) =
            if a = 1 then 1 else 0 := by
          unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
          rw [hev_r1.fderiv_eq]
          exact leg_pderiv4_coord a 1 (γ r_p)
        change TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a
            (fun w : LegVec4 => r_fn (toLeg4.symm (Φ_leg w))) (γ r_p) = _ at hcomp
        rw [hp1] at hcomp
        rw [← hcomp.symm]
        dsimp only [J_p]
        refine Finset.sum_congr rfl fun μ _ => ?_
        have hx_L : Φ_leg (γ r_p) = toLeg4 x_p := by
          dsimp only [Φ_leg, Function.comp_apply]; rw [hcor_rp]
        rw [hx_L, leg_pderiv4_comp μ r_fn x_p]
        ring
      have hgn_eq := (matrix_gram_inv_and_e1_normSq4 hgram_p hBp_det hdf_p).2.2
      change gradNormSq4 S.g r_fn x_p = B_p⁻¹ 1 1 at hgn_eq
      rw [boostedGncMat4_inv_eq hG0_ne hΔr_pos.ne'] at hgn_eq
      have hB11 : boostedGncInvMat4 r_p (G (γ 0)) (F (γ r_p)) (h₁ (γ r_p)) (h₂ (γ r_p))
          (g₁₁ (γ r_p)) (g₁₂ (γ r_p)) (g₂₂ (γ r_p)) 1 1 =
          (r_p ^ 2 / (G (γ 0)) ^ 2) * (hN_fn r_p - F (γ r_p)) := rfl
      rw [hB11] at hgn_eq
      have hb_p := hboost_norm x_p hxp_U
      have hrfn_p : r_fn x_p = r_p := by
        rw [← hcor_rp]; exact (hcor_maps (γ r_p) hγr_D).2
      rw [hrfn_p, hgn_eq, abs_of_pos hrp_pos] at hb_p
      have hQ_mul : Γ_DL x_p * ((r_p ^ 2 / (G (γ 0)) ^ 2) * (hN_fn r_p - F (γ r_p))) - r_p ^ 2 =
          r_p ^ 2 * Q_fn r_p := by
        dsimp only [Q_fn, x_p]; ring
      rw [hQ_mul, abs_mul, abs_of_pos (sq_pos_of_pos hrp_pos)] at hb_p
      have hQr_le : |Q_fn r_p| ≤ C_collar * r_p := by
        have h1 : r_p ^ 2 * |Q_fn r_p| ≤ r_p ^ 2 * (C_collar * r_p) := by
          calc r_p ^ 2 * |Q_fn r_p| ≤ C_collar * r_p ^ 3 := hb_p
            _ = r_p ^ 2 * (C_collar * r_p) := by ring
        exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hrp_pos)
      have hrp_cap : r_p ≤ |Q_fn 0| / (4 * (C_collar + 1)) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have hCr_lt : C_collar * r_p < |Q_fn 0| / 2 := by
        have hCp : 0 < C_collar + 1 := by linarith only [hCcol]
        have hle1 : C_collar * r_p ≤ (C_collar + 1) * r_p := by
          have hc_le : C_collar ≤ C_collar + 1 := le_add_of_nonneg_right zero_le_one
          exact mul_le_mul_of_nonneg_right hc_le hrp_pos.le
        calc C_collar * r_p ≤ (C_collar + 1) * r_p := hle1
          _ ≤ (C_collar + 1) * (|Q_fn 0| / (4 * (C_collar + 1))) :=
              mul_le_mul_of_nonneg_left hrp_cap hCp.le
          _ = |Q_fn 0| / 4 := by field_simp [hCp.ne']
          _ < |Q_fn 0| / 2 := div_lt_div_of_pos_left hε_pos (by norm_num) (by norm_num)
      have htri : |Q_fn 0| ≤ |Q_fn r_p - Q_fn 0| + |Q_fn r_p| :=
        calc |Q_fn 0| = |(Q_fn 0 - Q_fn r_p) + Q_fn r_p| :=
              congr_arg abs (sub_add_cancel (Q_fn 0) (Q_fn r_p)).symm
          _ ≤ |Q_fn 0 - Q_fn r_p| + |Q_fn r_p| := abs_add_le _ _
          _ = |Q_fn r_p - Q_fn 0| + |Q_fn r_p| :=
              congr_arg (· + |Q_fn r_p|) (abs_sub_comm (Q_fn 0) (Q_fn r_p))
      have hlt_self : |Q_fn 0| < |Q_fn 0| :=
        calc |Q_fn 0| ≤ |Q_fn r_p - Q_fn 0| + |Q_fn r_p| := htri
          _ < |Q_fn 0| / 2 + |Q_fn 0| / 2 :=
              add_lt_add_of_lt_of_le hQr_dist (le_trans hQr_le hCr_lt.le)
          _ = |Q_fn 0| := add_halves _
      exact lt_irrefl _ hlt_self
    dsimp only [Q_fn] at hQ0
    have hγ0_s : ((γ 0) 2, (γ 0) 3) = s := by
      have h2 : (γ 0) 2 = s.1 := rfl
      have h3 : (γ 0) 3 = s.2 := rfl
      rw [h2, h3, Prod.mk.eta]
    have hΓ0_eq : Γ_DL (Ψ₀ 0 (χ s)) = G (γ 0) := by
      rw [hΓ_nhek (χ s) (hχ_S2 s hs)]
      change _ = a₀ ^ 2 * (1 + (χ ((γ 0) 2, (γ 0) 3) 2) ^ 2)
      rw [hγ0_s]
    rw [hΓ0_eq] at hQ0
    have halg : ∀ (A F₀ B : ℝ), B ≠ 0 → B * ((A - F₀) / B ^ 2) - 1 = 0 → F₀ = A - B := by
      intro A F₀ B hB h
      field_simp [hB] at h
      rw [mul_zero] at h
      linarith only [h]
    exact halg (hN_fn 0) (F (γ 0)) (G (γ 0)) hG0_ne hQ0
  refine ⟨G, F, h₁, h₂, g₁₁, g₁₂, g₂₂, hD_open, hΦ_sm, hcor_maps,
    hG_sm, hF_sm, hh₁_sm, hh₂_sm, hgbil_sm (1, 0) (1, 0), hgbil_sm (1, 0) (0, 1),
    hgbil_sm (0, 1) (0, 1), (fun _ _ => rfl), hpd_zeros, hJ_cols, hpb_all, ?_, ?_, hF_horizon⟩
  · intro r s₁ s₂ hz
    have hr9 : r ∈ Ioo (-(r₁ / 9)) (r₁ / 9) := abs_lt.mp hz.1
    have hr3 : r ∈ Ioo (-(r₁ / 3)) (r₁ / 3) := ⟨by linarith [hr9.1], by linarith [hr9.2]⟩
    have hv1 : (![0, r, s₁, s₂] : LegVec4) 1 = r := rfl
    have hv2 : (![0, r, s₁, s₂] : LegVec4) 2 = s₁ := rfl
    have hv3 : (![0, r, s₁, s₂] : LegVec4) 3 = s₂ := rfl
    have hFK_z : F ![0, r, s₁, s₂] = F_K (r, χ (s₁, s₂)) := by
      change F_K ((![0, r, s₁, s₂] : LegVec4) 1,
        χ ((![0, r, s₁, s₂] : LegVec4) 2, (![0, r, s₁, s₂] : LegVec4) 3)) = _
      rw [hv1, hv2, hv3]
    have hh1_z : h₁ ![0, r, s₁, s₂] = h₁_q (r, (s₁, s₂)) := by
      change h₁_q ((![0, r, s₁, s₂] : LegVec4) 1,
        ((![0, r, s₁, s₂] : LegVec4) 2, (![0, r, s₁, s₂] : LegVec4) 3)) = _
      rw [hv1, hv2, hv3]
    have hh2_z : h₂ ![0, r, s₁, s₂] = h₂_q (r, (s₁, s₂)) := by
      change h₂_q ((![0, r, s₁, s₂] : LegVec4) 1,
        ((![0, r, s₁, s₂] : LegVec4) 2, (![0, r, s₁, s₂] : LegVec4) 3)) = _
      rw [hv1, hv2, hv3]
    have hg11_z : g₁₁ ![0, r, s₁, s₂] = g_bil_rs (1, 0) (1, 0) (r, (s₁, s₂)) := by
      change g_bil_rs (1, 0) (1, 0) ((![0, r, s₁, s₂] : LegVec4) 1,
        ((![0, r, s₁, s₂] : LegVec4) 2, (![0, r, s₁, s₂] : LegVec4) 3)) = _
      rw [hv1, hv2, hv3]
    have hg12_z : g₁₂ ![0, r, s₁, s₂] = g_bil_rs (1, 0) (0, 1) (r, (s₁, s₂)) := by
      change g_bil_rs (1, 0) (0, 1) ((![0, r, s₁, s₂] : LegVec4) 1,
        ((![0, r, s₁, s₂] : LegVec4) 2, (![0, r, s₁, s₂] : LegVec4) 3)) = _
      rw [hv1, hv2, hv3]
    have hg22_z : g₂₂ ![0, r, s₁, s₂] = g_bil_rs (0, 1) (0, 1) (r, (s₁, s₂)) := by
      change g_bil_rs (0, 1) (0, 1) ((![0, r, s₁, s₂] : LegVec4) 1,
        ((![0, r, s₁, s₂] : LegVec4) 2, (![0, r, s₁, s₂] : LegVec4) 3)) = _
      rw [hv1, hv2, hv3]
    refine ⟨rfl, ?_, ?_, ?_, hg11_z, hg12_z, hg22_z⟩
    · rw [hFK_z]; exact (hFK_eq r hr9 (χ (s₁, s₂)) (hχ_O (s₁, s₂) hz.2)).symm
    · rw [hh1_z]; exact (hh₁q_eq r hr3 (s₁, s₂) hz.2).symm
    · rw [hh2_z]; exact (hh₂q_eq r hr3 (s₁, s₂) hz.2).symm
  · intro s hs
    have hv1 : (![0, 0, s.1, s.2] : LegVec4) 1 = 0 := rfl
    have hv2 : (![0, 0, s.1, s.2] : LegVec4) 2 = s.1 := rfl
    have hv3 : (![0, 0, s.1, s.2] : LegVec4) 3 = s.2 := rfl
    have hh1_0 : h₁ ![0, 0, s.1, s.2] = h₁_q (0, s) := by
      change h₁_q ((![0, 0, s.1, s.2] : LegVec4) 1,
        ((![0, 0, s.1, s.2] : LegVec4) 2, (![0, 0, s.1, s.2] : LegVec4) 3)) = _
      rw [hv1, hv2, hv3, Prod.mk.eta]
    have hh2_0 : h₂ ![0, 0, s.1, s.2] = h₂_q (0, s) := by
      change h₂_q ((![0, 0, s.1, s.2] : LegVec4) 1,
        ((![0, 0, s.1, s.2] : LegVec4) 2, (![0, 0, s.1, s.2] : LegVec4) 3)) = _
      rw [hv1, hv2, hv3, Prod.mk.eta]
    rw [hh1_0, hh2_0]
    exact ⟨hh₁q_d0 s hs, hh₂q_d0 s hs⟩

/-- Extracts a normalized boosted tangent/null/`T`-orthogonal witness `(c, U₂_v, U₃_v)` with
`c ^ 2 + U₂_v ^ 2 + U₃_v ^ 2 = 1` and `0 ≤ boostedGncHessCubicCoeff ... c U₂_v U₃_v` from any
point `z = ![0, r, s₁, s₂] ∈ D_χ` (`0 < ε_ext * r`) at which `ε_ext * r_fn` fails to be strictly
`T`-null convex. -/
lemma corotChart_nonconvex_witness_at_v0
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {U : Set Vec4} {r_fn : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4}
    {χ : ℝ × ℝ → Vec3} {U₂ : Set (ℝ × ℝ)}
    {Ω_gnc a₀ r₁ ε_ext : ℝ}
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ stationaryCylinder4 S.Ω₃)
    (ha₀ : 0 < a₀)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hrf_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_fn (stationaryFlow4 s x) = r_fn x)
    (hε_cases : ε_ext = 1 ∨ ε_ext = -1)
    {G F h₁ h₂ g₁₁ g₁₂ g₂₂ : LegVec4 → ℝ}
    (hD_open : IsOpen {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (toLeg4 ∘ corotChartMap4 Ψ₀ χ Ω_gnc)
      {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hcor_maps : ∀ z ∈ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂},
      corotChartMap4 Ψ₀ χ Ω_gnc z ∈ boostedSubcollar4 U r_fn r₁ ∧
      r_fn (corotChartMap4 Ψ₀ χ Ω_gnc z) = z 1)
    (hG_sm : ContDiffOn ℝ (⊤ : ℕ∞) G {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hh₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) h₁ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hh₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) h₂ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hg₁₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) g₁₁ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hg₁₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) g₁₂ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hg₂₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) g₂₂ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hG_val : ∀ w ∈ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂},
      G w = a₀ ^ 2 * (1 + (χ (w 2, w 3) 2) ^ 2))
    (hpd_zeros : ∀ w ∈ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂},
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 G w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 G w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 F w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 h₁ w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 h₂ w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 g₁₁ w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 g₁₂ w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 g₂₂ w = 0)
    (hpb_all : ∀ z ∈ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂},
      TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
        (toLeg4 ∘ corotChartMap4 Ψ₀ χ Ω_gnc) (toLegMetric4 S.g) z =
        boostedGncMat4 (z 1) (G z) (F z) (h₁ z) (h₂ z) (g₁₁ z) (g₁₂ z) (g₂₂ z))
    {r s₁ s₂ : ℝ}
    (hz : (![0, r, s₁, s₂] : LegVec4) ∈ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hr_ext : 0 < ε_ext * r)
    (hΔ_pos : 0 < g₁₁ ![0, r, s₁, s₂] * g₂₂ ![0, r, s₁, s₂] - (g₁₂ ![0, r, s₁, s₂]) ^ 2)
    (hnot_conv : ¬ IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun y => ε_ext * r_fn y)
      (Ψ₀ r (χ (s₁, s₂)))) :
    let z : LegVec4 := ![0, r, s₁, s₂]
    let Φ_leg : LegVec4 → LegVec4 := toLeg4 ∘ corotChartMap4 Ψ₀ χ Ω_gnc
    ∃ (c U₂_v U₃_v : ℝ),
      c ^ 2 + U₂_v ^ 2 + U₃_v ^ 2 = 1 ∧
      F z * c ^ 2 + 2 * h₁ z * c * U₂_v + 2 * h₂ z * c * U₃_v +
        g₁₁ z * U₂_v ^ 2 + 2 * g₁₂ z * U₂_v * U₃_v + g₂₂ z * U₃_v ^ 2 = 0 ∧
      (∀ t_vec : LegVec4,
        (∀ μ : Fin 4,
          (∑ a : Fin 4,
            TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg z μ a * t_vec a) =
            (toLeg4 (stationaryVec4 (Ψ₀ r (χ (s₁, s₂))))) μ) →
        TruthMines.DegenerateErgoregionKillingExtension.bilinForm4
          (boostedGncMat4 r (G z) (F z) (h₁ z) (h₂ z) (g₁₁ z) (g₁₂ z) (g₂₂ z))
          t_vec ![c, 0, r * U₂_v, r * U₃_v] = 0) ∧
      0 ≤ boostedGncHessCubicCoeff
        r (G z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 G z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 G z)
        (F z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 F z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 F z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 F z)
        (h₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 h₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₁ z)
        (h₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 h₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₂ z)
        (g₁₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₁₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₁ z)
        (g₁₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₁₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₂ z)
        (g₂₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₂₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₂₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₂₂ z)
        c U₂_v U₃_v := by
  intro z Φ_leg
  let D_χ : Set LegVec4 := {w : LegVec4 | |w 1| < r₁ / 9 ∧ (w 2, w 3) ∈ U₂}
  let x : Vec4 := Ψ₀ r (χ (s₁, s₂))
  have hcor_z : corotChartMap4 Ψ₀ χ Ω_gnc z = x := by
    dsimp only [corotChartMap4, stationaryFlow4, z, x]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, mul_zero, rotZ3_zero, zero_smul, add_zero]
  have hx_U : x ∈ U := by rw [← hcor_z]; exact (hcor_maps z hz).1.1
  have hε_ne : ε_ext ≠ 0 := by rcases hε_cases with h | h <;> linarith
  have hr_ne : r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hr_ext; exact lt_irrefl 0 hr_ext
  have hG_pos : 0 < G z := by rw [hG_val z hz]; positivity
  let f_L : LegVec4 → ℝ := fun y => ε_ext * r_fn (toLeg4.symm y)
  let g_L := toLegMetric4 S.g
  have hnot_L : ¬ TruthMines.DegenerateErgoregionKillingExtension.IsStrictlyTNullConvexAt4
      g_L (toLegVecField4 stationaryVec4) f_L (toLeg4 x) := by
    dsimp only [g_L, f_L]
    have hiff := leg_isStrictlyTNullConvexAt4_iff S.g stationaryVec4 (fun y => ε_ext * r_fn y) x
    rwa [hiff]
  have hΦ_z : Φ_leg z = toLeg4 x := by dsimp only [Φ_leg, Function.comp_apply]; rw [hcor_z]
  have hΦ_d : DifferentiableAt ℝ Φ_leg z :=
    ((hΦ_sm.contDiffAt (hD_open.mem_nhds hz)).of_le (by norm_num)).differentiableAt one_ne_zero
  have hfL_sm : ContDiffOn ℝ 2 f_L (toLeg4 '' U) := by
    have hpre : toLeg4.symm ⁻¹' U = toLeg4 '' U := by
      ext w
      refine ⟨fun hw => ⟨toLeg4.symm w, hw, toLeg4.apply_symm_apply w⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      change toLeg4.symm (toLeg4 y) ∈ U
      rwa [toLeg4.symm_apply_apply]
    exact (contDiffOn_const.mul (hrf_sm.of_le (by norm_num))).comp
      toLeg4.symm.contDiff.contDiffOn fun w hw => by rwa [← hpre] at hw
  have hVU_open : IsOpen (toLeg4 '' U) := toLeg4.toHomeomorph.isOpenMap U hOpenU
  have hfL_d : DifferentiableAt ℝ f_L (Φ_leg z) := by
    rw [hΦ_z]
    exact ((hfL_sm.contDiffAt (hVU_open.mem_nhds ⟨x, hx_U, rfl⟩)).of_le
      one_le_two).differentiableAt one_ne_zero
  have hev_f : (fun w => f_L (Φ_leg w)) =ᶠ[𝓝 z] fun w : LegVec4 => ε_ext * w 1 := by
    filter_upwards [hD_open.mem_nhds hz] with w hw
    dsimp only [f_L, Φ_leg, Function.comp_apply]
    rw [toLeg4.symm_apply_apply, (hcor_maps w hw).2]
  let J := TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg z
  let B := boostedGncMat4 r (G z) (F z) (h₁ z) (h₂ z) (g₁₁ z) (g₁₂ z) (g₂₂ z)
  have hgram : J.transpose * S.g x * J = B := by
    have hpb := hpb_all z hz
    unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 toLegMetric4 at hpb
    change J.transpose * S.g (toLeg4.symm (Φ_leg z)) * J =
      boostedGncMat4 (z 1) (G z) (F z) (h₁ z) (h₂ z) (g₁₁ z) (g₁₂ z) (g₂₂ z) at hpb
    rw [hΦ_z, toLeg4.symm_apply_apply] at hpb
    exact hpb
  have hB_det : B.det ≠ 0 := by
    dsimp only [B]; rw [boostedGncMat4_det]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hG_pos.ne')) hΔ_pos.ne'
  have hJ_det : J.det ≠ 0 := by
    intro h0
    have hd := congr_arg Matrix.det hgram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hd
    exact hB_det hd.symm
  have hJ_unit : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ_det
  -- Verify `dirDeriv4 f_L (toLeg4 x) T = 0` and `df_L (toLeg4 x) ≠ 0` so failure gives a witness vector
  have hTf_0 : TruthMines.DegenerateErgoregionKillingExtension.dirDeriv4 f_L (toLeg4 x)
      (toLegVecField4 stationaryVec4 (toLeg4 x)) = 0 := by
    have hTeq : toLegVecField4 stationaryVec4 (toLeg4 x) = toLeg4 (stationaryVec4 x) := rfl
    rw [hTeq]
    dsimp only [f_L]
    rw [leg_dirDeriv4_comp (fun y => ε_ext * r_fn y) x (stationaryVec4 x)]
    unfold dirDeriv4
    have hb0 : ∀ μ : Fin 4, stationaryVec4 x μ = if μ = 0 then 1 else 0 := by
      intro μ; change (basisVec4 0) μ = _; rw [basisVec4_coord_ite]
    simp_rw [hb0]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, add_zero]
    have hrf_d : DifferentiableAt ℝ (fun y => ε_ext * r_fn y) x :=
      (differentiableAt_const ε_ext).mul
        (((hrf_sm.contDiffAt (hOpenU.mem_nhds hx_U)).of_le (by norm_num)).differentiableAt one_ne_zero)
    have hγ : HasDerivAt (fun t : ℝ => stationaryFlow4 t x) (basisVec4 0) 0 := by
      have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const (basisVec4 0)).const_add x
      simpa only [stationaryFlow4, one_smul] using h1
    have h0s : stationaryFlow4 0 x = x := by simp only [stationaryFlow4, zero_smul, add_zero]
    have hAt : HasFDerivAt (fun y => ε_ext * r_fn y) (fderiv ℝ (fun y => ε_ext * r_fn y) x)
        (stationaryFlow4 0 x) := by rw [h0s]; exact hrf_d.hasFDerivAt
    have hc := hAt.comp_hasDerivAt 0 hγ
    have hfn : ((fun y => ε_ext * r_fn y) ∘ fun t : ℝ => stationaryFlow4 t x) =
        fun _ : ℝ => ε_ext * r_fn x := by
      ext t; dsimp only [Function.comp_apply]; rw [hrf_ΦT t x hx_U]
    rw [hfn] at hc
    exact hc.unique (hasDerivAt_const 0 (ε_ext * r_fn x))
  have hdf_nz : ∃ μ : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ f_L (toLeg4 x) ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 := TruthMines.DegenerateErgoregionKillingExtension.pderiv4_comp_vec4 hfL_d hΦ_d 1
    rw [hΦ_z] at h1
    simp_rw [hall, zero_mul, Finset.sum_const_zero] at h1
    unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4 at h1
    rw [hev_f.fderiv_eq] at h1
    have hpd1 : fderiv ℝ (fun w : LegVec4 => ε_ext * w 1) z
        (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 1) = ε_ext := by
      have hw1 : DifferentiableAt ℝ (fun w : LegVec4 => w 1) z :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).differentiableAt
      rw [fderiv_const_mul hw1 ε_ext, _root_.smul_apply, smul_eq_mul]
      change ε_ext * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 (fun w => w 1) z = _
      rw [leg_pderiv4_coord 1 1 z]
      simp only [↓reduceIte, mul_one]
    rw [hpd1] at h1
    exact hε_ne h1
  unfold TruthMines.DegenerateErgoregionKillingExtension.IsStrictlyTNullConvexAt4 at hnot_L
  have hnot3 : ¬ ∀ v : LegVec4, v ≠ 0 →
      TruthMines.DegenerateErgoregionKillingExtension.dirDeriv4 f_L (toLeg4 x) v = 0 →
      TruthMines.DegenerateErgoregionKillingExtension.quadForm4 (g_L (toLeg4 x)) v = 0 →
      TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 (g_L (toLeg4 x))
        (toLegVecField4 stationaryVec4 (toLeg4 x)) v = 0 →
      TruthMines.DegenerateErgoregionKillingExtension.covHessian4 g_L f_L (toLeg4 x) v v < 0 :=
    fun h3 => hnot_L ⟨hTf_0, hdf_nz, h3⟩
  push Not at hnot3
  rcases hnot3 with ⟨v_L, hv_ne, hv_dd, hv_q, hv_b, hv_hess⟩
  let w₀ : LegVec4 := fun a => ∑ μ : Fin 4, J⁻¹ a μ * v_L μ
  have hJw₀ : (fun μ : Fin 4 => ∑ a : Fin 4, J μ a * w₀ a) = v_L := by
    ext μ
    dsimp only [w₀]
    have hr : (∑ a : Fin 4, J μ a * ∑ ν : Fin 4, J⁻¹ a ν * v_L ν) =
        ∑ ν : Fin 4, (J * J⁻¹) μ ν * v_L ν := by
      simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    rw [hr, Matrix.mul_nonsing_inv J hJ_unit]
    fin_cases μ <;>
      simp only [Matrix.one_apply, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        one_mul, zero_mul, add_zero, zero_add]
  have hw₀_ne : w₀ ≠ 0 := fun h0 => hv_ne (by rw [← hJw₀, h0]; ext μ; simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero])
  have hw₀_1 : w₀ 1 = 0 := by
    have hdd_pb := TruthMines.DegenerateErgoregionKillingExtension.dirDeriv4_pullback hfL_d hΦ_d w₀
    rw [hΦ_z, hJw₀, hv_dd] at hdd_pb
    unfold TruthMines.DegenerateErgoregionKillingExtension.dirDeriv4
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 at hdd_pb
    simp_rw [hev_f.fderiv_eq] at hdd_pb
    have hpd_ε : ∀ a : Fin 4,
        fderiv ℝ (fun w : LegVec4 => ε_ext * w 1) z
          (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 a) =
        if a = 1 then ε_ext else 0 := by
      intro a
      have hw1 : DifferentiableAt ℝ (fun w : LegVec4 => w 1) z :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).differentiableAt
      rw [fderiv_const_mul hw1 ε_ext, _root_.smul_apply, smul_eq_mul]
      change ε_ext * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a (fun w => w 1) z = _
      rw [leg_pderiv4_coord a 1 z]
      split_ifs <;> ring
    simp_rw [hpd_ε] at hdd_pb
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add] at hdd_pb
    exact (mul_eq_zero.mp hdd_pb).resolve_right hε_ne
  let c₀ : ℝ := w₀ 0
  let U₂_0 : ℝ := w₀ 2 / r
  let U₃_0 : ℝ := w₀ 3 / r
  have hw₀_eq : w₀ = ![c₀, 0, r * U₂_0, r * U₃_0] := by
    ext i; fin_cases i
    · rfl
    · exact hw₀_1
    · change w₀ 2 = r * (w₀ 2 / r); field_simp [hr_ne]
    · change w₀ 3 = r * (w₀ 3 / r); field_simp [hr_ne]
  have hnorm_pos : 0 < c₀ ^ 2 + U₂_0 ^ 2 + U₃_0 ^ 2 := by
    by_contra hle; push Not at hle
    have hc0 : c₀ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c₀, sq_nonneg U₂_0, sq_nonneg U₃_0])
    have hu2 : U₂_0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c₀, sq_nonneg U₂_0, sq_nonneg U₃_0])
    have hu3 : U₃_0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c₀, sq_nonneg U₂_0, sq_nonneg U₃_0])
    apply hw₀_ne
    rw [hw₀_eq, hc0, hu2, hu3, mul_zero]
    ext i; fin_cases i <;> rfl
  let N : ℝ := Real.sqrt (c₀ ^ 2 + U₂_0 ^ 2 + U₃_0 ^ 2)
  have hN_pos : 0 < N := Real.sqrt_pos.mpr hnorm_pos
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hN_sq : N ^ 2 = c₀ ^ 2 + U₂_0 ^ 2 + U₃_0 ^ 2 := Real.sq_sqrt hnorm_pos.le
  let c : ℝ := c₀ / N
  let U₂_v : ℝ := U₂_0 / N
  let U₃_v : ℝ := U₃_0 / N
  let w : LegVec4 := ![c, 0, r * U₂_v, r * U₃_v]
  have hw₀_scale : w₀ = N • w := by
    rw [hw₀_eq]
    ext i; fin_cases i <;>
      simp only [w, c, U₂_v, U₃_v, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero] <;>
      field_simp [hN_ne]
  have hunit_3 : c ^ 2 + U₂_v ^ 2 + U₃_v ^ 2 = 1 := by
    dsimp only [c, U₂_v, U₃_v]
    field_simp [hN_ne]
    linarith [hN_sq]
  have hBz : B = boostedGncMat4 (z 1) (G z) (F z) (h₁ z) (h₂ z) (g₁₁ z) (g₁₂ z) (g₂₂ z) := rfl
  -- 1. Boosted null equation
  have hq_B : TruthMines.DegenerateErgoregionKillingExtension.quadForm4 B w₀ = 0 := by
    rw [hBz, ← hpb_all z hz,
        TruthMines.DegenerateErgoregionKillingExtension.quadForm4_pullbackSym2_4 Φ_leg g_L z w₀,
        hΦ_z, hJw₀]
    exact hv_q
  have hnull_eq :
      F z * c ^ 2 + 2 * h₁ z * c * U₂_v + 2 * h₂ z * c * U₃_v +
        g₁₁ z * U₂_v ^ 2 + 2 * g₁₂ z * U₂_v * U₃_v + g₂₂ z * U₃_v ^ 2 = 0 := by
    rw [hw₀_scale] at hq_B
    have hq_exp :
        TruthMines.DegenerateErgoregionKillingExtension.quadForm4 B (N • w) =
          N ^ 2 * r ^ 2 *
            (F z * c ^ 2 + 2 * h₁ z * c * U₂_v + 2 * h₂ z * c * U₃_v +
              g₁₁ z * U₂_v ^ 2 + 2 * g₁₂ z * U₂_v * U₃_v + g₂₂ z * U₃_v ^ 2) := by
      unfold TruthMines.DegenerateErgoregionKillingExtension.quadForm4
        TruthMines.DegenerateErgoregionKillingExtension.bilinForm4
      dsimp only [B, boostedGncMat4, w]
      simp only [Fin.sum_univ_four, Fin.isValue, Pi.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.cons_val']
      ring
    rw [hq_exp] at hq_B
    have hNr_ne : N ^ 2 * r ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hN_ne) (pow_ne_zero 2 hr_ne)
    exact (mul_eq_zero.mp hq_B).resolve_left hNr_ne
  -- 2. Boosted `T`-orthogonality equation
  have hT_orth : ∀ t_vec : LegVec4,
      (∀ μ : Fin 4, (∑ a : Fin 4, J μ a * t_vec a) = (toLeg4 (stationaryVec4 x)) μ) →
      TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 B t_vec w = 0 := by
    intro t_vec ht
    have hb_B : TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 B t_vec w₀ = 0 := by
      rw [hBz, ← hpb_all z hz,
          TruthMines.DegenerateErgoregionKillingExtension.bilinForm4_pullbackSym2_4 Φ_leg g_L z t_vec w₀,
          hΦ_z, hJw₀]
      have ht_eq : (fun k : Fin 4 => ∑ a : Fin 4, J k a * t_vec a) =
          toLegVecField4 stationaryVec4 (toLeg4 x) := by
        ext k; rw [ht k]; rfl
      rw [ht_eq]
      exact hv_b
    rw [hw₀_scale] at hb_B
    have hb_scale :
        TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 B t_vec (N • w) =
          N * TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 B t_vec w := by
      unfold TruthMines.DegenerateErgoregionKillingExtension.bilinForm4
      simp only [Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hb_scale] at hb_B
    exact (mul_eq_zero.mp hb_B).resolve_left hN_ne
  -- 3. Boosted cubic Hessian inequality `0 ≤ boostedGncHessCubicCoeff ...`
  have hmaps_U : MapsTo Φ_leg D_χ (toLeg4 '' U) := fun y hy =>
    ⟨corotChartMap4 Ψ₀ χ Ω_gnc y, (hcor_maps y hy).1.1, rfl⟩
  have hgL_sm : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun y => g_L y p q) (toLeg4 '' U) := by
    have hpre : toLeg4.symm ⁻¹' U = toLeg4 '' U := by
      ext y
      refine ⟨fun hy => ⟨toLeg4.symm y, hy, toLeg4.apply_symm_apply y⟩, ?_⟩
      rintro ⟨u, hu, rfl⟩
      change toLeg4.symm (toLeg4 u) ∈ U
      rwa [toLeg4.symm_apply_apply]
    exact fun p q =>
      (((S.horizon_data.vacuum.smooth p q).mono hU_Ω).of_le (by norm_num)).comp
        toLeg4.symm.contDiff.contDiffOn fun y hy => by rwa [← hpre] at hy
  have hgL_symm : ∀ y ∈ toLeg4 '' U, (g_L y).IsSymm := by
    rintro _ ⟨u, hu, rfl⟩
    dsimp only [g_L, toLegMetric4]; rw [toLeg4.symm_apply_apply]
    exact (S.horizon_data.vacuum.lorentzian u (hU_Ω hu)).isSymm
  have hG_unit : IsUnit (g_L (Φ_leg z)).det := by
    rw [hΦ_z]; dsimp only [g_L, toLegMetric4]; rw [toLeg4.symm_apply_apply]
    exact isUnit_iff_ne_zero.mpr (S.horizon_data.vacuum.lorentzian x (hU_Ω hx_U)).det_neg.ne
  have hcov_pb := TruthMines.DegenerateErgoregionKillingExtension.covHessian4_pullback_on
    hD_open hVU_open hmaps_U (hΦ_sm.of_le (by norm_num)) hgL_sm hgL_symm hfL_sm hz hJ_unit hG_unit
    w₀ w₀
  rw [hΦ_z, hJw₀] at hcov_pb
  have hcov_congr :
      TruthMines.DegenerateErgoregionKillingExtension.covHessian4
        (TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg g_L)
        (fun y => f_L (Φ_leg y)) z w₀ w₀ =
      TruthMines.DegenerateErgoregionKillingExtension.covHessian4
        (TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg g_L)
        (fun y => ε_ext * y 1) z w₀ w₀ := by
    have hpd2 : ∀ a b : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b (fun y => f_L (Φ_leg y))) z =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b (fun y => ε_ext * y 1)) z := by
      intro a b
      have hev1 : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b (fun y => f_L (Φ_leg y)) =ᶠ[𝓝 z]
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b (fun y => ε_ext * y 1) := by
        rw [EventuallyEq, _root_.eventually_nhds_iff] at hev_f ⊢
        rcases hev_f with ⟨W_o, hWo_eq, hWo_open, hz_Wo⟩
        refine ⟨W_o, fun y hy => ?_, hWo_open, hz_Wo⟩
        have hy_ev : (fun u => f_L (Φ_leg u)) =ᶠ[𝓝 y] fun u => ε_ext * u 1 :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨W_o, hWo_open.mem_nhds hy, hWo_eq⟩
        unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
        rw [hy_ev.fderiv_eq]
      change fderiv ℝ (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b (fun y => f_L (Φ_leg y)))
          z (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 a) =
        fderiv ℝ (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b (fun y => ε_ext * y 1))
          z (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 a)
      rw [hev1.fderiv_eq]
    have hpd1 : ∀ c_i : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 c_i (fun y => f_L (Φ_leg y)) z =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 c_i (fun y => ε_ext * y 1) z := by
      intro c_i
      unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
      rw [hev_f.fderiv_eq]
    unfold TruthMines.DegenerateErgoregionKillingExtension.covHessian4
    simp_rw [hpd2, hpd1]
  rw [← hcov_pb, hcov_congr, hw₀_scale] at hv_hess
  have hcov_scale :
      TruthMines.DegenerateErgoregionKillingExtension.covHessian4
        (TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg g_L)
        (fun y => ε_ext * y 1) z (N • w) (N • w) =
      N ^ 2 *
        TruthMines.DegenerateErgoregionKillingExtension.covHessian4
          (TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg g_L)
          (fun y => ε_ext * y 1) z w w := by
    unfold TruthMines.DegenerateErgoregionKillingExtension.covHessian4
    simp only [Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hcov_scale] at hv_hess
  have hw_z1 : w = ![c, 0, z 1 * U₂_v, z 1 * U₃_v] := rfl
  rw [hw_z1,
      leg_covHessian4_boostedGnc_cubic hD_open
        (hG_sm.of_le (by norm_num)) (hF_sm.of_le (by norm_num))
        (hh₁_sm.of_le (by norm_num)) (hh₂_sm.of_le (by norm_num))
        (hg₁₁_sm.of_le (by norm_num)) (hg₁₂_sm.of_le (by norm_num))
        (hg₂₂_sm.of_le (by norm_num))
        (fun u hu => (hpd_zeros u hu).1)
        (fun u hu => (hpd_zeros u hu).2.1)
        (fun u hu => (hpd_zeros u hu).2.2.1)
        (fun u hu => (hpd_zeros u hu).2.2.2.1)
        (fun u hu => (hpd_zeros u hu).2.2.2.2.1)
        (fun u hu => (hpd_zeros u hu).2.2.2.2.2.1)
        (fun u hu => (hpd_zeros u hu).2.2.2.2.2.2.1)
        (fun u hu => (hpd_zeros u hu).2.2.2.2.2.2.2)
        hpb_all hz hG_pos.ne' hΔ_pos.ne' ε_ext c U₂_v U₃_v] at hv_hess
  change 0 ≤ N ^ 2 * ((ε_ext * r ^ 3) *
      boostedGncHessCubicCoeff r (G z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 G z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 G z)
        (F z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 F z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 F z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 F z)
        (h₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 h₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₁ z)
        (h₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 h₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₂ z)
        (g₁₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₁₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₁ z)
        (g₁₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₁₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₂ z)
        (g₂₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₂₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₂₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₂₂ z)
        c U₂_v U₃_v) at hv_hess
  have hfac_pos : 0 < N ^ 2 * (ε_ext * r ^ 3) := by
    have hr3_pos : 0 < ε_ext * r ^ 3 := by
      have h : ε_ext * r ^ 3 = (ε_ext * r) * r ^ 2 := by ring
      rw [h]; exact mul_pos hr_ext (sq_pos_of_ne_zero hr_ne)
    exact mul_pos (sq_pos_of_pos hN_pos) hr3_pos
  have hmul_assoc : N ^ 2 * ((ε_ext * r ^ 3) *
      boostedGncHessCubicCoeff r (G z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 G z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 G z)
        (F z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 F z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 F z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 F z)
        (h₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 h₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₁ z)
        (h₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 h₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₂ z)
        (g₁₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₁₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₁ z)
        (g₁₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₁₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₂ z)
        (g₂₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₂₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₂₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₂₂ z)
        c U₂_v U₃_v) =
      (N ^ 2 * (ε_ext * r ^ 3)) *
      boostedGncHessCubicCoeff r (G z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 G z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 G z)
        (F z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 F z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 F z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 F z)
        (h₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 h₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₁ z)
        (h₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 h₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₂ z)
        (g₁₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₁₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₁ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₁ z)
        (g₁₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₁₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₂ z)
        (g₂₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₂₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₂₂ z)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₂₂ z)
        c U₂_v U₃_v := (mul_assoc _ _ _).symm
  rw [hmul_assoc] at hv_hess
  exact ⟨c, U₂_v, U₃_v, hunit_3, hnull_eq, hT_orth, nonneg_of_mul_nonneg_right hv_hess hfac_pos⟩

/-- Continuity of `Leg.pderiv4 μ φ` on an open set `D` for any `C¹` function `φ`. -/
lemma continuousOn_leg_pderiv4_of_contDiffOn
    {D : Set LegVec4} (hD_open : IsOpen D) {φ : LegVec4 → ℝ}
    (hφ : ContDiffOn ℝ 1 φ D) (μ : Fin 4) :
    ContinuousOn (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ φ) D := by
  have hdf : ContinuousOn (fderiv ℝ φ) D := hφ.continuousOn_fderiv_of_isOpen hD_open le_rfl
  exact (ContinuousLinearMap.apply ℝ ℝ
    (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 μ)).continuous.comp_continuousOn hdf

/-- Sequential limit of `boostedGncHessCubicCoeff` when `r_k → 0`, `G_k → G₀ ≠ 0`,
`g₁₁_k * g₂₂_k - g₁₂_k ^ 2 → Δ₀ ≠ 0`, and all coefficient and direction sequences converge. -/
lemma tendsto_boostedGncHessCubicCoeff_zero
    {α : Type*} {l : Filter α}
    {r G G₂ G₃ F F_r F₂ F₃ h₁ h₁_r h₁_2 h₁_3 h₂ h₂_r h₂_2 h₂_3
     g₁₁ g₁₁_r g₁₁_2 g₁₁_3 g₁₂ g₁₂_r g₁₂_2 g₁₂_3 g₂₂ g₂₂_r g₂₂_2 g₂₂_3
     c U₂ U₃ : α → ℝ}
    {G₀ G₂₀ G₃₀ F₀ F_r₀ F₂₀ F₃₀ h₁₀ h₁_r₀ h₁_2₀ h₁_3₀ h₂₀ h₂_r₀ h₂_2₀ h₂_3₀
     g₁₁₀ g₁₁_r₀ g₁₁_2₀ g₁₁_3₀ g₁₂₀ g₁₂_r₀ g₁₂_2₀ g₁₂_3₀ g₂₂₀ g₂₂_r₀ g₂₂_2₀ g₂₂_3₀
     c₀ U₂₀ U₃₀ : ℝ}
    (hG₀_ne : G₀ ≠ 0) (hΔ₀_ne : g₁₁₀ * g₂₂₀ - g₁₂₀ ^ 2 ≠ 0)
    (hr : Tendsto r l (𝓝 0))
    (hG : Tendsto G l (𝓝 G₀)) (hG₂ : Tendsto G₂ l (𝓝 G₂₀)) (hG₃ : Tendsto G₃ l (𝓝 G₃₀))
    (hF : Tendsto F l (𝓝 F₀)) (hF_r : Tendsto F_r l (𝓝 F_r₀))
    (hF₂ : Tendsto F₂ l (𝓝 F₂₀)) (hF₃ : Tendsto F₃ l (𝓝 F₃₀))
    (hh₁ : Tendsto h₁ l (𝓝 h₁₀)) (hh₁_r : Tendsto h₁_r l (𝓝 h₁_r₀))
    (hh₁_2 : Tendsto h₁_2 l (𝓝 h₁_2₀)) (hh₁_3 : Tendsto h₁_3 l (𝓝 h₁_3₀))
    (hh₂ : Tendsto h₂ l (𝓝 h₂₀)) (hh₂_r : Tendsto h₂_r l (𝓝 h₂_r₀))
    (hh₂_2 : Tendsto h₂_2 l (𝓝 h₂_2₀)) (hh₂_3 : Tendsto h₂_3 l (𝓝 h₂_3₀))
    (hg₁₁ : Tendsto g₁₁ l (𝓝 g₁₁₀)) (hg₁₁_r : Tendsto g₁₁_r l (𝓝 g₁₁_r₀))
    (hg₁₁_2 : Tendsto g₁₁_2 l (𝓝 g₁₁_2₀)) (hg₁₁_3 : Tendsto g₁₁_3 l (𝓝 g₁₁_3₀))
    (hg₁₂ : Tendsto g₁₂ l (𝓝 g₁₂₀)) (hg₁₂_r : Tendsto g₁₂_r l (𝓝 g₁₂_r₀))
    (hg₁₂_2 : Tendsto g₁₂_2 l (𝓝 g₁₂_2₀)) (hg₁₂_3 : Tendsto g₁₂_3 l (𝓝 g₁₂_3₀))
    (hg₂₂ : Tendsto g₂₂ l (𝓝 g₂₂₀)) (hg₂₂_r : Tendsto g₂₂_r l (𝓝 g₂₂_r₀))
    (hg₂₂_2 : Tendsto g₂₂_2 l (𝓝 g₂₂_2₀)) (hg₂₂_3 : Tendsto g₂₂_3 l (𝓝 g₂₂_3₀))
    (hc : Tendsto c l (𝓝 c₀)) (hU₂ : Tendsto U₂ l (𝓝 U₂₀)) (hU₃ : Tendsto U₃ l (𝓝 U₃₀)) :
    Tendsto (fun k =>
      boostedGncHessCubicCoeff
        (r k) (G k) (G₂ k) (G₃ k) (F k) (F_r k) (F₂ k) (F₃ k)
        (h₁ k) (h₁_r k) (h₁_2 k) (h₁_3 k) (h₂ k) (h₂_r k) (h₂_2 k) (h₂_3 k)
        (g₁₁ k) (g₁₁_r k) (g₁₁_2 k) (g₁₁_3 k) (g₁₂ k) (g₁₂_r k) (g₁₂_2 k) (g₁₂_3 k)
        (g₂₂ k) (g₂₂_r k) (g₂₂_2 k) (g₂₂_3 k) (c k) (U₂ k) (U₃ k)) l
      (𝓝 (boostedGncHessCubicCoeff
        0 G₀ G₂₀ G₃₀ F₀ F_r₀ F₂₀ F₃₀
        h₁₀ h₁_r₀ h₁_2₀ h₁_3₀ h₂₀ h₂_r₀ h₂_2₀ h₂_3₀
        g₁₁₀ g₁₁_r₀ g₁₁_2₀ g₁₁_3₀ g₁₂₀ g₁₂_r₀ g₁₂_2₀ g₁₂_3₀
        g₂₂₀ g₂₂_r₀ g₂₂_2₀ g₂₂_3₀ c₀ U₂₀ U₃₀)) := by
  unfold boostedGncHessCubicCoeff
  have hΔ : Tendsto (fun k => g₁₁ k * g₂₂ k - (g₁₂ k) ^ 2) l (𝓝 (g₁₁₀ * g₂₂₀ - g₁₂₀ ^ 2)) :=
    (hg₁₁.mul hg₂₂).sub (hg₁₂.pow 2)
  have h2GΔ_ne : 2 * G₀ * (g₁₁₀ * g₂₂₀ - g₁₂₀ ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hG₀_ne) hΔ₀_ne
  have hhN : Tendsto (fun k =>
      (g₂₂ k * (h₁ k) ^ 2 - 2 * g₁₂ k * h₁ k * h₂ k + g₁₁ k * (h₂ k) ^ 2) /
        (g₁₁ k * g₂₂ k - (g₁₂ k) ^ 2)) l
      (𝓝 ((g₂₂₀ * h₁₀ ^ 2 - 2 * g₁₂₀ * h₁₀ * h₂₀ + g₁₁₀ * h₂₀ ^ 2) /
        (g₁₁₀ * g₂₂₀ - g₁₂₀ ^ 2))) :=
    ((((hg₂₂.mul (hh₁.pow 2)).sub (((tendsto_const_nhds.mul hg₁₂).mul hh₁).mul hh₂)).add
      (hg₁₁.mul (hh₂.pow 2))).div hΔ hΔ₀_ne)
  have hT₀ : Tendsto (fun k =>
      -(1 / G k) * (F₂ k * U₂ k * c k + F₃ k * U₃ k * c k + (U₂ k) ^ 2 * h₁_2 k +
        U₂ k * U₃ k * (h₁_3 k + h₂_2 k) + (U₃ k) ^ 2 * h₂_3 k)) l
      (𝓝 (-(1 / G₀) * (F₂₀ * U₂₀ * c₀ + F₃₀ * U₃₀ * c₀ + U₂₀ ^ 2 * h₁_2₀ +
        U₂₀ * U₃₀ * (h₁_3₀ + h₂_2₀) + U₃₀ ^ 2 * h₂_3₀))) :=
    ((tendsto_const_nhds.div hG hG₀_ne).neg).mul
      ((((((hF₂.mul hU₂).mul hc).add ((hF₃.mul hU₃).mul hc)).add ((hU₂.pow 2).mul hh₁_2)).add
        ((hU₂.mul hU₃).mul (hh₁_3.add hh₂_2))).add ((hU₃.pow 2).mul hh₂_3))
  have hT₁_inner : Tendsto (fun k =>
      F k * (c k) ^ 2 - G₂ k * U₂ k * c k - G₃ k * U₃ k * c k + U₂ k * c k * h₁ k +
        U₃ k * c k * h₂ k +
        (r k / 2) * (F_r k * (c k) ^ 2 + 2 * U₂ k * c k * h₁_r k + 2 * U₃ k * c k * h₂_r k +
          (U₂ k) ^ 2 * g₁₁_r k + 2 * U₂ k * U₃ k * g₁₂_r k + (U₃ k) ^ 2 * g₂₂_r k)) l
      (𝓝 (F₀ * c₀ ^ 2 - G₂₀ * U₂₀ * c₀ - G₃₀ * U₃₀ * c₀ + U₂₀ * c₀ * h₁₀ + U₃₀ * c₀ * h₂₀ +
        (0 / 2) * (F_r₀ * c₀ ^ 2 + 2 * U₂₀ * c₀ * h₁_r₀ + 2 * U₃₀ * c₀ * h₂_r₀ +
          U₂₀ ^ 2 * g₁₁_r₀ + 2 * U₂₀ * U₃₀ * g₁₂_r₀ + U₃₀ ^ 2 * g₂₂_r₀))) :=
    ((((((hF.mul (hc.pow 2)).sub ((hG₂.mul hU₂).mul hc)).sub ((hG₃.mul hU₃).mul hc)).add
      ((hU₂.mul hc).mul hh₁)).add ((hU₃.mul hc).mul hh₂)).add
      ((hr.div_const 2).mul
        (((((((hF_r.mul (hc.pow 2)).add (((tendsto_const_nhds.mul hU₂).mul hc).mul hh₁_r)).add
          (((tendsto_const_nhds.mul hU₃).mul hc).mul hh₂_r)).add ((hU₂.pow 2).mul hg₁₁_r)).add
          (((tendsto_const_nhds.mul hU₂).mul hU₃).mul hg₁₂_r)).add ((hU₃.pow 2).mul hg₂₂_r)))))
  have hT₁ := ((hhN.sub hF).div (hG.pow 2) (pow_ne_zero 2 hG₀_ne)).mul hT₁_inner
  have h2 : Tendsto (fun _ : α => (2 : ℝ)) l (𝓝 (2 : ℝ)) := tendsto_const_nhds
  have h2GΔ : Tendsto (fun k => 2 * G k * (g₁₁ k * g₂₂ k - (g₁₂ k) ^ 2)) l
      (𝓝 (2 * G₀ * (g₁₁₀ * g₂₂₀ - g₁₂₀ ^ 2))) :=
    (h2.mul hG).mul hΔ
  have hT₂ := (((hg₁₂.mul hh₂).sub (hg₂₂.mul hh₁)).div h2GΔ h2GΔ_ne).mul
    (((((((hF₂.mul (hc.pow 2)).sub ((hU₂.pow 2).mul hg₁₁_2)).sub
      (((h2.mul hU₂).mul hU₃).mul hg₁₁_3)).sub
      ((h2.mul (hU₃.pow 2)).mul hg₁₂_3)).add
      ((hU₃.pow 2).mul hg₂₂_2)).sub
      (((h2.mul hU₃).mul hc).mul (hh₁_3.sub hh₂_2))))
  have hT₃ := ((((hg₁₁.mul hh₂).sub (hg₁₂.mul hh₁)).div h2GΔ h2GΔ_ne).neg).mul
    (((((((hF₃.mul (hc.pow 2)).add ((hU₂.pow 2).mul hg₁₁_3)).sub
      ((h2.mul (hU₂.pow 2)).mul hg₁₂_2)).sub
      (((h2.mul hU₂).mul hU₃).mul hg₂₂_2)).add
      (((h2.mul hU₂).mul hc).mul (hh₁_3.sub hh₂_2))).sub
      ((hU₃.pow 2).mul hg₂₂_3)))
  exact ((hT₀.add hT₁).add hT₂).add hT₃

/-- Sequential compactness extraction at `z₀ = ![0, 0, 0, 0] ∈ D_χ` for a sequence of boosted
GNC non-convex points `(r_n, s_n) → (0, (0, 0))` (`0 < ε_ext * r_n`). -/
lemma corotChart_nonconvex_seq_limit_at_origin
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {U : Set Vec4} {Z_gnc : VecField4} {r_fn : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4}
    {χ : ℝ × ℝ → Vec3} {U₂ : Set (ℝ × ℝ)}
    {Ω_gnc a₀ r₁ ε_ext : ℝ}
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ stationaryCylinder4 S.Ω₃)
    (ha₀ : 0 < a₀) (hr₁_pos : 0 < r₁)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hrf_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_fn (stationaryFlow4 s x) = r_fn x)
    (hε_cases : ε_ext = 1 ∨ ε_ext = -1)
    (h0_U₂ : ((0 : ℝ), (0 : ℝ)) ∈ U₂)
    {G F h₁ h₂ g₁₁ g₁₂ g₂₂ : LegVec4 → ℝ}
    (hD_open : IsOpen {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (toLeg4 ∘ corotChartMap4 Ψ₀ χ Ω_gnc)
      {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hcor_maps : ∀ z ∈ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂},
      corotChartMap4 Ψ₀ χ Ω_gnc z ∈ boostedSubcollar4 U r_fn r₁ ∧
      r_fn (corotChartMap4 Ψ₀ χ Ω_gnc z) = z 1)
    (hG_sm : ContDiffOn ℝ (⊤ : ℕ∞) G {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hh₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) h₁ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hh₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) h₂ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hg₁₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) g₁₁ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hg₁₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) g₁₂ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hg₂₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) g₂₂ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hG_val : ∀ w ∈ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂},
      G w = a₀ ^ 2 * (1 + (χ (w 2, w 3) 2) ^ 2))
    (hpd_zeros : ∀ w ∈ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂},
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 G w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 G w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 F w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 h₁ w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 h₂ w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 g₁₁ w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 g₁₂ w = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 g₂₂ w = 0)
    (hpb_all : ∀ z ∈ {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂},
      TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
        (toLeg4 ∘ corotChartMap4 Ψ₀ χ Ω_gnc) (toLegMetric4 S.g) z =
        boostedGncMat4 (z 1) (G z) (F z) (h₁ z) (h₂ z) (g₁₁ z) (g₁₂ z) (g₂₂ z))
    (hΔ0_pos : 0 < g₁₁ ![0, 0, 0, 0] * g₂₂ ![0, 0, 0, 0] - (g₁₂ ![0, 0, 0, 0]) ^ 2)
    {r_seq : ℕ → ℝ} {s_seq : ℕ → ℝ × ℝ}
    (hr_ext : ∀ n : ℕ, 0 < ε_ext * r_seq n)
    (hr_lim : Tendsto r_seq atTop (𝓝 0))
    (hs_lim : Tendsto s_seq atTop (𝓝 ((0 : ℝ), (0 : ℝ))))
    (hz_mem : ∀ n : ℕ,
      (![0, r_seq n, (s_seq n).1, (s_seq n).2] : LegVec4) ∈
        {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂})
    (hnot_seq : ∀ n : ℕ,
      ¬ IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun y => ε_ext * r_fn y)
        (Ψ₀ (r_seq n) (χ (s_seq n)))) :
    let z₀ : LegVec4 := ![0, 0, 0, 0]
    let Φ_leg : LegVec4 → LegVec4 := toLeg4 ∘ corotChartMap4 Ψ₀ χ Ω_gnc
    ∃ (c_star U₂_star U₃_star : ℝ),
      c_star ^ 2 + U₂_star ^ 2 + U₃_star ^ 2 = 1 ∧
      F z₀ * c_star ^ 2 + 2 * h₁ z₀ * c_star * U₂_star + 2 * h₂ z₀ * c_star * U₃_star +
        g₁₁ z₀ * U₂_star ^ 2 + 2 * g₁₂ z₀ * U₂_star * U₃_star + g₂₂ z₀ * U₃_star ^ 2 = 0 ∧
      ((∀ n : ℕ, (s_seq n).2 = 0) →
        (∀ r s₁ : ℝ, (![0, r, s₁, 0] : LegVec4) ∈
            {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂} →
          ∀ μ : Fin 4,
            TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg ![0, r, s₁, 0] μ 0 =
              (stationaryVec4 (Ψ₀ r (χ (s₁, 0))) - Ω_gnc • Z_gnc (Ψ₀ r (χ (s₁, 0)))) μ ∧
            TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg ![0, r, s₁, 0] μ 3 =
              Z_gnc (Ψ₀ r (χ (s₁, 0))) μ) →
        Ω_gnc * (h₂ z₀ * c_star + g₁₂ z₀ * U₂_star + g₂₂ z₀ * U₃_star) = 0) ∧
      0 ≤ boostedGncHessCubicCoeff 0 (G z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 G z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 G z₀)
        (F z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 F z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 F z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 F z₀)
        (h₁ z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 h₁ z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₁ z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₁ z₀)
        (h₂ z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 h₂ z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₂ z₀)
        (g₁₁ z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₁₁ z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₁ z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₁ z₀)
        (g₁₂ z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₁₂ z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₂ z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₂ z₀)
        (g₂₂ z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₂₂ z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₂₂ z₀)
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₂₂ z₀)
        c_star U₂_star U₃_star := by
  intro z₀ Φ_leg
  let D_χ : Set LegVec4 := {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂}
  have hz₀_D : z₀ ∈ D_χ := by
    refine ⟨?_, h0_U₂⟩
    change |(0 : ℝ)| < r₁ / 9; rw [abs_zero]; linarith only [hr₁_pos]
  let z_seq : ℕ → LegVec4 := fun n => ![0, r_seq n, (s_seq n).1, (s_seq n).2]
  have hz_lim : Tendsto z_seq atTop (𝓝 z₀) := by
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · exact tendsto_const_nhds
    · exact hr_lim
    · exact continuous_fst.continuousAt.tendsto.comp hs_lim
    · exact continuous_snd.continuousAt.tendsto.comp hs_lim
  have hcont_at0 : ∀ {φ : LegVec4 → ℝ}, ContinuousOn φ D_χ → ContinuousAt φ z₀ :=
    fun hφ => hφ.continuousAt (hD_open.mem_nhds hz₀_D)
  have hΔ_seq_lim : Tendsto (fun n => g₁₁ (z_seq n) * g₂₂ (z_seq n) - (g₁₂ (z_seq n)) ^ 2)
      atTop (𝓝 (g₁₁ z₀ * g₂₂ z₀ - (g₁₂ z₀) ^ 2)) :=
    (((hcont_at0 hg₁₁_sm.continuousOn).tendsto.comp hz_lim).mul
      ((hcont_at0 hg₂₂_sm.continuousOn).tendsto.comp hz_lim)).sub
      (((hcont_at0 hg₁₂_sm.continuousOn).tendsto.comp hz_lim).pow 2)
  rcases Filter.eventually_atTop.mp (hΔ_seq_lim.eventually (isOpen_Ioi.mem_nhds hΔ0_pos)) with
    ⟨N₀, hN₀_Δ⟩
  have hwit_ex : ∀ m : ℕ,
      let z := z_seq (m + N₀)
      ∃ p : ℝ × (ℝ × ℝ),
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 ∧
        F z * p.1 ^ 2 + 2 * h₁ z * p.1 * p.2.1 + 2 * h₂ z * p.1 * p.2.2 +
          g₁₁ z * p.2.1 ^ 2 + 2 * g₁₂ z * p.2.1 * p.2.2 + g₂₂ z * p.2.2 ^ 2 = 0 ∧
        (∀ t_vec : LegVec4,
          (∀ μ : Fin 4,
            (∑ a : Fin 4,
              TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg z μ a * t_vec a) =
              (toLeg4 (stationaryVec4 (Ψ₀ (r_seq (m + N₀)) (χ (s_seq (m + N₀)))))) μ) →
          TruthMines.DegenerateErgoregionKillingExtension.bilinForm4
            (boostedGncMat4 (r_seq (m + N₀)) (G z) (F z) (h₁ z) (h₂ z) (g₁₁ z) (g₁₂ z) (g₂₂ z))
            t_vec ![p.1, 0, r_seq (m + N₀) * p.2.1, r_seq (m + N₀) * p.2.2] = 0) ∧
        0 ≤ boostedGncHessCubicCoeff (r_seq (m + N₀)) (G z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 G z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 G z)
          (F z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 F z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 F z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 F z)
          (h₁ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 h₁ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₁ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₁ z)
          (h₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 h₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₂ z)
          (g₁₁ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₁₁ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₁ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₁ z)
          (g₁₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₁₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₂ z)
          (g₂₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 g₂₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₂₂ z)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₂₂ z)
          p.1 p.2.1 p.2.2 := by
    intro m
    rcases corotChart_nonconvex_witness_at_v0 S hOpenU hU_Ω ha₀ hrf_sm hrf_ΦT hε_cases
        hD_open hΦ_sm hcor_maps hG_sm hF_sm hh₁_sm hh₂_sm hg₁₁_sm hg₁₂_sm hg₂₂_sm
        hG_val hpd_zeros hpb_all (hz_mem (m + N₀)) (hr_ext (m + N₀))
        (hN₀_Δ (m + N₀) (Nat.le_add_left N₀ m))
        (by rw [Prod.mk.eta]; exact hnot_seq (m + N₀)) with
      ⟨c, U₂_v, U₃_v, h1, h2, h3, h4⟩
    exact ⟨(c, (U₂_v, U₃_v)), h1, h2, (by simpa only [Prod.mk.eta] using h3), h4⟩
  let p_seq : ℕ → ℝ × (ℝ × ℝ) := fun m => Classical.choose (hwit_ex m)
  have hp_spec := fun m => Classical.choose_spec (hwit_ex m)
  let S_3 : Set (ℝ × (ℝ × ℝ)) := {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}
  have hS3_cl : IsClosed S_3 :=
    isClosed_eq
      (((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2)).add
        ((continuous_snd.comp continuous_snd).pow 2))
      continuous_const
  have hS3_cpt : IsCompact S_3 := by
    refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))).of_isClosed_subset hS3_cl ?_
    intro p hp
    change p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 at hp
    refine ⟨⟨by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2],
             by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2]⟩,
            ⟨⟨by nlinarith [sq_nonneg p.1, sq_nonneg p.2.2],
              by nlinarith [sq_nonneg p.1, sq_nonneg p.2.2]⟩,
             ⟨by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1],
              by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]⟩⟩⟩
  obtain ⟨p_star, hp_mem_S3, ψ, hψ_mono, hp_lim⟩ :=
    hS3_cpt.tendsto_subseq (fun m => (hp_spec m).1)
  let idx : ℕ → ℕ := fun k => ψ k + N₀
  have hidx_top : Tendsto idx atTop atTop :=
    (tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop
  have hz_sub_lim : Tendsto (fun k => z_seq (idx k)) atTop (𝓝 z₀) :=
    hz_lim.comp hidx_top
  have hr_sub_lim : Tendsto (fun k => r_seq (idx k)) atTop (𝓝 0) :=
    hr_lim.comp hidx_top
  have hc_lim : Tendsto (fun k => (p_seq (ψ k)).1) atTop (𝓝 p_star.1) :=
    continuous_fst.continuousAt.tendsto.comp hp_lim
  have hU2_lim : Tendsto (fun k => (p_seq (ψ k)).2.1) atTop (𝓝 p_star.2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hp_lim
  have hU3_lim : Tendsto (fun k => (p_seq (ψ k)).2.2) atTop (𝓝 p_star.2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hp_lim
  have hφ_lim : ∀ {φ : LegVec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) φ D_χ →
      Tendsto (fun k => φ (z_seq (idx k))) atTop (𝓝 (φ z₀)) :=
    fun hφ => (hcont_at0 hφ.continuousOn).tendsto.comp hz_sub_lim
  have hpd_lim : ∀ {φ : LegVec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) φ D_χ → ∀ μ : Fin 4,
      Tendsto (fun k => TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ φ (z_seq (idx k)))
        atTop (𝓝 (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ φ z₀)) :=
    fun hφ μ => (hcont_at0 (continuousOn_leg_pderiv4_of_contDiffOn hD_open
      (hφ.of_le (by norm_num)) μ)).tendsto.comp hz_sub_lim
  have hG0_pos : 0 < G z₀ := by rw [hG_val z₀ hz₀_D]; positivity
  refine ⟨p_star.1, p_star.2.1, p_star.2.2, hp_mem_S3, ?_, ?_, ?_⟩
  · have hnull_tend : Tendsto (fun k =>
        F (z_seq (idx k)) * (p_seq (ψ k)).1 ^ 2 +
          2 * h₁ (z_seq (idx k)) * (p_seq (ψ k)).1 * (p_seq (ψ k)).2.1 +
          2 * h₂ (z_seq (idx k)) * (p_seq (ψ k)).1 * (p_seq (ψ k)).2.2 +
          g₁₁ (z_seq (idx k)) * (p_seq (ψ k)).2.1 ^ 2 +
          2 * g₁₂ (z_seq (idx k)) * (p_seq (ψ k)).2.1 * (p_seq (ψ k)).2.2 +
          g₂₂ (z_seq (idx k)) * (p_seq (ψ k)).2.2 ^ 2) atTop
        (𝓝 (F z₀ * p_star.1 ^ 2 + 2 * h₁ z₀ * p_star.1 * p_star.2.1 + 2 * h₂ z₀ * p_star.1 * p_star.2.2 +
          g₁₁ z₀ * p_star.2.1 ^ 2 + 2 * g₁₂ z₀ * p_star.2.1 * p_star.2.2 + g₂₂ z₀ * p_star.2.2 ^ 2)) :=
      (((((((hφ_lim hF_sm).mul (hc_lim.pow 2)).add
        (((tendsto_const_nhds.mul (hφ_lim hh₁_sm)).mul hc_lim).mul hU2_lim)).add
        (((tendsto_const_nhds.mul (hφ_lim hh₂_sm)).mul hc_lim).mul hU3_lim)).add
        ((hφ_lim hg₁₁_sm).mul (hU2_lim.pow 2))).add
        (((tendsto_const_nhds.mul (hφ_lim hg₁₂_sm)).mul hU2_lim).mul hU3_lim)).add
        ((hφ_lim hg₂₂_sm).mul (hU3_lim.pow 2)))
    have hzero_seq : (fun k =>
        F (z_seq (idx k)) * (p_seq (ψ k)).1 ^ 2 +
          2 * h₁ (z_seq (idx k)) * (p_seq (ψ k)).1 * (p_seq (ψ k)).2.1 +
          2 * h₂ (z_seq (idx k)) * (p_seq (ψ k)).1 * (p_seq (ψ k)).2.2 +
          g₁₁ (z_seq (idx k)) * (p_seq (ψ k)).2.1 ^ 2 +
          2 * g₁₂ (z_seq (idx k)) * (p_seq (ψ k)).2.1 * (p_seq (ψ k)).2.2 +
          g₂₂ (z_seq (idx k)) * (p_seq (ψ k)).2.2 ^ 2) = fun _ => (0 : ℝ) :=
      funext fun k => (hp_spec (ψ k)).2.1
    rw [hzero_seq] at hnull_tend
    exact tendsto_nhds_unique hnull_tend tendsto_const_nhds
  · intro hs2_zero hJ03
    have hlin_zero : ∀ k : ℕ,
        r_seq (idx k) * (F (z_seq (idx k)) * (p_seq (ψ k)).1 +
          h₁ (z_seq (idx k)) * (p_seq (ψ k)).2.1 + h₂ (z_seq (idx k)) * (p_seq (ψ k)).2.2) +
          Ω_gnc * (h₂ (z_seq (idx k)) * (p_seq (ψ k)).1 +
            g₁₂ (z_seq (idx k)) * (p_seq (ψ k)).2.1 +
            g₂₂ (z_seq (idx k)) * (p_seq (ψ k)).2.2) = 0 := by
      intro k
      let n := idx k
      have hs_eq : s_seq n = ((s_seq n).1, 0) := Prod.ext rfl (hs2_zero n)
      have hz_eq : z_seq n = ![0, r_seq n, (s_seq n).1, 0] := by
        dsimp only [z_seq]; rw [hs2_zero n]
      have hz_0 : (![0, r_seq n, (s_seq n).1, 0] : LegVec4) ∈ D_χ := by
        rw [← hz_eq]; exact hz_mem n
      have hT_vec : ∀ μ : Fin 4,
          (∑ a : Fin 4,
            TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg (z_seq n) μ a *
              (![1, 0, 0, Ω_gnc] : LegVec4) a) =
            (toLeg4 (stationaryVec4 (Ψ₀ (r_seq n) (χ (s_seq n))))) μ := by
        intro μ
        rw [hz_eq, hs_eq]
        obtain ⟨hJ0, hJ3⟩ := hJ03 (r_seq n) (s_seq n).1 hz_0 μ
        simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mul_one, mul_zero, add_zero]
        rw [hJ0, hJ3, toLeg4_apply]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have horth_k := (hp_spec (ψ k)).2.2.1 ![1, 0, 0, Ω_gnc] hT_vec
      have hexp :
          TruthMines.DegenerateErgoregionKillingExtension.bilinForm4
            (boostedGncMat4 (r_seq n) (G (z_seq n)) (F (z_seq n)) (h₁ (z_seq n)) (h₂ (z_seq n))
              (g₁₁ (z_seq n)) (g₁₂ (z_seq n)) (g₂₂ (z_seq n)))
            ![1, 0, 0, Ω_gnc]
            ![(p_seq (ψ k)).1, 0, r_seq n * (p_seq (ψ k)).2.1, r_seq n * (p_seq (ψ k)).2.2] =
          r_seq n * (r_seq n * (F (z_seq n) * (p_seq (ψ k)).1 +
            h₁ (z_seq n) * (p_seq (ψ k)).2.1 + h₂ (z_seq n) * (p_seq (ψ k)).2.2) +
            Ω_gnc * (h₂ (z_seq n) * (p_seq (ψ k)).1 +
              g₁₂ (z_seq n) * (p_seq (ψ k)).2.1 +
              g₂₂ (z_seq n) * (p_seq (ψ k)).2.2)) := by
        unfold TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 boostedGncMat4
        simp only [Fin.sum_univ_four, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hexp] at horth_k
      have hr_ne : r_seq n ≠ 0 := by
        intro h0
        have hp := hr_ext n
        rw [h0, mul_zero] at hp
        exact lt_irrefl 0 hp
      exact (mul_eq_zero.mp horth_k).resolve_left hr_ne
    have hlin_tend : Tendsto (fun k =>
        r_seq (idx k) * (F (z_seq (idx k)) * (p_seq (ψ k)).1 +
          h₁ (z_seq (idx k)) * (p_seq (ψ k)).2.1 + h₂ (z_seq (idx k)) * (p_seq (ψ k)).2.2) +
          Ω_gnc * (h₂ (z_seq (idx k)) * (p_seq (ψ k)).1 +
            g₁₂ (z_seq (idx k)) * (p_seq (ψ k)).2.1 +
            g₂₂ (z_seq (idx k)) * (p_seq (ψ k)).2.2)) atTop
        (𝓝 (0 * (F z₀ * p_star.1 + h₁ z₀ * p_star.2.1 + h₂ z₀ * p_star.2.2) +
          Ω_gnc * (h₂ z₀ * p_star.1 + g₁₂ z₀ * p_star.2.1 + g₂₂ z₀ * p_star.2.2))) :=
      (hr_sub_lim.mul ((((hφ_lim hF_sm).mul hc_lim).add ((hφ_lim hh₁_sm).mul hU2_lim)).add
        ((hφ_lim hh₂_sm).mul hU3_lim))).add
        (tendsto_const_nhds.mul ((((hφ_lim hh₂_sm).mul hc_lim).add
          ((hφ_lim hg₁₂_sm).mul hU2_lim)).add ((hφ_lim hg₂₂_sm).mul hU3_lim)))
    rw [funext hlin_zero, zero_mul, zero_add] at hlin_tend
    exact (tendsto_nhds_unique hlin_tend tendsto_const_nhds)
  · have hc_tend := tendsto_boostedGncHessCubicCoeff_zero
      hG0_pos.ne' hΔ0_pos.ne' hr_sub_lim
      (hφ_lim hG_sm) (hpd_lim hG_sm 2) (hpd_lim hG_sm 3)
      (hφ_lim hF_sm) (hpd_lim hF_sm 1) (hpd_lim hF_sm 2) (hpd_lim hF_sm 3)
      (hφ_lim hh₁_sm) (hpd_lim hh₁_sm 1) (hpd_lim hh₁_sm 2) (hpd_lim hh₁_sm 3)
      (hφ_lim hh₂_sm) (hpd_lim hh₂_sm 1) (hpd_lim hh₂_sm 2) (hpd_lim hh₂_sm 3)
      (hφ_lim hg₁₁_sm) (hpd_lim hg₁₁_sm 1) (hpd_lim hg₁₁_sm 2) (hpd_lim hg₁₁_sm 3)
      (hφ_lim hg₁₂_sm) (hpd_lim hg₁₂_sm 1) (hpd_lim hg₁₂_sm 2) (hpd_lim hg₁₂_sm 3)
      (hφ_lim hg₂₂_sm) (hpd_lim hg₂₂_sm 1) (hpd_lim hg₂₂_sm 2) (hpd_lim hg₂₂_sm 3)
      hc_lim hU2_lim hU3_lim
    exact ge_of_tendsto' hc_tend fun k => (hp_spec (ψ k)).2.2.2

/-- Meridian reduction via Killing isometries `stationaryFlow4 (-v)` and `ΦZ_gnc (-θ)`: any
point `x ∈ boostedSubcollar4 U r_fn r₁` failing strict `T`-null convexity of `ε_ext * r_fn` shifts
to a meridian point `Ψ₀ (r_fn x) (sphereChart2 y 0)` (`y ∈ Icc (-1) 1`) at the same radius `r_fn x`. -/
lemma meridian_reduction_of_nonconvex_gnc_point
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {U : Set Vec4} {Z_gnc : VecField4} {ΦZ_gnc : ℝ → Vec4 → Vec4}
    {r_fn : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3}
    {r₀ r₁ ε_ext : ℝ}
    (_hOpenU : IsOpen U) (hU_Ω : U ⊆ stationaryCylinder4 S.Ω₃)
    (hr₁_le : r₁ ≤ r₀)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hrf_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_fn (stationaryFlow4 s x) = r_fn x)
    (hrf_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_fn (ΦZ_gnc θ x) = r_fn x)
    (hS2_O : unitSphere2 ⊆ O_S2)
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ_gnc θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hΨ₀_cov : ∀ x ∈ U, ∃ v : ℝ, ∃ q ∈ unitSphere2, stationaryFlow4 v (Ψ₀ (r_fn x) q) = x)
    (hFlow₁ : IsEffectivePeriodicKillingFlow4 S.g stationaryVec4 stationaryFlow4 Z_gnc ΦZ_gnc
      (boostedSubcollar4 U r_fn r₁) S.horizonCylinder)
    {x : Vec4} (hx : x ∈ boostedSubcollar4 U r_fn r₁)
    (hnot_x : ¬ IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun z => ε_ext * r_fn z) x) :
    ∃ y ∈ Icc (-1 : ℝ) 1,
      ¬ IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun z => ε_ext * r_fn z)
        (Ψ₀ (r_fn x) (sphereChart2 y 0)) := by
  let U₁ := boostedSubcollar4 U r_fn r₁
  have hU₁_open : IsOpen U₁ := hFlow₁.isOpen_domain
  have hU₁_Ω : U₁ ⊆ stationaryCylinder4 S.Ω₃ := fun _ hz => hU_Ω hz.1
  have hf_sm : ContDiffOn ℝ 2 (fun z => ε_ext * r_fn z) U₁ :=
    ((contDiffOn_const (c := ε_ext)).mul (hrf_sm.mono fun _ hz => hz.1)).of_le (by norm_num)
  rcases hΨ₀_cov x hx.1 with ⟨v, q, hq_S2, hvq⟩
  rcases sphereChart2_surj_on_unitSphere2 hq_S2 with ⟨y, hy_Icc, θ, _hθ, hq_eq⟩
  let r := r_fn x
  have hr1_abs : |r| < r₁ := hx.2
  have hr0_m : r ∈ Ioo (-r₀) r₀ :=
    ⟨by linarith [(abs_lt.mp hr1_abs).1, hr₁_le], by linarith [(abs_lt.mp hr1_abs).2, hr₁_le]⟩
  have hq0_S2 : sphereChart2 y 0 ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy_Icc 0
  let x₀ : Vec4 := Ψ₀ r (sphereChart2 y 0)
  have hx₀_U₁ : x₀ ∈ U₁ := by
    refine ⟨hΨ₀_U r hr0_m _ (hS2_O hq0_S2), ?_⟩
    rw [hΨ₀_rf r hr0_m _ (hS2_O hq0_S2)]; exact hr1_abs
  have hΦZ_x0 : ΦZ_gnc θ x₀ = Ψ₀ r q := by
    dsimp only [x₀]
    rw [hΨ₀_eq θ r hr0_m _ (hS2_O hq0_S2), rotZ3_sphereChart2, zero_add, hq_eq]
  let x₁ : Vec4 := Ψ₀ r q
  have hx₁_U₁ : x₁ ∈ U₁ := by dsimp only [x₁]; rw [← hΦZ_x0]; exact hFlow₁.flow_mapsTo θ hx₀_U₁
  refine ⟨y, hy_Icc, fun hconv₀ => hnot_x ?_⟩
  -- Step 1: transport `hconv₀` at `x₀` along `ΦZ_gnc θ` (`A := ΦZ_gnc (-θ)` at `x₁`) to `x₁`
  have hΦZ_cd : ∀ α : ℝ, ContDiffOn ℝ 2 (ΦZ_gnc α) U₁ := fun α =>
    (hFlow₁.smooth_flow_Z.comp (contDiffOn_const.prodMk contDiffOn_id)
      fun _ hz => ⟨trivial, hz⟩).of_le (by norm_num)
  have hAx₁ : ΦZ_gnc (-θ) x₁ = x₀ := by
    dsimp only [x₁]
    rw [← hΦZ_x0, ← hFlow₁.flow_add (-θ) θ x₀ hx₀_U₁, neg_add_cancel, hFlow₁.flow_zero x₀ hx₀_U₁]
  have hconv₁ : IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun z => ε_ext * r_fn z) x₁ :=
    isStrictlyTNullConvexAt4_of_isometry_on S hU₁_open hU₁_Ω
      (hFlow₁.flow_mapsTo (-θ)) (hΦZ_cd (-θ)) (hΦZ_cd θ)
      (fun z hz => by
        rw [← hFlow₁.flow_add θ (-θ) z hz, add_neg_cancel, hFlow₁.flow_zero z hz])
      (fun z hz => hFlow₁.flow_isometry (-θ) z hz)
      (fun s z hz => (hFlow₁.flows_commute s (-θ) z hz).symm)
      hf_sm (fun z hz => by rw [hrf_ΦZ (-θ) z hz.1]) hx₁_U₁
      (by rwa [hAx₁])
  -- Step 2: transport `hconv₁` at `x₁` along `stationaryFlow4 v` (`A := stationaryFlow4 (-v)` at `x`) to `x`
  have hsf_cd : ∀ α : ℝ, ContDiffOn ℝ 2 (stationaryFlow4 α) U₁ := fun α => by
    unfold stationaryFlow4; exact contDiffOn_id.add contDiffOn_const
  have hAx : stationaryFlow4 (-v) x = x₁ := by
    dsimp only [x₁]
    rw [← hvq]
    unfold stationaryFlow4
    rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  exact isStrictlyTNullConvexAt4_of_isometry_on S hU₁_open hU₁_Ω
    (hFlow₁.stationary_invariant (-v)) (hsf_cd (-v)) (hsf_cd v)
    (fun z _ => by
      unfold stationaryFlow4
      rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero])
    (fun z hz => (stationaryFlow4_jacobian_and_pullback S (-v)).2 z (hU₁_Ω hz))
    (fun s z _ => by
      unfold stationaryFlow4
      rw [add_assoc, add_assoc, ← add_smul, ← add_smul, add_comm s (-v)])
    hf_sm (fun z hz => by rw [hrf_ΦT (-v) z hz.1]) hx
    (by rwa [hAx])

lemma vec3_eq_of_coords {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Evaluates `fderiv ℝ χ s (1, 0)` and `fderiv ℝ χ s (0, 1)` for a differentiable chart
`χ : ℝ × ℝ → Vec3` directly from 1D coordinate partial derivatives. -/
lemma fderiv_prod2_vec3_of_partial_hasDerivAt
    {χ : ℝ × ℝ → Vec3} {s : ℝ × ℝ} {v₁ v₂ : Vec3}
    (hχ_d : DifferentiableAt ℝ χ s)
    (hv₁0 : HasDerivAt (fun t : ℝ => χ (s.1 + t, s.2) 0) (v₁ 0) 0)
    (hv₁1 : HasDerivAt (fun t : ℝ => χ (s.1 + t, s.2) 1) (v₁ 1) 0)
    (hv₁2 : HasDerivAt (fun t : ℝ => χ (s.1 + t, s.2) 2) (v₁ 2) 0)
    (hv₂0 : HasDerivAt (fun t : ℝ => χ (s.1, s.2 + t) 0) (v₂ 0) 0)
    (hv₂1 : HasDerivAt (fun t : ℝ => χ (s.1, s.2 + t) 1) (v₂ 1) 0)
    (hv₂2 : HasDerivAt (fun t : ℝ => χ (s.1, s.2 + t) 2) (v₂ 2) 0) :
    fderiv ℝ χ s (1, 0) = v₁ ∧ fderiv ℝ χ s (0, 1) = v₂ := by
  let γ₁ : ℝ → ℝ × ℝ := fun t => (s.1 + t, s.2)
  have hγ₁ : HasDerivAt γ₁ (1, 0) 0 := by
    have h1 := (((hasDerivAt_id' (0 : ℝ)).const_add s.1).hasFDerivAt.prodMk
      (hasDerivAt_const (0 : ℝ) s.2).hasFDerivAt).hasDerivAt
    simpa only [γ₁, ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.smulRight_apply, one_smul] using h1
  have h0_1 : γ₁ 0 = s := by dsimp only [γ₁]; rw [add_zero, Prod.mk.eta]
  have hAt1 : HasFDerivAt χ (fderiv ℝ χ s) (γ₁ 0) := by rw [h0_1]; exact hχ_d.hasFDerivAt
  have hc1 : ∀ i : Fin 3,
      HasDerivAt (fun t : ℝ => χ (s.1 + t, s.2) i) ((fderiv ℝ χ s (1, 0)) i) 0 := fun i =>
    (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hAt1.comp_hasDerivAt 0 hγ₁)
  let γ₂ : ℝ → ℝ × ℝ := fun t => (s.1, s.2 + t)
  have hγ₂ : HasDerivAt γ₂ (0, 1) 0 := by
    have h1 := ((hasDerivAt_const (0 : ℝ) s.1).hasFDerivAt.prodMk
      ((hasDerivAt_id' (0 : ℝ)).const_add s.2).hasFDerivAt).hasDerivAt
    simpa only [γ₂, ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.smulRight_apply, one_smul] using h1
  have h0_2 : γ₂ 0 = s := by dsimp only [γ₂]; rw [add_zero, Prod.mk.eta]
  have hAt2 : HasFDerivAt χ (fderiv ℝ χ s) (γ₂ 0) := by rw [h0_2]; exact hχ_d.hasFDerivAt
  have hc2 : ∀ i : Fin 3,
      HasDerivAt (fun t : ℝ => χ (s.1, s.2 + t) i) ((fderiv ℝ χ s (0, 1)) i) 0 := fun i =>
    (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hAt2.comp_hasDerivAt 0 hγ₂)
  exact ⟨vec3_eq_of_coords
      ((hc1 0).deriv.symm.trans hv₁0.deriv)
      ((hc1 1).deriv.symm.trans hv₁1.deriv)
      ((hc1 2).deriv.symm.trans hv₁2.deriv),
    vec3_eq_of_coords
      ((hc2 0).deriv.symm.trans hv₂0.deriv)
      ((hc2 1).deriv.symm.trans hv₂1.deriv)
      ((hc2 2).deriv.symm.trans hv₂2.deriv)⟩

/-- Directional derivative of `φ : LegVec4 → ℝ` along `t ↦ ![0, 0, t * a, t * b]` at `0`. -/
lemma leg_hasDerivAt_plane23_at_origin
    {φ : LegVec4 → ℝ} (hφ_d : DifferentiableAt ℝ φ ![0, 0, 0, 0]) (a b : ℝ) :
    HasDerivAt (fun t : ℝ => φ ![0, 0, t * a, t * b])
      (a * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 φ ![0, 0, 0, 0] +
       b * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 φ ![0, 0, 0, 0]) 0 := by
  let z₀ : LegVec4 := ![0, 0, 0, 0]
  let e₂ : LegVec4 := TruthMines.DegenerateErgoregionKillingExtension.basisVec4 2
  let e₃ : LegVec4 := TruthMines.DegenerateErgoregionKillingExtension.basisVec4 3
  let v : LegVec4 := a • e₂ + b • e₃
  have hv_line : ∀ t : ℝ, (z₀ + t • v : LegVec4) = ![0, 0, t * a, t * b] := by
    intro t; ext i; fin_cases i <;>
      simp only [z₀, v, e₂, e₃, TruthMines.DegenerateErgoregionKillingExtension.basisVec4,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add]
  have hγ : HasDerivAt (fun t : ℝ => z₀ + t • v) v 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z₀
    simpa only [one_smul] using h1
  have h0 : z₀ + (0 : ℝ) • v = z₀ := by rw [zero_smul, add_zero]
  have hAt : HasFDerivAt φ (fderiv ℝ φ z₀) (z₀ + (0 : ℝ) • v) := by
    rw [h0]; exact hφ_d.hasFDerivAt
  have hcomp := hAt.comp_hasDerivAt 0 hγ
  have hfn : (φ ∘ fun t : ℝ => z₀ + t • v) = fun t : ℝ => φ ![0, 0, t * a, t * b] := by
    ext t; dsimp only [Function.comp_apply]; rw [hv_line t]
  rw [hfn] at hcomp
  have hval : fderiv ℝ φ z₀ v =
      a * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 φ z₀ +
      b * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 φ z₀ := by
    dsimp only [v]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  rwa [hval] at hcomp

lemma leg_pderiv4_two_at_origin
    {φ : LegVec4 → ℝ} (hφ_d : DifferentiableAt ℝ φ ![0, 0, 0, 0]) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ => φ ![0, 0, t, 0]) d 0) :
    TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 φ ![0, 0, 0, 0] = d := by
  have h1 := leg_hasDerivAt_plane23_at_origin hφ_d 1 0
  simp only [mul_one, mul_zero, one_mul, zero_mul, add_zero] at h1
  exact h1.deriv.symm.trans hd.deriv

lemma leg_pderiv4_three_at_origin
    {φ : LegVec4 → ℝ} (hφ_d : DifferentiableAt ℝ φ ![0, 0, 0, 0]) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ => φ ![0, 0, 0, t]) d 0) :
    TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 φ ![0, 0, 0, 0] = d := by
  have h1 := leg_hasDerivAt_plane23_at_origin hφ_d 0 1
  simp only [mul_one, mul_zero, one_mul, zero_mul, zero_add] at h1
  exact h1.deriv.symm.trans hd.deriv

/-- Pure rational identity collapsing `boostedGncHessCubicCoeff 0` to `-c_star ^ 2` at any belt
horizon point where `h₁ = h₁_2 = h₁_3 = 0`, `g₁₂ = g₁₂_2 = g₁₂_3 = 0`, all `∂₃` derivatives vanish,
`F₀ = h₂₀ ^ 2 / g₂₂₀ - G₀`, `F₂ = (2 * h₂₀ * h₂_2 * g₂₂₀ - h₂₀ ^ 2 * g₂₂_2) / g₂₂₀ ^ 2 - G₂`, and
`U₃_star = -(h₂₀ / g₂₂₀) * c_star`. -/
lemma boostedGncHessCubicCoeff_belt_eq_neg_sq
    {G₀ G₂ F_r₀ h₁_r₀ h₂₀ h₂_r₀ h₂_2 g₁₁₀ g₁₁_r₀ g₁₁_2 g₁₂_r₀ g₂₂₀ g₂₂_r₀ g₂₂_2
     c_star U₂_star : ℝ}
    (hG₀ : G₀ ≠ 0) (hg₁₁ : g₁₁₀ ≠ 0) (hg₂₂ : g₂₂₀ ≠ 0) :
    boostedGncHessCubicCoeff 0 G₀ G₂ 0
      (h₂₀ ^ 2 / g₂₂₀ - G₀) F_r₀
      ((2 * h₂₀ * h₂_2 * g₂₂₀ - h₂₀ ^ 2 * g₂₂_2) / g₂₂₀ ^ 2 - G₂) 0
      0 h₁_r₀ 0 0 h₂₀ h₂_r₀ h₂_2 0
      g₁₁₀ g₁₁_r₀ g₁₁_2 0 0 g₁₂_r₀ 0 0 g₂₂₀ g₂₂_r₀ g₂₂_2 0
      c_star U₂_star (-(h₂₀ / g₂₂₀) * c_star) = -c_star ^ 2 := by
  unfold boostedGncHessCubicCoeff
  have hΔ : g₁₁₀ * g₂₂₀ - (0 : ℝ) ^ 2 ≠ 0 := by
    rw [ne_eq, sq, mul_zero, sub_zero]; exact mul_ne_zero hg₁₁ hg₂₂
  field_simp [hG₀, hg₁₁, hg₂₂, hΔ]
  ring

/-- Local belt chart domain `{s : ℝ × ℝ | y_star + s.1 ∈ Ioo (-1) 1}` around `y_star ∈ Ioo (-1) 1`. -/
def beltChartDom2 (y_star : ℝ) : Set (ℝ × ℝ) :=
  {s : ℝ × ℝ | y_star + s.1 ∈ Ioo (-1 : ℝ) 1}

/-- Local belt chart `s ↦ sphereChart2 (y_star + s.1) s.2` on `unitSphere2`. -/
def beltChartMap2 (y_star : ℝ) (s : ℝ × ℝ) : Vec3 :=
  sphereChart2 (y_star + s.1) s.2

/-- Smoothness, `unitSphere2` mapping, and partial derivatives of `beltChartMap2 y_star`. -/
lemma beltChart_smooth_and_partials {y_star : ℝ} (hy_star : y_star ∈ Ioo (-1 : ℝ) 1) :
    IsOpen (beltChartDom2 y_star) ∧
    ((0 : ℝ), (0 : ℝ)) ∈ beltChartDom2 y_star ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (beltChartMap2 y_star) (beltChartDom2 y_star) ∧
    (∀ s ∈ beltChartDom2 y_star, beltChartMap2 y_star s ∈ unitSphere2) ∧
    (∀ s ∈ beltChartDom2 y_star,
      let y := y_star + s.1
      let q := beltChartMap2 y_star s
      fderiv ℝ (beltChartMap2 y_star) s (1, 0) =
        mkVec3 (-y * q 0 / (1 - y ^ 2)) (-y * q 1 / (1 - y ^ 2)) 1 ∧
      fderiv ℝ (beltChartMap2 y_star) s (0, 1) =
        mkVec3 (-q 1) (q 0) 0) := by
  have hOpen : IsOpen (beltChartDom2 y_star) :=
    isOpen_Ioo.preimage (continuous_const.add continuous_fst)
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ beltChartDom2 y_star := by
    change y_star + 0 ∈ Ioo (-1 : ℝ) 1; rwa [add_zero]
  have hS2 : ∀ s ∈ beltChartDom2 y_star, beltChartMap2 y_star s ∈ unitSphere2 :=
    fun s hs => sphereChart2_mem_unitSphere2 ⟨hs.1.le, hs.2.le⟩ s.2
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (beltChartMap2 y_star) (beltChartDom2 y_star) := by
    have hy_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ × ℝ => y_star + s.1) (beltChartDom2 y_star) :=
      contDiffOn_const.add contDiff_fst.contDiffOn
    have hrad_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ × ℝ => Real.sqrt (1 - (y_star + s.1) ^ 2))
        (beltChartDom2 y_star) :=
      (contDiffOn_const.sub (hy_sm.pow 2)).sqrt fun s hs => by
        have hpos : 0 < 1 - (y_star + s.1) ^ 2 := by nlinarith only [hs.1, hs.2]
        exact hpos.ne'
    have hcos_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ × ℝ => Real.cos s.2) (beltChartDom2 y_star) :=
      (Real.contDiff_cos.comp contDiff_snd).contDiffOn
    have hsin_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ × ℝ => Real.sin s.2) (beltChartDom2 y_star) :=
      (Real.contDiff_sin.comp contDiff_snd).contDiffOn
    have hfn : beltChartMap2 y_star = fun s : ℝ × ℝ =>
        (Real.sqrt (1 - (y_star + s.1) ^ 2) * Real.cos s.2) • basisVec3 0 +
        (Real.sqrt (1 - (y_star + s.1) ^ 2) * Real.sin s.2) • basisVec3 1 +
        (y_star + s.1) • basisVec3 2 := by
      funext s
      refine vec3_eq_of_coords ?_ ?_ ?_ <;>
        simp only [beltChartMap2, sphereChart2, mkVec3_zero, mkVec3_one, mkVec3_two,
          basisVec3, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
          smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          mul_one, mul_zero, add_zero, zero_add]
    rw [hfn]
    exact ((((hrad_sm.mul hcos_sm).smul contDiffOn_const).add
      ((hrad_sm.mul hsin_sm).smul contDiffOn_const)).add
      (hy_sm.smul contDiffOn_const))
  refine ⟨hOpen, h0_mem, hsm, hS2, fun s hs => ?_⟩
  dsimp only
  let y₀ := y_star + s.1
  let φ₀ := s.2
  have h1_pos : 0 < 1 - y₀ ^ 2 := by nlinarith only [hs.1, hs.2]
  have hsq_pos : 0 < Real.sqrt (1 - y₀ ^ 2) := Real.sqrt_pos.mpr h1_pos
  have hsq_sq : (Real.sqrt (1 - y₀ ^ 2)) ^ 2 = 1 - y₀ ^ 2 := Real.sq_sqrt h1_pos.le
  have hχ_d : DifferentiableAt ℝ (beltChartMap2 y_star) s :=
    ((hsm.contDiffAt (hOpen.mem_nhds hs)).of_le (by norm_num)).differentiableAt one_ne_zero
  have hd_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - (y₀ + t) ^ 2))
      (-y₀ / Real.sqrt (1 - y₀ ^ 2)) 0 := by
    have hpoly : HasDerivAt (fun t : ℝ => 1 - (y₀ + t) ^ 2) (-2 * y₀) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
        (((hasDerivAt_id' (0 : ℝ)).const_add y₀).fun_pow 2)
      have hval : (0 : ℝ) - (2 : ℕ) * (y₀ + 0) ^ (2 - 1) * 1 = -2 * y₀ := by ring
      rwa [hval] at h1
    have h0_val : 1 - (y₀ + 0) ^ 2 = 1 - y₀ ^ 2 := by rw [add_zero]
    have h1 := hpoly.sqrt (by rw [h0_val]; exact h1_pos.ne')
    rw [h0_val] at h1
    have hval : (-2 * y₀) / (2 * Real.sqrt (1 - y₀ ^ 2)) = -y₀ / Real.sqrt (1 - y₀ ^ 2) := by ring
    rwa [hval] at h1
  apply fderiv_prod2_vec3_of_partial_hasDerivAt hχ_d
  · have hfn : (fun t : ℝ => beltChartMap2 y_star (s.1 + t, s.2) 0) =
        fun t : ℝ => Real.sqrt (1 - (y₀ + t) ^ 2) * Real.cos φ₀ := by
      ext t; dsimp only [beltChartMap2, sphereChart2, y₀, φ₀]
      rw [mkVec3_zero, add_assoc]
    rw [hfn, mkVec3_zero]
    have hq0 : beltChartMap2 y_star s 0 = Real.sqrt (1 - y₀ ^ 2) * Real.cos φ₀ := by
      dsimp only [beltChartMap2, sphereChart2]; rw [mkVec3_zero]
    rw [hq0]
    have h1 := hd_sqrt.mul_const (Real.cos φ₀)
    have hval : (-y₀ / Real.sqrt (1 - y₀ ^ 2)) * Real.cos φ₀ =
        -y₀ * (Real.sqrt (1 - y₀ ^ 2) * Real.cos φ₀) / (1 - y₀ ^ 2) := by
      field_simp [hsq_pos.ne', h1_pos.ne']; rw [hsq_sq]
    rwa [hval] at h1
  · have hfn : (fun t : ℝ => beltChartMap2 y_star (s.1 + t, s.2) 1) =
        fun t : ℝ => Real.sqrt (1 - (y₀ + t) ^ 2) * Real.sin φ₀ := by
      ext t; dsimp only [beltChartMap2, sphereChart2, y₀, φ₀]
      rw [mkVec3_one, add_assoc]
    rw [hfn, mkVec3_one]
    have hq1 : beltChartMap2 y_star s 1 = Real.sqrt (1 - y₀ ^ 2) * Real.sin φ₀ := by
      dsimp only [beltChartMap2, sphereChart2]; rw [mkVec3_one]
    rw [hq1]
    have h1 := hd_sqrt.mul_const (Real.sin φ₀)
    have hval : (-y₀ / Real.sqrt (1 - y₀ ^ 2)) * Real.sin φ₀ =
        -y₀ * (Real.sqrt (1 - y₀ ^ 2) * Real.sin φ₀) / (1 - y₀ ^ 2) := by
      field_simp [hsq_pos.ne', h1_pos.ne']; rw [hsq_sq]
    rwa [hval] at h1
  · have hfn : (fun t : ℝ => beltChartMap2 y_star (s.1 + t, s.2) 2) = fun t : ℝ => y₀ + t := by
      ext t; dsimp only [beltChartMap2, sphereChart2, y₀]
      rw [mkVec3_two, add_assoc]
    rw [hfn, mkVec3_two]
    exact (hasDerivAt_id' (0 : ℝ)).const_add y₀
  · have hfn : (fun t : ℝ => beltChartMap2 y_star (s.1, s.2 + t) 0) =
        fun t : ℝ => Real.sqrt (1 - y₀ ^ 2) * Real.cos (φ₀ + t) := by
      ext t; dsimp only [beltChartMap2, sphereChart2, y₀, φ₀]; rw [mkVec3_zero]
    rw [hfn, mkVec3_zero]
    have hq1 : beltChartMap2 y_star s 1 = Real.sqrt (1 - y₀ ^ 2) * Real.sin φ₀ := by
      dsimp only [beltChartMap2, sphereChart2]; rw [mkVec3_one]
    rw [hq1]
    have h1 := (((hasDerivAt_id' (0 : ℝ)).const_add φ₀).cos).const_mul (Real.sqrt (1 - y₀ ^ 2))
    rw [add_zero, mul_one] at h1
    have hval : Real.sqrt (1 - y₀ ^ 2) * -Real.sin φ₀ =
        -(Real.sqrt (1 - y₀ ^ 2) * Real.sin φ₀) := by ring
    rwa [hval] at h1
  · have hfn : (fun t : ℝ => beltChartMap2 y_star (s.1, s.2 + t) 1) =
        fun t : ℝ => Real.sqrt (1 - y₀ ^ 2) * Real.sin (φ₀ + t) := by
      ext t; dsimp only [beltChartMap2, sphereChart2, y₀, φ₀]; rw [mkVec3_one]
    rw [hfn, mkVec3_one]
    have hq0 : beltChartMap2 y_star s 0 = Real.sqrt (1 - y₀ ^ 2) * Real.cos φ₀ := by
      dsimp only [beltChartMap2, sphereChart2]; rw [mkVec3_zero]
    rw [hq0]
    have h1 := (((hasDerivAt_id' (0 : ℝ)).const_add φ₀).sin).const_mul (Real.sqrt (1 - y₀ ^ 2))
    rwa [add_zero, mul_one] at h1
  · have hfn : (fun t : ℝ => beltChartMap2 y_star (s.1, s.2 + t) 2) = fun _ : ℝ => y₀ := by
      ext t; dsimp only [beltChartMap2, sphereChart2, y₀]; rw [mkVec3_two]
    rw [hfn, mkVec3_two]
    exact hasDerivAt_const (0 : ℝ) y₀

/-- Differentiating `ΦZ_gnc θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q)` at `θ = 0` identifies
`fderiv ℝ (Ψ₀ r) q (mkVec3 (-q 1) (q 0) 0) = Z_gnc (Ψ₀ r q)`. -/
lemma psi0_fderiv_azimuth_eq_Z_gnc
    {U : Set Vec4} {Z_gnc : VecField4} {ΦZ_gnc : ℝ → Vec4 → Vec4}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} {r₀ : ℝ}
    (hOpen_O : IsOpen O_S2)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ_gnc θ x σ) (Z_gnc x σ) 0)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ_gnc θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    {r : ℝ} (hr : r ∈ Ioo (-r₀) r₀) {q : Vec3} (hq : q ∈ O_S2) :
    fderiv ℝ (Ψ₀ r) q (mkVec3 (-q 1) (q 0) 0) = Z_gnc (Ψ₀ r q) := by
  have hOpenP : IsOpen (Ioo (-r₀) r₀ ×ˢ O_S2) := isOpen_Ioo.prod hOpen_O
  have hΨr_d : DifferentiableAt ℝ (Ψ₀ r) q :=
    (((hΨ₀_sm.contDiffAt (hOpenP.mem_nhds ⟨hr, hq⟩)).of_le (by norm_num)).differentiableAt
      one_ne_zero).comp q (hasFDerivAt_prodMk_right (𝕜 := ℝ) r q).differentiableAt
  have hrot_d : HasDerivAt (fun θ : ℝ => rotZ3 θ q) (mkVec3 (-q 1) (q 0) 0) 0 := by
    apply hasDerivAt_vec3_of_coords
    intro i; fin_cases i
    · simp only [rotZ3]
      have h1 := ((Real.hasDerivAt_cos 0).mul_const (q 0)).fun_sub
        ((Real.hasDerivAt_sin 0).mul_const (q 1))
      have hval : -Real.sin 0 * q 0 - Real.cos 0 * q 1 = -q 1 := by
        rw [Real.sin_zero, Real.cos_zero]; ring
      rwa [hval] at h1
    · simp only [rotZ3]
      have h1 := ((Real.hasDerivAt_sin 0).mul_const (q 0)).fun_add
        ((Real.hasDerivAt_cos 0).mul_const (q 1))
      have hval : Real.cos 0 * q 0 + -Real.sin 0 * q 1 = q 0 := by
        rw [Real.sin_zero, Real.cos_zero]; ring
      rwa [hval] at h1
    · simp only [rotZ3]
      exact hasDerivAt_const 0 (q 2)
  have hAt : HasFDerivAt (Ψ₀ r) (fderiv ℝ (Ψ₀ r) q) (rotZ3 0 q) := by
    rw [rotZ3_zero]; exact hΨr_d.hasFDerivAt
  have hcomp := hAt.comp_hasDerivAt (0 : ℝ) hrot_d
  ext σ
  have hc_σ := (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
  have hfn : ((EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ) ∘ (Ψ₀ r) ∘ fun θ : ℝ => rotZ3 θ q) =
      fun θ : ℝ => ΦZ_gnc θ (Ψ₀ r q) σ := by
    ext θ; dsimp only [Function.comp_apply]
    rw [← hΨ₀_eq θ r hr q hq]; rfl
  rw [hfn] at hc_σ
  exact hc_σ.deriv.symm.trans (hΦZ_gen (Ψ₀ r q) (hΨ₀_U r hr q hq) σ).deriv

/-- Belt-chart (`y_star ∈ Ioo (-1) 1`) sequential contradiction against failure of strict
`T`-null convexity of `ε_ext * r_fn` along meridian points `Ψ₀ (r_seq n) (sphereChart2 (y_seq n) 0)`. -/
lemma gnc_strict_T_null_convex_contradiction_belt
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {U : Set Vec4} {Z_gnc L₀ : VecField4} {ΦZ_gnc : ℝ → Vec4 → Vec4}
    {r_fn Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3}
    {Ω_gnc a₀ r₀ r₁ C_collar ε_ext y_star : ℝ}
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ stationaryCylinder4 S.Ω₃)
    (hΩ_ne : Ω_gnc ≠ 0) (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hCcol : 0 < C_collar)
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ r₀)
    (hε_cases : ε_ext = 1 ∨ ε_ext = -1)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_gnc U)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hΓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Γ_DL U)
    (hboost_norm : ∀ x ∈ U, |Γ_DL x * gradNormSq4 S.g r_fn x - (r_fn x) ^ 2| ≤ C_collar * |r_fn x| ^ 3)
    (hrf_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_fn (stationaryFlow4 s x) = r_fn x)
    (hrf_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_fn (ΦZ_gnc θ x) = r_fn x)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ_gnc θ x σ) (Z_gnc x σ) 0)
    (hL₀_null : ∀ x ∈ U, quadForm4 (S.g x) (L₀ x) = 0)
    (hK_null : ∀ x ∈ S.horizonCylinder, quadForm4 (S.g x) (stationaryVec4 x - Ω_gnc • Z_gnc x) = 0)
    (hK_norm : ∀ x ∈ S.horizonCylinder, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, S.g x μ ν * (stationaryVec4 x - Ω_gnc • Z_gnc x) μ) = α * pderiv4 ν r_fn x)
    (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ S.horizonCylinder)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ_gnc θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hKL₀ : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      bilinForm4 (S.g (Ψ₀ r q)) (collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc (Ψ₀ r q)) (L₀ (Ψ₀ r q)) = 1)
    (hL₀_orth : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (S.g (Ψ₀ r q)) (L₀ (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u) = 0)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hNHEK : ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (S.g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0))
    (hMerid_deriv : ∀ q ∈ unitSphere2, ∀ u : Vec3,
      @inner ℝ Vec3 _ q u = 0 → q 0 * u 1 - q 1 * u 0 = 0 →
      HasDerivAt
        (fun r => bilinForm4 (S.g (Ψ₀ r q))
          (collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u))
        0 0)
    (hFlow₁ : IsEffectivePeriodicKillingFlow4 S.g stationaryVec4 stationaryFlow4 Z_gnc ΦZ_gnc
      (boostedSubcollar4 U r_fn r₁) S.horizonCylinder)
    (hDegH₁ : IsDegenerateKillingHorizon4 S.g (fun x => stationaryVec4 x - Ω_gnc • Z_gnc x)
      (boostedSubcollar4 U r_fn r₁) S.horizonCylinder)
    (hy_star : y_star ∈ Ioo (-1 : ℝ) 1)
    {r_seq y_seq : ℕ → ℝ}
    (hr_ext : ∀ n : ℕ, 0 < ε_ext * r_seq n)
    (hr_lt : ∀ n : ℕ, |r_seq n| < r₁ / 9)
    (hr_lim : Tendsto r_seq atTop (𝓝 0))
    (hy_lim : Tendsto y_seq atTop (𝓝 y_star))
    (hnot_seq : ∀ n : ℕ,
      ¬ IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun z => ε_ext * r_fn z)
        (Ψ₀ (r_seq n) (sphereChart2 (y_seq n) 0))) :
    False := by
  let U₂ := beltChartDom2 y_star
  let χ := beltChartMap2 y_star
  obtain ⟨hU₂_open, h0_U₂, hχ_sm, hχ_S2, hχ_part⟩ := beltChart_smooth_and_partials hy_star
  obtain ⟨G, F, h₁, h₂, g₁₁, g₁₂, g₂₂, hD_open, hΦ_sm, hcor_maps,
      hG_sm, hF_sm, hh₁_sm, hh₂_sm, hg₁₁_sm, hg₁₂_sm, hg₂₂_sm,
      hG_val, hpd_zeros, hJ_cols, hpb_all, hvals_v0, hh_d0, hF_horizon⟩ :=
    corotChart_jacobian_and_pullback_boostedGnc S hOpenU hU_Ω ha₀ hr₀ hCcol hr₁_pos hr₁_le
      hZ_sm hrf_sm hΓ_sm hboost_norm hrf_ΦT hrf_ΦZ hΦZ_gen hL₀_null hK_null hK_norm
      hOpen_O hS2_O hrot_O hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hΨ₀_deriv hΨ₀_eq hKL₀ hL₀_orth hΓ_nhek
      hFlow₁ hDegH₁ hU₂_open hχ_sm hχ_S2
  let D_χ : Set LegVec4 := {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂}
  let Φ_leg : LegVec4 → LegVec4 := toLeg4 ∘ corotChartMap4 Ψ₀ χ Ω_gnc
  let z₀ : LegVec4 := ![0, 0, 0, 0]
  have hz₀_D : z₀ ∈ D_χ := by
    refine ⟨?_, h0_U₂⟩
    change |(0 : ℝ)| < r₁ / 9; rw [abs_zero]; linarith only [hr₁_pos]
  have hdiff_z0 : ∀ {φ : LegVec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) φ D_χ → DifferentiableAt ℝ φ z₀ :=
    fun hφ => ((hφ.contDiffAt (hD_open.mem_nhds hz₀_D)).of_le (by norm_num)).differentiableAt one_ne_zero
  have hχ_orth := unitSphere2_chart_orth hU₂_open (hχ_sm.of_le (by norm_num)) hχ_S2
  -- Meridian values along `![0, 0, s₁, 0]` for `(s₁, 0) ∈ U₂`
  have hmerid_vals : ∀ s₁ : ℝ, (s₁, (0 : ℝ)) ∈ U₂ →
      let y := y_star + s₁
      h₁ ![0, 0, s₁, 0] = 0 ∧
      g₁₁ ![0, 0, s₁, 0] = a₀ ^ 2 * (1 + y ^ 2) / (1 - y ^ 2) ∧
      g₁₂ ![0, 0, s₁, 0] = 0 ∧
      g₂₂ ![0, 0, s₁, 0] = 4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) := by
    intro s₁ hs₁ y
    have hy_ioo : y ∈ Ioo (-1 : ℝ) 1 := hs₁
    have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith only [hy_ioo.1, hy_ioo.2]
    have h1yp_pos : 0 < 1 + y ^ 2 := by positivity
    let q := χ (s₁, 0)
    have hq_S2 : q ∈ unitSphere2 := hχ_S2 (s₁, 0) hs₁
    have hq0 : q 0 = Real.sqrt (1 - y ^ 2) := by
      dsimp only [q, χ, beltChartMap2, sphereChart2]
      rw [mkVec3_zero, Real.cos_zero, mul_one]
    have hq1 : q 1 = 0 := by
      dsimp only [q, χ, beltChartMap2, sphereChart2]
      rw [mkVec3_one, Real.sin_zero, mul_zero]
    have hq2 : q 2 = y := by
      dsimp only [q, χ, beltChartMap2, sphereChart2]; rw [mkVec3_two]
    have hq0_sq : (q 0) ^ 2 = 1 - y ^ 2 := by rw [hq0]; exact Real.sq_sqrt h1y_pos.le
    obtain ⟨he1, he2⟩ := hχ_part (s₁, 0) hs₁
    let e₁ := fderiv ℝ χ (s₁, 0) (1, 0)
    let e₂ := fderiv ℝ χ (s₁, 0) (0, 1)
    have he1_orth : @inner ℝ Vec3 _ q e₁ = 0 := hχ_orth (s₁, 0) hs₁ (1, 0)
    have he2_orth : @inner ℝ Vec3 _ q e₂ = 0 := hχ_orth (s₁, 0) hs₁ (0, 1)
    have he1_ang : q 0 * e₁ 1 - q 1 * e₁ 0 = 0 := by
      change q 0 * (fderiv ℝ χ (s₁, 0) (1, 0)) 1 - q 1 * (fderiv ℝ χ (s₁, 0) (1, 0)) 0 = 0
      rw [he1, mkVec3_one, mkVec3_zero, hq1]; ring
    have he2_ang : q 0 * e₂ 1 - q 1 * e₂ 0 = 1 - y ^ 2 := by
      change q 0 * (fderiv ℝ χ (s₁, 0) (0, 1)) 1 - q 1 * (fderiv ℝ χ (s₁, 0) (0, 1)) 0 = _
      rw [he2, mkVec3_one, mkVec3_zero, hq1]
      change q 0 * q 0 - 0 * -0 = 1 - y ^ 2
      linarith only [hq0_sq]
    have hh1_zero : h₁ ![0, 0, s₁, 0] = 0 :=
      ((hh_d0 (s₁, 0) hs₁).1.deriv.symm.trans
        (hMerid_deriv q hq_S2 e₁ he1_orth he1_ang).deriv)
    have hz_s1 : (![0, 0, s₁, 0] : LegVec4) ∈ D_χ := by
      refine ⟨?_, hs₁⟩
      change |(0 : ℝ)| < r₁ / 9; rw [abs_zero]; linarith only [hr₁_pos]
    obtain ⟨_, _, _, _, hg11_v, hg12_v, hg22_v⟩ := hvals_v0 0 s₁ 0 hz_s1
    have he1_norm : @inner ℝ Vec3 _ e₁ e₁ = 1 / (1 - y ^ 2) := by
      rw [PiLp.inner_apply]
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      change e₁ 0 * e₁ 0 + e₁ 1 * e₁ 1 + e₁ 2 * e₁ 2 = _
      dsimp only [e₁]; rw [he1, mkVec3_zero, mkVec3_one, mkVec3_two]
      change (-y * q 0 / (1 - y ^ 2)) * (-y * q 0 / (1 - y ^ 2)) +
        (-y * q 1 / (1 - y ^ 2)) * (-y * q 1 / (1 - y ^ 2)) + 1 * 1 = _
      rw [hq1]; field_simp [h1y_pos.ne']; rw [hq0_sq]; ring
    have he12_inn : @inner ℝ Vec3 _ e₁ e₂ = 0 := by
      rw [PiLp.inner_apply]
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      change e₂ 0 * e₁ 0 + e₂ 1 * e₁ 1 + e₂ 2 * e₁ 2 = 0
      dsimp only [e₁, e₂]; rw [he1, he2, mkVec3_zero, mkVec3_one, mkVec3_two]
      change -(q 1) * (-y * q 0 / (1 - y ^ 2)) + q 0 * (-y * q 1 / (1 - y ^ 2)) + 0 * 1 = 0
      rw [hq1]; ring
    have he2_norm : @inner ℝ Vec3 _ e₂ e₂ = 1 - y ^ 2 := by
      rw [PiLp.inner_apply]
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      change e₂ 0 * e₂ 0 + e₂ 1 * e₂ 1 + e₂ 2 * e₂ 2 = _
      dsimp only [e₂]; rw [he2, mkVec3_zero, mkVec3_one, mkVec3_two]
      change -(q 1) * -(q 1) + q 0 * q 0 + 0 * 0 = 1 - y ^ 2
      rw [hq1]; linarith only [hq0_sq]
    refine ⟨hh1_zero, ?_, ?_, ?_⟩
    · rw [hg11_v]; unfold quadForm4
      rw [hNHEK q hq_S2 e₁ e₁ he1_orth he1_orth, hq2, he1_norm, he1_ang]
      field_simp [h1y_pos.ne', h1yp_pos.ne']; ring
    · rw [hg12_v, hNHEK q hq_S2 e₁ e₂ he1_orth he2_orth, hq2, he12_inn, he1_ang]; ring
    · rw [hg22_v]; unfold quadForm4
      rw [hNHEK q hq_S2 e₂ e₂ he2_orth he2_orth, hq2, he2_norm, he2_ang]
      field_simp [h1yp_pos.ne']; ring
  -- `∂₃`-invariance of `G, F, h₁, h₂, g₁₁, g₁₂, g₂₂` at `z₀`
  have hpd3_G : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 G z₀ = 0 := by
    apply leg_pderiv4_three_at_origin (hdiff_z0 hG_sm)
    have hconst : (fun t : ℝ => G ![0, 0, 0, t]) = fun _ : ℝ => a₀ ^ 2 * (1 + y_star ^ 2) := by
      ext t
      have hzt_D : (![0, 0, 0, t] : LegVec4) ∈ D_χ := by
        refine ⟨?_, ?_⟩
        · change |(0 : ℝ)| < r₁ / 9; rw [abs_zero]; linarith only [hr₁_pos]
        · change y_star + 0 ∈ Ioo (-1 : ℝ) 1; rwa [add_zero]
      rw [hG_val ![0, 0, 0, t] hzt_D]
      change a₀ ^ 2 * (1 + (beltChartMap2 y_star (0, t) 2) ^ 2) = _
      dsimp only [beltChartMap2, sphereChart2]; rw [mkVec3_two, add_zero]
    rw [hconst]; exact hasDerivAt_const 0 _
  have hmat_rot_inv : ∀ (r t : ℝ), |r| < r₁ / 9 →
      boostedGncMat4 r (G ![0, r, 0, t]) (F ![0, r, 0, t]) (h₁ ![0, r, 0, t])
        (h₂ ![0, r, 0, t]) (g₁₁ ![0, r, 0, t]) (g₁₂ ![0, r, 0, t]) (g₂₂ ![0, r, 0, t]) =
      boostedGncMat4 r (G ![0, r, 0, 0]) (F ![0, r, 0, 0]) (h₁ ![0, r, 0, 0])
        (h₂ ![0, r, 0, 0]) (g₁₁ ![0, r, 0, 0]) (g₁₂ ![0, r, 0, 0]) (g₂₂ ![0, r, 0, 0]) := by
    intro r t hr_abs
    let z_b : LegVec4 := ![0, r, 0, 0]
    let z_t : LegVec4 := ![0, r, 0, t]
    have hzb_D : z_b ∈ D_χ := ⟨hr_abs, h0_U₂⟩
    have hzt_D : z_t ∈ D_χ := ⟨hr_abs, h0_U₂⟩
    let shift3 : LegVec4 → LegVec4 :=
      fun w => w + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 3
    have hshift_zb : shift3 z_b = z_t := by
      ext i; fin_cases i <;>
        simp only [shift3, z_b, z_t, TruthMines.DegenerateErgoregionKillingExtension.basisVec4,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_one, mul_zero, add_zero, zero_add]
    have hshift_d : DifferentiableAt ℝ shift3 z_b :=
      differentiableAt_id.add (differentiableAt_const _)
    have hJ_shift : TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 shift3 z_b = 1 := by
      ext m a
      change fderiv ℝ (fun w : LegVec4 => w m +
        (t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 3) m) z_b
          (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 a) = _
      rw [fderiv_add_const]
      change TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a (fun w : LegVec4 => w m) z_b = _
      rw [leg_pderiv4_coord a m z_b]
      simp only [Matrix.one_apply, eq_comm]
    let A_L : LegVec4 → LegVec4 := toLeg4 ∘ (ΦZ_gnc t) ∘ toLeg4.symm
    have hzb_U1 : corotChartMap4 Ψ₀ χ Ω_gnc z_b ∈ boostedSubcollar4 U r_fn r₁ :=
      (hcor_maps z_b hzb_D).1
    have hAL_d : DifferentiableAt ℝ A_L (Φ_leg z_b) := by
      have hV1_open : IsOpen (toLeg4 '' boostedSubcollar4 U r_fn r₁) :=
        toLeg4.toHomeomorph.isOpenMap _ hFlow₁.isOpen_domain
      have hpre : toLeg4.symm ⁻¹' boostedSubcollar4 U r_fn r₁ =
          toLeg4 '' boostedSubcollar4 U r_fn r₁ := by
        ext w
        refine ⟨fun hw => ⟨toLeg4.symm w, hw, toLeg4.apply_symm_apply w⟩, ?_⟩
        rintro ⟨y, hy, rfl⟩
        show toLeg4.symm (toLeg4 y) ∈ boostedSubcollar4 U r_fn r₁
        rwa [toLeg4.symm_apply_apply]
      have hfl_sm : ContDiffOn ℝ (⊤ : ℕ∞) (ΦZ_gnc t) (boostedSubcollar4 U r_fn r₁) :=
        hFlow₁.smooth_flow_Z.comp (contDiffOn_const.prodMk contDiffOn_id)
          fun _ hy => ⟨trivial, hy⟩
      have hAL_cd : ContDiffOn ℝ (⊤ : ℕ∞) A_L (toLeg4 '' boostedSubcollar4 U r_fn r₁) :=
        toLeg4.contDiff.comp_contDiffOn (hfl_sm.comp toLeg4.symm.contDiff.contDiffOn
          fun w hw => by rwa [← hpre] at hw)
      exact ((hAL_cd.contDiffAt (hV1_open.mem_nhds ⟨_, hzb_U1, rfl⟩)).of_le
        (by norm_num)).differentiableAt one_ne_zero
    have hΦ_d_zb : DifferentiableAt ℝ Φ_leg z_b :=
      ((hΦ_sm.contDiffAt (hD_open.mem_nhds hzb_D)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hΦ_d_zt : DifferentiableAt ℝ Φ_leg z_t :=
      ((hΦ_sm.contDiffAt (hD_open.mem_nhds hzt_D)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hcomp_ev : Φ_leg ∘ shift3 =ᶠ[𝓝 z_b] A_L ∘ Φ_leg := by
      filter_upwards [hD_open.mem_nhds hzb_D] with w hw
      dsimp only [Φ_leg, A_L, Function.comp_apply]
      rw [toLeg4.symm_apply_apply]
      congr 1
      have hc0 : (shift3 w) 0 = w 0 := by change w 0 + t * 0 = w 0; ring
      have hc1 : (shift3 w) 1 = w 1 := by change w 1 + t * 0 = w 1; ring
      have hc2 : (shift3 w) 2 = w 2 := by change w 2 + t * 0 = w 2; ring
      have hc3 : (shift3 w) 3 = w 3 + t := by change w 3 + t * 1 = w 3 + t; ring
      unfold corotChartMap4
      rw [hc0, hc1, hc2, hc3]
      dsimp only [χ, beltChartMap2]
      rw [rotZ3_sphereChart2, rotZ3_sphereChart2]
      have hang : w 3 + t + -Ω_gnc * w 0 = (w 3 + -Ω_gnc * w 0) + t := by ring
      rw [hang, ← rotZ3_sphereChart2]
      have hr0_w : w 1 ∈ Ioo (-r₀) r₀ :=
        ⟨by linarith [(abs_lt.mp hw.1).1, hr₁_pos, hr₁_le],
         by linarith [(abs_lt.mp hw.1).2, hr₁_pos, hr₁_le]⟩
      let q_w := sphereChart2 (y_star + w 2) (w 3 + -Ω_gnc * w 0)
      have hqw_O : q_w ∈ O_S2 :=
        hS2_O (sphereChart2_mem_unitSphere2 ⟨hw.2.1.le, hw.2.2.le⟩ _)
      rw [← hΨ₀_eq t (w 1) hr0_w q_w hqw_O]
      have hx_U1 : Ψ₀ (w 1) q_w ∈ boostedSubcollar4 U r_fn r₁ := by
        refine ⟨hΨ₀_U (w 1) hr0_w q_w hqw_O, ?_⟩
        rw [hΨ₀_rf (w 1) hr0_w q_w hqw_O]
        exact lt_trans hw.1 (by linarith only [hr₁_pos])
      exact hFlow₁.flows_commute (w 0) t (Ψ₀ (w 1) q_w) hx_U1
    have hJ_comp_eq :
        TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (Φ_leg ∘ shift3) z_b =
          TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (A_L ∘ Φ_leg) z_b := by
      ext m a
      change TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a
          (fun w => (Φ_leg ∘ shift3) w m) z_b =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a
          (fun w => (A_L ∘ Φ_leg) w m) z_b
      unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
      have hev_m : (fun w => (Φ_leg ∘ shift3) w m) =ᶠ[𝓝 z_b] fun w => (A_L ∘ Φ_leg) w m :=
        hcomp_ev.mono fun _ hw => congr_arg (fun u : LegVec4 => u m) hw
      rw [hev_m.fderiv_eq]
    have hpb_lhs :
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 (Φ_leg ∘ shift3)
          (toLegMetric4 S.g) z_b =
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg (toLegMetric4 S.g) z_t := by
      have h1 := leg_pullbackSym2_4_comp (g_L := toLegMetric4 S.g)
        (by rwa [hshift_zb]) hshift_d
      rw [h1]
      unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
      rw [hJ_shift, hshift_zb, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hpb_rhs :
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 (A_L ∘ Φ_leg)
          (toLegMetric4 S.g) z_b =
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg (toLegMetric4 S.g) z_b := by
      rw [leg_pullbackSym2_4_comp hAL_d hΦ_d_zb]
      unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
      have hiso : TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 A_L
          (toLegMetric4 S.g) (Φ_leg z_b) = toLegMetric4 S.g (Φ_leg z_b) := by
        dsimp only [Φ_leg, Function.comp_apply]
        rw [leg_pullbackSym2_4_toLeg_conj, hFlow₁.flow_isometry t _ hzb_U1]
        dsimp only [toLegMetric4]; rw [toLeg4.symm_apply_apply]
      unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 at hiso
      rw [hiso]
    have hpb_mid :
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 (Φ_leg ∘ shift3)
          (toLegMetric4 S.g) z_b =
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 (A_L ∘ Φ_leg)
          (toLegMetric4 S.g) z_b := by
      unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
      rw [hJ_comp_eq, hcomp_ev.eq_of_nhds]
    have heq_pb :
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg (toLegMetric4 S.g) z_t =
        TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg (toLegMetric4 S.g) z_b := by
      rw [← hpb_lhs, hpb_mid, hpb_rhs]
    have h1 := hpb_all z_t hzt_D
    have h2 := hpb_all z_b hzb_D
    dsimp only [z_t, z_b] at h1 h2 heq_pb
    change TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg (toLegMetric4 S.g)
        ![0, r, 0, t] =
      boostedGncMat4 r (G ![0, r, 0, t]) (F ![0, r, 0, t]) (h₁ ![0, r, 0, t])
        (h₂ ![0, r, 0, t]) (g₁₁ ![0, r, 0, t]) (g₁₂ ![0, r, 0, t]) (g₂₂ ![0, r, 0, t]) at h1
    change TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4 Φ_leg (toLegMetric4 S.g)
        ![0, r, 0, 0] =
      boostedGncMat4 r (G ![0, r, 0, 0]) (F ![0, r, 0, 0]) (h₁ ![0, r, 0, 0])
        (h₂ ![0, r, 0, 0]) (g₁₁ ![0, r, 0, 0]) (g₁₂ ![0, r, 0, 0]) (g₂₂ ![0, r, 0, 0]) at h2
    rw [← h1, ← h2, heq_pb]
  have hconst_from_r : ∀ {φ : LegVec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) φ D_χ →
      (∀ (r t : ℝ), |r| < r₁ / 9 → r ≠ 0 → φ ![0, r, 0, t] = φ ![0, r, 0, 0]) →
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 φ z₀ = 0 := by
    intro φ hφ_sm hφ_r
    apply leg_pderiv4_three_at_origin (hdiff_z0 hφ_sm)
    have hconst : (fun t : ℝ => φ ![0, 0, 0, t]) = fun _ : ℝ => φ z₀ := by
      ext t
      let ρ_seq : ℕ → ℝ := fun m => (r₁ / 18) / ((m : ℝ) + 1)
      have hρ_pos : ∀ m : ℕ, 0 < ρ_seq m := fun m => div_pos (by linarith only [hr₁_pos]) (by positivity)
      have hρ_lt : ∀ m : ℕ, |ρ_seq m| < r₁ / 9 := fun m => by
        rw [abs_of_pos (hρ_pos m)]
        have hle : ρ_seq m ≤ r₁ / 18 :=
          div_le_self (by linarith only [hr₁_pos]) (by linarith [Nat.cast_nonneg (α := ℝ) m])
        linarith only [hle, hr₁_pos]
      have hρ_lim : Tendsto ρ_seq atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      have hzt_D : (![0, 0, 0, t] : LegVec4) ∈ D_χ := ⟨by
        change |(0 : ℝ)| < r₁ / 9; rw [abs_zero]; linarith only [hr₁_pos], h0_U₂⟩
      have hzl : ∀ s₂ : ℝ, (![0, 0, 0, s₂] : LegVec4) ∈ D_χ →
          Tendsto (fun m => φ ![0, ρ_seq m, 0, s₂]) atTop (𝓝 (φ ![0, 0, 0, s₂])) := by
        intro s₂ hs₂
        have hc : Tendsto (fun m : ℕ => (![0, ρ_seq m, 0, s₂] : LegVec4)) atTop (𝓝 ![0, 0, 0, s₂]) := by
          rw [tendsto_pi_nhds]; intro i; fin_cases i
          · exact tendsto_const_nhds
          · exact hρ_lim
          · exact tendsto_const_nhds
          · exact tendsto_const_nhds
        exact (hφ_sm.continuousOn.continuousAt (hD_open.mem_nhds hs₂)).tendsto.comp hc
      have h1 := hzl t hzt_D
      have h2 := hzl 0 hz₀_D
      have heq_seq : (fun m => φ ![0, ρ_seq m, 0, t]) = fun m => φ ![0, ρ_seq m, 0, 0] :=
        funext fun m => hφ_r (ρ_seq m) t (hρ_lt m) (hρ_pos m).ne'
      rw [heq_seq] at h1
      exact tendsto_nhds_unique h1 h2
    rw [hconst]; exact hasDerivAt_const 0 (φ z₀)
  have hpd3_F : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 F z₀ = 0 :=
    hconst_from_r hF_sm fun r t hr hne => by
      have hm := congr_fun (congr_fun (hmat_rot_inv r t hr) 0) 0
      dsimp only [boostedGncMat4, Matrix.of_apply, Matrix.cons_val_zero] at hm
      exact mul_left_cancel₀ (pow_ne_zero 2 hne) hm
  have hpd3_h1 : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₁ z₀ = 0 :=
    hconst_from_r hh₁_sm fun r t hr hne => by
      have hm := congr_fun (congr_fun (hmat_rot_inv r t hr) 0) 2
      dsimp only [boostedGncMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hm
      exact mul_left_cancel₀ hne hm
  have hpd3_h2 : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₂ z₀ = 0 :=
    hconst_from_r hh₂_sm fun r t hr hne => by
      have hm := congr_fun (congr_fun (hmat_rot_inv r t hr) 0) 3
      dsimp only [boostedGncMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hm
      exact mul_left_cancel₀ hne hm
  have hpd3_g11 : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₁ z₀ = 0 :=
    hconst_from_r hg₁₁_sm fun r t hr _ => by
      have hm := congr_fun (congr_fun (hmat_rot_inv r t hr) 2) 2
      simpa only [boostedGncMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] using hm
  have hpd3_g12 : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₂ z₀ = 0 :=
    hconst_from_r hg₁₂_sm fun r t hr _ => by
      have hm := congr_fun (congr_fun (hmat_rot_inv r t hr) 2) 3
      simpa only [boostedGncMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] using hm
  have hpd3_g22 : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₂₂ z₀ = 0 :=
    hconst_from_r hg₂₂_sm fun r t hr _ => by
      have hm := congr_fun (congr_fun (hmat_rot_inv r t hr) 3) 3
      simpa only [boostedGncMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] using hm
  -- Values and `∂₂` derivatives at `z₀`
  obtain ⟨hh1_0, hg11_0, hg12_0, hg22_0⟩ := hmerid_vals 0 h0_U₂
  rw [add_zero] at hg11_0 hg22_0
  have h1ys_pos : 0 < 1 - y_star ^ 2 := by nlinarith only [hy_star.1, hy_star.2]
  have h1ysp_pos : 0 < 1 + y_star ^ 2 := by positivity
  have hg11_pos : 0 < g₁₁ z₀ := by rw [hg11_0]; positivity
  have hg22_pos : 0 < g₂₂ z₀ := by rw [hg22_0]; positivity
  have hG0_pos : 0 < G z₀ := by rw [hG_val z₀ hz₀_D]; positivity
  have hΔ0_pos : 0 < g₁₁ z₀ * g₂₂ z₀ - (g₁₂ z₀) ^ 2 := by
    rw [hg12_0]; nlinarith [mul_pos hg11_pos hg22_pos]
  let I_belt : Set ℝ := {t : ℝ | (t, (0 : ℝ)) ∈ U₂}
  have hI_nhds : I_belt ∈ 𝓝 (0 : ℝ) :=
    (hU₂_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds h0_U₂
  have hpd2_h1 : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₁ z₀ = 0 := by
    apply leg_pderiv4_two_at_origin (hdiff_z0 hh₁_sm)
    have hev : (fun t : ℝ => h₁ ![0, 0, t, 0]) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [hI_nhds] with t ht
      exact (hmerid_vals t ht).1
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  have hpd2_g12 : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₂ z₀ = 0 := by
    apply leg_pderiv4_two_at_origin (hdiff_z0 hg₁₂_sm)
    have hev : (fun t : ℝ => g₁₂ ![0, 0, t, 0]) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [hI_nhds] with t ht
      exact (hmerid_vals t ht).2.2.1
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  have hF_merid : ∀ t ∈ I_belt,
      F ![0, 0, t, 0] = (h₂ ![0, 0, t, 0]) ^ 2 / g₂₂ ![0, 0, t, 0] - G ![0, 0, t, 0] := by
    intro t ht
    obtain ⟨ht_h1, ht_g11, ht_g12, ht_g22⟩ := hmerid_vals t ht
    have hyt : y_star + t ∈ Ioo (-1 : ℝ) 1 := ht
    have h1yt : 0 < 1 - (y_star + t) ^ 2 := by nlinarith only [hyt.1, hyt.2]
    have hg11_t : 0 < g₁₁ ![0, 0, t, 0] := by rw [ht_g11]; positivity
    have hg22_t : 0 < g₂₂ ![0, 0, t, 0] := by rw [ht_g22]; positivity
    have hΔ_t : 0 < g₁₁ ![0, 0, t, 0] * g₂₂ ![0, 0, t, 0] - (g₁₂ ![0, 0, t, 0]) ^ 2 := by
      rw [ht_g12]; nlinarith [mul_pos hg11_t hg22_t]
    rw [hF_horizon (t, 0) ht hΔ_t, ht_h1, ht_g12]
    field_simp [hg11_t.ne', hg22_t.ne']
    ring
  have hF0_eq : F z₀ = (h₂ z₀) ^ 2 / g₂₂ z₀ - G z₀ := hF_merid 0 h0_U₂
  have hpd2_F :
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 F z₀ =
        (2 * h₂ z₀ * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z₀ * g₂₂ z₀ -
          (h₂ z₀) ^ 2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₂₂ z₀) /
          (g₂₂ z₀) ^ 2 -
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 G z₀ := by
    apply leg_pderiv4_two_at_origin (hdiff_z0 hF_sm)
    have hdh2 : HasDerivAt (fun t : ℝ => h₂ ![0, 0, t, 0])
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z₀) 0 := by
      have h1 := leg_hasDerivAt_plane23_at_origin (hdiff_z0 hh₂_sm) 1 0
      simpa only [mul_one, mul_zero, one_mul, zero_mul, add_zero] using h1
    have hdg22 : HasDerivAt (fun t : ℝ => g₂₂ ![0, 0, t, 0])
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₂₂ z₀) 0 := by
      have h1 := leg_hasDerivAt_plane23_at_origin (hdiff_z0 hg₂₂_sm) 1 0
      simpa only [mul_one, mul_zero, one_mul, zero_mul, add_zero] using h1
    have hdG : HasDerivAt (fun t : ℝ => G ![0, 0, t, 0])
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 G z₀) 0 := by
      have h1 := leg_hasDerivAt_plane23_at_origin (hdiff_z0 hG_sm) 1 0
      simpa only [mul_one, mul_zero, one_mul, zero_mul, add_zero] using h1
    have hquot : HasDerivAt (fun t : ℝ => (h₂ ![0, 0, t, 0]) ^ 2 / g₂₂ ![0, 0, t, 0] - G ![0, 0, t, 0])
        ((2 * h₂ z₀ * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z₀ * g₂₂ z₀ -
          (h₂ z₀) ^ 2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₂₂ z₀) /
          (g₂₂ z₀) ^ 2 -
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 G z₀) 0 := by
      have hsq := hdh2.pow 2
      have hval_sq : (2 : ℕ) * (h₂ z₀) ^ (2 - 1) *
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z₀ =
          2 * h₂ z₀ * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z₀ := by ring
      rw [hval_sq] at hsq
      exact (hsq.div hdg22 hg22_pos.ne').sub hdG
    have hev : (fun t : ℝ => F ![0, 0, t, 0]) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => (h₂ ![0, 0, t, 0]) ^ 2 / g₂₂ ![0, 0, t, 0] - G ![0, 0, t, 0] := by
      filter_upwards [hI_nhds] with t ht
      exact hF_merid t ht
    exact hquot.congr_of_eventuallyEq hev
  -- Extract shifted meridian sequence inside `U₂`
  rcases Filter.eventually_atTop.mp (hy_lim.eventually (isOpen_Ioo.mem_nhds hy_star)) with
    ⟨N_y, hNy⟩
  let r_s : ℕ → ℝ := fun k => r_seq (k + N_y)
  let s_s : ℕ → ℝ × ℝ := fun k => (y_seq (k + N_y) - y_star, 0)
  have hrs_lim : Tendsto r_s atTop (𝓝 0) := hr_lim.comp (tendsto_add_atTop_nat N_y)
  have hss_lim : Tendsto s_s atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    have h1 : Tendsto (fun k => y_seq (k + N_y) - y_star) atTop (𝓝 (y_star - y_star)) :=
      (hy_lim.comp (tendsto_add_atTop_nat N_y)).sub tendsto_const_nhds
    rw [sub_self] at h1
    exact h1.prodMk_nhds tendsto_const_nhds
  have hzs_mem : ∀ k : ℕ, (![0, r_s k, (s_s k).1, (s_s k).2] : LegVec4) ∈ D_χ := by
    intro k
    refine ⟨hr_lt (k + N_y), ?_⟩
    change y_star + (y_seq (k + N_y) - y_star) ∈ Ioo (-1 : ℝ) 1
    rw [add_sub_cancel]
    exact hNy (k + N_y) (Nat.le_add_left N_y k)
  have hnot_s : ∀ k : ℕ,
      ¬ IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun z => ε_ext * r_fn z)
        (Ψ₀ (r_s k) (χ (s_s k))) := by
    intro k
    have hχ_eq : χ (s_s k) = sphereChart2 (y_seq (k + N_y)) 0 := by
      dsimp only [χ, beltChartMap2, s_s]; rw [add_sub_cancel]
    rw [hχ_eq]
    exact hnot_seq (k + N_y)
  obtain ⟨c_star, U₂_star, U₃_star, hunit, hnull, hT_orth_imp, hcoeff_nn⟩ :=
    corotChart_nonconvex_seq_limit_at_origin S hOpenU hU_Ω ha₀ hr₁_pos hrf_sm hrf_ΦT hε_cases h0_U₂
      hD_open hΦ_sm hcor_maps hG_sm hF_sm hh₁_sm hh₂_sm hg₁₁_sm hg₁₂_sm hg₂₂_sm
      hG_val hpd_zeros hpb_all hΔ0_pos
      (fun k => hr_ext (k + N_y)) hrs_lim hss_lim hzs_mem hnot_s
  have hJ03 : ∀ r s₁ : ℝ, (![0, r, s₁, 0] : LegVec4) ∈ D_χ → ∀ μ : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg ![0, r, s₁, 0] μ 0 =
        (stationaryVec4 (Ψ₀ r (χ (s₁, 0))) - Ω_gnc • Z_gnc (Ψ₀ r (χ (s₁, 0)))) μ ∧
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg ![0, r, s₁, 0] μ 3 =
        Z_gnc (Ψ₀ r (χ (s₁, 0))) μ := by
    intro r s₁ hz μ
    obtain ⟨h0, _, _, h3⟩ := hJ_cols r s₁ 0 hz μ
    refine ⟨h0, ?_⟩
    rw [h3, (hχ_part (s₁, 0) hz.2).2]
    have hr9 : r ∈ Ioo (-(r₁ / 9)) (r₁ / 9) := abs_lt.mp hz.1
    have h9_r0 : r₁ / 9 ≤ r₀ := le_trans (div_le_self hr₁_pos.le (by norm_num)) hr₁_le
    have hr0_m : r ∈ Ioo (-r₀) r₀ :=
      ⟨by linarith only [hr9.1, h9_r0], by linarith only [hr9.2, h9_r0]⟩
    rw [psi0_fderiv_azimuth_eq_Z_gnc hOpen_O hΦZ_gen hΨ₀_sm hΨ₀_U hΨ₀_eq hr0_m
      (hS2_O (hχ_S2 (s₁, 0) hz.2))]
  have horth0 := hT_orth_imp (fun _ => rfl) hJ03
  have hlin0 : h₂ z₀ * c_star + g₂₂ z₀ * U₃_star = 0 := by
    have h1 := (mul_eq_zero.mp horth0).resolve_left hΩ_ne
    rw [hg12_0, zero_mul, add_zero] at h1
    exact h1
  have hU3_eq : U₃_star = -(h₂ z₀ / g₂₂ z₀) * c_star := by
    have h1 : g₂₂ z₀ * U₃_star = -(h₂ z₀ * c_star) := by linarith only [hlin0]
    calc U₃_star = (g₂₂ z₀ * U₃_star) / g₂₂ z₀ := by field_simp [hg22_pos.ne']
      _ = -(h₂ z₀ * c_star) / g₂₂ z₀ := by rw [h1]
      _ = -(h₂ z₀ / g₂₂ z₀) * c_star := by ring
  have hc_ne : c_star ≠ 0 := by
    intro hc0
    have hU3_0 : U₃_star = 0 := by rw [hU3_eq, hc0, mul_zero]
    rw [hc0, hU3_0] at hnull hunit
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, add_zero, zero_add] at hnull hunit
    have hU2_0 : U₂_star ^ 2 = 0 := (mul_eq_zero.mp hnull).resolve_left hg11_pos.ne'
    linarith only [hunit, hU2_0]
  rw [hpd3_G, hF0_eq, hpd2_F, hpd3_F, hh1_0, hpd2_h1, hpd3_h1, hpd3_h2,
      hg12_0, hpd2_g12, hpd3_g12, hpd3_g11, hpd3_g22, hU3_eq,
      boostedGncHessCubicCoeff_belt_eq_neg_sq hG0_pos.ne' hg11_pos.ne' hg22_pos.ne'] at hcoeff_nn
  have hc_pos : 0 < c_star ^ 2 := sq_pos_of_ne_zero hc_ne
  linarith only [hcoeff_nn, hc_pos]

/-- Pure rational identity collapsing `boostedGncHessCubicCoeff 0` to `-c_star ^ 2` at either
horizon pole where `h₁₀ = h₂₀ = 0`, `G₂ = G₃ = F₂ = F₃ = 0`, `F₀ = -G₀`, and
`U₂_star ^ 2 * h₁_2 + U₂_star * U₃_star * (h₁_3 + h₂_2) + U₃_star ^ 2 * h₂_3 = 0`. -/
lemma boostedGncHessCubicCoeff_pole_eq_neg_sq
    {G₀ F_r₀ h₁_r₀ h₁_2 h₁_3 h₂_r₀ h₂_2 h₂_3
     g₁₁₀ g₁₁_r₀ g₁₁_2 g₁₁_3 g₁₂₀ g₁₂_r₀ g₁₂_2 g₁₂_3 g₂₂₀ g₂₂_r₀ g₂₂_2 g₂₂_3
     c_star U₂_star U₃_star : ℝ}
    (hG₀ : G₀ ≠ 0) (_hΔ : g₁₁₀ * g₂₂₀ - g₁₂₀ ^ 2 ≠ 0)
    (hquad : U₂_star ^ 2 * h₁_2 + U₂_star * U₃_star * (h₁_3 + h₂_2) + U₃_star ^ 2 * h₂_3 = 0) :
    boostedGncHessCubicCoeff 0 G₀ 0 0 (-G₀) F_r₀ 0 0
      0 h₁_r₀ h₁_2 h₁_3 0 h₂_r₀ h₂_2 h₂_3
      g₁₁₀ g₁₁_r₀ g₁₁_2 g₁₁_3 g₁₂₀ g₁₂_r₀ g₁₂_2 g₁₂_3 g₂₂₀ g₂₂_r₀ g₂₂_2 g₂₂_3
      c_star U₂_star U₃_star = -c_star ^ 2 := by
  unfold boostedGncHessCubicCoeff
  have hsum : 0 * U₂_star * c_star + 0 * U₃_star * c_star + U₂_star ^ 2 * h₁_2 +
      U₂_star * U₃_star * (h₁_3 + h₂_2) + U₃_star ^ 2 * h₂_3 = 0 := by
    linarith only [hquad]
  rw [hsum]
  field_simp [hG₀]
  ring

/-- Local pole chart domain `{s : ℝ × ℝ | s.1 ^ 2 + s.2 ^ 2 < 1 / 2}`. -/
def poleChartDom2 : Set (ℝ × ℝ) :=
  {s : ℝ × ℝ | s.1 ^ 2 + s.2 ^ 2 < 1 / 2}

/-- Local pole chart `s ↦ mkVec3 s.1 s.2 (σ * √(1 - s.1² - s.2²))` (`σ ∈ {1, -1}`). -/
def poleChartMap2 (σ : ℝ) (s : ℝ × ℝ) : Vec3 :=
  mkVec3 s.1 s.2 (σ * Real.sqrt (1 - s.1 ^ 2 - s.2 ^ 2))

/-- Smoothness, `unitSphere2` mapping, and partial derivatives of `poleChartMap2 σ`. -/
lemma poleChart_smooth_and_partials {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsOpen poleChartDom2 ∧
    ((0 : ℝ), (0 : ℝ)) ∈ poleChartDom2 ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (poleChartMap2 σ) poleChartDom2 ∧
    (∀ s ∈ poleChartDom2, poleChartMap2 σ s ∈ unitSphere2) ∧
    (∀ s ∈ poleChartDom2,
      let z_s := Real.sqrt (1 - s.1 ^ 2 - s.2 ^ 2)
      fderiv ℝ (poleChartMap2 σ) s (1, 0) = mkVec3 1 0 (-σ * s.1 / z_s) ∧
      fderiv ℝ (poleChartMap2 σ) s (0, 1) = mkVec3 0 1 (-σ * s.2 / z_s)) := by
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hOpen : IsOpen poleChartDom2 :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ poleChartDom2 := by
    change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < 1 / 2; norm_num
  have hS2 : ∀ s ∈ poleChartDom2, poleChartMap2 σ s ∈ unitSphere2 := by
    intro s hs
    have hrad : 0 ≤ 1 - s.1 ^ 2 - s.2 ^ 2 := by
      change s.1 ^ 2 + s.2 ^ 2 < 1 / 2 at hs; linarith only [hs]
    change ‖poleChartMap2 σ s‖ = 1
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, poleChartMap2, mkVec3_zero, mkVec3_one, mkVec3_two,
      Real.norm_eq_abs, sq_abs]
    have hsq : (σ * Real.sqrt (1 - s.1 ^ 2 - s.2 ^ 2)) ^ 2 = 1 - s.1 ^ 2 - s.2 ^ 2 := by
      rw [mul_pow, hσ_sq, one_mul, Real.sq_sqrt hrad]
    rw [hsq]
    have h1 : s.1 ^ 2 + s.2 ^ 2 + (1 - s.1 ^ 2 - s.2 ^ 2) = 1 := by ring
    rw [h1, Real.sqrt_one]
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (poleChartMap2 σ) poleChartDom2 := by
    have hrad_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun s : ℝ × ℝ => Real.sqrt (1 - s.1 ^ 2 - s.2 ^ 2)) poleChartDom2 :=
      ((contDiffOn_const.sub (contDiff_fst.contDiffOn.pow 2)).sub
        (contDiff_snd.contDiffOn.pow 2)).sqrt fun s hs => by
        change s.1 ^ 2 + s.2 ^ 2 < 1 / 2 at hs
        have hpos : 0 < 1 - s.1 ^ 2 - s.2 ^ 2 := by linarith only [hs]
        exact hpos.ne'
    have hfn : poleChartMap2 σ = fun s : ℝ × ℝ =>
        s.1 • basisVec3 0 + s.2 • basisVec3 1 +
          (σ * Real.sqrt (1 - s.1 ^ 2 - s.2 ^ 2)) • basisVec3 2 := by
      funext s
      refine vec3_eq_of_coords ?_ ?_ ?_ <;>
        simp only [poleChartMap2, mkVec3_zero, mkVec3_one, mkVec3_two,
          basisVec3, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
          smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          mul_one, mul_zero, add_zero, zero_add]
    rw [hfn]
    exact (((contDiff_fst.contDiffOn.smul contDiffOn_const).add
      (contDiff_snd.contDiffOn.smul contDiffOn_const)).add
      ((contDiffOn_const.mul hrad_sm).smul contDiffOn_const))
  refine ⟨hOpen, h0_mem, hsm, hS2, fun s hs => ?_⟩
  dsimp only
  have hrad_pos : 0 < 1 - s.1 ^ 2 - s.2 ^ 2 := by
    change s.1 ^ 2 + s.2 ^ 2 < 1 / 2 at hs; linarith only [hs]
  have hχ_d : DifferentiableAt ℝ (poleChartMap2 σ) s :=
    ((hsm.contDiffAt (hOpen.mem_nhds hs)).of_le (by norm_num)).differentiableAt one_ne_zero
  apply fderiv_prod2_vec3_of_partial_hasDerivAt hχ_d
  · simp only [poleChartMap2, mkVec3_zero]
    exact (hasDerivAt_id' (0 : ℝ)).const_add s.1
  · simp only [poleChartMap2, mkVec3_one]
    exact hasDerivAt_const (0 : ℝ) s.2
  · simp only [poleChartMap2, mkVec3_two]
    have hpoly : HasDerivAt (fun t : ℝ => 1 - (s.1 + t) ^ 2 - s.2 ^ 2) (-2 * s.1) 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
        (((hasDerivAt_id' (0 : ℝ)).const_add s.1).fun_pow 2)).fun_sub
        (hasDerivAt_const (0 : ℝ) (s.2 ^ 2))
      have hval : ((0 : ℝ) - (2 : ℕ) * (s.1 + 0) ^ (2 - 1) * 1) - 0 = -2 * s.1 := by ring
      rwa [hval] at h1
    have h0_val : 1 - (s.1 + 0) ^ 2 - s.2 ^ 2 = 1 - s.1 ^ 2 - s.2 ^ 2 := by rw [add_zero]
    have hsq := (hpoly.sqrt (by rw [h0_val]; exact hrad_pos.ne')).const_mul σ
    rw [h0_val] at hsq
    have hval : σ * (-2 * s.1 / (2 * Real.sqrt (1 - s.1 ^ 2 - s.2 ^ 2))) =
        -σ * s.1 / Real.sqrt (1 - s.1 ^ 2 - s.2 ^ 2) := by ring
    rwa [hval] at hsq
  · simp only [poleChartMap2, mkVec3_zero]
    exact hasDerivAt_const (0 : ℝ) s.1
  · simp only [poleChartMap2, mkVec3_one]
    exact (hasDerivAt_id' (0 : ℝ)).const_add s.2
  · simp only [poleChartMap2, mkVec3_two]
    have hpoly : HasDerivAt (fun t : ℝ => 1 - s.1 ^ 2 - (s.2 + t) ^ 2) (-2 * s.2) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (1 - s.1 ^ 2)).fun_sub
        (((hasDerivAt_id' (0 : ℝ)).const_add s.2).fun_pow 2)
      have hval : (0 : ℝ) - (2 : ℕ) * (s.2 + 0) ^ (2 - 1) * 1 = -2 * s.2 := by ring
      rwa [hval] at h1
    have h0_val : 1 - s.1 ^ 2 - (s.2 + 0) ^ 2 = 1 - s.1 ^ 2 - s.2 ^ 2 := by rw [add_zero]
    have hsq := (hpoly.sqrt (by rw [h0_val]; exact hrad_pos.ne')).const_mul σ
    rw [h0_val] at hsq
    have hval : σ * (-2 * s.2 / (2 * Real.sqrt (1 - s.1 ^ 2 - s.2 ^ 2))) =
        -σ * s.2 / Real.sqrt (1 - s.1 ^ 2 - s.2 ^ 2) := by ring
    rwa [hval] at hsq

/-- Pole-chart (`σ ∈ {1, -1}`) sequential contradiction against failure of strict `T`-null
convexity of `ε_ext * r_fn` along meridian points `Ψ₀ (r_seq n) (sphereChart2 (y_seq n) 0)`
converging to `y_seq n → σ`. -/
lemma gnc_strict_T_null_convex_contradiction_pole
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {U : Set Vec4} {Z_gnc L₀ : VecField4} {ΦZ_gnc : ℝ → Vec4 → Vec4}
    {r_fn Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3}
    {Ω_gnc a₀ r₀ r₁ C_collar ε_ext σ : ℝ}
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ stationaryCylinder4 S.Ω₃)
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hCcol : 0 < C_collar)
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ r₀)
    (hε_cases : ε_ext = 1 ∨ ε_ext = -1)
    (hσ : σ = 1 ∨ σ = -1)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_gnc U)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hΓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Γ_DL U)
    (hboost_norm : ∀ x ∈ U, |Γ_DL x * gradNormSq4 S.g r_fn x - (r_fn x) ^ 2| ≤ C_collar * |r_fn x| ^ 3)
    (hrf_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_fn (stationaryFlow4 s x) = r_fn x)
    (hrf_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_fn (ΦZ_gnc θ x) = r_fn x)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ_i : Fin 4, HasDerivAt (fun θ => ΦZ_gnc θ x σ_i) (Z_gnc x σ_i) 0)
    (hL₀_null : ∀ x ∈ U, quadForm4 (S.g x) (L₀ x) = 0)
    (hK_null : ∀ x ∈ S.horizonCylinder, quadForm4 (S.g x) (stationaryVec4 x - Ω_gnc • Z_gnc x) = 0)
    (hK_norm : ∀ x ∈ S.horizonCylinder, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, S.g x μ ν * (stationaryVec4 x - Ω_gnc • Z_gnc x) μ) = α * pderiv4 ν r_fn x)
    (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ S.horizonCylinder)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ_gnc θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hKL₀ : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      bilinForm4 (S.g (Ψ₀ r q)) (collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc (Ψ₀ r q)) (L₀ (Ψ₀ r q)) = 1)
    (hL₀_orth : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (S.g (Ψ₀ r q)) (L₀ (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u) = 0)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hNHEK : ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (S.g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0))
    (hMerid_deriv : ∀ q ∈ unitSphere2, ∀ u : Vec3,
      @inner ℝ Vec3 _ q u = 0 → q 0 * u 1 - q 1 * u 0 = 0 →
      HasDerivAt
        (fun r => bilinForm4 (S.g (Ψ₀ r q))
          (collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u))
        0 0)
    (hFlow₁ : IsEffectivePeriodicKillingFlow4 S.g stationaryVec4 stationaryFlow4 Z_gnc ΦZ_gnc
      (boostedSubcollar4 U r_fn r₁) S.horizonCylinder)
    (hDegH₁ : IsDegenerateKillingHorizon4 S.g (fun x => stationaryVec4 x - Ω_gnc • Z_gnc x)
      (boostedSubcollar4 U r_fn r₁) S.horizonCylinder)
    {r_seq y_seq : ℕ → ℝ}
    (hy_Icc : ∀ n : ℕ, y_seq n ∈ Icc (-1 : ℝ) 1)
    (hr_ext : ∀ n : ℕ, 0 < ε_ext * r_seq n)
    (hr_lt : ∀ n : ℕ, |r_seq n| < r₁ / 9)
    (hr_lim : Tendsto r_seq atTop (𝓝 0))
    (hy_lim : Tendsto y_seq atTop (𝓝 σ))
    (hnot_seq : ∀ n : ℕ,
      ¬ IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun z => ε_ext * r_fn z)
        (Ψ₀ (r_seq n) (sphereChart2 (y_seq n) 0))) :
    False := by
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let U₂ := poleChartDom2
  let χ := poleChartMap2 σ
  obtain ⟨hU₂_open, h0_U₂, hχ_sm, hχ_S2, hχ_part⟩ := poleChart_smooth_and_partials hσ
  obtain ⟨G, F, h₁, h₂, g₁₁, g₁₂, g₂₂, hD_open, hΦ_sm, hcor_maps,
      hG_sm, hF_sm, hh₁_sm, hh₂_sm, hg₁₁_sm, hg₁₂_sm, hg₂₂_sm,
      hG_val, hpd_zeros, _hJ_cols, hpb_all, hvals_v0, hh_d0, hF_horizon⟩ :=
    corotChart_jacobian_and_pullback_boostedGnc S hOpenU hU_Ω ha₀ hr₀ hCcol hr₁_pos hr₁_le
      hZ_sm hrf_sm hΓ_sm hboost_norm hrf_ΦT hrf_ΦZ hΦZ_gen hL₀_null hK_null hK_norm
      hOpen_O hS2_O hrot_O hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hΨ₀_deriv hΨ₀_eq hKL₀ hL₀_orth hΓ_nhek
      hFlow₁ hDegH₁ hU₂_open hχ_sm hχ_S2
  let D_χ : Set LegVec4 := {z : LegVec4 | |z 1| < r₁ / 9 ∧ (z 2, z 3) ∈ U₂}
  let z₀ : LegVec4 := ![0, 0, 0, 0]
  have hz₀_D : z₀ ∈ D_χ := by
    refine ⟨?_, h0_U₂⟩
    change |(0 : ℝ)| < r₁ / 9; rw [abs_zero]; linarith only [hr₁_pos]
  have hdiff_z0 : ∀ {φ : LegVec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) φ D_χ → DifferentiableAt ℝ φ z₀ :=
    fun hφ => ((hφ.contDiffAt (hD_open.mem_nhds hz₀_D)).of_le (by norm_num)).differentiableAt one_ne_zero
  have hχ_orth := unitSphere2_chart_orth hU₂_open (hχ_sm.of_le (by norm_num)) hχ_S2
  -- 1. Radial meridian identity `s.1 * h₁(0, s) + s.2 * h₂(0, s) = 0` across `U₂`
  have hrad_h : ∀ s ∈ U₂, s.1 * h₁ ![0, 0, s.1, s.2] + s.2 * h₂ ![0, 0, s.1, s.2] = 0 := by
    intro s hs
    let q := χ s
    let e₁ := fderiv ℝ χ s (1, 0)
    let e₂ := fderiv ℝ χ s (0, 1)
    let u_rad : Vec3 := s.1 • e₁ + s.2 • e₂
    have hu_orth : @inner ℝ Vec3 _ q u_rad = 0 := by
      dsimp only [u_rad]
      rw [inner_add_right, inner_smul_right, inner_smul_right,
          hχ_orth s hs (1, 0), hχ_orth s hs (0, 1), mul_zero, mul_zero, add_zero]
    obtain ⟨he1, he2⟩ := hχ_part s hs
    have hu_ang : q 0 * u_rad 1 - q 1 * u_rad 0 = 0 := by
      dsimp only [q, χ, poleChartMap2, u_rad, e₁, e₂]
      rw [he1, he2]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_zero, mkVec3_one]
      ring
    have hd_zero := hMerid_deriv q (hχ_S2 s hs) u_rad hu_orth hu_ang
    obtain ⟨hd1, hd2⟩ := hh_d0 s hs
    have hd_comb := (hd1.const_mul s.1).add (hd2.const_mul s.2)
    have hlin_bil : ∀ r : ℝ,
        s.1 * bilinForm4 (S.g (Ψ₀ r q))
          (collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q e₁) +
        s.2 * bilinForm4 (S.g (Ψ₀ r q))
          (collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q e₂) =
        bilinForm4 (S.g (Ψ₀ r q))
          (collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u_rad) := by
      intro r
      dsimp only [u_rad]
      rw [map_add, map_smul, map_smul]
      unfold bilinForm4
      simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hd_comb' : HasDerivAt
        (fun r => bilinForm4 (S.g (Ψ₀ r q))
          (collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u_rad))
        (s.1 * h₁ ![0, 0, s.1, s.2] + s.2 * h₂ ![0, 0, s.1, s.2]) 0 := by
      have hfn_comb :
          ((fun y => s.1 * bilinForm4 (S.g (Ψ₀ y (poleChartMap2 σ s)))
              (collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc (Ψ₀ y (poleChartMap2 σ s)))
              ((fderiv ℝ (Ψ₀ y) (poleChartMap2 σ s)) ((fderiv ℝ (poleChartMap2 σ) s) (1, 0)))) +
           (fun y => s.2 * bilinForm4 (S.g (Ψ₀ y (poleChartMap2 σ s)))
              (collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc (Ψ₀ y (poleChartMap2 σ s)))
              ((fderiv ℝ (Ψ₀ y) (poleChartMap2 σ s)) ((fderiv ℝ (poleChartMap2 σ) s) (0, 1))))) =
          (fun r => bilinForm4 (S.g (Ψ₀ r q))
            (collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u_rad)) := by
        funext r; exact hlin_bil r
      exact hfn_comb ▸ hd_comb
    exact hd_comb'.deriv.symm.trans hd_zero.deriv
  -- Deduce `h₁ z₀ = 0`, `h₂ z₀ = 0`, and `a² h₁_2 + a b (h₁_3 + h₂_2) + b² h₂_3 = 0`
  have hh1_0 : h₁ z₀ = 0 := by
    let τ : ℕ → ℝ := fun m => (1 : ℝ) / ((m : ℝ) + 3)
    have hτ_pos : ∀ m : ℕ, 0 < τ m := fun m => div_pos one_pos (by positivity)
    have hτ_lt : ∀ m : ℕ, (τ m) ^ 2 + (0 : ℝ) ^ 2 < 1 / 2 := fun m => by
      have hle : τ m ≤ 1 / 3 := by
        dsimp only [τ]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      nlinarith [hτ_pos m, hle]
    have hτ_lim : Tendsto τ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (3 : ℝ) tendsto_natCast_atTop_atTop)
    have hz_τ : Tendsto (fun m => (![0, 0, τ m, 0] : LegVec4)) atTop (𝓝 z₀) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact hτ_lim
      · exact tendsto_const_nhds
    have hlim1 : Tendsto (fun m => h₁ ![0, 0, τ m, 0]) atTop (𝓝 (h₁ z₀)) :=
      (hh₁_sm.continuousOn.continuousAt (hD_open.mem_nhds hz₀_D)).tendsto.comp hz_τ
    have hzero_m : (fun m => h₁ ![0, 0, τ m, 0]) = fun _ => (0 : ℝ) := by
      ext m
      have h := hrad_h (τ m, 0) (hτ_lt m)
      dsimp only at h
      rw [zero_mul, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (hτ_pos m).ne'
    rw [hzero_m] at hlim1
    exact tendsto_nhds_unique hlim1 tendsto_const_nhds
  have hh2_0 : h₂ z₀ = 0 := by
    let τ : ℕ → ℝ := fun m => (1 : ℝ) / ((m : ℝ) + 3)
    have hτ_pos : ∀ m : ℕ, 0 < τ m := fun m => div_pos one_pos (by positivity)
    have hτ_lt : ∀ m : ℕ, (0 : ℝ) ^ 2 + (τ m) ^ 2 < 1 / 2 := fun m => by
      have hle : τ m ≤ 1 / 3 := by
        dsimp only [τ]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      nlinarith [hτ_pos m, hle]
    have hτ_lim : Tendsto τ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (3 : ℝ) tendsto_natCast_atTop_atTop)
    have hz_τ : Tendsto (fun m => (![0, 0, 0, τ m] : LegVec4)) atTop (𝓝 z₀) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact hτ_lim
    have hlim2 : Tendsto (fun m => h₂ ![0, 0, 0, τ m]) atTop (𝓝 (h₂ z₀)) :=
      (hh₂_sm.continuousOn.continuousAt (hD_open.mem_nhds hz₀_D)).tendsto.comp hz_τ
    have hzero_m : (fun m => h₂ ![0, 0, 0, τ m]) = fun _ => (0 : ℝ) := by
      ext m
      have h := hrad_h (0, τ m) (hτ_lt m)
      dsimp only at h
      rw [zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left (hτ_pos m).ne'
    rw [hzero_m] at hlim2
    exact tendsto_nhds_unique hlim2 tendsto_const_nhds
  have hh_quad : ∀ a b : ℝ,
      a ^ 2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₁ z₀ +
      a * b * (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₁ z₀ +
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z₀) +
      b ^ 2 * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₂ z₀ = 0 := by
    intro a b
    let ψ_ab : ℝ → ℝ := fun t => a * h₁ ![0, 0, t * a, t * b] + b * h₂ ![0, 0, t * a, t * b]
    have hd_ψ : HasDerivAt ψ_ab
        (a * (a * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₁ z₀ +
          b * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₁ z₀) +
         b * (a * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z₀ +
          b * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₂ z₀)) 0 :=
      ((leg_hasDerivAt_plane23_at_origin (hdiff_z0 hh₁_sm) a b).const_mul a).add
        ((leg_hasDerivAt_plane23_at_origin (hdiff_z0 hh₂_sm) a b).const_mul b)
    have hnhds_ab : {t : ℝ | (t * a, t * b) ∈ U₂} ∈ 𝓝 (0 : ℝ) := by
      have hc : Continuous (fun t : ℝ => (t * a, t * b)) :=
        (continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const)
      refine (hU₂_open.preimage hc).mem_nhds ?_
      change (0 * a, 0 * b) ∈ U₂
      rw [zero_mul, zero_mul]
      exact h0_U₂
    have hev0 : ψ_ab =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [hnhds_ab] with t ht
      by_cases ht0 : t = 0
      · dsimp only [ψ_ab]; rw [ht0, zero_mul, zero_mul]
        change a * h₁ z₀ + b * h₂ z₀ = 0
        rw [hh1_0, hh2_0, mul_zero, mul_zero, add_zero]
      · have hmul : t * ψ_ab t = 0 := by
          have h1 := hrad_h (t * a, t * b) ht
          dsimp only [ψ_ab] at h1 ⊢
          linarith only [h1]
        exact (mul_eq_zero.mp hmul).resolve_left ht0
    have hd0 := hd_ψ.deriv.symm.trans ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0).deriv
    linarith only [hd0]
  -- 2. Values of `G`, `g₁₁`, `g₁₂`, `g₂₂`, `F` and derivatives of `G`, `F` at `z₀`
  have hG0_val : G z₀ = 2 * a₀ ^ 2 := by
    rw [hG_val z₀ hz₀_D]
    change a₀ ^ 2 * (1 + (poleChartMap2 σ (0, 0) 2) ^ 2) = _
    dsimp only [poleChartMap2]; rw [mkVec3_two]
    have h1 : (1 : ℝ) - 0 ^ 2 - 0 ^ 2 = 1 := by ring
    rw [h1, Real.sqrt_one, mul_one, hσ_sq]; ring
  have hG0_pos : 0 < G z₀ := by rw [hG0_val]; positivity
  have hI_pole : {t : ℝ | t ^ 2 < 1 / 2} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds (by norm_num)
  have hpd2_G : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 G z₀ = 0 := by
    apply leg_pderiv4_two_at_origin (hdiff_z0 hG_sm)
    have hev : (fun t : ℝ => G ![0, 0, t, 0]) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => a₀ ^ 2 * (2 - t ^ 2) := by
      filter_upwards [hI_pole] with t ht
      change t ^ 2 < 1 / 2 at ht
      have hzt : (![0, 0, t, 0] : LegVec4) ∈ D_χ := ⟨by
        change |(0 : ℝ)| < r₁ / 9; rw [abs_zero]; linarith only [hr₁_pos],
        by change t ^ 2 + (0 : ℝ) ^ 2 < 1 / 2; linarith only [ht]⟩
      rw [hG_val ![0, 0, t, 0] hzt]
      change a₀ ^ 2 * (1 + (poleChartMap2 σ (t, 0) 2) ^ 2) = _
      dsimp only [poleChartMap2]; rw [mkVec3_two, mul_pow, hσ_sq, one_mul,
        Real.sq_sqrt (by linarith only [ht] : 0 ≤ 1 - t ^ 2 - (0 : ℝ) ^ 2)]
      ring
    have hd_poly : HasDerivAt (fun t : ℝ => a₀ ^ 2 * (2 - t ^ 2)) 0 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub ((hasDerivAt_id' (0 : ℝ)).pow 2)).const_mul (a₀ ^ 2)
      have hval : a₀ ^ 2 * ((0 : ℝ) - (2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) = 0 := by ring
      rwa [hval] at h1
    exact hd_poly.congr_of_eventuallyEq hev
  have hpd3_G : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 G z₀ = 0 := by
    apply leg_pderiv4_three_at_origin (hdiff_z0 hG_sm)
    have hev : (fun t : ℝ => G ![0, 0, 0, t]) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => a₀ ^ 2 * (2 - t ^ 2) := by
      filter_upwards [hI_pole] with t ht
      change t ^ 2 < 1 / 2 at ht
      have hzt : (![0, 0, 0, t] : LegVec4) ∈ D_χ := ⟨by
        change |(0 : ℝ)| < r₁ / 9; rw [abs_zero]; linarith only [hr₁_pos],
        by change (0 : ℝ) ^ 2 + t ^ 2 < 1 / 2; linarith only [ht]⟩
      rw [hG_val ![0, 0, 0, t] hzt]
      change a₀ ^ 2 * (1 + (poleChartMap2 σ (0, t) 2) ^ 2) = _
      dsimp only [poleChartMap2]; rw [mkVec3_two, mul_pow, hσ_sq, one_mul,
        Real.sq_sqrt (by linarith only [ht] : 0 ≤ 1 - (0 : ℝ) ^ 2 - t ^ 2)]
      ring
    have hd_poly : HasDerivAt (fun t : ℝ => a₀ ^ 2 * (2 - t ^ 2)) 0 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub ((hasDerivAt_id' (0 : ℝ)).pow 2)).const_mul (a₀ ^ 2)
      have hval : a₀ ^ 2 * ((0 : ℝ) - (2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) = 0 := by ring
      rwa [hval] at h1
    exact hd_poly.congr_of_eventuallyEq hev
  obtain ⟨_, _, _, _, hg11_v0, hg12_v0, hg22_v0⟩ := hvals_v0 0 0 0 hz₀_D
  obtain ⟨he1_0, he2_0⟩ := hχ_part (0, 0) h0_U₂
  have hq00_eq : χ (0, 0) = mkVec3 0 0 σ := by
    dsimp only [χ, poleChartMap2]
    have h1 : (1 : ℝ) - 0 ^ 2 - 0 ^ 2 = 1 := by ring
    rw [h1, Real.sqrt_one, mul_one]
  have he1_0_eq : fderiv ℝ χ (0, 0) (1, 0) = mkVec3 1 0 0 := by
    rw [he1_0]; congr 1; ring
  have he2_0_eq : fderiv ℝ χ (0, 0) (0, 1) = mkVec3 0 1 0 := by
    rw [he2_0]; congr 1; ring
  have hg11_0 : g₁₁ z₀ = 2 * a₀ ^ 2 := by
    change g₁₁ ![0, 0, 0, 0] = _; rw [hg11_v0]; unfold quadForm4
    rw [hNHEK (χ (0, 0)) (hχ_S2 (0, 0) h0_U₂) _ _
      (hχ_orth (0, 0) h0_U₂ (1, 0)) (hχ_orth (0, 0) h0_U₂ (1, 0)),
      hq00_eq, he1_0_eq, PiLp.inner_apply]
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      mkVec3_zero, mkVec3_one, mkVec3_two, hσ_sq]
    ring
  have hg12_0 : g₁₂ z₀ = 0 := by
    change g₁₂ ![0, 0, 0, 0] = _; rw [hg12_v0]
    rw [hNHEK (χ (0, 0)) (hχ_S2 (0, 0) h0_U₂) _ _
      (hχ_orth (0, 0) h0_U₂ (1, 0)) (hχ_orth (0, 0) h0_U₂ (0, 1)),
      hq00_eq, he1_0_eq, he2_0_eq, PiLp.inner_apply]
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      mkVec3_zero, mkVec3_one, mkVec3_two]
    ring
  have hg22_0 : g₂₂ z₀ = 2 * a₀ ^ 2 := by
    change g₂₂ ![0, 0, 0, 0] = _; rw [hg22_v0]; unfold quadForm4
    rw [hNHEK (χ (0, 0)) (hχ_S2 (0, 0) h0_U₂) _ _
      (hχ_orth (0, 0) h0_U₂ (0, 1)) (hχ_orth (0, 0) h0_U₂ (0, 1)),
      hq00_eq, he2_0_eq, PiLp.inner_apply]
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      mkVec3_zero, mkVec3_one, mkVec3_two, hσ_sq]
    ring
  have hΔ0_pos : 0 < g₁₁ z₀ * g₂₂ z₀ - (g₁₂ z₀) ^ 2 := by
    rw [hg11_0, hg12_0, hg22_0]
    have ha4 : 0 < a₀ ^ 4 := pow_pos ha₀ 4
    nlinarith only [ha4]
  have hF0_eq : F z₀ = -G z₀ := by
    have h1 := hF_horizon (0, 0) h0_U₂ hΔ0_pos
    change F z₀ = (g₂₂ z₀ * (h₁ z₀) ^ 2 - 2 * g₁₂ z₀ * h₁ z₀ * h₂ z₀ + g₁₁ z₀ * (h₂ z₀) ^ 2) /
      (g₁₁ z₀ * g₂₂ z₀ - (g₁₂ z₀) ^ 2) - G z₀ at h1
    rw [hh1_0, hh2_0] at h1
    norm_num at h1
    linarith only [h1]
  -- `F₂ = 0` and `F₃ = 0` since `h₁ z₀ = h₂ z₀ = 0` makes `hNormSq` vanish to second order
  have hpd_F_dir : ∀ (a b : ℝ),
      HasDerivAt (fun t : ℝ => F ![0, 0, t * a, t * b]) 0 0 := by
    intro a b
    let γ_ab : ℝ → LegVec4 := fun t => ![0, 0, t * a, t * b]
    have hγ0 : γ_ab 0 = z₀ := by
      ext i; fin_cases i <;>
        simp only [γ_ab, z₀, zero_mul]
    let Δ_t : ℝ → ℝ := fun t => g₁₁ (γ_ab t) * g₂₂ (γ_ab t) - (g₁₂ (γ_ab t)) ^ 2
    let N_t : ℝ → ℝ := fun t =>
      g₂₂ (γ_ab t) * (h₁ (γ_ab t)) ^ 2 - 2 * g₁₂ (γ_ab t) * h₁ (γ_ab t) * h₂ (γ_ab t) +
        g₁₁ (γ_ab t) * (h₂ (γ_ab t)) ^ 2
    have hhd : ∀ {φ : LegVec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) φ D_χ →
        HasDerivAt (fun t => φ (γ_ab t))
          (a * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 φ z₀ +
           b * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 φ z₀) 0 :=
      fun hφ => leg_hasDerivAt_plane23_at_origin (hdiff_z0 hφ) a b
    have hd_h1_sq : HasDerivAt (fun t => (h₁ (γ_ab t)) ^ 2) 0 0 := by
      have h1 := (hhd hh₁_sm).fun_pow 2
      rw [hγ0, hh1_0] at h1
      have hv : (2 : ℕ) * (0 : ℝ) ^ (2 - 1) *
          (a * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₁ z₀ +
           b * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₁ z₀) = 0 := by ring
      rwa [hv] at h1
    have hd_h2_sq : HasDerivAt (fun t => (h₂ (γ_ab t)) ^ 2) 0 0 := by
      have h1 := (hhd hh₂_sm).fun_pow 2
      rw [hγ0, hh2_0] at h1
      have hv : (2 : ℕ) * (0 : ℝ) ^ (2 - 1) *
          (a * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 h₂ z₀ +
           b * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 h₂ z₀) = 0 := by ring
      rwa [hv] at h1
    have hd_h12 : HasDerivAt (fun t => h₁ (γ_ab t) * h₂ (γ_ab t)) 0 0 := by
      have h1 := (hhd hh₁_sm).fun_mul (hhd hh₂_sm)
      rw [hγ0, hh1_0, hh2_0] at h1
      simpa only [mul_zero, zero_mul, add_zero] using h1
    have hd_N : HasDerivAt N_t 0 0 := by
      have h1 := (((hhd hg₂₂_sm).fun_mul hd_h1_sq).fun_sub
        (((hhd hg₁₂_sm).const_mul (2 : ℝ)).fun_mul hd_h12)).fun_add
        ((hhd hg₁₁_sm).fun_mul hd_h2_sq)
      rw [hγ0, hh1_0, hh2_0] at h1
      have hv : ((a * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₂₂ z₀ +
            b * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₂₂ z₀) * 0 ^ 2 +
            g₂₂ z₀ * 0 -
          (2 * (a * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₂ z₀ +
            b * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₂ z₀) * (0 * 0) +
            2 * g₁₂ z₀ * 0)) +
          ((a * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₁ z₀ +
            b * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₁ z₀) * 0 ^ 2 +
            g₁₁ z₀ * 0) = 0 := by ring
      have hN_eq : (fun t => g₂₂ (γ_ab t) * (h₁ (γ_ab t)) ^ 2 -
          2 * g₁₂ (γ_ab t) * (h₁ (γ_ab t) * h₂ (γ_ab t)) +
          g₁₁ (γ_ab t) * (h₂ (γ_ab t)) ^ 2) = N_t := by
        ext t; dsimp only [N_t]; ring
      rw [hv, hN_eq] at h1
      exact h1
    have hN0 : N_t 0 = 0 := by dsimp only [N_t]; rw [hγ0, hh1_0, hh2_0]; ring
    have hΔ0 : Δ_t 0 = g₁₁ z₀ * g₂₂ z₀ - (g₁₂ z₀) ^ 2 := by dsimp only [Δ_t]; rw [hγ0]
    have hd_Δ : HasDerivAt Δ_t
        ((a * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₁ z₀ +
          b * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₁ z₀) * g₂₂ (γ_ab 0) +
         g₁₁ (γ_ab 0) * (a * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₂₂ z₀ +
          b * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₂₂ z₀) -
         (2 : ℕ) * g₁₂ (γ_ab 0) ^ (2 - 1) *
          (a * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 g₁₂ z₀ +
           b * TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 g₁₂ z₀)) 0 :=
      ((hhd hg₁₁_sm).fun_mul (hhd hg₂₂_sm)).fun_sub ((hhd hg₁₂_sm).fun_pow 2)
    have hd_quot : HasDerivAt (fun t => N_t t / Δ_t t) 0 0 := by
      have h1 := hd_N.div hd_Δ (by rw [hΔ0]; exact hΔ0_pos.ne')
      rw [hN0, zero_mul, zero_mul, sub_self, zero_div] at h1
      exact h1
    have hd_G : HasDerivAt (fun t => G (γ_ab t)) 0 0 := by
      have h1 := hhd hG_sm
      rw [hpd2_G, hpd3_G, mul_zero, mul_zero, add_zero] at h1
      exact h1
    have hd_rhs : HasDerivAt (fun t => N_t t / Δ_t t - G (γ_ab t)) 0 0 := by
      simpa only [sub_zero] using hd_quot.fun_sub hd_G
    have hΔ_ca : ContinuousAt Δ_t 0 := hd_Δ.continuousAt
    have hU2_nhds : {t : ℝ | (t * a, t * b) ∈ U₂} ∈ 𝓝 (0 : ℝ) := by
      refine (hU₂_open.preimage
        ((continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const))).mem_nhds ?_
      change (0 * a, 0 * b) ∈ U₂; rw [zero_mul, zero_mul]; exact h0_U₂
    have hΔ_nhds : {t : ℝ | 0 < Δ_t t} ∈ 𝓝 (0 : ℝ) :=
      hΔ_ca.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by rw [hΔ0]; exact hΔ0_pos))
    have hev : (fun t : ℝ => F (γ_ab t)) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ => N_t t / Δ_t t - G (γ_ab t) := by
      filter_upwards [hU2_nhds, hΔ_nhds] with t htU htΔ
      exact hF_horizon (t * a, t * b) htU htΔ
    exact hd_rhs.congr_of_eventuallyEq hev
  have hpd2_F : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 F z₀ = 0 :=
    leg_pderiv4_two_at_origin (hdiff_z0 hF_sm) (by simpa only [mul_one, mul_zero] using hpd_F_dir 1 0)
  have hpd3_F : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 F z₀ = 0 :=
    leg_pderiv4_three_at_origin (hdiff_z0 hF_sm) (by simpa only [mul_one, mul_zero] using hpd_F_dir 0 1)
  -- 3. Map `sphereChart2 (y_seq n) 0` into `poleChartMap2 σ` for large `n`
  have hσy_lim : Tendsto (fun n => σ * y_seq n) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := σ)).mul hy_lim
    have hsq1 : σ * σ = 1 := by linarith only [hσ_sq]
    rwa [hsq1] at h1
  have h1my_lim : Tendsto (fun n => 1 - (y_seq n) ^ 2) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hy_lim.pow 2)
    rwa [hσ_sq, sub_self] at h1
  rcases Filter.eventually_atTop.mp (hσy_lim.eventually (isOpen_Ioi.mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    with ⟨N₁, hN₁⟩
  rcases Filter.eventually_atTop.mp (h1my_lim.eventually (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    with ⟨N₂, hN₂⟩
  let N₀ := max N₁ N₂
  let r_s : ℕ → ℝ := fun k => r_seq (k + N₀)
  let s_s : ℕ → ℝ × ℝ := fun k => (Real.sqrt (1 - (y_seq (k + N₀)) ^ 2), 0)
  have hrs_lim : Tendsto r_s atTop (𝓝 0) := hr_lim.comp (tendsto_add_atTop_nat N₀)
  have hss_lim : Tendsto s_s atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    have hsq_lim : Tendsto (fun k => Real.sqrt (1 - (y_seq (k + N₀)) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (h1my_lim.comp (tendsto_add_atTop_nat N₀))
    rw [Real.sqrt_zero] at hsq_lim
    exact hsq_lim.prodMk_nhds tendsto_const_nhds
  have hzs_mem : ∀ k : ℕ, (![0, r_s k, (s_s k).1, (s_s k).2] : LegVec4) ∈ D_χ := by
    intro k
    have hn_ge2 : N₂ ≤ k + N₀ := le_trans (le_max_right N₁ N₂) (Nat.le_add_left N₀ k)
    have h1my_nn : 0 ≤ 1 - (y_seq (k + N₀)) ^ 2 := by
      have hy_b := hy_Icc (k + N₀)
      nlinarith only [hy_b.1, hy_b.2]
    refine ⟨hr_lt (k + N₀), ?_⟩
    change (Real.sqrt (1 - (y_seq (k + N₀)) ^ 2)) ^ 2 + (0 : ℝ) ^ 2 < 1 / 2
    rw [Real.sq_sqrt h1my_nn]
    linarith [hN₂ (k + N₀) hn_ge2]
  have hnot_s : ∀ k : ℕ,
      ¬ IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun z => ε_ext * r_fn z)
        (Ψ₀ (r_s k) (χ (s_s k))) := by
    intro k
    have hn_ge1 : N₁ ≤ k + N₀ := le_trans (le_max_left N₁ N₂) (Nat.le_add_left N₀ k)
    have hσy_pos : 0 < σ * y_seq (k + N₀) := by linarith [hN₁ (k + N₀) hn_ge1]
    have hy_b := hy_Icc (k + N₀)
    have h1my_nn : 0 ≤ 1 - (y_seq (k + N₀)) ^ 2 := by nlinarith only [hy_b.1, hy_b.2]
    have hχ_eq : χ (s_s k) = sphereChart2 (y_seq (k + N₀)) 0 := by
      dsimp only [χ, poleChartMap2, sphereChart2, s_s]
      refine vec3_eq_of_coords ?_ ?_ ?_
      · rw [mkVec3_zero, mkVec3_zero, Real.cos_zero, mul_one]
      · rw [mkVec3_one, mkVec3_one, Real.sin_zero, mul_zero]
      · rw [mkVec3_two, mkVec3_two, Real.sq_sqrt h1my_nn]
        have hinner : 1 - (1 - (y_seq (k + N₀)) ^ 2) - (0 : ℝ) ^ 2 = (y_seq (k + N₀)) ^ 2 := by ring
        rw [hinner, Real.sqrt_sq_eq_abs]
        rcases hσ with rfl | rfl
        · rw [one_mul] at hσy_pos ⊢; exact abs_of_pos hσy_pos
        · have hy_neg : y_seq (k + N₀) < 0 := by linarith only [hσy_pos]
          rw [abs_of_neg hy_neg]; ring
    rw [hχ_eq]
    exact hnot_seq (k + N₀)
  obtain ⟨c_star, U₂_star, U₃_star, hunit, hnull, _hT_orth, hcoeff_nn⟩ :=
    corotChart_nonconvex_seq_limit_at_origin (Z_gnc := Z_gnc)
      S hOpenU hU_Ω ha₀ hr₁_pos hrf_sm hrf_ΦT hε_cases h0_U₂
      hD_open hΦ_sm hcor_maps hG_sm hF_sm hh₁_sm hh₂_sm hg₁₁_sm hg₁₂_sm hg₂₂_sm
      hG_val hpd_zeros hpb_all hΔ0_pos
      (fun k => hr_ext (k + N₀)) hrs_lim hss_lim hzs_mem hnot_s
  have hc_pos : 0 < c_star ^ 2 := by
    rw [hF0_eq, hG0_val, hh1_0, hh2_0, hg11_0, hg12_0, hg22_0] at hnull
    have ha2 : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀
    nlinarith only [hunit, hnull, ha2]
  rw [hpd2_G, hpd3_G, hF0_eq, hpd2_F, hpd3_F, hh1_0, hh2_0,
      boostedGncHessCubicCoeff_pole_eq_neg_sq hG0_pos.ne' hΔ0_pos.ne'
        (hh_quad U₂_star U₃_star)] at hcoeff_nn
  linarith only [hcoeff_nn, hc_pos]

/-- Global strict `T`-null convexity of the exterior-oriented boosted GNC radial function
`ε_ext * r_fn` across `{x ∈ boostedSubcollar4 U r_fn r_conv | 0 < ε_ext * r_fn x}` for a uniform
positive subcollar radius `r_conv ∈ (0, r₁ / 2]`. -/
lemma gnc_witness_strict_T_null_convex
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {U : Set Vec4} {Z_gnc L₀ : VecField4} {ΦZ_gnc : ℝ → Vec4 → Vec4}
    {r_fn Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3}
    {Ω_gnc a₀ r₀ r₁ C_collar ε_ext : ℝ}
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ stationaryCylinder4 S.Ω₃)
    (hΩ_ne : Ω_gnc ≠ 0) (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hCcol : 0 < C_collar)
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ r₀)
    (hε_cases : ε_ext = 1 ∨ ε_ext = -1)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_gnc U)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hΓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Γ_DL U)
    (hboost_norm : ∀ x ∈ U, |Γ_DL x * gradNormSq4 S.g r_fn x - (r_fn x) ^ 2| ≤ C_collar * |r_fn x| ^ 3)
    (hrf_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_fn (stationaryFlow4 s x) = r_fn x)
    (hrf_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_fn (ΦZ_gnc θ x) = r_fn x)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ_i : Fin 4, HasDerivAt (fun θ => ΦZ_gnc θ x σ_i) (Z_gnc x σ_i) 0)
    (hL₀_null : ∀ x ∈ U, quadForm4 (S.g x) (L₀ x) = 0)
    (hK_null : ∀ x ∈ S.horizonCylinder, quadForm4 (S.g x) (stationaryVec4 x - Ω_gnc • Z_gnc x) = 0)
    (hK_norm : ∀ x ∈ S.horizonCylinder, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, S.g x μ ν * (stationaryVec4 x - Ω_gnc • Z_gnc x) μ) = α * pderiv4 ν r_fn x)
    (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ S.horizonCylinder)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ_gnc θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hΨ₀_cov : ∀ x ∈ U, ∃ v : ℝ, ∃ q ∈ unitSphere2, stationaryFlow4 v (Ψ₀ (r_fn x) q) = x)
    (hKL₀ : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      bilinForm4 (S.g (Ψ₀ r q)) (collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc (Ψ₀ r q)) (L₀ (Ψ₀ r q)) = 1)
    (hL₀_orth : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (S.g (Ψ₀ r q)) (L₀ (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u) = 0)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hNHEK : ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (S.g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0))
    (hMerid_deriv : ∀ q ∈ unitSphere2, ∀ u : Vec3,
      @inner ℝ Vec3 _ q u = 0 → q 0 * u 1 - q 1 * u 0 = 0 →
      HasDerivAt
        (fun r => bilinForm4 (S.g (Ψ₀ r q))
          (collarHorizonGen4 stationaryVec4 Z_gnc Ω_gnc (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u))
        0 0)
    (hFlow₁ : IsEffectivePeriodicKillingFlow4 S.g stationaryVec4 stationaryFlow4 Z_gnc ΦZ_gnc
      (boostedSubcollar4 U r_fn r₁) S.horizonCylinder)
    (hDegH₁ : IsDegenerateKillingHorizon4 S.g (fun x => stationaryVec4 x - Ω_gnc • Z_gnc x)
      (boostedSubcollar4 U r_fn r₁) S.horizonCylinder) :
    ∃ r_conv : ℝ, 0 < r_conv ∧ r_conv ≤ r₁ / 2 ∧
      ∀ x ∈ boostedSubcollar4 U r_fn r_conv, 0 < ε_ext * r_fn x →
        IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun z => ε_ext * r_fn z) x := by
  by_contra hno
  push Not at hno
  let ρ_n : ℕ → ℝ := fun n => (r₁ / 18) / ((n : ℝ) + 1)
  have hρ_pos : ∀ n : ℕ, 0 < ρ_n n := fun n => div_pos (by linarith only [hr₁_pos]) (by positivity)
  have hρ_le18 : ∀ n : ℕ, ρ_n n ≤ r₁ / 18 := fun n =>
    div_le_self (by linarith only [hr₁_pos]) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hex_n : ∀ n : ℕ, ∃ (r : ℝ) (y : ℝ),
      |r| < ρ_n n ∧ 0 < ε_ext * r ∧ y ∈ Icc (-1 : ℝ) 1 ∧
      ¬ IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun z => ε_ext * r_fn z)
        (Ψ₀ r (sphereChart2 y 0)) := by
    intro n
    rcases hno (ρ_n n) (hρ_pos n) (by linarith [hρ_le18 n, hr₁_pos]) with
      ⟨x, hx_sub, hx_ext, hx_not⟩
    have hx_sub1 : x ∈ boostedSubcollar4 U r_fn r₁ :=
      ⟨hx_sub.1, lt_of_lt_of_le hx_sub.2 (by linarith [hρ_le18 n, hr₁_pos])⟩
    obtain ⟨y, hy_Icc, hy_not⟩ :=
      meridian_reduction_of_nonconvex_gnc_point S hOpenU hU_Ω hr₁_le hrf_sm hrf_ΦT hrf_ΦZ
        hS2_O hΨ₀_U hΨ₀_rf hΨ₀_eq hΨ₀_cov hFlow₁ hx_sub1 hx_not
    exact ⟨r_fn x, y, hx_sub.2, hx_ext, hy_Icc, hy_not⟩
  let r_raw : ℕ → ℝ := fun n => Classical.choose (hex_n n)
  let y_raw : ℕ → ℝ := fun n => Classical.choose (Classical.choose_spec (hex_n n))
  have hraw_spec := fun n => Classical.choose_spec (Classical.choose_spec (hex_n n))
  obtain ⟨y_star, hy_star_Icc, φ, hφ_mono, hy_lim⟩ :=
    isCompact_Icc.tendsto_subseq fun n => (hraw_spec n).2.2.1
  let r_seq : ℕ → ℝ := fun k => r_raw (φ k)
  let y_seq : ℕ → ℝ := fun k => y_raw (φ k)
  have hr_lim : Tendsto r_seq atTop (𝓝 0) := by
    have hρ_sub : Tendsto (fun k => ρ_n (φ k)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).comp
        hφ_mono.tendsto_atTop
    exact squeeze_zero_norm' (Filter.Eventually.of_forall fun k => by
      rw [Real.norm_eq_abs]; exact (hraw_spec (φ k)).1.le) hρ_sub
  have hr_lt : ∀ k : ℕ, |r_seq k| < r₁ / 9 := fun k =>
    lt_of_lt_of_le (hraw_spec (φ k)).1 (by linarith [hρ_le18 (φ k), hr₁_pos])
  by_cases hy1 : y_star = 1
  · subst hy1
    exact gnc_strict_T_null_convex_contradiction_pole S hOpenU hU_Ω ha₀ hr₀ hCcol hr₁_pos hr₁_le
      hε_cases (Or.inl rfl) hZ_sm hrf_sm hΓ_sm hboost_norm hrf_ΦT hrf_ΦZ hΦZ_gen hL₀_null
      hK_null hK_norm hOpen_O hS2_O hrot_O hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hΨ₀_deriv hΨ₀_eq
      hKL₀ hL₀_orth hΓ_nhek hNHEK hMerid_deriv hFlow₁ hDegH₁
      (fun k => (hraw_spec (φ k)).2.2.1) (fun k => (hraw_spec (φ k)).2.1) hr_lt hr_lim hy_lim
      (fun k => (hraw_spec (φ k)).2.2.2)
  · by_cases hym1 : y_star = -1
    · subst hym1
      exact gnc_strict_T_null_convex_contradiction_pole S hOpenU hU_Ω ha₀ hr₀ hCcol hr₁_pos hr₁_le
        hε_cases (Or.inr rfl) hZ_sm hrf_sm hΓ_sm hboost_norm hrf_ΦT hrf_ΦZ hΦZ_gen hL₀_null
        hK_null hK_norm hOpen_O hS2_O hrot_O hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hΨ₀_deriv hΨ₀_eq
        hKL₀ hL₀_orth hΓ_nhek hNHEK hMerid_deriv hFlow₁ hDegH₁
        (fun k => (hraw_spec (φ k)).2.2.1) (fun k => (hraw_spec (φ k)).2.1) hr_lt hr_lim hy_lim
        (fun k => (hraw_spec (φ k)).2.2.2)
    · have hy_ioo : y_star ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hy_star_Icc.1 (Ne.symm hym1), lt_of_le_of_ne hy_star_Icc.2 hy1⟩
      exact gnc_strict_T_null_convex_contradiction_belt S hOpenU hU_Ω hΩ_ne ha₀ hr₀ hCcol
        hr₁_pos hr₁_le hε_cases hZ_sm hrf_sm hΓ_sm hboost_norm hrf_ΦT hrf_ΦZ hΦZ_gen hL₀_null
        hK_null hK_norm hOpen_O hS2_O hrot_O hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hΨ₀_deriv hΨ₀_eq
        hKL₀ hL₀_orth hΓ_nhek hNHEK hMerid_deriv hFlow₁ hDegH₁ hy_ioo
        (fun k => (hraw_spec (φ k)).2.1) hr_lt hr_lim hy_lim
        (fun k => (hraw_spec (φ k)).2.2.2)

/-- Synchronized convex boosted Gaussian null subcollar calibrated against a
`CalibratedHawkingCollar4 S`: packages the exterior-oriented GNC radial coordinate `ρ_ext`
(`0 < ρ_ext` on `S.exteriorDomain`, strictly `T`-null convex everywhere on
`stationaryCylinder4 W_shell ∩ S.exteriorDomain`), horizon pole zero `C.Z_col x_ax = 0`, open and
compact subshells `{|ρ_ext (0, q)| < r_a}` / `{|ρ_ext (0, q)| ≤ r_a}`, and nonvanishing spatial
gradient of `ρ_ext`. -/
structure SynchronizedConvexGncCollar4
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    (C : S.CalibratedHawkingCollar4) where
  r_shell : ℝ
  r_shell_pos : 0 < r_shell
  W_shell : Set Vec3
  W_shell_open : IsOpen W_shell
  W_shell_connected : IsConnected W_shell
  W_shell_sub : W_shell ⊆ C.W_col
  horizon_sub_W_shell : S.horizonSection3 ⊆ W_shell
  ρ_ext : Vec4 → ℝ
  ρ_ext_smooth : ContDiffOn ℝ (⊤ : ℕ∞) ρ_ext (stationaryCylinder4 W_shell)
  axis_horizon_point : ∃ x_ax ∈ S.horizonCylinder, C.Z_col x_ax = 0
  ρ_abs_lt : ∀ x ∈ stationaryCylinder4 W_shell, |ρ_ext x| < r_shell
  ρ_stationary :
    ∀ s : ℝ, ∀ x ∈ stationaryCylinder4 W_shell, ρ_ext (stationaryFlow4 s x) = ρ_ext x
  ρ_rot_invariant :
    ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_shell, ρ_ext (C.ΦZ_col θ x) = ρ_ext x
  horizon_iff_zero :
    ∀ x ∈ stationaryCylinder4 W_shell, x ∈ S.horizonCylinder ↔ ρ_ext x = 0
  exterior_iff_pos :
    ∀ x ∈ stationaryCylinder4 W_shell, x ∈ S.exteriorDomain ↔ 0 < ρ_ext x
  subshell_open :
    ∀ r_a ∈ Ioc (0 : ℝ) r_shell,
      IsOpen {q ∈ W_shell | |ρ_ext (spacetimePoint4 0 q)| < r_a} ∧
      S.horizonSection3 ⊆ {q ∈ W_shell | |ρ_ext (spacetimePoint4 0 q)| < r_a}
  subshell_compact :
    ∀ r_a ∈ Ioo (0 : ℝ) r_shell,
      IsCompact {q ∈ W_shell | |ρ_ext (spacetimePoint4 0 q)| ≤ r_a}
  strict_T_null_convex_exterior :
    ∀ x ∈ stationaryCylinder4 W_shell, 0 < ρ_ext x →
      IsStrictlyTNullConvexAt4 S.g stationaryVec4 ρ_ext x
  grad_ρ_spatial_ne_zero :
    ∀ q ∈ W_shell, 0 < ρ_ext (spacetimePoint4 0 q) →
      ∃ i : Fin 3, pderiv4 i.succ ρ_ext (spacetimePoint4 0 q) ≠ 0

/-- Synthesizes a `SynchronizedConvexGncCollar4 S C` for any `CalibratedHawkingCollar4 S` by
combining `exists_stationary_gnc_collar`, `subcollar_killing_of_stationary_gnc_collar_witness`,
`synchronize_collar_with_gnc_witness`, and `gnc_witness_strict_T_null_convex`. -/
theorem exists_synchronized_convex_gnc_collar
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    (C : S.CalibratedHawkingCollar4) :
    Nonempty (SynchronizedConvexGncCollar4 S C) := by
  rcases (exists_stationary_gnc_collar S.horizon_data).exists_gnc_collar with
    ⟨U, Z_gnc, L₀, ΦZ_gnc, r_aff, r_fn, Γ_DL, A_aux, Ψ₀, O_S2, Ω_gnc, a₀, r₀, C_collar, hW⟩
  rcases subcollar_killing_of_stationary_gnc_collar_witness S.horizon_data ⟨hW⟩ with
    ⟨r₁, hr₁_pos, hr₁_le, hKill₁, hFlow₁, hDegH₁⟩
  rcases hW with
    ⟨hOpenU, hU_Ω, _hH_U, hΩ_ne, ha₀, hr₀, hCcol, hΦT_U,
     hZ_sm, _hL₀_sm, _hra_sm, hrf_sm, hΓ_sm,
     hH_rf, _hH_ra, _hrf_lt, hrf_reg, hrf_null,
     _hΓ_bds, hrf_def, hra_ΦT, hra_ΦZ, hΓ_ΦT, hΓ_ΦZ, _hT_Γ, _hZ_Γ, _hL₀_Γ, hboost_norm,
     hΦZ_sm, hΦZ_U, hΦZ_H, hΦZ_zero, hΦZ_add, hΦZ_per, hΦZ_eff, hΦZ_gen, hTZ, hFlows,
     _hL₀_calU, _hKL₀_H, hL₀_null, _hL₀_geod, _hL₀_Z, _hL₀_T, _hL₀_gauge,
     hK_ne, hK_null, hK_norm, hK_geod, _hjets,
     hOpen_O, hS2_O, hrot_O, hΨ₀_sm, hΨ₀_U, hΨ₀_H, hΨ₀_rf, hΨ₀_deriv, hΨ₀_eq, hΨ₀_cov,
     hKL₀, hL₀_orth, hΓ_nhek, hNHEK, hMerid_deriv, _⟩
  have hrf_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_fn (stationaryFlow4 s x) = r_fn x := fun s x hx => by
    rw [hrf_def (stationaryFlow4 s x) (hΦT_U s hx), hra_ΦT s x hx, hΓ_ΦT s x hx, ← hrf_def x hx]
  have hrf_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_fn (ΦZ_gnc θ x) = r_fn x := fun θ x hx => by
    rw [hrf_def (ΦZ_gnc θ x) (hΦZ_U θ hx), hra_ΦZ θ x hx, hΓ_ΦZ θ x hx, ← hrf_def x hx]
  obtain ⟨r_sync, ε_ext, W_sync, hrs_pos, hrs_le_half, hε_cases, hWs_open, _hWs_conn,
      hWs_sub_C, _hH_Ws, hUs_eq, hx_pole_H, hZC_pole, _hωZ_eq, hrf_ΦZC, hH_iff_s, hext_iff_s⟩ :=
    synchronize_collar_with_gnc_witness S C hOpenU hU_Ω hΩ_ne ha₀ hr₀ hr₁_pos hr₁_le
      hΦT_U hZ_sm hrf_sm hH_rf hrf_reg hrf_null hrf_ΦT hrf_ΦZ
      hΦZ_sm hΦZ_U hΦZ_H hΦZ_zero hΦZ_add hΦZ_per hΦZ_eff hΦZ_gen hTZ hFlows
      hL₀_null hK_ne hK_null hK_norm hK_geod
      hOpen_O hS2_O hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hΨ₀_eq hΨ₀_cov hKL₀ hL₀_orth hNHEK hKill₁
  obtain ⟨r_conv, hrc_pos, hrc_le_half, hconv_ext⟩ :=
    gnc_witness_strict_T_null_convex S hOpenU hU_Ω hΩ_ne ha₀ hr₀ hCcol hr₁_pos hr₁_le hε_cases
      hZ_sm hrf_sm hΓ_sm hboost_norm hrf_ΦT hrf_ΦZ hΦZ_gen hL₀_null hK_null hK_norm
      hOpen_O hS2_O hrot_O hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hΨ₀_deriv hΨ₀_eq hΨ₀_cov
      hKL₀ hL₀_orth hΓ_nhek hNHEK hMerid_deriv hFlow₁ hDegH₁
  let r_shell : ℝ := min r_sync r_conv
  have hrsh_pos : 0 < r_shell := lt_min hrs_pos hrc_pos
  have hrsh_le_sync : r_shell ≤ r_sync := min_le_left _ _
  have hrsh_le_conv : r_shell ≤ r_conv := min_le_right _ _
  have hrsh_le_r0 : r_shell ≤ r₀ :=
    le_trans hrsh_le_sync (le_trans hrs_le_half (le_trans (half_le_self hr₁_pos.le) hr₁_le))
  have hε_sq : ε_ext * ε_ext = 1 := by rcases hε_cases with rfl | rfl <;> norm_num
  have hε_abs : |ε_ext| = 1 := by rcases hε_cases with rfl | rfl <;> norm_num
  let ρ_ext : Vec4 → ℝ := fun x => ε_ext * r_fn x
  have hSub_sh := subcollar_open_and_equivariant_of_boosted_collar
    hOpenU hrsh_pos hrf_sm.continuousOn hH_rf hΦT_U hΦZ_U hrf_ΦT hrf_ΦZ
  let W_shell : Set Vec3 := {q ∈ S.Ω₃ | spacetimePoint4 0 q ∈ boostedSubcollar4 U r_fn r_shell}
  have hUsh_cyl : boostedSubcollar4 U r_fn r_shell = stationaryCylinder4 W_shell := by
    ext x; constructor
    · intro hx
      refine ⟨hU_Ω hx.1, ?_⟩
      have hfl : stationaryFlow4 (-x 0) x = spacetimePoint4 0 (spatialProj4 x) := by
        have hfl0 : stationaryFlow4 (-x 0) (spacetimePoint4 (x 0) (spatialProj4 x)) =
            spacetimePoint4 0 (spatialProj4 x) := by
          rw [stationaryFlow4_spacetimePoint4_e4, add_neg_cancel]
        rwa [spacetimePoint4_spatialProj4_e4] at hfl0
      rw [← hfl]; exact hSub_sh.2.2.2.1 (-x 0) hx
    · rintro ⟨_, hx0⟩
      have hfl : stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) = x := by
        rw [stationaryFlow4_spacetimePoint4_e4, zero_add, spacetimePoint4_spatialProj4_e4]
      rw [← hfl]; exact hSub_sh.2.2.2.1 (x 0) hx0
  have hUsh_sub_Usync : stationaryCylinder4 W_shell ⊆ stationaryCylinder4 W_sync := by
    rw [← hUsh_cyl, hUs_eq]
    exact fun _ hx => ⟨hx.1, lt_of_lt_of_le hx.2 hrsh_le_sync⟩
  have hWsh_open : IsOpen W_shell := by
    apply isOpen_of_isOpen_stationaryCylinder4_e4
    rw [← hUsh_cyl]; exact hSub_sh.1
  have hWsh_sub_C : W_shell ⊆ C.W_col := fun q hq => by
    apply hWs_sub_C
    have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 W_shell := by
      rw [← hUsh_cyl]; exact hq.2
    have hx' := hUsh_sub_Usync hx
    change spatialProj4 (spacetimePoint4 0 q) ∈ W_sync at hx'
    rwa [spatialProj4_spacetimePoint4_e4] at hx'
  have hH_Wsh : S.horizonSection3 ⊆ W_shell := fun q hq => by
    refine ⟨S.horizonSection3_sub_Ω₃ hq, hSub_sh.2.2.1 ?_⟩
    change spatialProj4 (spacetimePoint4 0 q) ∈ S.horizonSection3
    rwa [spatialProj4_spacetimePoint4_e4]
  have hWsh_conn : IsConnected W_shell := by
    let map_gnc : ℝ × ℝ × Vec3 → Vec4 := fun p => stationaryFlow4 p.1 (Ψ₀ p.2.1 p.2.2)
    have hmap_cont : ContinuousOn map_gnc (Set.univ ×ˢ (Ioo (-r_shell) r_shell ×ˢ unitSphere2)) := by
      have hψ_c : ContinuousOn (fun p : ℝ × ℝ × Vec3 => Ψ₀ p.2.1 p.2.2)
          (Set.univ ×ˢ (Ioo (-r_shell) r_shell ×ˢ unitSphere2)) :=
        hΨ₀_sm.continuousOn.comp continuous_snd.continuousOn fun p hp =>
          ⟨⟨lt_of_le_of_lt (neg_le_neg hrsh_le_r0) hp.2.1.1,
            lt_of_lt_of_le hp.2.1.2 hrsh_le_r0⟩, hS2_O hp.2.2⟩
      unfold map_gnc stationaryFlow4
      exact hψ_c.add (continuous_fst.continuousOn.smul continuousOn_const)
    have hUsh_img : boostedSubcollar4 U r_fn r_shell =
        map_gnc '' (Set.univ ×ˢ (Ioo (-r_shell) r_shell ×ˢ unitSphere2)) := by
      ext x; constructor
      · rintro ⟨hxU, hr_lt⟩
        obtain ⟨v, q, hq_S2, hvq⟩ := hΨ₀_cov x hxU
        exact ⟨(v, r_fn x, q), ⟨trivial, abs_lt.mp hr_lt, hq_S2⟩, hvq⟩
      · rintro ⟨⟨v, r, q⟩, ⟨_, hr_ioo, hq_S2⟩, rfl⟩
        have hr0_mem : r ∈ Ioo (-r₀) r₀ :=
          ⟨lt_of_le_of_lt (neg_le_neg hrsh_le_r0) hr_ioo.1, lt_of_lt_of_le hr_ioo.2 hrsh_le_r0⟩
        have hx0_U : Ψ₀ r q ∈ U := hΨ₀_U r hr0_mem q (hS2_O hq_S2)
        refine ⟨hΦT_U v hx0_U, ?_⟩
        dsimp only [map_gnc]
        rw [hrf_ΦT v (Ψ₀ r q) hx0_U, hΨ₀_rf r hr0_mem q (hS2_O hq_S2)]
        exact abs_lt.mpr hr_ioo
    have hUsh_conn : IsConnected (boostedSubcollar4 U r_fn r_shell) := by
      rw [hUsh_img]
      exact (isConnected_univ.prod
        ((isConnected_Ioo (by linarith only [hrsh_pos] : -r_shell < r_shell)).prod
          isConnected_unitSphere2_ci)).image _ hmap_cont
    have hW_img : W_shell = spatialProj4 '' boostedSubcollar4 U r_fn r_shell := by
      ext q; constructor
      · intro hq; exact ⟨spacetimePoint4 0 q, hq.2, spatialProj4_spacetimePoint4_e4 0 q⟩
      · rintro ⟨x, hx, rfl⟩; rw [hUsh_cyl] at hx; exact hx
    rw [hW_img]
    exact hUsh_conn.image _ continuous_spatialProj4_e4.continuousOn
  have hρ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ρ_ext (stationaryCylinder4 W_shell) :=
    (contDiffOn_const (c := ε_ext)).mul (hrf_sm.mono fun x hx => by
      rw [← hUsh_cyl] at hx; exact hx.1)
  have hρ_abs : ∀ x ∈ stationaryCylinder4 W_shell, |ρ_ext x| < r_shell := by
    intro x hx
    rw [← hUsh_cyl] at hx
    dsimp only [ρ_ext]; rw [abs_mul, hε_abs, one_mul]; exact hx.2
  have hρ_stat : ∀ s : ℝ, ∀ x ∈ stationaryCylinder4 W_shell,
      ρ_ext (stationaryFlow4 s x) = ρ_ext x := fun s x hx => by
    rw [← hUsh_cyl] at hx
    dsimp only [ρ_ext]; rw [hrf_ΦT s x hx.1]
  have hρ_rot : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_shell,
      ρ_ext (C.ΦZ_col θ x) = ρ_ext x := fun θ x hx => by
    dsimp only [ρ_ext]; rw [hrf_ΦZC θ x (hUsh_sub_Usync hx)]
  have hH_iff : ∀ x ∈ stationaryCylinder4 W_shell, x ∈ S.horizonCylinder ↔ ρ_ext x = 0 :=
    fun x hx => hH_iff_s x (hUsh_sub_Usync hx)
  have hext_iff : ∀ x ∈ stationaryCylinder4 W_shell, x ∈ S.exteriorDomain ↔ 0 < ρ_ext x :=
    fun x hx => hext_iff_s x (hUsh_sub_Usync hx)
  have hconv_sh : ∀ x ∈ stationaryCylinder4 W_shell, 0 < ρ_ext x →
      IsStrictlyTNullConvexAt4 S.g stationaryVec4 ρ_ext x := fun x hx hpos => by
    rw [← hUsh_cyl] at hx
    exact hconv_ext x ⟨hx.1, lt_of_lt_of_le hx.2 hrsh_le_conv⟩ hpos
  refine ⟨{
    r_shell := r_shell
    r_shell_pos := hrsh_pos
    W_shell := W_shell
    W_shell_open := hWsh_open
    W_shell_connected := hWsh_conn
    W_shell_sub := hWsh_sub_C
    horizon_sub_W_shell := hH_Wsh
    ρ_ext := ρ_ext
    ρ_ext_smooth := hρ_sm
    axis_horizon_point := ⟨Ψ₀ 0 (mkVec3 0 0 1), hx_pole_H, hZC_pole⟩
    ρ_abs_lt := hρ_abs
    ρ_stationary := hρ_stat
    ρ_rot_invariant := hρ_rot
    horizon_iff_zero := hH_iff
    exterior_iff_pos := hext_iff
    subshell_open := fun r_a hra => by
      have hsp_c : Continuous (fun q : Vec3 => spacetimePoint4 0 q) :=
        continuous_spacetimePoint4_e4.comp (continuous_const.prodMk continuous_id)
      have hcont_q : ContinuousOn (fun q : Vec3 => |ρ_ext (spacetimePoint4 0 q)|) W_shell :=
        continuous_abs.comp_continuousOn
          (hρ_sm.continuousOn.comp hsp_c.continuousOn fun q hq => by
            change spatialProj4 (spacetimePoint4 0 q) ∈ W_shell
            rwa [spatialProj4_spacetimePoint4_e4])
      refine ⟨hcont_q.isOpen_inter_preimage hWsh_open isOpen_Iio, fun q hq => ?_⟩
      refine ⟨hH_Wsh hq, ?_⟩
      have hxH : spacetimePoint4 0 q ∈ S.horizonCylinder := by
        change spatialProj4 (spacetimePoint4 0 q) ∈ S.horizonSection3
        rwa [spatialProj4_spacetimePoint4_e4]
      have hx_sh : spacetimePoint4 0 q ∈ stationaryCylinder4 W_shell := by
        change spatialProj4 (spacetimePoint4 0 q) ∈ W_shell
        rw [spatialProj4_spacetimePoint4_e4]; exact hH_Wsh hq
      rw [(hH_iff _ hx_sh).mp hxH, abs_zero]
      exact hra.1
    subshell_compact := fun r_a hra => by
      let Φ_sh : ℝ × Vec3 → Vec3 := fun p => spatialProj4 (Ψ₀ (ε_ext * p.1) p.2)
      have hK_prod : IsCompact (Icc (-r_a) r_a ×ˢ unitSphere2) :=
        isCompact_Icc.prod isCompact_unitSphere2
      have hΦ_cont : ContinuousOn Φ_sh (Icc (-r_a) r_a ×ˢ unitSphere2) := by
        have harg : ContinuousOn (fun p : ℝ × Vec3 => (ε_ext * p.1, p.2))
            (Icc (-r_a) r_a ×ˢ unitSphere2) :=
          ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
        have hmaps : MapsTo (fun p : ℝ × Vec3 => (ε_ext * p.1, p.2))
            (Icc (-r_a) r_a ×ˢ unitSphere2) (Ioo (-r₀) r₀ ×ˢ O_S2) := by
          rintro ⟨ρ, u⟩ ⟨hρ, hu⟩
          refine ⟨abs_lt.mp ?_, hS2_O hu⟩
          rw [abs_mul, hε_abs, one_mul]
          exact lt_of_le_of_lt (abs_le.mpr hρ) (lt_of_lt_of_le hra.2 hrsh_le_r0)
        exact continuous_spatialProj4_e4.comp_continuousOn (hΨ₀_sm.continuousOn.comp harg hmaps)
      have himg : {q ∈ W_shell | |ρ_ext (spacetimePoint4 0 q)| ≤ r_a} =
          Φ_sh '' (Icc (-r_a) r_a ×ˢ unitSphere2) := by
        ext q; constructor
        · rintro ⟨hq_sh, hρ_le⟩
          let x := spacetimePoint4 0 q
          have hx_sub : x ∈ boostedSubcollar4 U r_fn r_shell := hq_sh.2
          obtain ⟨v, u, hu_S2, hvu⟩ := hΨ₀_cov x hx_sub.1
          refine ⟨(ρ_ext x, u), ⟨abs_le.mp hρ_le, hu_S2⟩, ?_⟩
          dsimp only [Φ_sh, ρ_ext]
          have hmul : ε_ext * (ε_ext * r_fn x) = r_fn x := by
            rw [← mul_assoc, hε_sq, one_mul]
          rw [hmul, ← spatialProj4_stationaryFlow4_e4 v (Ψ₀ (r_fn x) u), hvu,
              spatialProj4_spacetimePoint4_e4]
        · rintro ⟨⟨ρ, u⟩, ⟨hρ_icc, hu_S2⟩, rfl⟩
          have hρ_abs_le : |ρ| ≤ r_a := abs_le.mpr hρ_icc
          have hερ_r0 : ε_ext * ρ ∈ Ioo (-r₀) r₀ := by
            apply abs_lt.mp
            rw [abs_mul, hε_abs, one_mul]
            exact lt_of_le_of_lt hρ_abs_le (lt_of_lt_of_le hra.2 hrsh_le_r0)
          let y := Ψ₀ (ε_ext * ρ) u
          have hy_U : y ∈ U := hΨ₀_U (ε_ext * ρ) hερ_r0 u (hS2_O hu_S2)
          have hy_rf : r_fn y = ε_ext * ρ := hΨ₀_rf (ε_ext * ρ) hερ_r0 u (hS2_O hu_S2)
          have hy_sub : y ∈ boostedSubcollar4 U r_fn r_shell := by
            refine ⟨hy_U, ?_⟩
            rw [hy_rf, abs_mul, hε_abs, one_mul]
            exact lt_of_le_of_lt hρ_abs_le hra.2
          have hy_sh : y ∈ stationaryCylinder4 W_shell := by rwa [← hUsh_cyl]
          have hq_sh : Φ_sh (ρ, u) ∈ W_shell := hy_sh
          have hfl : stationaryFlow4 (-y 0) y = spacetimePoint4 0 (Φ_sh (ρ, u)) := by
            have hfl0 : stationaryFlow4 (-y 0) (spacetimePoint4 (y 0) (spatialProj4 y)) =
                spacetimePoint4 0 (spatialProj4 y) := by
              rw [stationaryFlow4_spacetimePoint4_e4, add_neg_cancel]
            rwa [spacetimePoint4_spatialProj4_e4] at hfl0
          refine ⟨hq_sh, ?_⟩
          rw [← hfl, hρ_stat (-y 0) y hy_sh]
          dsimp only [ρ_ext]
          rw [hy_rf, ← mul_assoc, hε_sq, one_mul]
          exact hρ_abs_le
      rw [himg]
      exact hK_prod.image_of_continuousOn hΦ_cont
    strict_T_null_convex_exterior := hconv_sh
    grad_ρ_spatial_ne_zero := fun q hq hpos => by
      let x := spacetimePoint4 0 q
      have hx_sh : x ∈ stationaryCylinder4 W_shell := by
        change spatialProj4 (spacetimePoint4 0 q) ∈ W_shell
        rwa [spatialProj4_spacetimePoint4_e4]
      obtain ⟨hT_dd, ⟨μ, hμ_ne⟩, _⟩ := hconv_sh x hx_sh hpos
      have hpd0 : pderiv4 0 ρ_ext x = 0 := by
        unfold dirDeriv4 at hT_dd
        have hb0 : ∀ α : Fin 4, stationaryVec4 x α = if α = 0 then 1 else 0 := by
          intro α; change (basisVec4 0) α = _; rw [basisVec4_coord_ite]
        simp_rw [hb0] at hT_dd
        simpa only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          one_mul, zero_mul, add_zero] using hT_dd
      cases μ using Fin.cases with
      | zero => exact False.elim (hμ_ne hpd0)
      | succ i => exact ⟨i, hμ_ne⟩
  }⟩


/-! ### 2. Negative-Band Ernst Anchors and Frontier Orbit-Area Positivity -/

/-- Local congruence of `IsStrictlyTNullConvexAt4` under eventual equality `f₁ =ᶠ[𝓝 x] f₂`. -/
lemma isStrictlyTNullConvexAt4_congr_nhds_pes
    {g : Sym2Field4} {T : VecField4} {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (hev : f₁ =ᶠ[𝓝 x] f₂) :
    IsStrictlyTNullConvexAt4 g T f₁ x ↔ IsStrictlyTNullConvexAt4 g T f₂ x := by
  obtain ⟨O, hO_sub, hO_open, hxO⟩ := _root_.eventually_nhds_iff.mp hev
  have hpd_O : ∀ (ν : Fin 4), ∀ y ∈ O, pderiv4 ν f₁ y = pderiv4 ν f₂ y := by
    intro ν y hy
    have hev_y : f₁ =ᶠ[𝓝 y] f₂ := Filter.eventually_of_mem (hO_open.mem_nhds hy) hO_sub
    unfold pderiv4
    rw [hev_y.fderiv_eq]
  have hpd_x : ∀ ν : Fin 4, pderiv4 ν f₁ x = pderiv4 ν f₂ x := fun ν => hpd_O ν x hxO
  have hpd2_x : ∀ μ ν : Fin 4,
      pderiv4 μ (pderiv4 ν f₁) x = pderiv4 μ (pderiv4 ν f₂) x := by
    intro μ ν
    have hev_pd : pderiv4 ν f₁ =ᶠ[𝓝 x] pderiv4 ν f₂ :=
      Filter.eventually_of_mem (hO_open.mem_nhds hxO) (hpd_O ν)
    change (fderiv ℝ (pderiv4 ν f₁) x) (basisVec4 μ) = (fderiv ℝ (pderiv4 ν f₂) x) (basisVec4 μ)
    rw [hev_pd.fderiv_eq]
  have hdd_eq : ∀ u : Vec4, dirDeriv4 f₁ x u = dirDeriv4 f₂ x u := by
    intro u
    unfold dirDeriv4
    simp_rw [hpd_x]
  have hhess_eq : ∀ u : Vec4, covHessian4 g f₁ x u u = covHessian4 g f₂ x u u := by
    intro u
    unfold covHessian4
    simp_rw [hpd2_x, hpd_x]
  unfold IsStrictlyTNullConvexAt4
  simp_rw [hdd_eq, hpd_x, hhess_eq]

/-- Translating a `C²` scalar function `f` by a constant `-c` preserves `IsStrictlyTNullConvexAt4`. -/
lemma isStrictlyTNullConvexAt4_sub_const_pes
    {g : Sym2Field4} {T : VecField4} {f : Vec4 → ℝ} {x : Vec4}
    (hf_cd : ContDiffAt ℝ 2 f x) (c : ℝ)
    (hconv : IsStrictlyTNullConvexAt4 g T f x) :
    IsStrictlyTNullConvexAt4 g T (fun z => f z - c) x := by
  have hev_d : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
    filter_upwards [hf_cd.eventually (by norm_num)] with y hy
    exact (hy.of_le one_le_two).differentiableAt one_ne_zero
  have hpd_ev : ∀ ν : Fin 4,
      pderiv4 ν (fun z => f z - c) =ᶠ[𝓝 x] pderiv4 ν f := by
    intro ν
    filter_upwards [hev_d] with y hy
    unfold pderiv4
    rw [(hy.hasFDerivAt.sub_const c).fderiv]
  have hpd_x : ∀ ν : Fin 4, pderiv4 ν (fun z => f z - c) x = pderiv4 ν f x :=
    fun ν => (hpd_ev ν).self_of_nhds
  have hpd2_x : ∀ μ ν : Fin 4,
      pderiv4 μ (pderiv4 ν (fun z => f z - c)) x = pderiv4 μ (pderiv4 ν f) x := by
    intro μ ν
    have h := hpd_ev ν
    change (fderiv ℝ (pderiv4 ν (fun z => f z - c)) x) (basisVec4 μ) = (fderiv ℝ (pderiv4 ν f) x) (basisVec4 μ)
    rw [h.fderiv_eq]
  have hdd_eq : ∀ u : Vec4, dirDeriv4 (fun z => f z - c) x u = dirDeriv4 f x u := by
    intro u; unfold dirDeriv4; simp_rw [hpd_x]
  have hhess_eq : ∀ u : Vec4,
      covHessian4 g (fun z => f z - c) x u u = covHessian4 g f x u u := by
    intro u; unfold covHessian4; simp_rw [hpd2_x, hpd_x]
  rcases hconv with ⟨h1, h2, h3⟩
  refine ⟨by rwa [hdd_eq], ?_, fun u hu hdu hnu hou => ?_⟩
  · rcases h2 with ⟨μ, hμ⟩; exact ⟨μ, by rwa [hpd_x]⟩
  · rw [hhess_eq]; rw [hdd_eq] at hdu; exact h3 u hu hdu hnu hou

/-- Smooth step cutoff `ψ_neg : ℝ → ℝ` equal to `1` on `(-∞, -2 δ₂ / 3]` and `0` on `[-δ₂ / 3, ∞)`. -/
lemma exists_smooth_neg_step_cutoff_pes {δ₂ : ℝ} (hδ₂ : 0 < δ₂) :
    ∃ ψ_neg : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ_neg ∧
      (∀ s : ℝ, 0 ≤ ψ_neg s ∧ ψ_neg s ≤ 1) ∧
      (∀ s : ℝ, s ≤ -2 * δ₂ / 3 → ψ_neg s = 1) ∧
      (∀ s : ℝ, -δ₂ / 3 ≤ s → ψ_neg s = 0) := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1 / 3, 2 / 3, by norm_num, by norm_num⟩
  let ψ_step : ℝ → ℝ := fun u => if u ≤ 0 then 1 else bump u
  have hstep_one : ∀ u : ℝ, u ≤ 1 / 3 → ψ_step u = 1 := by
    intro u hu
    dsimp only [ψ_step]
    split_ifs with hle
    · rfl
    · push Not at hle
      apply bump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hle]
      exact hu
  have hstep_zero : ∀ u : ℝ, 2 / 3 ≤ u → ψ_step u = 0 := by
    intro u hu
    dsimp only [ψ_step]
    have hnot : ¬ u ≤ 0 := by linarith only [hu]
    simp only [hnot, ↓reduceIte]
    apply bump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith only [hu])]
    exact hu
  have hstep_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_step := by
    rw [contDiff_iff_contDiffAt]
    intro u
    rcases lt_or_ge u (1 / 3 : ℝ) with hlt | hge
    · have hev : ψ_step =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with w hw
        exact hstep_one w (le_of_lt hw)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hpos : (0 : ℝ) < u := by linarith only [hge]
      have hev : ψ_step =ᶠ[𝓝 u] bump := by
        filter_upwards [isOpen_Ioi.mem_nhds hpos] with w hw
        dsimp only [ψ_step]
        have hnot : ¬ w ≤ 0 := not_le.mpr hw
        simp only [hnot, ↓reduceIte]
      exact (bump.contDiff (n := (⊤ : ℕ∞))).contDiffAt.congr_of_eventuallyEq hev
  let ψ_neg : ℝ → ℝ := fun s => ψ_step (1 + s / δ₂)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_neg :=
    hstep_cd.comp (contDiff_const.add (contDiff_id.div_const δ₂))
  refine ⟨ψ_neg, hψ_cd, fun s => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · dsimp only [ψ_neg, ψ_step]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨bump.nonneg, bump.le_one⟩
  · apply hstep_one
    have hdiv : s / δ₂ ≤ -2 / 3 := by
      rw [div_le_iff₀ hδ₂]
      linarith only [hs]
    linarith only [hdiv]
  · apply hstep_zero
    have hdiv : -1 / 3 ≤ s / δ₂ := by
      rw [le_div_iff₀ hδ₂]
      linarith only [hs]
    linarith only [hdiv]


/-- **Negative-Band Ernst Linear End Anchors**:
outside an open horizon neighborhood `W₁ ⊇ S.horizonSection3`, yields a band width `δ₂ ∈ (0, 1/4]`,
a twist bound `Y_bound ≥ 0`, and smooth `T`-invariant functions `F_plus, F_minus : Vec4 → ℝ` on
`stationaryCylinder4 S.Ω₃` that are strictly `T`-null convex across `{q ∈ S.Q \ W₁ | |X(0, q)| ≤ δ₂}`,
equal `-2 X ± Y` on `{-δ₂ / 3 ≤ X}`, satisfy `0 < F_±(0, q) - c` on `{-δ₂ ≤ X(0, q) ≤ -2 δ₂ / 3}`
for all `c ≤ 2 Y_bound + 2`, and are invariant along every circular Killing field commuting with `T`. -/
theorem exists_negative_band_ernst_anchors_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {W₁ : Set Vec3} (hW₁_open : IsOpen W₁) (hH_sub : S.horizonSection3 ⊆ W₁)
    {Y₃ : Vec3 → ℝ} (hY₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y₃ S.Ω₃)
    (hY_pd : ∀ x ∈ stationaryCylinder4 S.Ω₃, ∀ μ : Fin 4,
      pderiv4 μ (fun z => Y₃ (spatialProj4 z)) x = twistOneForm4 S.g stationaryVec4 x μ) :
    ∃ (δ₂ Y_bound : ℝ) (F_plus F_minus : Vec4 → ℝ),
      0 < δ₂ ∧ δ₂ ≤ 1 / 4 ∧ 0 ≤ Y_bound ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F_plus (stationaryCylinder4 S.Ω₃) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F_minus (stationaryCylinder4 S.Ω₃) ∧
      (∀ x ∈ stationaryCylinder4 S.Ω₃,
        dirDeriv4 F_plus x (stationaryVec4 x) = 0 ∧
        dirDeriv4 F_minus x (stationaryVec4 x) = 0) ∧
      (∀ s : ℝ, ∀ x ∈ stationaryCylinder4 S.Ω₃,
        F_plus (stationaryFlow4 s x) = F_plus x ∧
        F_minus (stationaryFlow4 s x) = F_minus x) ∧
      (∀ q ∈ S.Q \ W₁, |killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)| ≤ δ₂ →
        |Y₃ q| ≤ Y_bound ∧
        IsStrictlyTNullConvexAt4 S.g stationaryVec4 F_plus (spacetimePoint4 0 q) ∧
        IsStrictlyTNullConvexAt4 S.g stationaryVec4 F_minus (spacetimePoint4 0 q)) ∧
      (∀ z ∈ stationaryCylinder4 S.Ω₃, -δ₂ / 3 ≤ killingNorm4 stationaryVec4 S.g z →
        F_plus z = -2 * killingNorm4 stationaryVec4 S.g z + Y₃ (spatialProj4 z) ∧
        F_minus z = -2 * killingNorm4 stationaryVec4 S.g z - Y₃ (spatialProj4 z)) ∧
      (∀ q ∈ S.Q \ W₁,
        -δ₂ ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) →
        killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) ≤ -2 * δ₂ / 3 →
        ∀ c : ℝ, c ≤ 2 * Y_bound + 2 →
          0 < F_plus (spacetimePoint4 0 q) - c ∧
          0 < F_minus (spacetimePoint4 0 q) - c) ∧
      (∀ {U : Set Vec4}, U ⊆ stationaryCylinder4 S.Ω₃ →
        ∀ {Z : VecField4}, IsKillingField4 Z S.g U →
          (∀ x ∈ U, lieBracket4 stationaryVec4 Z x = 0) →
          (∀ x ∈ U, ∑ σ : Fin 4, Z x σ * twistOneForm4 S.g stationaryVec4 x σ = 0) →
          ∀ (c : ℝ), ∀ x ∈ U,
            dirDeriv4 (fun z => F_plus z - c) x (Z x) = 0 ∧
            dirDeriv4 (fun z => F_minus z - c) x (Z x) = 0) := by
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hband⟩ :=
    S.exists_uniform_ernst_gram_and_convex_band hW₁_open hH_sub hY₃_cd hY_pd
  let X : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
  let Y : Vec4 → ℝ := fun z => Y₃ (spatialProj4 z)
  have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) X (stationaryCylinder4 S.Ω₃) := by
    have hfn : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
    rw [hfn]; exact S.horizon_data.vacuum.smooth 0 0
  have hY_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y (stationaryCylinder4 S.Ω₃) :=
    hY₃_cd.comp contDiff_spatialProj4_e4.contDiffOn fun _ hz => hz
  let K_band : Set Vec3 := {q ∈ S.Q \ W₁ | -δ₂ ≤ X (spacetimePoint4 0 q)}
  have hK_cpt : IsCompact K_band :=
    S.isCompact_ergoregionBand3_diff_open hW₁_open hH_sub hδ₂_le
  have hYb_ex : ∃ Y_bound : ℝ, 0 ≤ Y_bound ∧ ∀ q ∈ K_band, |Y₃ q| ≤ Y_bound := by
    rcases Set.eq_empty_or_nonempty K_band with hemp | hne
    · exact ⟨0, le_rfl, fun q hq => False.elim (by rw [hemp] at hq; exact hq)⟩
    · have hcont_abs : ContinuousOn (fun q : Vec3 => |Y₃ q|) K_band :=
        continuous_abs.comp_continuousOn (hY₃_cd.continuousOn.mono fun _ hq => S.Q_sub_Ω₃ hq.1.1)
      obtain ⟨q_max, hq_max, hmax⟩ := hK_cpt.exists_isMaxOn hne hcont_abs
      exact ⟨|Y₃ q_max|, abs_nonneg _, fun q hq => hmax hq⟩
  obtain ⟨Y_bound, hYb_nn, hYb_le⟩ := hYb_ex
  obtain ⟨ψ_neg, hψ_cd, _hψ_bds, hψ_one, hψ_zero⟩ := exists_smooth_neg_step_cutoff_pes hδ₂_pos
  let M_amp : ℝ := 4 * Y_bound + 4
  let F_plus : Vec4 → ℝ := fun z => -2 * X z + Y z + M_amp * ψ_neg (X z)
  let F_minus : Vec4 → ℝ := fun z => -2 * X z - Y z + M_amp * ψ_neg (X z)
  have hFp_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_plus (stationaryCylinder4 S.Ω₃) :=
    ((contDiffOn_const.mul hX_cd).add hY_cd).add (contDiffOn_const.mul (hψ_cd.comp_contDiffOn hX_cd))
  have hFm_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_minus (stationaryCylinder4 S.Ω₃) :=
    ((contDiffOn_const.mul hX_cd).sub hY_cd).add (contDiffOn_const.mul (hψ_cd.comp_contDiffOn hX_cd))
  have hpd_Fp_Fm : ∀ x ∈ stationaryCylinder4 S.Ω₃, ∀ μ : Fin 4,
      pderiv4 μ F_plus x =
        (-2 + M_amp * deriv ψ_neg (X x)) * pderiv4 μ X x + pderiv4 μ Y x ∧
      pderiv4 μ F_minus x =
        (-2 + M_amp * deriv ψ_neg (X x)) * pderiv4 μ X x - pderiv4 μ Y x := by
    intro x hx μ
    have hX_d : DifferentiableAt ℝ X x :=
      ((hX_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx)).of_le
        (by norm_num)).differentiableAt one_ne_zero
    have hY_d : DifferentiableAt ℝ Y x :=
      ((hY_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx)).of_le
        (by norm_num)).differentiableAt one_ne_zero
    have hψ_hd : HasDerivAt ψ_neg (deriv ψ_neg (X x)) (X x) :=
      ((hψ_cd.contDiffAt.of_le (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    have hψX_fd : HasFDerivAt (fun z => ψ_neg (X z))
        ((deriv ψ_neg (X x)) • fderiv ℝ X x) x :=
      hψ_hd.comp_hasFDerivAt x hX_d.hasFDerivAt
    have hFp_fd : HasFDerivAt F_plus
        ((-2 : ℝ) • fderiv ℝ X x + fderiv ℝ Y x +
          M_amp • ((deriv ψ_neg (X x)) • fderiv ℝ X x)) x :=
      ((hX_d.hasFDerivAt.const_mul (-2)).add hY_d.hasFDerivAt).add (hψX_fd.const_mul M_amp)
    have hFm_fd : HasFDerivAt F_minus
        ((-2 : ℝ) • fderiv ℝ X x - fderiv ℝ Y x +
          M_amp • ((deriv ψ_neg (X x)) • fderiv ℝ X x)) x :=
      ((hX_d.hasFDerivAt.const_mul (-2)).sub hY_d.hasFDerivAt).add (hψX_fd.const_mul M_amp)
    unfold pderiv4
    refine ⟨?_, ?_⟩
    · rw [hFp_fd.fderiv]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring
    · rw [hFm_fd.fderiv]
      simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
      ring
  have hpd0_Y : ∀ x ∈ stationaryCylinder4 S.Ω₃, pderiv4 0 Y x = 0 := by
    intro x hx
    rw [hY_pd x hx 0]
    have hself := twistOneForm4_self_contraction_eq_zero_e4 (g := S.g) stationaryVec4
      (S.horizon_data.vacuum.lorentzian x hx).isSymm
    unfold stationaryVec4 at hself ⊢
    simpa only [basisVec4_coord_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] using hself
  have hT_dd : ∀ x ∈ stationaryCylinder4 S.Ω₃,
      dirDeriv4 F_plus x (stationaryVec4 x) = 0 ∧
      dirDeriv4 F_minus x (stationaryVec4 x) = 0 := by
    intro x hx
    obtain ⟨hp1, hp2⟩ := hpd_Fp_Fm x hx 0
    have hpX0 : pderiv4 0 X x = 0 := S.pderiv4_zero_killingNorm_stationary hx
    have hpY0 : pderiv4 0 Y x = 0 := hpd0_Y x hx
    unfold dirDeriv4 stationaryVec4
    simp only [basisVec4_coord_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [hp1, hp2, hpX0, hpY0]
    exact ⟨by ring, by ring⟩
  have hflow_stat : ∀ s : ℝ, ∀ x ∈ stationaryCylinder4 S.Ω₃,
      F_plus (stationaryFlow4 s x) = F_plus x ∧
      F_minus (stationaryFlow4 s x) = F_minus x := by
    intro s x hx
    have hq_Ω : spatialProj4 x ∈ S.Ω₃ := hx
    have hfl_eq : stationaryFlow4 s x = spacetimePoint4 (x 0 + s) (spatialProj4 x) := by
      conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 x, stationaryFlow4_spacetimePoint4_e4]
    have hx_eq : x = spacetimePoint4 (x 0) (spatialProj4 x) :=
      (spacetimePoint4_spatialProj4_e4 x).symm
    have hX_eq : X (stationaryFlow4 s x) = X x := by
      dsimp only [X]
      rw [hfl_eq, S.killingNorm_stationary_spacetimePoint4_eq hq_Ω (x 0 + s)]
      conv_rhs => rw [hx_eq, S.killingNorm_stationary_spacetimePoint4_eq hq_Ω (x 0)]
    have hY_eq : Y (stationaryFlow4 s x) = Y x := by
      dsimp only [Y]; rw [hfl_eq, spatialProj4_spacetimePoint4_e4]
    dsimp only [F_plus, F_minus]
    rw [hX_eq, hY_eq]
    exact ⟨rfl, rfl⟩
  refine ⟨δ₂, Y_bound, F_plus, F_minus, hδ₂_pos, hδ₂_le, hYb_nn, hFp_cd, hFm_cd,
    hT_dd, hflow_stat, fun q hq hX_abs => ?_, fun z _ hXz => ?_,
    fun q hq hX_ge hX_le c hc => ?_, fun {U} hU_sub {Z} hZ_kill hZ_comm hZ_tw c x hx => ?_⟩
  · have hq_K : q ∈ K_band := ⟨hq, (abs_le.mp hX_abs).1⟩
    have hq_Ω : q ∈ S.Ω₃ := S.Q_sub_Ω₃ hq.1
    have hx0_Ω : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ := by
      change spatialProj4 (spacetimePoint4 0 q) ∈ S.Ω₃
      rwa [spatialProj4_spacetimePoint4_e4]
    obtain ⟨_, hconv_p0, hconv_m0, hgram⟩ := hband q hq hX_abs
    refine ⟨hYb_le q hq_K, ?_⟩
    rcases lt_or_ge (-δ₂ / 4) (X (spacetimePoint4 0 q)) with hgt | hle
    · have hX_ca : ContinuousAt X (spacetimePoint4 0 q) :=
        hX_cd.continuousOn.continuousAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx0_Ω)
      have hlt3 : -δ₂ / 3 < X (spacetimePoint4 0 q) := by linarith only [hδ₂_pos, hgt]
      have hev_ge : ∀ᶠ z in 𝓝 (spacetimePoint4 0 q), -δ₂ / 3 ≤ X z := by
        filter_upwards [hX_ca.eventually (isOpen_Ioi.mem_nhds hlt3)] with z hz
        exact le_of_lt hz
      have hev_p : F_plus =ᶠ[𝓝 (spacetimePoint4 0 q)] (fun z => -2 * X z + Y z) := by
        filter_upwards [hev_ge] with z hz
        dsimp only [F_plus]
        rw [hψ_zero (X z) hz, mul_zero, add_zero]
      have hev_m : F_minus =ᶠ[𝓝 (spacetimePoint4 0 q)] (fun z => -2 * X z - Y z) := by
        filter_upwards [hev_ge] with z hz
        dsimp only [F_minus]
        rw [hψ_zero (X z) hz, mul_zero, add_zero]
      exact ⟨(isStrictlyTNullConvexAt4_congr_nhds_pes hev_p).mpr hconv_p0,
             (isStrictlyTNullConvexAt4_congr_nhds_pes hev_m).mpr hconv_m0⟩
    · have hX_neg : X (spacetimePoint4 0 q) < 0 := by linarith only [hδ₂_pos, hle]
      let a_coeff : ℝ := -2 + M_amp * deriv ψ_neg (X (spacetimePoint4 0 q))
      obtain ⟨i₁, hi₁⟩ := hgram a_coeff 1 (Or.inr one_ne_zero)
      obtain ⟨i₂, hi₂⟩ := hgram a_coeff (-1) (Or.inr (by norm_num))
      have hgp : pderiv4 i₁.succ F_plus (spacetimePoint4 0 q) ≠ 0 := by
        rw [(hpd_Fp_Fm (spacetimePoint4 0 q) hx0_Ω i₁.succ).1]
        simpa only [one_mul] using hi₁
      have hgm : pderiv4 i₂.succ F_minus (spacetimePoint4 0 q) ≠ 0 := by
        rw [(hpd_Fp_Fm (spacetimePoint4 0 q) hx0_Ω i₂.succ).2]
        have heq : a_coeff * pderiv4 i₂.succ X (spacetimePoint4 0 q) -
            pderiv4 i₂.succ Y (spacetimePoint4 0 q) =
            a_coeff * pderiv4 i₂.succ X (spacetimePoint4 0 q) +
            (-1 : ℝ) * pderiv4 i₂.succ Y (spacetimePoint4 0 q) := by ring
        rwa [heq]
      exact ⟨S.vacuous_strict_T_null_convex_of_timelike_T hx0_Ω hX_neg
               (hT_dd _ hx0_Ω).1 ⟨i₁.succ, hgp⟩,
             S.vacuous_strict_T_null_convex_of_timelike_T hx0_Ω hX_neg
               (hT_dd _ hx0_Ω).2 ⟨i₂.succ, hgm⟩⟩
  · dsimp only [F_plus, F_minus]
    rw [hψ_zero (X z) hXz, mul_zero, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · have hq_K : q ∈ K_band := ⟨hq, hX_ge⟩
    have hY_abs := abs_le.mp (hYb_le q hq_K)
    have hψ1 : ψ_neg (X (spacetimePoint4 0 q)) = 1 := hψ_one _ hX_le
    have hY_sp : Y (spacetimePoint4 0 q) = Y₃ q := by
      dsimp only [Y]; rw [spatialProj4_spacetimePoint4_e4]
    dsimp only [F_plus, F_minus, M_amp]
    rw [hψ1, hY_sp, mul_one]
    exact ⟨by linarith only [hδ₂_pos, hYb_nn, hY_abs.1, hY_abs.2, hX_le, hc],
           by linarith only [hδ₂_pos, hYb_nn, hY_abs.1, hY_abs.2, hX_le, hc]⟩
  · have hx_Ω : x ∈ stationaryCylinder4 S.Ω₃ := hU_sub hx
    have hp0_Z : ∀ σ : Fin 4, pderiv4 0 (fun z => Z z σ) x = 0 := by
      intro σ
      have h0 : (∑ μ : Fin 4,
          ((basisVec4 0 : Vec4) μ * pderiv4 μ (fun z => Z z σ) x -
            Z x μ * pderiv4 μ (fun _ : Vec4 => (basisVec4 0 : Vec4) σ) x)) = 0 := by
        have hcomm_σ : lieBracket4 stationaryVec4 Z x σ = 0 := by rw [hZ_comm x hx]; rfl
        exact hcomm_σ
      have hcst : ∀ μ : Fin 4, pderiv4 μ (fun _ : Vec4 => (basisVec4 0 : Vec4) σ) x = 0 := by
        intro μ; unfold pderiv4; rw [(hasFDerivAt_const ((basisVec4 0 : Vec4) σ) x).fderiv, _root_.zero_apply]
      have h0' : (∑ μ : Fin 4, (basisVec4 0 : Vec4) μ * pderiv4 μ (fun z => Z z σ) x) = 0 := by
        rw [← h0]; refine Finset.sum_congr rfl fun μ _ => ?_; rw [hcst μ, mul_zero, sub_zero]
      have hb0 : ∀ μ : Fin 4, (basisVec4 0 : Vec4) μ = if μ = 0 then 1 else 0 :=
        fun μ => basisVec4_coord_ite 0 μ
      simp_rw [hb0] at h0'
      rw [Fin.sum_univ_four] at h0'
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, add_zero] at h0'
      exact h0'
    have hZX : dirDeriv4 X x (Z x) = 0 := by
      have hk00 := hZ_kill x hx 0 0
      unfold lieDerivMetric4 at hk00
      have hsum0 : (∑ σ : Fin 4, S.g x σ 0 * pderiv4 0 (fun y => Z y σ) x) = 0 := by
        simp_rw [hp0_Z, mul_zero]; exact Finset.sum_const_zero
      have hsum0' : (∑ σ : Fin 4, S.g x 0 σ * pderiv4 0 (fun y => Z y σ) x) = 0 := by
        simp_rw [hp0_Z, mul_zero]; exact Finset.sum_const_zero
      rw [hsum0, hsum0', add_zero, add_zero] at hk00
      have hfn : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
      unfold dirDeriv4
      rw [hfn]
      exact hk00
    have hZY : dirDeriv4 Y x (Z x) = 0 := by
      dsimp only [Y]
      unfold dirDeriv4
      simp_rw [hY_pd x hx_Ω]
      exact hZ_tw x hx
    have hFp_d : DifferentiableAt ℝ F_plus x :=
      ((hFp_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx_Ω)).of_le
        (by norm_num)).differentiableAt one_ne_zero
    have hFm_d : DifferentiableAt ℝ F_minus x :=
      ((hFm_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx_Ω)).of_le
        (by norm_num)).differentiableAt one_ne_zero
    have hpd_sub_p : ∀ μ : Fin 4,
        pderiv4 μ (fun z => F_plus z - c) x = pderiv4 μ F_plus x := by
      intro μ; unfold pderiv4; rw [(hFp_d.hasFDerivAt.sub_const c).fderiv]
    have hpd_sub_m : ∀ μ : Fin 4,
        pderiv4 μ (fun z => F_minus z - c) x = pderiv4 μ F_minus x := by
      intro μ; unfold pderiv4; rw [(hFm_d.hasFDerivAt.sub_const c).fderiv]
    let a_x : ℝ := -2 + M_amp * deriv ψ_neg (X x)
    have hsum_p : dirDeriv4 (fun z => F_plus z - c) x (Z x) =
        a_x * dirDeriv4 X x (Z x) + dirDeriv4 Y x (Z x) := by
      unfold dirDeriv4
      simp_rw [hpd_sub_p, (hpd_Fp_Fm x hx_Ω _).1]
      simp only [Fin.sum_univ_four]
      ring
    have hsum_m : dirDeriv4 (fun z => F_minus z - c) x (Z x) =
        a_x * dirDeriv4 X x (Z x) - dirDeriv4 Y x (Z x) := by
      unfold dirDeriv4
      simp_rw [hpd_sub_m, (hpd_Fp_Fm x hx_Ω _).2]
      simp only [Fin.sum_univ_four]
      ring
    rw [hsum_p, hsum_m, hZX, hZY, mul_zero, add_zero, sub_zero]
    exact ⟨rfl, rfl⟩


/-- **Coordinate-Free Papapetrou Null-Orthogonal Covariant Acceleration Collinearity**:
if `Z` is a smooth circular Killing field commuting with `T = stationaryVec4` on an open set
`U ⊆ stationaryCylinder4 S.Ω₃`, and at `p ∈ U` inside `{g(T, T) > 0}` the orbit-area invariant
`W[T, Z](p)` vanishes while the `T`-orthogonal Killing combination
`V := fun x => Z x - (-c) • stationaryVec4 x` (`c = -g_p(T, Z) / g_p(T, T)`) satisfies `V p ≠ 0`,
then `V p` is null, `T`-orthogonal, and its covariant self-acceleration `(∇_V V)(p)` is collinear
with `V p`. -/
lemma papapetrou_null_orth_covAccel_collinear_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {U : Set Vec4} (hU_open : IsOpen U) (hU_sub : U ⊆ stationaryCylinder4 S.Ω₃)
    {Z : VecField4}
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hZ_kill : IsKillingField4 Z S.g U)
    (hZ_comm : ∀ x ∈ U, lieBracket4 stationaryVec4 Z x = 0)
    (hZ_circ : SatisfiesPapapetrouCircularity4 stationaryVec4 Z S.g U)
    {p : Vec4} (hp : p ∈ U)
    (hX_pos : 0 < killingNorm4 stationaryVec4 S.g p)
    (horb_zero : orbitAreaInvariant4 stationaryVec4 Z S.g p = 0) :
    let c : ℝ := -bilinForm4 (S.g p) (stationaryVec4 p) (Z p) /
      killingNorm4 stationaryVec4 S.g p
    let V : VecField4 := fun x => Z x - (-c) • stationaryVec4 x
    V p ≠ 0 →
      bilinForm4 (S.g p) (stationaryVec4 p) (V p) = 0 ∧
      quadForm4 (S.g p) (V p) = 0 ∧
      ∃ lam : ℝ, ∀ μ : Fin 4,
        (∑ α : Fin 4, V p α *
          (pderiv4 α (fun y => V y μ) p +
            ∑ σ : Fin 4, christoffel4 S.g p μ α σ * V p σ)) =
          lam * V p μ := by
  intro c V hVp_ne
  have hp_Ω : p ∈ stationaryCylinder4 S.Ω₃ := hU_sub hp
  have hlor_p : IsLorentzianMatrix4 (S.g p) := S.horizon_data.vacuum.lorentzian p hp_Ω
  have hgs : ∀ a b : Fin 4, S.g p b a = S.g p a b := fun a b => by
    have := congr_fun (congr_fun hlor_p.isSymm a) b
    simpa only [Matrix.transpose_apply] using this
  have hg_sm_U : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.g z μ ν) U :=
    fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono hU_sub
  have hg_lor_U : IsLorentzianMetric4 S.g U :=
    fun z hz => S.horizon_data.vacuum.lorentzian z (hU_sub hz)
  have hT_sm_U : ContDiffOn ℝ (⊤ : ℕ∞) stationaryVec4 U := contDiffOn_const
  have hT_kill_U : IsKillingField4 stationaryVec4 S.g U :=
    fun z hz => S.horizon_data.killing_T z (hU_sub hz)
  have hV_coord : ∀ x : Vec4, ∀ μ : Fin 4, V x μ = Z x μ + c * stationaryVec4 x μ := by
    intro x μ
    change Z x μ - (-c) * stationaryVec4 x μ = _
    ring
  have hX_ne : killingNorm4 stationaryVec4 S.g p ≠ 0 := hX_pos.ne'
  have horth_TV : bilinForm4 (S.g p) (stationaryVec4 p) (V p) = 0 := by
    unfold bilinForm4
    simp_rw [hV_coord p]
    have h1 :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          S.g p μ ν * stationaryVec4 p μ * (Z p ν + c * stationaryVec4 p ν)) =
        bilinForm4 (S.g p) (stationaryVec4 p) (Z p) +
          c * killingNorm4 stationaryVec4 S.g p := by
      unfold killingNorm4 quadForm4 bilinForm4
      simp only [Fin.sum_univ_four]
      ring
    rw [h1]
    dsimp only [c]
    rw [div_mul_cancel₀ _ hX_ne]
    ring
  have horth_ZV : bilinForm4 (S.g p) (Z p) (V p) = 0 := by
    have horb := horb_zero
    unfold orbitAreaInvariant4 at horb
    have hlin : bilinForm4 (S.g p) (Z p) (V p) =
        killingNorm4 Z S.g p + c * bilinForm4 (S.g p) (stationaryVec4 p) (Z p) := by
      unfold killingNorm4 quadForm4 bilinForm4
      simp_rw [hV_coord p]
      simp only [Fin.sum_univ_four]
      simp_rw [hgs 1 0, hgs 2 0, hgs 3 0, hgs 2 1, hgs 3 1, hgs 3 2]
      ring
    have hxc : killingNorm4 stationaryVec4 S.g p * c =
        -bilinForm4 (S.g p) (stationaryVec4 p) (Z p) := by
      dsimp only [c]; rw [mul_div_cancel₀ _ hX_ne]
    have h2 : killingNorm4 stationaryVec4 S.g p * bilinForm4 (S.g p) (Z p) (V p) = 0 := by
      rw [hlin, mul_add, ← mul_assoc, hxc]
      linarith only [horb]
    exact (mul_eq_zero.mp h2).resolve_left hX_ne
  have hnull_V : quadForm4 (S.g p) (V p) = 0 := by
    have h1 : quadForm4 (S.g p) (V p) =
        bilinForm4 (S.g p) (Z p) (V p) + c * bilinForm4 (S.g p) (stationaryVec4 p) (V p) := by
      unfold quadForm4 bilinForm4
      simp_rw [hV_coord p]
      simp only [Fin.sum_univ_four]
      ring
    rw [h1, horth_ZV, horth_TV, mul_zero, add_zero]
  refine ⟨horth_TV, hnull_V, ?_⟩
  -- Covectors `a = T♭`, `b = Z♭`, `w = V♭` and skew tensor `F = D(V♭)`
  let a : Fin 4 → ℝ := covectorLower4 S.g stationaryVec4 p
  let b : Fin 4 → ℝ := covectorLower4 S.g Z p
  let w : Fin 4 → ℝ := covectorLower4 S.g V p
  let F : Fin 4 → Fin 4 → ℝ := covDerivCovec4 S.g V p
  have hcT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => (-c) • stationaryVec4 x) U := by
    unfold stationaryVec4; exact contDiffOn_const
  have hw_eq : ∀ β : Fin 4, w β = b β + c * a β := by
    intro β
    dsimp only [w, a, b]
    unfold covectorLower4
    simp_rw [hV_coord p]
    simp only [Fin.sum_univ_four]
    ring
  have hF_eq : ∀ γ δ : Fin 4,
      F γ δ = covDerivCovec4 S.g Z p γ δ + c * covDerivCovec4 S.g stationaryVec4 p γ δ := by
    intro γ δ
    dsimp only [F, V]
    rw [covDerivCovec4_sub_eq hU_open hg_sm_U hZ_sm hcT_sm hp γ δ,
        covDerivCovec4_smul_eq hU_open hg_sm_U hT_sm_U (-c) hp γ δ]
    ring
  have hF_skew : ∀ γ δ : Fin 4, F δ γ = -F γ δ := by
    intro γ δ
    rw [hF_eq δ γ, hF_eq γ δ,
        (covDerivCovec4_skew_and_half_curl_of_killing4 hU_open hg_sm_U hg_lor_U
          hZ_sm hZ_kill hp γ δ).1,
        (covDerivCovec4_skew_and_half_curl_of_killing4 hU_open hg_sm_U hg_lor_U
          hT_sm_U hT_kill_U hp γ δ).1]
    ring
  have hV_sm : ContDiffOn ℝ (⊤ : ℕ∞) V U :=
    hZ_sm.sub hcT_sm
  have hV_kill : IsKillingField4 V S.g U := by
    intro x hx μ ν
    have hZ0 := hZ_kill x hx μ ν
    have hT0 := isKillingField4_smul_of_open hU_open hT_sm_U hT_kill_U c x hx μ ν
    have hZd : ∀ σ : Fin 4, DifferentiableAt ℝ (fun z => Z z σ) x := fun σ =>
      ((((EuclideanSpace.proj (𝕜 := ℝ) σ).contDiff.comp_contDiffOn hZ_sm).contDiffAt
        (hU_open.mem_nhds hx)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hpdV : ∀ α σ : Fin 4,
        pderiv4 α (fun z => V z σ) x =
          pderiv4 α (fun z => Z z σ) x + pderiv4 α (fun z => (c • stationaryVec4 z) σ) x := by
      intro α σ
      have hTd : DifferentiableAt ℝ (fun z : Vec4 => (c • stationaryVec4 z) σ) x := by
        unfold stationaryVec4; exact differentiableAt_const _
      have hfn : (fun z => V z σ) =
          fun z => Z z σ + (c • stationaryVec4 z) σ := by
        funext z; exact hV_coord z σ
      rw [hfn]
      unfold pderiv4
      rw [((hZd σ).hasFDerivAt.fun_add hTd.hasFDerivAt).fderiv, _root_.add_apply]
    unfold lieDerivMetric4 at hZ0 hT0 ⊢
    simp_rw [hpdV, hV_coord x]
    have hsplit :
        (∑ σ : Fin 4, (Z x σ + c * stationaryVec4 x σ) * pderiv4 σ (fun y => S.g y μ ν) x +
          ∑ σ : Fin 4, S.g x σ ν *
            (pderiv4 μ (fun y => Z y σ) x + pderiv4 μ (fun y => (c • stationaryVec4 y) σ) x) +
          ∑ σ : Fin 4, S.g x μ σ *
            (pderiv4 ν (fun y => Z y σ) x + pderiv4 ν (fun y => (c • stationaryVec4 y) σ) x)) =
        (∑ σ : Fin 4, Z x σ * pderiv4 σ (fun y => S.g y μ ν) x +
          ∑ σ : Fin 4, S.g x σ ν * pderiv4 μ (fun y => Z y σ) x +
          ∑ σ : Fin 4, S.g x μ σ * pderiv4 ν (fun y => Z y σ) x) +
        (∑ σ : Fin 4, (c • stationaryVec4 x) σ * pderiv4 σ (fun y => S.g y μ ν) x +
          ∑ σ : Fin 4, S.g x σ ν * pderiv4 μ (fun y => (c • stationaryVec4 y) σ) x +
          ∑ σ : Fin 4, S.g x μ σ * pderiv4 ν (fun y => (c • stationaryVec4 y) σ) x) := by
      have hc_coord : ∀ σ : Fin 4, (c • stationaryVec4 x) σ = c * stationaryVec4 x σ :=
        fun _ => rfl
      simp_rw [hc_coord]
      simp only [Fin.sum_univ_four]
      ring
    rw [hsplit, hZ0, hT0, add_zero]
  -- Contractions `∑ v a = 0`, `∑ v b = 0`, `a 0 > 0`, `w 0 = 0`, and `d 0 = 0`
  have hva0 : (∑ α : Fin 4, V p α * a α) = 0 := by
    have h1 : (∑ α : Fin 4, V p α * a α) = bilinForm4 (S.g p) (stationaryVec4 p) (V p) := by
      dsimp only [a]; unfold covectorLower4 bilinForm4
      simp only [Fin.sum_univ_four]
      simp_rw [hgs 1 0, hgs 2 0, hgs 3 0, hgs 2 1, hgs 3 1, hgs 3 2]
      ring
    rw [h1, horth_TV]
  have hvb0 : (∑ α : Fin 4, V p α * b α) = 0 := by
    have h1 : (∑ α : Fin 4, V p α * b α) = bilinForm4 (S.g p) (Z p) (V p) := by
      dsimp only [b]; unfold covectorLower4 bilinForm4
      simp only [Fin.sum_univ_four]
      simp_rw [hgs 1 0, hgs 2 0, hgs 3 0, hgs 2 1, hgs 3 1, hgs 3 2]
      ring
    rw [h1, horth_ZV]
  have ha0_eq : a 0 = killingNorm4 stationaryVec4 S.g p := by
    dsimp only [a]
    unfold covectorLower4 killingNorm4 quadForm4 bilinForm4 stationaryVec4
    simp only [basisVec4_coord_ite, mul_ite, mul_one, mul_zero,
      Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have ha0_ne : a 0 ≠ 0 := by rw [ha0_eq]; exact hX_ne
  have hw0_zero : w 0 = 0 := by
    have h1 : w 0 = bilinForm4 (S.g p) (stationaryVec4 p) (V p) := by
      dsimp only [w]
      unfold covectorLower4 bilinForm4 stationaryVec4
      simp only [basisVec4_coord_ite, Fin.sum_univ_four,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    rw [h1, horth_TV]
  let d : Fin 4 → ℝ := fun β => ∑ α : Fin 4, V p α * F α β
  have hp0_V : ∀ σ : Fin 4, pderiv4 0 (fun y => V y σ) p = 0 := by
    intro σ
    have h0 : (∑ μ : Fin 4,
        ((basisVec4 0 : Vec4) μ * pderiv4 μ (fun z => Z z σ) p -
          Z p μ * pderiv4 μ (fun _ : Vec4 => (basisVec4 0 : Vec4) σ) p)) = 0 := by
      have hcomm_σ : lieBracket4 stationaryVec4 Z p σ = 0 := by rw [hZ_comm p hp]; rfl
      exact hcomm_σ
    have hcst : ∀ μ : Fin 4, pderiv4 μ (fun _ : Vec4 => (basisVec4 0 : Vec4) σ) p = 0 := by
      intro μ; unfold pderiv4; rw [(hasFDerivAt_const ((basisVec4 0 : Vec4) σ) p).fderiv, _root_.zero_apply]
    have h0' : (∑ μ : Fin 4, (basisVec4 0 : Vec4) μ * pderiv4 μ (fun z => Z z σ) p) = 0 := by
      rw [← h0]; refine Finset.sum_congr rfl fun μ _ => ?_; rw [hcst μ, mul_zero, sub_zero]
    have hp0_Z : pderiv4 0 (fun y => Z y σ) p = 0 := by
      rw [Fin.sum_univ_four] at h0'
      simp only [basisVec4_coord_ite, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        one_mul, zero_mul, add_zero] at h0'
      exact h0'
    have hZd : DifferentiableAt ℝ (fun y => Z y σ) p :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) σ).contDiff.comp_contDiffOn hZ_sm).contDiffAt
        (hU_open.mem_nhds hp)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hfn : (fun y => V y σ) = fun y => Z y σ + c * (basisVec4 0 : Vec4) σ := by
      funext y; exact hV_coord y σ
    rw [hfn]
    unfold pderiv4
    rw [((hZd.hasFDerivAt.add_const (c * (basisVec4 0 : Vec4) σ))).fderiv]
    exact hp0_Z
  have hp0_g : ∀ μ ν : Fin 4, pderiv4 0 (fun y => S.g y μ ν) p = 0 := by
    intro μ ν
    have hkT := S.horizon_data.killing_T p hp_Ω μ ν
    unfold lieDerivMetric4 stationaryVec4 at hkT
    have hcst : ∀ α σ : Fin 4, pderiv4 α (fun _ : Vec4 => (basisVec4 0 : Vec4) σ) p = 0 := by
      intro α σ; unfold pderiv4; rw [(hasFDerivAt_const ((basisVec4 0 : Vec4) σ) p).fderiv, _root_.zero_apply]
    have hcs1 : (∑ σ : Fin 4, S.g p σ ν * pderiv4 μ (fun _ : Vec4 => (basisVec4 0 : Vec4) σ) p) = 0 := by
      simp_rw [hcst, mul_zero]; exact Finset.sum_const_zero
    have hcs2 : (∑ σ : Fin 4, S.g p μ σ * pderiv4 ν (fun _ : Vec4 => (basisVec4 0 : Vec4) σ) p) = 0 := by
      simp_rw [hcst, mul_zero]; exact Finset.sum_const_zero
    rw [hcs1, hcs2, add_zero, add_zero] at hkT
    simpa only [basisVec4_coord_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] using hkT
  have hd0_zero : d 0 = 0 := by
    have hF_half : ∀ α : Fin 4,
        F α 0 = (1 / 2 : ℝ) *
          (pderiv4 α (fun y => covectorLower4 S.g V y 0) p -
           pderiv4 0 (fun y => covectorLower4 S.g V y α) p) :=
      fun α => (covDerivCovec4_skew_and_half_curl_of_killing4 hU_open hg_sm_U hg_lor_U
        hV_sm hV_kill hp α 0).2
    have hp0_low : ∀ α : Fin 4, pderiv4 0 (fun y => covectorLower4 S.g V y α) p = 0 := by
      intro α
      rw [pderiv4_covectorLower4_eq hU_open hg_sm_U hV_sm hp 0 α]
      refine Finset.sum_eq_zero fun μ _ => ?_
      rw [hp0_g α μ, hp0_V μ]; ring
    have hsum_kill0 :
        (∑ α : Fin 4, V p α * pderiv4 α (fun y => covectorLower4 S.g V y 0) p) = 0 := by
      have hk0 : ∀ μ : Fin 4, lieDerivMetric4 V S.g p 0 μ = 0 :=
        fun μ => hV_kill p hp 0 μ
      have hcomb : (∑ μ : Fin 4, V p μ * lieDerivMetric4 V S.g p 0 μ) = 0 := by
        simp_rw [hk0, mul_zero]; exact Finset.sum_const_zero
      unfold lieDerivMetric4 at hcomb
      have hpV_sum : ∀ μ : Fin 4, (∑ σ : Fin 4, S.g p σ μ * pderiv4 0 (fun y => V y σ) p) = 0 := fun μ => by
        simp_rw [hp0_V, mul_zero]; exact Finset.sum_const_zero
      simp_rw [hpV_sum] at hcomb
      have hpd_all : ∀ α : Fin 4, pderiv4 α (fun y => covectorLower4 S.g V y 0) p =
          ∑ μ : Fin 4, (pderiv4 α (fun y => S.g y 0 μ) p * V p μ + S.g p 0 μ * pderiv4 α (fun y => V y μ) p) :=
        fun α => pderiv4_covectorLower4_eq hU_open hg_sm_U hV_sm hp α 0
      simp_rw [hpd_all]
      linarith only [hcomb, show
        (∑ α : Fin 4, V p α * ∑ μ : Fin 4,
          (pderiv4 α (fun y => S.g y 0 μ) p * V p μ +
            S.g p 0 μ * pderiv4 α (fun y => V y μ) p)) =
        (∑ μ : Fin 4, V p μ *
          (∑ σ : Fin 4, V p σ * pderiv4 σ (fun y => S.g y 0 μ) p + 0 +
            ∑ σ : Fin 4, S.g p 0 σ * pderiv4 μ (fun y => V y σ) p)) by
        simp only [Fin.sum_univ_four]; ring]
    dsimp only [d]
    simp_rw [hF_half, hp0_low, sub_zero]
    have hpull :
        (∑ α : Fin 4, V p α * ((1 / 2 : ℝ) * pderiv4 α (fun y => covectorLower4 S.g V y 0) p)) =
          (1 / 2 : ℝ) * ∑ α : Fin 4, V p α * pderiv4 α (fun y => covectorLower4 S.g V y 0) p := by
      simp only [Fin.sum_univ_four]; ring
    rw [hpull, hsum_kill0, mul_zero]
  -- Alternating 4-form `Pf4` vanishes identically by `SatisfiesPapapetrouCircularity4`
  let Pf4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun α β γ δ =>
    (a α * b β - a β * b α) * F γ δ -
    (a α * b γ - a γ * b α) * F β δ +
    (a α * b δ - a δ * b α) * F β γ +
    (a β * b γ - a γ * b β) * F α δ -
    (a β * b δ - a δ * b β) * F α γ +
    (a γ * b δ - a δ * b γ) * F α β
  have hPf_12 : ∀ α β γ δ, Pf4 β α γ δ = -Pf4 α β γ δ := by
    intro α β γ δ; dsimp only [Pf4]; rw [hF_skew α β]; ring
  have hPf_23 : ∀ α β γ δ, Pf4 α γ β δ = -Pf4 α β γ δ := by
    intro α β γ δ; dsimp only [Pf4]; rw [hF_skew β γ]; ring
  have hPf_34 : ∀ α β γ δ, Pf4 α β δ γ = -Pf4 α β γ δ := by
    intro α β γ δ; dsimp only [Pf4]; rw [hF_skew γ δ]; ring
  have hP0123_zero : Pf4 0 1 2 3 = 0 := by
    obtain ⟨hpapT, hpapZ⟩ := hZ_circ p hp
    have hpapV : papapetrouFourForm4 stationaryVec4 Z V S.g p = 0 := by
      have hlin : papapetrouFourForm4 stationaryVec4 Z V S.g p =
          papapetrouFourForm4 stationaryVec4 Z Z S.g p +
            c * papapetrouFourForm4 stationaryVec4 Z stationaryVec4 S.g p := by
        unfold papapetrouFourForm4
        simp_rw [show ∀ γ δ : Fin 4, covDerivCovec4 S.g V p γ δ = F γ δ from fun _ _ => rfl,
          hF_eq]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => by ring
      rw [hlin, hpapZ, hpapT, mul_zero, add_zero]
    unfold papapetrouFourForm4 at hpapV
    have hrew :
        (∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            covectorLower4 S.g stationaryVec4 p (σ 0) *
            covectorLower4 S.g Z p (σ 1) *
            covDerivCovec4 S.g V p (σ 2) (σ 3)) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 α β γ δ *
            (a α * b β * F γ δ) := by
      simpa only [mul_assoc, a, b, F] using
        TruthMines.DegenerateErgoregionKillingExtension.sum_perm_fin4_eq_sum_leviCivita4
          (fun α β γ δ => a α * (b β * F γ δ))
    rw [hrew] at hpapV
    have h4 :
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 α β γ δ *
            (a α * b β * F γ δ)) = 2 * Pf4 0 1 2 3 := by
      dsimp only [Pf4]
      simp only [Fin.sum_univ_four,
        TruthMines.DegenerateErgoregionKillingExtension.leviCivita4,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      rw [hF_skew 0 1, hF_skew 0 2, hF_skew 0 3, hF_skew 1 2, hF_skew 1 3, hF_skew 2 3]
      ring
    rw [h4] at hpapV
    linarith only [hpapV]
  have hPf_all : ∀ α β γ δ : Fin 4, Pf4 α β γ δ = 0 := by
    intro α β γ δ
    rw [TruthMines.DegenerateErgoregionKillingExtension.alt4_eq_leviCivita4_mul
      Pf4 hPf_12 hPf_23 hPf_34 α β γ δ, hP0123_zero, mul_zero]
  -- Contracting `Pf4 α 0 γ δ = 0` with `V p α` yields `d γ * w δ = d δ * w γ`
  have hdw_col : ∀ γ δ : Fin 4, d γ * w δ = d δ * w γ := by
    intro γ δ
    have hsum0 : (∑ α : Fin 4, V p α * Pf4 α 0 γ δ) = 0 := by
      simp_rw [hPf_all _ 0 γ δ, mul_zero]; exact Finset.sum_const_zero
    have hexp :
        (∑ α : Fin 4, V p α * Pf4 α 0 γ δ) =
          (∑ α : Fin 4, V p α * a α) * (b 0 * F γ δ - b γ * F 0 δ + b δ * F 0 γ) -
          (∑ α : Fin 4, V p α * b α) * (a 0 * F γ δ - a γ * F 0 δ + a δ * F 0 γ) +
          (a 0 * b γ - a γ * b 0) * d δ -
          (a 0 * b δ - a δ * b 0) * d γ +
          (a γ * b δ - a δ * b γ) * d 0 := by
      dsimp only [Pf4, d]
      simp only [Fin.sum_univ_four]
      ring
    rw [hexp, hva0, hvb0, hd0_zero, zero_mul, zero_mul, mul_zero, sub_zero, zero_add, add_zero]
      at hsum0
    have haw : ∀ τ : Fin 4, a 0 * b τ - a τ * b 0 = a 0 * w τ - a τ * w 0 := by
      intro τ; rw [hw_eq τ, hw_eq 0]; ring
    rw [haw γ, haw δ, hw0_zero] at hsum0
    have hfac : a 0 * (d δ * w γ - d γ * w δ) = 0 := by linarith only [hsum0]
    have hsub0 := (mul_eq_zero.mp hfac).resolve_left ha0_ne
    linarith only [hsub0]
  -- Nonvanishing of `w = V♭` and inversion via `(S.g p)⁻¹`
  have hu_det : IsUnit (S.g p).det := isUnit_iff_ne_zero.mpr hlor_p.det_neg.ne
  have hinv_mul : (S.g p)⁻¹ * S.g p = 1 := Matrix.nonsing_inv_mul (S.g p) hu_det
  have hinv_entry : ∀ μ β : Fin 4,
      (∑ τ : Fin 4, (S.g p)⁻¹ μ τ * S.g p τ β) = if μ = β then 1 else 0 := by
    intro μ β
    have := congr_fun (congr_fun hinv_mul μ) β
    simpa only [Matrix.mul_apply, Matrix.one_apply] using this
  have hw_ne : ∃ δ₀ : Fin 4, w δ₀ ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hVp_ne
    ext μ
    change V p μ = 0
    have hrec : (∑ τ : Fin 4, (S.g p)⁻¹ μ τ * w τ) = V p μ := by
      dsimp only [w]; unfold covectorLower4
      have h1 : (∑ τ : Fin 4, (S.g p)⁻¹ μ τ * ∑ β : Fin 4, S.g p τ β * V p β) =
          ∑ β : Fin 4, (∑ τ : Fin 4, (S.g p)⁻¹ μ τ * S.g p τ β) * V p β := by
        simp only [Fin.sum_univ_four]; ring
      rw [h1]
      simp_rw [hinv_entry μ _]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← hrec]
    simp_rw [h_all, mul_zero]; exact Finset.sum_const_zero
  obtain ⟨δ₀, hδ₀_ne⟩ := hw_ne
  let lam : ℝ := d δ₀ / w δ₀
  have hd_eq_lam : ∀ τ : Fin 4, d τ = lam * w τ := by
    intro τ
    dsimp only [lam]
    rw [div_mul_eq_mul_div, ← hdw_col τ δ₀, mul_div_cancel_right₀ _ hδ₀_ne]
  -- Relate `d τ` to lowered contravariant acceleration `∑_β g_{τβ} (∇_V V)^β`
  have hd_lower : ∀ τ : Fin 4,
      d τ = ∑ β : Fin 4, S.g p τ β *
        (∑ α : Fin 4, V p α *
          (pderiv4 α (fun y => V y β) p +
            ∑ σ : Fin 4, christoffel4 S.g p β α σ * V p σ)) := by
    intro τ
    have hF_low : ∀ α : Fin 4,
        F α τ = ∑ β : Fin 4, S.g p τ β *
          (pderiv4 α (fun y => V y β) p +
            ∑ σ : Fin 4, christoffel4 S.g p β α σ * V p σ) := by
      intro α
      dsimp only [F]
      unfold covDerivCovec4
      rw [pderiv4_covectorLower4_eq hU_open hg_sm_U hV_sm hp α τ]
      unfold covectorLower4
      have hchr1 :
          (∑ σ : Fin 4, christoffel4 S.g p σ α τ * ∑ β : Fin 4, S.g p σ β * V p β) =
            ∑ β : Fin 4, (∑ σ : Fin 4, christoffel4 S.g p σ α τ * S.g p σ β) * V p β := by
        simp only [Fin.sum_univ_four]; ring
      have hchr2 : ∀ β : Fin 4,
          S.g p τ β * (∑ σ : Fin 4, christoffel4 S.g p β α σ * V p σ) =
            ∑ σ : Fin 4, (christoffel4 S.g p β α σ * S.g p τ β) * V p σ := by
        intro β; simp only [Fin.sum_univ_four]; ring
      rw [hchr1]
      simp_rw [sum_christoffel4_mul_metric_eq hg_lor_U hp α τ _]
      have hsum_chr2 :
          (∑ β : Fin 4, S.g p τ β *
            (pderiv4 α (fun y => V y β) p +
              ∑ σ : Fin 4, christoffel4 S.g p β α σ * V p σ)) =
          (∑ β : Fin 4, S.g p τ β * pderiv4 α (fun y => V y β) p) +
          ∑ σ : Fin 4, (∑ β : Fin 4, christoffel4 S.g p β α σ * S.g p β τ) * V p σ := by
        simp_rw [hgs τ _]
        simp only [Fin.sum_univ_four]; ring
      rw [hsum_chr2]
      simp_rw [sum_christoffel4_mul_metric_eq hg_lor_U hp α _ τ]
      have hp_symm : ∀ c a' b' : Fin 4,
          pderiv4 c (fun z => S.g z b' a') p = pderiv4 c (fun z => S.g z a' b') p := by
        intro c a' b'
        have hev : (fun z => S.g z b' a') =ᶠ[𝓝 p] fun z => S.g z a' b' := by
          filter_upwards [hU_open.mem_nhds hp] with z hz
          have := congr_fun (congr_fun (hg_lor_U z hz).isSymm a') b'
          simpa only [Matrix.transpose_apply] using this
        unfold pderiv4; rw [hev.fderiv_eq]
      simp only [Fin.sum_univ_four]
      rw [hp_symm α τ 0, hp_symm α τ 1, hp_symm α τ 2, hp_symm α τ 3]
      ring
    dsimp only [d]
    simp_rw [hF_low]
    simp only [Fin.sum_univ_four]; ring
  refine ⟨lam, fun μ => ?_⟩
  let acc : Fin 4 → ℝ := fun β =>
    ∑ α : Fin 4, V p α *
      (pderiv4 α (fun y => V y β) p + ∑ σ : Fin 4, christoffel4 S.g p β α σ * V p σ)
  have hacc_rec : (∑ τ : Fin 4, (S.g p)⁻¹ μ τ * d τ) = acc μ := by
    simp_rw [hd_lower]
    have h1 : (∑ τ : Fin 4, (S.g p)⁻¹ μ τ * ∑ β : Fin 4, S.g p τ β * acc β) =
        ∑ β : Fin 4, (∑ τ : Fin 4, (S.g p)⁻¹ μ τ * S.g p τ β) * acc β := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1]
    simp_rw [hinv_entry μ _]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hlam_rec : (∑ τ : Fin 4, (S.g p)⁻¹ μ τ * (lam * w τ)) = lam * V p μ := by
    dsimp only [w]; unfold covectorLower4
    have h1 : (∑ τ : Fin 4, (S.g p)⁻¹ μ τ * (lam * ∑ β : Fin 4, S.g p τ β * V p β)) =
        lam * ∑ β : Fin 4, (∑ τ : Fin 4, (S.g p)⁻¹ μ τ * S.g p τ β) * V p β := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1]
    simp_rw [hinv_entry μ _]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change acc μ = lam * V p μ
  rw [← hacc_rec, ← hlam_rec]
  simp_rw [hd_eq_lam]


/-- Pointwise second-derivative local-minimum test at `0`. -/
lemma second_deriv_nonneg_of_isLocalMin_zero_pes
    {g_fn g1 : ℝ → ℝ} {L : ℝ}
    (hg0 : g_fn 0 = 0)
    (hnn : ∀ᶠ u in 𝓝 (0 : ℝ), 0 ≤ g_fn u)
    (hg1 : ∀ᶠ u in 𝓝 (0 : ℝ), HasDerivAt g_fn (g1 u) u)
    (hg2 : HasDerivAt g1 L 0) :
    g1 0 = 0 ∧ 0 ≤ L := by
  have hloc : IsLocalMin g_fn 0 := by
    change ∀ᶠ u in 𝓝 (0 : ℝ), g_fn 0 ≤ g_fn u
    rwa [hg0]
  have hg1_0 : g1 0 = 0 := hloc.hasDerivAt_eq_zero hg1.self_of_nhds
  refine ⟨hg1_0, ?_⟩
  by_contra hL_neg
  push Not at hL_neg
  have hsl : Tendsto (fun t : ℝ => t⁻¹ • (g1 (0 + t) - g1 0)) (𝓝[>] 0) (𝓝 L) :=
    hg2.tendsto_slope_zero_right
  have hev_sl : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (g1 (0 + t) - g1 0) < 0 :=
    hsl.eventually (isOpen_Iio.mem_nhds hL_neg)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.eventually_nhds_iff.mp (hnn.and hg1)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev_sl
  let r : ℝ := min δ₁ δ₂ / 2
  have hr_pos : 0 < r := half_pos (lt_min hδ₁_pos hδ₂_pos)
  have hr_lt1' : r < δ₁ :=
    lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_left _ _)
  have hr_lt2' : r < δ₂ :=
    lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_right _ _)
  have hcont_r : ContinuousOn g_fn (Icc 0 r) := by
    intro u hu
    have hdu : dist u 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact lt_of_le_of_lt hu.2 hr_lt1'
    exact (hδ₁_sub hdu).2.continuousAt.continuousWithinAt
  have hderiv_r : ∀ u ∈ Ioo 0 r, HasDerivAt g_fn (g1 u) u := by
    intro u hu
    have hdu : dist u 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
      exact lt_trans hu.2 hr_lt1'
    exact (hδ₁_sub hdu).2
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g_fn g1 hr_pos hcont_r
    hderiv_r
  have hξ_sl_neg : g1 ξ < 0 := by
    have hd2 : dist ξ 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
      exact lt_trans hξ.2 hr_lt2'
    have hlt0 : ξ⁻¹ • (g1 (0 + ξ) - g1 0) < 0 := hδ₂_sub ⟨hd2, hξ.1⟩
    rw [zero_add, hg1_0, sub_zero, smul_eq_mul] at hlt0
    by_contra hge
    push Not at hge
    have hnn_mul : 0 ≤ ξ⁻¹ * g1 ξ := mul_nonneg (inv_nonneg.mpr hξ.1.le) hge
    linarith only [hlt0, hnn_mul]
  have hr_nn : 0 ≤ g_fn r := by
    have hdr : dist r 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_lt1'
    exact (hδ₁_sub hdr).1
  rw [hg0, sub_zero, sub_zero] at hslope
  have hξ_nn : 0 ≤ g1 ξ := by
    rw [hslope]
    exact div_nonneg hr_nn hr_pos.le
  linarith only [hξ_sl_neg, hξ_nn]

/-- **Frontier `W[T, Z_ext] > 0` Preservation for Finite Unions of Strictly `T`-Null Convex Domains**:
if `(W_ext, Z_ext, Φ_ext)` (`W_ext ⊆ S.Q`) is a `2π`-periodic circular stationary Killing flow
extending `W_orig` (`W_orig ⊆ W_ext`, `Φ_ext`-invariant `W_orig`, with `0 < W[T, Z_ext](0, q)` on
`W_orig ∩ {0 < X(0, q)}`), then at every ergoregion frontier point `q_star ∈ W_ext ∩ frontier W_orig`
(`0 < X(0, q_star)`) admitting a local union-of-strictly-`T`-null-convex representation
`W_orig ∩ V_f = {q ∈ V_f | ∃ k ∈ I, f k (0, q) < 0}`, one still has
`0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 q_star)`. -/
theorem frontier_orbit_area_pos_of_union_strict_T_null_convex
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {W_orig W_ext V_f : Set Vec3}
    (hW_orig : IsOpen W_orig) (hW_ext : IsOpen W_ext) (hV_f : IsOpen V_f)
    (_hW_orig_sub : W_orig ⊆ W_ext) (hW_ext_sub_Q : W_ext ⊆ S.Q) (hV_f_sub : V_f ⊆ W_ext)
    {Z_ext : VecField4} {Φ_ext : ℝ → Vec4 → Vec4}
    (hFlow_ext : IsStationaryEffectivePeriodicFlow4 Z_ext Φ_ext S.g (stationaryCylinder4 W_ext))
    (hW_orig_inv : ∀ θ : ℝ, MapsTo (Φ_ext θ) (stationaryCylinder4 W_orig) (stationaryCylinder4 W_orig))
    (hCirc_ext : SatisfiesPapapetrouCircularity4 stationaryVec4 Z_ext S.g (stationaryCylinder4 W_ext))
    (hOrb_orig : ∀ q ∈ W_orig,
      0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) →
      0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 q))
    {q_star : Vec3} (hq_star_Vf : q_star ∈ V_f)
    (hq_star_fr : q_star ∈ frontier W_orig)
    (hX_pos : 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q_star))
    {ι : Type*} (I : Finset ι) (hI_ne : I.Nonempty)
    {f : ι → Vec4 → ℝ}
    (hf_cd : ∀ k ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (f k) (stationaryCylinder4 V_f))
    (hf_stat : ∀ k ∈ I, ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 (f k) x (stationaryVec4 x) = 0)
    (hf_zero : ∀ k ∈ I, f k (spacetimePoint4 0 q_star) = 0)
    (hf_conv : ∀ k ∈ I, IsStrictlyTNullConvexAt4 S.g stationaryVec4 (f k) (spacetimePoint4 0 q_star))
    (hunion_iff : ∀ q ∈ V_f, q ∈ W_orig ↔ ∃ k ∈ I, f k (spacetimePoint4 0 q) < 0) :
    0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 q_star) := by
  let p : Vec4 := spacetimePoint4 0 q_star
  have hW_ext_sub : W_ext ⊆ S.Ω₃ := hW_ext_sub_Q.trans S.Q_sub_Ω₃
  have hq_star_ext : q_star ∈ W_ext := hV_f_sub hq_star_Vf
  have hq_star_Q : q_star ∈ S.Q := hW_ext_sub_Q hq_star_ext
  have hp_ext : p ∈ stationaryCylinder4 W_ext := by
    change spatialProj4 p ∈ W_ext; dsimp only [p]; rwa [spatialProj4_spacetimePoint4_e4]
  have hpt0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => spacetimePoint4 0 q) :=
    contDiff_spacetimePoint4_e4.comp (contDiff_const.prodMk contDiff_id)
  have hZ_time := stationaryEffectivePeriodicFlow4_time_indep hW_ext hFlow_ext
  have hOrb_cont : ContinuousOn
      (fun q : Vec3 => orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 q))
      W_ext := by
    have horb4_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (orbitAreaInvariant4 stationaryVec4 Z_ext S.g) (stationaryCylinder4 W_ext) := by
      unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
      have hg_cd : ∀ μ ν : Fin 4,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.g z μ ν) (stationaryCylinder4 W_ext) :=
        fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono fun _ hz => hW_ext_sub hz
      have hZ_c : ∀ μ : Fin 4,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z_ext z μ) (stationaryCylinder4 W_ext) :=
        fun μ => (EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hFlow_ext.smooth_Z
      refine (ContDiffOn.pow ?_ 2).sub (ContDiffOn.mul ?_ ?_)
      · exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ((hg_cd μ ν).mul contDiffOn_const).mul (hZ_c ν)
      · exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ((hg_cd μ ν).mul contDiffOn_const).mul contDiffOn_const
      · exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ((hg_cd μ ν).mul (hZ_c μ)).mul (hZ_c ν)
    exact horb4_cd.continuousOn.comp hpt0_cd.continuous.continuousOn fun q hq => by
      change spatialProj4 (spacetimePoint4 0 q) ∈ W_ext
      rwa [spatialProj4_spacetimePoint4_e4]
  have hX₃_cont : ContinuousOn
      (fun q : Vec3 => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)) S.Ω₃ := by
    have hfn : (fun q : Vec3 => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)) =
        fun q : Vec3 => S.g (spacetimePoint4 0 q) 0 0 :=
      funext fun q => S.killingNorm_stationary_eq_g00 _
    rw [hfn]
    exact (S.horizon_data.vacuum.smooth 0 0).continuousOn.comp hpt0_cd.continuous.continuousOn
      fun q hq => hq
  have hOrb_nonneg : 0 ≤ orbitAreaInvariant4 stationaryVec4 Z_ext S.g p := by
    by_contra hneg
    push Not at hneg
    let U_bad : Set Vec3 :=
      {q ∈ W_ext | 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} ∩
      {q ∈ W_ext | orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 q) < 0}
    have hU_bad_open : IsOpen U_bad :=
      ((hX₃_cont.mono hW_ext_sub).isOpen_inter_preimage hW_ext isOpen_Ioi).inter
        (hOrb_cont.isOpen_inter_preimage hW_ext isOpen_Iio)
    have hq_star_bad : q_star ∈ U_bad := ⟨⟨hq_star_ext, hX_pos⟩, ⟨hq_star_ext, hneg⟩⟩
    obtain ⟨q₁, hq₁_bad, hq₁_orig⟩ := mem_closure_iff.mp hq_star_fr.1 U_bad hU_bad_open hq_star_bad
    have hpos1 := hOrb_orig q₁ hq₁_orig hq₁_bad.1.2
    linarith only [hpos1, hq₁_bad.2.2]
  rcases lt_or_eq_of_le hOrb_nonneg with hpos | hzero
  · exact hpos
  · exfalso
    have horb_zero : orbitAreaInvariant4 stationaryVec4 Z_ext S.g p = 0 := hzero.symm
    let sp_clm : Vec4 →L[ℝ] Vec3 :=
      ContinuousLinearMap.mk
        { toFun := spatialProj4
          map_add' := fun a b => by ext i; rfl
          map_smul' := fun c a => by ext i; rfl }
        continuous_spatialProj4_e4
    -- Step 1: `spatialProj4 (Z_ext p) ≠ 0` via `periodic_ergoregion_orbit_exit_and_sup_lower_bound`
    have hsp_Z_ne : spatialProj4 (Z_ext p) ≠ 0 := by
      intro hsp_zero
      obtain ⟨r_p, hr_p_pos, _hball2_ergo, h_exit_sup⟩ :=
        S.periodic_ergoregion_orbit_exit_and_sup_lower_bound hq_star_Q hX_pos
      let F₃ : Vec3 → Vec3 := fun q => spatialProj4 (Z_ext (spacetimePoint4 0 q))
      have hF₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) F₃ W_ext :=
        contDiff_spatialProj4_e4.contDiffOn.comp
          (hFlow_ext.smooth_Z.comp hpt0_cd.contDiffOn fun q hq => by
            change spatialProj4 (spacetimePoint4 0 q) ∈ W_ext
            rwa [spatialProj4_spacetimePoint4_e4])
          (Set.mapsTo_univ _ _)
      have hΦ_fix : ∀ θ : ℝ, spatialProj4 (Φ_ext θ p) = q_star := by
        intro θ
        let η₁ : ℝ → Vec3 := fun τ => spatialProj4 (Φ_ext τ p)
        let η₂ : ℝ → Vec3 := fun _ => q_star
        have hη₁_W : ∀ τ ∈ Icc (min 0 θ) (max 0 θ), η₁ τ ∈ W_ext :=
          fun τ _ => hFlow_ext.flow_maps τ hp_ext
        have hη₂_W : ∀ τ ∈ Icc (min 0 θ) (max 0 θ), η₂ τ ∈ W_ext :=
          fun _ _ => hq_star_ext
        have hη₁_hd : ∀ τ ∈ Icc (min 0 θ) (max 0 θ), HasDerivAt η₁ (F₃ (η₁ τ)) τ := by
          intro τ _
          have h1 := hasDerivAt_statPeriodicFlow4 hFlow_ext hp_ext τ
          have h2 := sp_clm.hasFDerivAt.comp_hasDerivAt τ h1
          have hZ_eq : sp_clm (Z_ext (Φ_ext τ p)) = F₃ (η₁ τ) := by
            obtain ⟨_, hZ_τ, _, _⟩ :=
              S.orbitArea_and_killingNorm_along_stationaryPeriodicFlow hW_ext hW_ext_sub_Q
                hFlow_ext hp_ext τ
            exact congr_arg spatialProj4 hZ_τ.symm
          rwa [hZ_eq] at h2
        have hη₂_hd : ∀ τ ∈ Icc (min 0 θ) (max 0 θ), HasDerivAt η₂ (F₃ (η₂ τ)) τ := by
          intro τ _
          have hF0 : F₃ q_star = 0 := hsp_zero
          dsimp only [η₂]; rw [hF0]; exact hasDerivAt_const τ q_star
        have h0_mem : (0 : ℝ) ∈ Icc (min 0 θ) (max 0 θ) := ⟨min_le_left 0 θ, le_max_left 0 θ⟩
        have hθ_mem : θ ∈ Icc (min 0 θ) (max 0 θ) := ⟨min_le_right 0 θ, le_max_right 0 θ⟩
        have hmatch0 : η₁ 0 = η₂ 0 := by
          dsimp only [η₁, η₂]
          rw [hFlow_ext.flow_zero p hp_ext]
          exact spatialProj4_spacetimePoint4_e4 0 q_star
        exact ode_unique_on_Icc_normed hW_ext (hF₃_cd.of_le (by norm_num)) h0_mem
          hη₁_W hη₂_W hη₁_hd hη₂_hd hmatch0 θ hθ_mem
      -- Compactness of `[0, 2π]` gives a neighborhood of `q_star` whose `[0, 2π]`-orbits stay in `ball q_star r_p`
      let Ψ₃_flow : ℝ × Vec3 → Vec3 := fun s => spatialProj4 (Φ_ext s.1 (spacetimePoint4 0 s.2))
      have hΨ_cont : ContinuousOn Ψ₃_flow (Set.univ ×ˢ W_ext) := by
        refine continuous_spatialProj4_e4.comp_continuousOn
          (hFlow_ext.smooth_flow.continuousOn.comp
            (continuous_fst.prodMk (hpt0_cd.continuous.comp continuous_snd)).continuousOn ?_)
        rintro ⟨θ, q⟩ ⟨_, hq⟩
        refine ⟨trivial, ?_⟩
        change spatialProj4 (spacetimePoint4 0 q) ∈ W_ext
        rwa [spatialProj4_spacetimePoint4_e4]
      have hOpen_pre : IsOpen ((Set.univ ×ˢ W_ext) ∩ Ψ₃_flow ⁻¹' Metric.ball q_star r_p) :=
        hΨ_cont.isOpen_inter_preimage (isOpen_univ.prod hW_ext) Metric.isOpen_ball
      have hsub_slice : Icc (0 : ℝ) (2 * Real.pi) ×ˢ ({q_star} : Set Vec3) ⊆
          (Set.univ ×ˢ W_ext) ∩ Ψ₃_flow ⁻¹' Metric.ball q_star r_p := by
        rintro ⟨θ, q⟩ ⟨_, hq_eq⟩
        have hq_eq' : q = q_star := hq_eq
        rw [hq_eq']
        refine ⟨⟨trivial, hq_star_ext⟩, ?_⟩
        change dist (spatialProj4 (Φ_ext θ p)) q_star < r_p
        rw [hΦ_fix θ, dist_self]; exact hr_p_pos
      obtain ⟨U_θ, V_q, _hUθ_open, hVq_open, hIcc_Uθ, hq_star_Vq, hprod_sub⟩ :=
        generalized_tube_lemma isCompact_Icc isCompact_singleton hOpen_pre hsub_slice
      let U_pick : Set Vec3 :=
        V_q ∩ {q ∈ W_ext | 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}
      have hU_pick_open : IsOpen U_pick :=
        hVq_open.inter ((hX₃_cont.mono hW_ext_sub).isOpen_inter_preimage hW_ext isOpen_Ioi)
      have hq_star_Upick : q_star ∈ U_pick :=
        ⟨hq_star_Vq (Set.mem_singleton q_star), ⟨hq_star_ext, hX_pos⟩⟩
      obtain ⟨q₁, hq₁_pick, hq₁_orig⟩ :=
        mem_closure_iff.mp hq_star_fr.1 U_pick hU_pick_open hq_star_Upick
      have horb_q₁ : 0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 q₁) :=
        hOrb_orig q₁ hq₁_orig hq₁_pick.2.2
      obtain ⟨⟨θ_exit, hθ_exit, hdist_ge⟩, _⟩ :=
        h_exit_sup hW_ext hW_ext_sub_Q hFlow_ext hq₁_pick.2.1 horb_q₁
      have hθ_icc : θ_exit ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨hθ_exit.1.le, hθ_exit.2.le⟩
      have hmem_prod : (θ_exit, q₁) ∈ U_θ ×ˢ V_q := ⟨hIcc_Uθ hθ_icc, hq₁_pick.1⟩
      have hdist_lt : dist (spatialProj4 (Φ_ext θ_exit (spacetimePoint4 0 q₁))) q_star < r_p :=
        (hprod_sub hmem_prod).2
      linarith only [hr_p_pos, hdist_ge, hdist_lt]
    -- Step 2: Null `T`-orthogonal Killing vector `V = Z_ext - (-c) • T` and integral curve `σ_c`
    let c : ℝ := -bilinForm4 (S.g p) (stationaryVec4 p) (Z_ext p) /
      killingNorm4 stationaryVec4 S.g p
    let V : VecField4 := fun x => Z_ext x - (-c) • stationaryVec4 x
    have hVp_ne : V p ≠ 0 := by
      intro hV0
      apply hsp_Z_ne
      ext i
      have hi : V p i.succ = 0 := by rw [hV0]; rfl
      change Z_ext p i.succ = 0
      have hbi : (stationaryVec4 p) i.succ = 0 := by
        change (basisVec4 0) i.succ = 0
        rw [basisVec4_coord_ite]
        simp only [Fin.succ_ne_zero, ↓reduceIte]
      have hVi : V p i.succ = Z_ext p i.succ - (-c) * (stationaryVec4 p) i.succ := rfl
      rw [hVi, hbi, mul_zero, sub_zero] at hi
      exact hi
    have hU_ext_open : IsOpen (stationaryCylinder4 W_ext) := isOpen_stationaryCylinder4_e4 hW_ext
    have hU_ext_sub : stationaryCylinder4 W_ext ⊆ stationaryCylinder4 S.Ω₃ :=
      fun _ hz => hW_ext_sub hz
    obtain ⟨horth_TV, hnull_V, ⟨lam, hacc_lam⟩⟩ :=
      papapetrou_null_orth_covAccel_collinear_pes S hU_ext_open hU_ext_sub
        hFlow_ext.smooth_Z hFlow_ext.killing_Z hFlow_ext.commutes_stationary hCirc_ext
        hp_ext hX_pos horb_zero hVp_ne
    let σ_c : ℝ → Vec4 := fun u => stationaryFlow4 (c * u) (Φ_ext u p)
    have hσ_c_0 : σ_c 0 = p := by
      dsimp only [σ_c]
      rw [mul_zero, hFlow_ext.flow_zero p hp_ext]
      unfold stationaryFlow4
      rw [zero_smul, add_zero]
    have hσ_c_W : ∀ u : ℝ, σ_c u ∈ stationaryCylinder4 W_ext := by
      intro u
      have h1 : Φ_ext u p ∈ stationaryCylinder4 W_ext := hFlow_ext.flow_maps u hp_ext
      change spatialProj4 (stationaryFlow4 (c * u) (Φ_ext u p)) ∈ W_ext
      have hsp_eq : spatialProj4 (stationaryFlow4 (c * u) (Φ_ext u p)) =
          spatialProj4 (Φ_ext u p) := by
        conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ_ext u p),
          stationaryFlow4_spacetimePoint4_e4, spatialProj4_spacetimePoint4_e4]
      rw [hsp_eq]; exact h1
    have hσ_c_not_orig : ∀ u : ℝ, spatialProj4 (σ_c u) ∉ W_orig := by
      intro u h_in
      have hsp_eq : spatialProj4 (σ_c u) = spatialProj4 (Φ_ext u p) := by
        dsimp only [σ_c]
        conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ_ext u p),
          stationaryFlow4_spacetimePoint4_e4, spatialProj4_spacetimePoint4_e4]
      rw [hsp_eq] at h_in
      have hy_orig : Φ_ext u p ∈ stationaryCylinder4 W_orig := h_in
      have hp_orig : Φ_ext (-u) (Φ_ext u p) ∈ stationaryCylinder4 W_orig :=
        hW_orig_inv (-u) hy_orig
      rw [← hFlow_ext.flow_add (-u) u p hp_ext, neg_add_cancel,
          hFlow_ext.flow_zero p hp_ext] at hp_orig
      have hq_star_orig : q_star ∈ W_orig := by
        change spatialProj4 p ∈ W_orig at hp_orig
        dsimp only [p] at hp_orig
        rwa [spatialProj4_spacetimePoint4_e4] at hp_orig
      have hnot_orig : q_star ∉ W_orig := by
        intro hin
        exact hq_star_fr.2 (by rwa [hW_orig.interior_eq])
      exact hnot_orig hq_star_orig
    have hσ_c_hd : ∀ u : ℝ, HasDerivAt σ_c (V (σ_c u)) u := by
      intro u
      have h1 := hasDerivAt_statPeriodicFlow4 hFlow_ext hp_ext u
      have h2 : HasDerivAt (fun τ : ℝ => (c * τ) • (basisVec4 0 : Vec4))
          (c • (basisVec4 0 : Vec4)) u := by
        rw [vec4_hasDerivAt_iff_coords]
        intro μ
        have hlin : HasDerivAt (fun τ : ℝ => (c * τ) * (basisVec4 0 : Vec4) μ)
            ((0 * u + c * 1) * (basisVec4 0 : Vec4) μ) u :=
          ((hasDerivAt_const u c).fun_mul (hasDerivAt_id u)).mul_const ((basisVec4 0 : Vec4) μ)
        have hsc : (0 * u + c * 1) * (basisVec4 0 : Vec4) μ = (c • (basisVec4 0 : Vec4)) μ := by
          change (0 * u + c * 1) * (basisVec4 0 : Vec4) μ = c * (basisVec4 0 : Vec4) μ; ring
        rwa [hsc] at hlin
      have hadd := h1.add h2
      have hV_eq : Z_ext (Φ_ext u p) + c • (basisVec4 0 : Vec4) = V (σ_c u) := by
        have hZ_eq : Z_ext (σ_c u) = Z_ext (Φ_ext u p) := by
          let q_u := spatialProj4 (Φ_ext u p)
          have hqu_W : q_u ∈ W_ext := hFlow_ext.flow_maps u hp_ext
          have hfl : σ_c u = spacetimePoint4 ((Φ_ext u p) 0 + c * u) q_u := by
            dsimp only [σ_c, q_u]
            conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ_ext u p),
              stationaryFlow4_spacetimePoint4_e4]
          have hpt : Φ_ext u p = spacetimePoint4 ((Φ_ext u p) 0) q_u :=
            (spacetimePoint4_spatialProj4_e4 (Φ_ext u p)).symm
          rw [hfl, hZ_time q_u hqu_W _, hpt, ← hZ_time q_u hqu_W ((Φ_ext u p) 0)]
        ext μ
        change Z_ext (Φ_ext u p) μ + c * (basisVec4 0 : Vec4) μ =
          Z_ext (σ_c u) μ - (-c) * (stationaryVec4 (σ_c u)) μ
        rw [hZ_eq]
        unfold stationaryVec4
        ring
      rw [hV_eq] at hadd
      exact hadd
    -- Step 3: Pick `k₀ ∈ I` and differentiate `g_fn u := f k₀ (σ_c u)` twice at `u = 0`
    obtain ⟨k₀, hk₀⟩ := hI_ne
    let fk : Vec4 → ℝ := f k₀
    have hfk_cd : ContDiffOn ℝ (⊤ : ℕ∞) fk (stationaryCylinder4 V_f) := hf_cd k₀ hk₀
    have hU_Vf_open : IsOpen (stationaryCylinder4 V_f) := isOpen_stationaryCylinder4_e4 hV_f
    have hp_Vf : p ∈ stationaryCylinder4 V_f := by
      change spatialProj4 p ∈ V_f; dsimp only [p]; rwa [spatialProj4_spacetimePoint4_e4]
    have hev_Vf : ∀ᶠ u : ℝ in 𝓝 0, σ_c u ∈ stationaryCylinder4 V_f :=
      (hσ_c_hd 0).continuousAt.eventually (by rw [hσ_c_0]; exact hU_Vf_open.mem_nhds hp_Vf)
    let g_fn : ℝ → ℝ := fun u => fk (σ_c u)
    let h_fn : Vec4 → ℝ := fun y => dirDeriv4 fk y (V y)
    let g1 : ℝ → ℝ := fun u => h_fn (σ_c u)
    have hg0 : g_fn 0 = 0 := by dsimp only [g_fn]; rw [hσ_c_0]; exact hf_zero k₀ hk₀
    have hfk_time_const : ∀ y ∈ stationaryCylinder4 V_f,
        fk y = fk (spacetimePoint4 0 (spatialProj4 y)) := by
      intro y hy
      let q_y := spatialProj4 y
      have hqy_Vf : q_y ∈ V_f := hy
      let α_t : ℝ → ℝ := fun t => fk (spacetimePoint4 t q_y)
      have hα_hd : ∀ t : ℝ, HasDerivAt α_t 0 t := by
        intro t
        have hyt_Vf : spacetimePoint4 t q_y ∈ stationaryCylinder4 V_f := by
          change spatialProj4 (spacetimePoint4 t q_y) ∈ V_f
          rwa [spatialProj4_spacetimePoint4_e4]
        have hfk_d : DifferentiableAt ℝ fk (spacetimePoint4 t q_y) :=
          ((hfk_cd.contDiffAt (hU_Vf_open.mem_nhds hyt_Vf)).of_le
            (by norm_num)).differentiableAt one_ne_zero
        have hpt_hd : HasDerivAt (fun s : ℝ => spacetimePoint4 s q_y) (basisVec4 0) t := by
          rw [vec4_hasDerivAt_iff_coords]
          intro μ; cases μ using Fin.cases with
          | zero =>
            have h0 : (fun s : ℝ => (spacetimePoint4 s q_y) 0) = fun s => s := rfl
            have hb0 : (basisVec4 0 : Vec4) 0 = 1 := by
              rw [basisVec4_coord_ite]; simp only [↓reduceIte]
            rw [h0, hb0]; exact hasDerivAt_id t
          | succ i =>
            have hi : (fun s : ℝ => (spacetimePoint4 s q_y) i.succ) = fun _ => q_y i := rfl
            have hbi : (basisVec4 0 : Vec4) i.succ = 0 := by
              rw [basisVec4_coord_ite]; simp only [Fin.succ_ne_zero, ↓reduceIte]
            rw [hi, hbi]; exact hasDerivAt_const t (q_y i)
        have hc := hfk_d.hasFDerivAt.comp_hasDerivAt t hpt_hd
        rw [← dirDeriv4_eq_fderiv_apply (basisVec4 0)] at hc
        have hst0 : dirDeriv4 fk (spacetimePoint4 t q_y) (basisVec4 0) = 0 :=
          hf_stat k₀ hk₀ _ hyt_Vf
        rwa [hst0] at hc
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := α_t)
        (s := Icc (min 0 (y 0)) (max 0 (y 0))) (C := 0)
        (fun t _ => (hα_hd t).differentiableAt)
        (fun t _ => by rw [(hα_hd t).deriv, norm_zero])
        (convex_Icc _ _) ⟨min_le_right 0 (y 0), le_max_right 0 (y 0)⟩
        ⟨min_le_left 0 (y 0), le_max_left 0 (y 0)⟩
      rw [zero_mul] at hmvt
      have heq := sub_eq_zero.mp (norm_le_zero_iff.mp hmvt)
      dsimp only [α_t, q_y] at heq
      rw [spacetimePoint4_spatialProj4_e4] at heq
      exact heq.symm
    have hnn : ∀ᶠ u : ℝ in 𝓝 0, 0 ≤ g_fn u := by
      filter_upwards [hev_Vf] with u hu_Vf
      dsimp only [g_fn]
      rw [hfk_time_const (σ_c u) hu_Vf]
      by_contra hlt
      push Not at hlt
      have h_in : spatialProj4 (σ_c u) ∈ W_orig :=
        (hunion_iff (spatialProj4 (σ_c u)) hu_Vf).mpr ⟨k₀, hk₀, hlt⟩
      exact hσ_c_not_orig u h_in
    have hg1 : ∀ᶠ u : ℝ in 𝓝 0, HasDerivAt g_fn (g1 u) u := by
      filter_upwards [hev_Vf] with u hu_Vf
      have hfk_d : DifferentiableAt ℝ fk (σ_c u) :=
        ((hfk_cd.contDiffAt (hU_Vf_open.mem_nhds hu_Vf)).of_le
          (by norm_num)).differentiableAt one_ne_zero
      have hc := hfk_d.hasFDerivAt.comp_hasDerivAt u (hσ_c_hd u)
      rwa [← dirDeriv4_eq_fderiv_apply (V (σ_c u))] at hc
    -- Differentiability of `h_fn` at `p`
    have hcT_sm_ext : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => (-c) • stationaryVec4 x) (stationaryCylinder4 W_ext) := by
      unfold stationaryVec4; exact contDiffOn_const
    have hV_sm : ContDiffOn ℝ (⊤ : ℕ∞) V (stationaryCylinder4 W_ext) :=
      hFlow_ext.smooth_Z.sub hcT_sm_ext
    have hh_d : DifferentiableAt ℝ h_fn p := by
      dsimp only [h_fn]
      unfold dirDeriv4
      refine DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.mul ?_ ?_
      · exact ((((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn hV_sm).contDiffAt
          (hU_ext_open.mem_nhds hp_ext)).of_le (by norm_num)).differentiableAt one_ne_zero
      · have hfk_at : ContDiffAt ℝ (⊤ : ℕ∞) fk p :=
          hfk_cd.contDiffAt (hU_Vf_open.mem_nhds hp_Vf)
        exact (((ContinuousLinearMap.apply ℝ ℝ (basisVec4 ν)).contDiff.contDiffAt.comp p
          (hfk_at.fderiv_right (m := (⊤ : ℕ∞)) (by norm_num))).of_le (by norm_num)).differentiableAt one_ne_zero
    have hg2_raw : HasDerivAt g1 (dirDeriv4 h_fn p (V p)) 0 := by
      have hat : HasFDerivAt h_fn (fderiv ℝ h_fn p) (σ_c 0) := by
        rw [hσ_c_0]; exact hh_d.hasFDerivAt
      have hc := hat.comp_hasDerivAt 0 (hσ_c_hd 0)
      rw [hσ_c_0] at hc
      rwa [← dirDeriv4_eq_fderiv_apply (V p)] at hc
    have hpd_h : ∀ μ : Fin 4,
        pderiv4 μ h_fn p = ∑ ν : Fin 4,
          (pderiv4 μ (fun y => V y ν) p * pderiv4 ν fk p +
            V p ν * pderiv4 μ (pderiv4 ν fk) p) := by
      intro μ
      have hterm_d : ∀ ν : Fin 4,
          DifferentiableAt ℝ (fun y => V y ν) p ∧ DifferentiableAt ℝ (pderiv4 ν fk) p := by
        intro ν
        refine ⟨((((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn hV_sm).contDiffAt
          (hU_ext_open.mem_nhds hp_ext)).of_le (by norm_num)).differentiableAt one_ne_zero, ?_⟩
        have hfk_at : ContDiffAt ℝ (⊤ : ℕ∞) fk p :=
          hfk_cd.contDiffAt (hU_Vf_open.mem_nhds hp_Vf)
        exact (((ContinuousLinearMap.apply ℝ ℝ (basisVec4 ν)).contDiff.contDiffAt.comp p
          (hfk_at.fderiv_right (m := (⊤ : ℕ∞)) (by norm_num))).of_le (by norm_num)).differentiableAt one_ne_zero
      have hs_fd := HasFDerivAt.fun_sum fun ν (_ : ν ∈ Finset.univ) =>
        (hterm_d ν).1.hasFDerivAt.mul (hterm_d ν).2.hasFDerivAt
      change (fderiv ℝ h_fn p) (basisVec4 μ) = _
      have hfn_eq : h_fn = fun y => ∑ ν : Fin 4, ((fun z => V z ν) * pderiv4 ν fk) y := by
        funext y; rfl
      rw [hfn_eq, hs_fd.fderiv, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      unfold pderiv4
      ring
    have hL_eq : dirDeriv4 h_fn p (V p) =
        covHessian4 S.g fk p (V p) (V p) + lam * dirDeriv4 fk p (V p) := by
      have h1 : dirDeriv4 h_fn p (V p) =
          covHessian4 S.g fk p (V p) (V p) +
          ∑ ν : Fin 4,
            (∑ α : Fin 4, V p α *
              (pderiv4 α (fun y => V y ν) p +
                ∑ σ : Fin 4, christoffel4 S.g p ν α σ * V p σ)) * pderiv4 ν fk p := by
        unfold dirDeriv4 covHessian4
        simp_rw [hpd_h]
        simp only [Fin.sum_univ_four]
        ring
      have hacc_lam' : ∀ ν : Fin 4,
          (∑ α : Fin 4, V p α *
            (pderiv4 α (fun y => V y ν) p +
              ∑ σ : Fin 4, christoffel4 S.g p ν α σ * V p σ)) = lam * V p ν := hacc_lam
      rw [h1]
      simp_rw [hacc_lam']
      unfold dirDeriv4
      simp only [Fin.sum_univ_four]
      ring
    rw [hL_eq] at hg2_raw
    obtain ⟨hg1_0, hL_nn⟩ := second_deriv_nonneg_of_isLocalMin_zero_pes hg0 hnn hg1 hg2_raw
    have hdd_Vp : dirDeriv4 fk p (V p) = 0 := by
      dsimp only [g1, h_fn] at hg1_0
      rwa [hσ_c_0] at hg1_0
    rw [hdd_Vp, mul_zero, add_zero] at hL_nn
    have hhess_neg : covHessian4 S.g fk p (V p) (V p) < 0 :=
      (hf_conv k₀ hk₀).2.2 (V p) hVp_ne hdd_Vp hnull_V horth_TV
    linarith only [hL_nn, hhess_neg]


/-- **Frontier Invariance under Local Smooth Extensions of Complete Periodic Flows**:
if `W_orig ⊆ Vec3` is open and preserved by a `2π`-periodic stationary Killing flow `(Z_orig, Φ_orig)`,
and `Z_loc` is a smooth time-independent vector field on `stationaryCylinder4 V` (`V` open) agreeing
with `Z_orig` on `stationaryCylinder4 (V ∩ W_orig)`, then every spatial integral curve
`η : [0, T] → V` of `q ↦ spatialProj4 (Z_loc (0, q))` starting on `frontier W_orig` stays in
`frontier W_orig` throughout `[0, T]`. -/
lemma frontier_invariant_of_complete_flow_pes
    {W_orig V : Set Vec3} (hW_orig : IsOpen W_orig) (hV_open : IsOpen V)
    {g : Sym2Field4} {Z_orig : VecField4} {Φ_orig : ℝ → Vec4 → Vec4}
    (horig_flow : IsStationaryEffectivePeriodicFlow4 Z_orig Φ_orig g (stationaryCylinder4 W_orig))
    {Z_loc : VecField4}
    (hZl_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_loc (stationaryCylinder4 V))
    (hZl_ag : ∀ x ∈ stationaryCylinder4 (V ∩ W_orig), Z_loc x = Z_orig x)
    {η : ℝ → Vec3} {T : ℝ} (hT : 0 ≤ T)
    (hη0 : η 0 ∈ frontier W_orig)
    (hηV : ∀ s ∈ Icc 0 T, η s ∈ V)
    (hη_hd : ∀ s ∈ Icc 0 T,
      HasDerivAt η (spatialProj4 (Z_loc (spacetimePoint4 0 (η s)))) s) :
    ∀ s ∈ Icc 0 T, η s ∈ frontier W_orig := by
  have hpt0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => spacetimePoint4 0 q) :=
    contDiff_spacetimePoint4_e4.comp (contDiff_const.prodMk contDiff_id)
  let sp_clm : Vec4 →L[ℝ] Vec3 :=
    ContinuousLinearMap.mk
      { toFun := spatialProj4
        map_add' := fun a b => by ext i; rfl
        map_smul' := fun c a => by ext i; rfl }
      continuous_spatialProj4_e4
  let F_loc : Vec3 → Vec3 := fun q => spatialProj4 (Z_loc (spacetimePoint4 0 q))
  let F_orig : Vec3 → Vec3 := fun q => spatialProj4 (Z_orig (spacetimePoint4 0 q))
  have hFl_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_loc V :=
    contDiff_spatialProj4_e4.contDiffOn.comp
      (hZl_sm.comp hpt0_cd.contDiffOn fun q hq => by
        change spatialProj4 (spacetimePoint4 0 q) ∈ V
        rwa [spatialProj4_spacetimePoint4_e4])
      (Set.mapsTo_univ _ _)
  have hF_ag : ∀ q ∈ V ∩ W_orig, F_loc q = F_orig q := by
    intro q hq
    have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 (V ∩ W_orig) := by
      change spatialProj4 (spacetimePoint4 0 q) ∈ V ∩ W_orig
      rwa [spatialProj4_spacetimePoint4_e4]
    dsimp only [F_loc, F_orig]
    rw [hZl_ag _ hx]
  have hZorig_time := stationaryEffectivePeriodicFlow4_time_indep hW_orig horig_flow
  let ψ_orig : ℝ → Vec3 → Vec3 := fun u q => spatialProj4 (Φ_orig u (spacetimePoint4 0 q))
  have hψ_maps : ∀ u : ℝ, ∀ q ∈ W_orig, ψ_orig u q ∈ W_orig := by
    intro u q hq
    have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 W_orig := by
      change spatialProj4 (spacetimePoint4 0 q) ∈ W_orig
      rwa [spatialProj4_spacetimePoint4_e4]
    exact horig_flow.flow_maps u hx
  have hψ_zero : ∀ q ∈ W_orig, ψ_orig 0 q = q := by
    intro q hq
    have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 W_orig := by
      change spatialProj4 (spacetimePoint4 0 q) ∈ W_orig
      rwa [spatialProj4_spacetimePoint4_e4]
    dsimp only [ψ_orig]
    rw [horig_flow.flow_zero _ hx, spatialProj4_spacetimePoint4_e4]
  have hψ_hd : ∀ q ∈ W_orig, ∀ u : ℝ, HasDerivAt (fun τ => ψ_orig τ q) (F_orig (ψ_orig u q)) u := by
    intro q hq u
    have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 W_orig := by
      change spatialProj4 (spacetimePoint4 0 q) ∈ W_orig
      rwa [spatialProj4_spacetimePoint4_e4]
    have h1 := hasDerivAt_statPeriodicFlow4 horig_flow hx u
    have h2 := sp_clm.hasFDerivAt.comp_hasDerivAt u h1
    have hqu_W : ψ_orig u q ∈ W_orig := hψ_maps u q hq
    have hZ_eq : sp_clm (Z_orig (Φ_orig u (spacetimePoint4 0 q))) = F_orig (ψ_orig u q) := by
      have hpt : spacetimePoint4 ((Φ_orig u (spacetimePoint4 0 q)) 0) (ψ_orig u q) =
          Φ_orig u (spacetimePoint4 0 q) :=
        spacetimePoint4_spatialProj4_e4 (Φ_orig u (spacetimePoint4 0 q))
      have ht := hZorig_time (ψ_orig u q) hqu_W ((Φ_orig u (spacetimePoint4 0 q)) 0)
      rw [hpt] at ht
      exact congr_arg spatialProj4 ht
    rwa [hZ_eq] at h2
  have hη_cont : ContinuousOn η (Icc 0 T) :=
    fun s hs => (hη_hd s hs).continuousAt.continuousWithinAt
  have hη0_not_orig : η 0 ∉ W_orig := by
    intro hin; exact hη0.2 (by rwa [hW_orig.interior_eq])
  -- Part 1: `η s ∉ W_orig` for all `s ∈ Icc 0 T`
  have h_not_orig : ∀ s₁ ∈ Icc 0 T, η s₁ ∉ W_orig := by
    intro s₁ hs₁ h_in
    have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁.1 fun h0 => hη0_not_orig (h0 ▸ h_in)
    have hη_cont1 : ContinuousOn η (Icc 0 s₁) :=
      hη_cont.mono fun u hu => ⟨hu.1, hu.2.trans hs₁.2⟩
    let B : Set ℝ := Icc 0 s₁ ∩ η ⁻¹' W_origᶜ
    have hB_closed : IsClosed B :=
      hη_cont1.preimage_isClosed_of_isClosed isClosed_Icc hW_orig.isClosed_compl
    have hB_cpt : IsCompact B := isCompact_Icc.of_isClosed_subset hB_closed Set.inter_subset_left
    have h0_B : (0 : ℝ) ∈ B := ⟨⟨le_rfl, hs₁_pos.le⟩, hη0_not_orig⟩
    let s₀ : ℝ := sSup B
    have hs₀_B : s₀ ∈ B := hB_cpt.sSup_mem ⟨0, h0_B⟩
    have hs₀_lt : s₀ < s₁ := lt_of_le_of_ne hs₀_B.1.2 fun heq => hs₀_B.2 (heq ▸ h_in)
    have hIoc_in : ∀ u ∈ Ioc s₀ s₁, η u ∈ W_orig := by
      intro u hu
      by_contra hnot
      have hu_B : u ∈ B := ⟨⟨hs₀_B.1.1.trans hu.1.le, hu.2⟩, hnot⟩
      exact not_lt_of_ge (le_csSup hB_cpt.bddAbove hu_B) hu.1
    let γ : ℝ → Vec3 := fun u => ψ_orig (u - s₁) (η s₁)
    have hγ_W : ∀ u : ℝ, γ u ∈ W_orig := fun u => hψ_maps (u - s₁) (η s₁) h_in
    have hγ_hd : ∀ u : ℝ, HasDerivAt γ (F_orig (γ u)) u := by
      intro u
      have hsub : HasDerivAt (fun τ : ℝ => τ - s₁) (1 - 0) u :=
        (hasDerivAt_id u).fun_sub (hasDerivAt_const u s₁)
      have hc := HasDerivAt.scomp (h := fun τ : ℝ => τ - s₁) u (hψ_hd (η s₁) h_in (u - s₁)) hsub
      have hfn : ((fun τ => ψ_orig τ (η s₁)) ∘ fun τ : ℝ => τ - s₁) = γ := rfl
      rw [hfn, sub_zero, one_smul] at hc
      exact hc
    -- Let `E_eq := {u ∈ Icc s₀ s₁ | η u = γ u}`? Even simpler: on `Icc (s₀ + ε) s₁`, if `γ` stayed in `V`,
    -- wait: `γ u` might only be known to lie in `V` on the connected component of `{u ∈ Ioc s₀ s₁ | η u = γ u}` containing `s₁`!
    let A_eq : Set ℝ := {u ∈ Ioc s₀ s₁ | η u = γ u}
    have hs₁_A : s₁ ∈ A_eq := by
      refine ⟨⟨hs₀_lt, le_rfl⟩, ?_⟩
      dsimp only [γ]; rw [sub_self, hψ_zero (η s₁) h_in]
    -- Infimum `s_star := sInf A_eq` must equal `s₀`
    have hA_bdd : BddBelow A_eq := ⟨s₀, fun u hu => hu.1.1.le⟩
    let s_star : ℝ := sInf A_eq
    have hs_star_ge : s₀ ≤ s_star := le_csInf ⟨s₁, hs₁_A⟩ fun u hu => hu.1.1.le
    have hs_star_le : s_star ≤ s₁ := csInf_le hA_bdd hs₁_A
    have hη_eq_γ_at_star : η s_star = γ s_star := by
      have hη_ca : ContinuousWithinAt η (Icc s₀ s₁) s_star :=
        (hη_cont1 s_star ⟨hs₀_B.1.1.trans hs_star_ge, hs_star_le⟩).mono
          (fun u hu => ⟨hs₀_B.1.1.trans hu.1, hu.2⟩)
      have hγ_ca : ContinuousWithinAt γ (Icc s₀ s₁) s_star :=
        (hγ_hd s_star).continuousAt.continuousWithinAt
      by_contra hne
      let d_pos : ℝ := dist (η s_star) (γ s_star) / 3
      have hd_pos : 0 < d_pos := div_pos (dist_pos.mpr hne) (by norm_num)
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp
        (hη_ca.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hd_pos)))
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.mp
        (hγ_ca.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hd_pos)))
      obtain ⟨u_a, hu_a_A, hu_a_lt⟩ :=
        (csInf_lt_iff hA_bdd ⟨s₁, hs₁_A⟩).mp (lt_add_of_pos_right s_star (lt_min hδ₁_pos hδ₂_pos))
      have hua_ge : s_star ≤ u_a := csInf_le hA_bdd hu_a_A
      have hua_cc : u_a ∈ Icc s₀ s₁ := ⟨hu_a_A.1.1.le, hu_a_A.1.2⟩
      have hdu1 : dist u_a s_star < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hua_ge)]
        exact lt_of_lt_of_le (sub_lt_iff_lt_add'.mpr hu_a_lt) (min_le_left _ _)
      have hdu2 : dist u_a s_star < δ₂ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hua_ge)]
        exact lt_of_lt_of_le (sub_lt_iff_lt_add'.mpr hu_a_lt) (min_le_right _ _)
      have hb1 : dist (η u_a) (η s_star) < d_pos := hδ₁ ⟨hdu1, hua_cc⟩
      have hb2 : dist (γ u_a) (γ s_star) < d_pos := hδ₂ ⟨hdu2, hua_cc⟩
      have htri : dist (η s_star) (γ s_star) ≤
          dist (η s_star) (η u_a) + dist (η u_a) (γ s_star) := dist_triangle _ _ _
      have hb1' : dist (η s_star) (η u_a) < d_pos := by rw [dist_comm]; exact hb1
      have hb2' : dist (η u_a) (γ s_star) < d_pos := by rw [hu_a_A.2]; exact hb2
      dsimp only [d_pos] at hd_pos hb1' hb2'
      linarith only [hd_pos, hb1', hb2', htri]
    rcases eq_or_lt_of_le hs_star_ge with h_eq_s0 | h_gt_s0
    · rw [← h_eq_s0] at hη_eq_γ_at_star
      exact hs₀_B.2 (hη_eq_γ_at_star.symm ▸ hγ_W s₀)
    · -- `s₀ < s_star ≤ s₁`: local ODE uniqueness around `s_star` contradicts `s_star = sInf A_eq`
      have hs_star_0T : s_star ∈ Icc 0 T := ⟨hs₀_B.1.1.trans hs_star_ge, hs_star_le.trans hs₁.2⟩
      have hp_VW : η s_star ∈ V ∩ W_orig := ⟨hηV s_star hs_star_0T, hIoc_in s_star ⟨h_gt_s0, hs_star_le⟩⟩
      have hγ_VW : γ s_star ∈ V ∩ W_orig := hη_eq_γ_at_star ▸ hp_VW
      have hη_ev : ∀ᶠ u in 𝓝 s_star, u ∈ Icc 0 T → η u ∈ V ∩ W_orig := by
        have hca : ContinuousWithinAt η (Icc 0 T) s_star := hη_cont s_star hs_star_0T
        obtain ⟨δ_o, hδ_o_pos, hsub_o⟩ := Metric.mem_nhdsWithin_iff.mp
          (hca.eventually ((hV_open.inter hW_orig).mem_nhds hp_VW))
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_o_pos)] with u hu h0T
        exact hsub_o ⟨hu, h0T⟩
      have hγ_ev : ∀ᶠ u in 𝓝 s_star, γ u ∈ V ∩ W_orig :=
        (hγ_hd s_star).continuousAt.eventually ((hV_open.inter hW_orig).mem_nhds hγ_VW)
      obtain ⟨δ_loc, hδ_loc_pos, hδ_loc⟩ := Metric.eventually_nhds_iff.mp (hη_ev.and hγ_ev)
      let ε_step : ℝ := min (δ_loc / 2) ((s_star - s₀) / 2)
      have hε_pos : 0 < ε_step :=
        lt_min (half_pos hδ_loc_pos) (half_pos (sub_pos.mpr h_gt_s0))
      let u_left : ℝ := s_star - ε_step
      have hu_left_gt : s₀ < u_left := by
        dsimp only [u_left]
        have hle : ε_step ≤ (s_star - s₀) / 2 := min_le_right _ _
        linarith only [h_gt_s0, hle]
      have hu_left_lt : u_left < s_star := sub_lt_self s_star hε_pos
      have hsub_0T : Icc u_left s_star ⊆ Icc 0 T :=
        fun u hu => ⟨hs₀_B.1.1.trans (hu_left_gt.le.trans hu.1), hu.2.trans hs_star_0T.2⟩
      have h_in_VW : ∀ u ∈ Icc u_left s_star, η u ∈ V ∩ W_orig ∧ γ u ∈ V ∩ W_orig := by
        intro u hu
        have hdu : dist u s_star < δ_loc := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)]
          have h1 : s_star - u ≤ ε_step := by dsimp only [u_left] at hu; linarith only [hu.1]
          have h2 : ε_step ≤ δ_loc / 2 := min_le_left _ _
          linarith only [hδ_loc_pos, h1, h2]
        exact ⟨(hδ_loc hdu).1 (hsub_0T hu), (hδ_loc hdu).2⟩
      have heq_left : η u_left = γ u_left :=
        ode_unique_on_Icc_normed hV_open (hFl_cd.of_le (by norm_num)) ⟨hu_left_lt.le, le_rfl⟩
          (fun u hu => (h_in_VW u hu).1.1)
          (fun u hu => (h_in_VW u hu).2.1)
          (fun u hu => hη_hd u (hsub_0T hu))
          (fun u hu => by rw [hF_ag (γ u) (h_in_VW u hu).2]; exact hγ_hd u)
          hη_eq_γ_at_star u_left ⟨le_rfl, hu_left_lt.le⟩
      have hu_left_A : u_left ∈ A_eq := ⟨⟨hu_left_gt, hu_left_lt.le.trans hs_star_le⟩, heq_left⟩
      exact not_lt_of_ge (csInf_le hA_bdd hu_left_A) hu_left_lt
  -- Part 2: `η s ∈ closure W_orig` for all `s ∈ Icc 0 T` via clopen Gronwall stability
  have h_in_cl : ∀ s ∈ Icc 0 T, η s ∈ closure W_orig := by
    let C_cl : Set ℝ := {s ∈ Icc 0 T | η s ∈ closure W_orig}
    have h0_C : (0 : ℝ) ∈ C_cl := ⟨⟨le_rfl, hT⟩, hη0.1⟩
    have hloc_cl : ∀ s₀ ∈ C_cl, ∃ δ > 0, ∀ s₁ ∈ Icc 0 T, |s₁ - s₀| ≤ δ → s₁ ∈ C_cl := by
      intro s₀ hs₀
      let p₀ : Vec3 := η s₀
      have hp₀_V : p₀ ∈ V := hηV s₀ hs₀.1
      obtain ⟨K_lip, V_lip, hV_lip_nhds, hlip⟩ :=
        ((hFl_cd.of_le (by norm_num)).contDiffAt (hV_open.mem_nhds hp₀_V)).exists_lipschitzOnWith
      obtain ⟨r_b, hr_b_pos, hball_lip⟩ :=
        Metric.mem_nhds_iff.mp (Filter.inter_mem hV_lip_nhds (hV_open.mem_nhds hp₀_V))
      have hη_ev_b : ∀ᶠ s in 𝓝[Icc 0 T] s₀, η s ∈ Metric.ball p₀ (r_b / 2) :=
        (hη_cont s₀ hs₀.1).eventually
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr_b_pos)))
      obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp hη_ev_b
      let L : ℝ := (K_lip : ℝ) + 1
      have hL_pos : 0 < L := by
        dsimp only [L]
        have hK_nn : (0 : ℝ) ≤ (K_lip : ℝ) := NNReal.coe_nonneg K_lip
        linarith only [hK_nn]
      let δ : ℝ := min (δ₀ / 2) (Real.log 2 / (2 * L))
      have hδ_pos : 0 < δ :=
        lt_min (half_pos hδ₀_pos) (div_pos (Real.log_pos one_lt_two) (mul_pos two_pos hL_pos))
      refine ⟨δ, hδ_pos, fun s₁ hs₁ hds₁ => ⟨hs₁, ?_⟩⟩
      rw [Metric.mem_closure_iff]
      intro ε₀ hε₀_pos
      let ε : ℝ := min (ε₀ / 3) (r_b / 6)
      have hε_pos : 0 < ε := lt_min (div_pos hε₀_pos (by norm_num)) (div_pos hr_b_pos (by norm_num))
      obtain ⟨q₀, hq₀_orig, hq₀_dist⟩ := Metric.mem_closure_iff.mp hs₀.2 ε hε_pos
      let σ_dir : ℝ := if s₀ ≤ s₁ then 1 else -1
      let Δ : ℝ := |s₁ - s₀|
      have hΔ_nn : 0 ≤ Δ := abs_nonneg _
      have hΔ_le_δ : Δ ≤ δ := hds₁
      have hs₁_eq : s₀ + σ_dir * Δ = s₁ := by
        dsimp only [σ_dir, Δ]
        split_ifs with hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
        · push Not at hle
          rw [abs_of_neg (sub_neg.mpr hle)]; ring
      have hseg_0T : ∀ t ∈ Icc 0 Δ, s₀ + σ_dir * t ∈ Icc 0 T := by
        intro t ht
        dsimp only [σ_dir, Δ] at ht ⊢
        split_ifs with hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at ht
          exact ⟨by linarith only [hs₀.1.1, ht.1], by linarith only [hs₁.2, ht.2]⟩
        · push Not at hle
          rw [abs_of_neg (sub_neg.mpr hle)] at ht
          exact ⟨by linarith only [hs₁.1, ht.2], by linarith only [hs₀.1.2, ht.1]⟩
      let α_t : ℝ → Vec3 := fun t => η (s₀ + σ_dir * t)
      let β_t : ℝ → Vec3 := fun t => ψ_orig (σ_dir * t) q₀
      have hα_ball : ∀ t ∈ Icc 0 Δ, dist (α_t t) p₀ < r_b / 2 := by
        intro t ht
        apply hδ₀_sub
        refine ⟨?_, hseg_0T t ht⟩
        rw [Metric.mem_ball, Real.dist_eq]
        have hσ_abs : |σ_dir| = 1 := by
          dsimp only [σ_dir]; split_ifs <;> norm_num
        have h1 : |(s₀ + σ_dir * t) - s₀| = t := by
          rw [add_sub_cancel_left, abs_mul, hσ_abs, one_mul, abs_of_nonneg ht.1]
        rw [h1]
        have hle1 : δ ≤ δ₀ / 2 := min_le_left _ _
        linarith only [hδ₀_pos, ht.2, hΔ_le_δ, hle1]
      have hα_hd : ∀ t ∈ Icc 0 Δ, HasDerivAt α_t (σ_dir • F_loc (α_t t)) t := by
        intro t ht
        have hlin : HasDerivAt (fun τ : ℝ => s₀ + σ_dir * τ) (0 + (0 * t + σ_dir * 1)) t :=
          (hasDerivAt_const t s₀).add ((hasDerivAt_const t σ_dir).mul (hasDerivAt_id t))
        have hc := HasDerivAt.scomp (h := fun τ : ℝ => s₀ + σ_dir * τ) t
          (hη_hd _ (hseg_0T t ht)) hlin
        have hfn : (η ∘ fun τ : ℝ => s₀ + σ_dir * τ) = α_t := rfl
        have hsc : (0 + (0 * t + σ_dir * 1)) = σ_dir := by ring
        rw [hfn, hsc] at hc
        exact hc
      have hβ_hd : ∀ t : ℝ, HasDerivAt β_t (σ_dir • F_orig (β_t t)) t := by
        intro t
        have hlin : HasDerivAt (fun τ : ℝ => σ_dir * τ) (0 * t + σ_dir * 1) t :=
          (hasDerivAt_const t σ_dir).mul (hasDerivAt_id t)
        have hc := HasDerivAt.scomp (h := fun τ : ℝ => σ_dir * τ) t
          (hψ_hd q₀ hq₀_orig (σ_dir * t)) hlin
        have hfn : ((fun τ => ψ_orig τ q₀) ∘ fun τ : ℝ => σ_dir * τ) = β_t := rfl
        have hsc : 0 * t + σ_dir * 1 = σ_dir := by ring
        rw [hfn, hsc] at hc
        exact hc
      -- Show `‖β_t Δ - α_t Δ‖ < 2 * ε` by ruling out `E_bad := {t ∈ Icc 0 Δ | 2 * ε ≤ ‖β_t t - α_t t‖}`
      have hdist_Δ : ‖β_t Δ - α_t Δ‖ < 2 * ε := by
        by_contra hge_Δ
        push Not at hge_Δ
        let E_bad : Set ℝ := Icc 0 Δ ∩ (fun t => ‖β_t t - α_t t‖) ⁻¹' Ici (2 * ε)
        have hdiff_cont : ContinuousOn (fun t => ‖β_t t - α_t t‖) (Icc 0 Δ) := by
          have hcβ : ContinuousOn β_t (Icc 0 Δ) := fun t _ => (hβ_hd t).continuousAt.continuousWithinAt
          have hcα : ContinuousOn α_t (Icc 0 Δ) := fun t ht => (hα_hd t ht).continuousAt.continuousWithinAt
          exact continuous_norm.comp_continuousOn (hcβ.sub hcα)
        have hE_closed : IsClosed E_bad :=
          hdiff_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        have hE_cpt : IsCompact E_bad :=
          isCompact_Icc.of_isClosed_subset hE_closed Set.inter_subset_left
        have hΔ_E : Δ ∈ E_bad := ⟨⟨hΔ_nn, le_rfl⟩, hge_Δ⟩
        let t_star : ℝ := sInf E_bad
        have ht_star_E : t_star ∈ E_bad := hE_cpt.sInf_mem ⟨Δ, hΔ_E⟩
        have h0_lt : ‖β_t 0 - α_t 0‖ < ε := by
          have hb0 : β_t 0 = q₀ := by dsimp only [β_t]; rw [mul_zero, hψ_zero q₀ hq₀_orig]
          have ha0 : α_t 0 = p₀ := by dsimp only [α_t]; rw [mul_zero, add_zero]
          rw [hb0, ha0, ← dist_eq_norm, dist_comm]
          exact hq₀_dist
        have ht_star_pos : 0 < t_star := by
          refine lt_of_le_of_ne ht_star_E.1.1 fun h0 => ?_
          have hge0 : 2 * ε ≤ ‖β_t 0 - α_t 0‖ := h0 ▸ ht_star_E.2
          linarith only [hε_pos, h0_lt, hge0]
        have hle_2ε : ∀ t ∈ Icc 0 t_star, ‖β_t t - α_t t‖ ≤ 2 * ε := by
          intro t ht
          rcases lt_or_eq_of_le ht.2 with hlt | rfl
          · by_contra hgt; push Not at hgt
            have ht_E : t ∈ E_bad := ⟨⟨ht.1, hlt.le.trans ht_star_E.1.2⟩, hgt.le⟩
            exact not_lt_of_ge (csInf_le hE_cpt.bddBelow ht_E) hlt
          · -- At `t = t_star`, approximate from `Ico 0 t_star` via `hdiff_cont`
            have hca : ContinuousWithinAt (fun τ => ‖β_t τ - α_t τ‖) (Icc 0 Δ) t_star :=
              hdiff_cont t_star ht_star_E.1
            by_contra hgt; push Not at hgt
            obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := Metric.mem_nhdsWithin_iff.mp
              (hca.eventually (isOpen_Ioi.mem_nhds hgt))
            let t_mid : ℝ := t_star - min (δ_c / 2) (t_star / 2)
            have htm_nn : 0 ≤ t_mid := by
              dsimp only [t_mid]
              have h1 : min (δ_c / 2) (t_star / 2) ≤ t_star / 2 := min_le_right _ _
              linarith only [ht_star_pos, h1]
            have htm_lt : t_mid < t_star :=
              sub_lt_self t_star (lt_min (half_pos hδ_c_pos) (half_pos ht_star_pos))
            have hdtm : dist t_mid t_star < δ_c := by
              rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htm_lt.le)]
              have h1 : t_star - t_mid = min (δ_c / 2) (t_star / 2) := by dsimp only [t_mid]; ring
              rw [h1]
              exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_c_pos)
            have hgt_m : 2 * ε < ‖β_t t_mid - α_t t_mid‖ :=
              hδ_c ⟨hdtm, ⟨htm_nn, htm_lt.le.trans ht_star_E.1.2⟩⟩
            have htm_E : t_mid ∈ E_bad :=
              ⟨⟨htm_nn, htm_lt.le.trans ht_star_E.1.2⟩, hgt_m.le⟩
            exact not_lt_of_ge (csInf_le hE_cpt.bddBelow htm_E) htm_lt
        have h_in_lip : ∀ t ∈ Icc 0 t_star,
            α_t t ∈ V_lip ∧ β_t t ∈ V_lip ∧ β_t t ∈ V ∩ W_orig := by
          intro t ht
          have ht_Δ : t ∈ Icc 0 Δ := ⟨ht.1, ht.2.trans ht_star_E.1.2⟩
          have hα_b : dist (α_t t) p₀ < r_b / 2 := hα_ball t ht_Δ
          have hα_rb : α_t t ∈ Metric.ball p₀ r_b :=
            lt_trans hα_b (half_lt_self hr_b_pos)
          have hβ_rb : β_t t ∈ Metric.ball p₀ r_b := by
            rw [Metric.mem_ball]
            have htri : dist (β_t t) p₀ ≤ dist (β_t t) (α_t t) + dist (α_t t) p₀ :=
              dist_triangle _ _ _
            rw [dist_eq_norm (β_t t) (α_t t)] at htri
            have h2e : 2 * ε ≤ r_b / 3 := by
              have h1 : ε ≤ r_b / 6 := min_le_right _ _
              linarith only [h1]
            exact lt_of_le_of_lt htri (by linarith only [hr_b_pos, hle_2ε t ht, h2e, hα_b])
          exact ⟨(hball_lip hα_rb).1, (hball_lip hβ_rb).1,
            (hball_lip hβ_rb).2, hψ_maps (σ_dir * t) q₀ hq₀_orig⟩
        let d_fn : ℝ → Vec3 := fun t => β_t t - α_t t
        let G_fn : ℝ → ℝ := fun t => Real.exp (-2 * L * t) * ‖d_fn t‖ ^ 2
        have hG_hd : ∀ t ∈ Icc 0 t_star,
            HasDerivAt G_fn
              (Real.exp (-2 * L * t) *
                (-2 * L * ‖d_fn t‖ ^ 2 +
                  2 * @inner ℝ Vec3 _ (d_fn t) (σ_dir • (F_loc (β_t t) - F_loc (α_t t))))) t := by
          intro t ht
          have ht_Δ : t ∈ Icc 0 Δ := ⟨ht.1, ht.2.trans ht_star_E.1.2⟩
          obtain ⟨_, _, hβ_VW⟩ := h_in_lip t ht
          have hβ_hd_loc : HasDerivAt β_t (σ_dir • F_loc (β_t t)) t := by
            rw [hF_ag (β_t t) hβ_VW]; exact hβ_hd t
          have hd_hd : HasDerivAt d_fn (σ_dir • (F_loc (β_t t) - F_loc (α_t t))) t := by
            have hsub := hβ_hd_loc.fun_sub (hα_hd t ht_Δ)
            rw [← smul_sub] at hsub
            exact hsub
          have hinner := hd_hd.inner (𝕜 := ℝ) hd_hd
          have hfn : (fun r => @inner ℝ Vec3 _ (d_fn r) (d_fn r)) = fun r => ‖d_fn r‖ ^ 2 := by
            funext r; exact real_inner_self_eq_norm_sq (d_fn r)
          have hval : @inner ℝ Vec3 _ (d_fn t) (σ_dir • (F_loc (β_t t) - F_loc (α_t t))) +
              @inner ℝ Vec3 _ (σ_dir • (F_loc (β_t t) - F_loc (α_t t))) (d_fn t) =
              2 * @inner ℝ Vec3 _ (d_fn t) (σ_dir • (F_loc (β_t t) - F_loc (α_t t))) := by
            rw [real_inner_comm (σ_dir • (F_loc (β_t t) - F_loc (α_t t))) (d_fn t)]; ring
          rw [hfn, hval] at hinner
          have hexp : HasDerivAt (fun r => Real.exp (-2 * L * r))
              (Real.exp (-2 * L * t) * (-2 * L)) t := by
            have hlin : HasDerivAt (fun r : ℝ => -2 * L * r) (-2 * L) t := by
              have h1 := (hasDerivAt_const t (-2 * L)).mul (hasDerivAt_id t)
              dsimp only [id] at h1
              have hsc : 0 * t + (-2 * L) * 1 = -2 * L := by ring
              have hfn2 : ((fun _ : ℝ => -2 * L) * id) = fun r : ℝ => -2 * L * r := rfl
              rw [hfn2, hsc] at h1
              exact h1
            exact hlin.exp
          convert hexp.mul hinner using 1; ring
        have hG_anti : AntitoneOn G_fn (Icc 0 t_star) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t_star)
            (fun t ht => (hG_hd t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hG_hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
          intro t ht
          rw [interior_Icc] at ht
          have ht_cc : t ∈ Icc 0 t_star := ⟨ht.1.le, ht.2.le⟩
          rw [(hG_hd t ht_cc).deriv]
          obtain ⟨hα_l, hβ_l, _⟩ := h_in_lip t ht_cc
          have hlip_t : ‖F_loc (β_t t) - F_loc (α_t t)‖ ≤ (K_lip : ℝ) * ‖d_fn t‖ := by
            simpa only [dist_eq_norm, d_fn] using hlip.dist_le_mul (β_t t) hβ_l (α_t t) hα_l
          have hσ_norm : ‖σ_dir‖ = 1 := by
            rw [Real.norm_eq_abs]; dsimp only [σ_dir]; split_ifs <;> norm_num
          have hcs : |@inner ℝ Vec3 _ (d_fn t) (σ_dir • (F_loc (β_t t) - F_loc (α_t t)))| ≤
              L * ‖d_fn t‖ ^ 2 := by
            calc |@inner ℝ Vec3 _ (d_fn t) (σ_dir • (F_loc (β_t t) - F_loc (α_t t)))|
                ≤ ‖d_fn t‖ * ‖σ_dir • (F_loc (β_t t) - F_loc (α_t t))‖ :=
                    abs_real_inner_le_norm _ _
              _ = ‖d_fn t‖ * ‖F_loc (β_t t) - F_loc (α_t t)‖ := by
                    rw [norm_smul, hσ_norm, one_mul]
              _ ≤ ‖d_fn t‖ * ((K_lip : ℝ) * ‖d_fn t‖) :=
                    mul_le_mul_of_nonneg_left hlip_t (norm_nonneg _)
              _ ≤ L * ‖d_fn t‖ ^ 2 := by
                    have hKL : (K_lip : ℝ) ≤ L := by dsimp only [L]; linarith only
                    have h1 := mul_le_mul_of_nonneg_right hKL (sq_nonneg ‖d_fn t‖)
                    have h2 : ‖d_fn t‖ * ((K_lip : ℝ) * ‖d_fn t‖) = (K_lip : ℝ) * ‖d_fn t‖ ^ 2 := by
                      ring
                    linarith only [h1, h2]
          have hneg : -2 * L * ‖d_fn t‖ ^ 2 +
              2 * @inner ℝ Vec3 _ (d_fn t) (σ_dir • (F_loc (β_t t) - F_loc (α_t t))) ≤ 0 := by
            linarith only [(abs_le.mp hcs).2]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg
        have hG_le : G_fn t_star ≤ G_fn 0 := hG_anti ⟨le_rfl, ht_star_pos.le⟩ ⟨ht_star_pos.le, le_rfl⟩ ht_star_pos.le
        have hG0 : G_fn 0 < ε ^ 2 := by
          dsimp only [G_fn, d_fn]
          rw [mul_zero, Real.exp_zero, one_mul]
          nlinarith only [norm_nonneg (β_t 0 - α_t 0), hε_pos, h0_lt]
        have hexp_le2 : Real.exp (2 * L * t_star) ≤ 2 := by
          have ht_le_δ : t_star ≤ δ := ht_star_E.1.2.trans hΔ_le_δ
          have hδ_le_log : δ ≤ Real.log 2 / (2 * L) := min_le_right _ _
          have hmul_le : 2 * L * t_star ≤ Real.log 2 := by
            have h2L : 0 < 2 * L := mul_pos two_pos hL_pos
            have h1 : t_star ≤ Real.log 2 / (2 * L) := ht_le_δ.trans hδ_le_log
            rwa [le_div_iff₀ h2L, mul_comm] at h1
          calc Real.exp (2 * L * t_star) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hmul_le
            _ = 2 := Real.exp_log two_pos
        have hnorm_sq_lt : ‖d_fn t_star‖ ^ 2 < 2 * ε ^ 2 := by
          have h1 : ‖d_fn t_star‖ ^ 2 = Real.exp (2 * L * t_star) * G_fn t_star := by
            dsimp only [G_fn]
            rw [← mul_assoc, ← Real.exp_add]
            have hadd : 2 * L * t_star + (-2 * L * t_star) = 0 := by ring
            rw [hadd, Real.exp_zero, one_mul]
          rw [h1]
          have hG_nn : 0 ≤ G_fn t_star := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
          have h2 : Real.exp (2 * L * t_star) * G_fn t_star ≤ 2 * G_fn 0 :=
            mul_le_mul hexp_le2 hG_le hG_nn two_pos.le
          linarith only [h2, hG0]
        have hnorm_sq_ge : 4 * ε ^ 2 ≤ ‖d_fn t_star‖ ^ 2 := by
          have hge : 2 * ε ≤ ‖d_fn t_star‖ := ht_star_E.2
          nlinarith only [hε_pos, hge]
        nlinarith only [hε_pos, hnorm_sq_lt, hnorm_sq_ge]
      refine ⟨β_t Δ, hψ_maps (σ_dir * Δ) q₀ hq₀_orig, ?_⟩
      have hα_Δ : α_t Δ = η s₁ := by dsimp only [α_t]; rw [hs₁_eq]
      rw [← hα_Δ, dist_comm, dist_eq_norm]
      have hε_le : ε ≤ ε₀ / 3 := min_le_left _ _
      linarith only [hε₀_pos, hdist_Δ, hε_le]
    -- Connectedness of `Icc 0 T` implies `C_cl = Icc 0 T`
    have hC_closed : IsClosed C_cl :=
      hη_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
    by_contra h_not_all
    push Not at h_not_all
    rcases h_not_all with ⟨s_bad, hs_bad_0T, hs_bad_not⟩
    let D_bad : Set ℝ := {s ∈ Icc 0 s_bad | s ∉ C_cl}
    -- Simpler: take `s_sup := sSup (C_cl ∩ Icc 0 s_bad)`!
    let C_sub : Set ℝ := Icc 0 s_bad ∩ C_cl
    have hCs_closed : IsClosed C_sub := isClosed_Icc.inter hC_closed
    have hCs_cpt : IsCompact C_sub := isCompact_Icc.of_isClosed_subset hCs_closed Set.inter_subset_left
    have h0_Cs : (0 : ℝ) ∈ C_sub := ⟨⟨le_rfl, hs_bad_0T.1⟩, h0_C⟩
    let s_max : ℝ := sSup C_sub
    have hs_max_Cs : s_max ∈ C_sub := hCs_cpt.sSup_mem ⟨0, h0_Cs⟩
    have hs_max_lt : s_max < s_bad :=
      lt_of_le_of_ne hs_max_Cs.1.2 fun heq => hs_bad_not (heq ▸ hs_max_Cs.2).2
    obtain ⟨δ_m, hδ_m_pos, hδ_m⟩ := hloc_cl s_max hs_max_Cs.2
    let s_next : ℝ := s_max + min (δ_m / 2) ((s_bad - s_max) / 2)
    have hs_next_gt : s_max < s_next :=
      lt_add_of_pos_right s_max (lt_min (half_pos hδ_m_pos) (half_pos (sub_pos.mpr hs_max_lt)))
    have hs_next_le : s_next ≤ s_bad := by
      dsimp only [s_next]
      have h1 : min (δ_m / 2) ((s_bad - s_max) / 2) ≤ (s_bad - s_max) / 2 := min_le_right _ _
      linarith only [hs_max_lt, h1]
    have hs_next_0T : s_next ∈ Icc 0 T :=
      ⟨hs_max_Cs.1.1.trans hs_next_gt.le, hs_next_le.trans hs_bad_0T.2⟩
    have hds_next : |s_next - s_max| ≤ δ_m := by
      have hsub : s_next - s_max = min (δ_m / 2) ((s_bad - s_max) / 2) := by
        dsimp only [s_next]; ring
      rw [hsub, abs_of_pos (lt_min (half_pos hδ_m_pos) (half_pos (sub_pos.mpr hs_max_lt)))]
      exact (min_le_left _ _).trans (half_le_self hδ_m_pos.le)
    have hs_next_C : s_next ∈ C_cl := hδ_m s_next hs_next_0T hds_next
    have hs_next_Cs : s_next ∈ C_sub := ⟨⟨hs_next_0T.1, hs_next_le⟩, hs_next_C⟩
    exact not_lt_of_ge (le_csSup hCs_cpt.bddAbove hs_next_Cs) hs_next_gt
  intro s hs
  refine ⟨h_in_cl s hs, ?_⟩
  rw [hW_orig.interior_eq]
  exact h_not_orig s hs


/-- **Universal Union-Convex Compact-Slice Periodic Killing Extension with `W[T, Z] > 0` Preservation**:
extends `(W_orig, Z_orig, Φ_orig)` (`W_orig ⊆ S.Q` open, connected, overlapping an invariant
connected horizon subcollar `W_s ⊆ C.W_col`) across any compact `(X₃, Y₃)`-cut frontier slice
`C_slice = {q ∈ frontier W_orig ∩ S.Q | P_XY (X₃ q) (Y₃ q)} ⊆ U_target` (`Disjoint W_s U_target`)
whose points admit local finite-union strictly `T`-null convex representations of `W_orig`,
preserving connectedness, `2π`-periodicity, agreement with `C.Z_col` on `W_s`, and strict
orbit-area positivity `0 < W[T, Z_ext](0, q)` everywhere on `(W_orig ∪ W_tube) ∩ {0 ≤ X₃}`. -/
theorem union_convex_slice_periodic_extension_with_orbit_area_pos
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    (C : S.CalibratedHawkingCollar4)
    (h_axis_H : ∃ x_ax ∈ S.horizonCylinder, C.Z_col x_ax = 0)
    {Y₃ : Vec3 → ℝ} (hY₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y₃ S.Ω₃)
    (hY_pd : ∀ x ∈ stationaryCylinder4 S.Ω₃, ∀ μ : Fin 4,
      pderiv4 μ (fun z => Y₃ (spatialProj4 z)) x = twistOneForm4 S.g stationaryVec4 x μ)
    {W_s W_orig U_target C_slice : Set Vec3}
    (hW_s_open : IsOpen W_s) (hW_s_conn : IsConnected W_s)
    (hW_s_sub : W_s ⊆ C.W_col) (hH_Ws : S.horizonSection3 ⊆ W_s)
    (hW_s_inv : ∀ θ : ℝ, MapsTo (C.ΦZ_col θ) (stationaryCylinder4 W_s) (stationaryCylinder4 W_s))
    (hW_orig_open : IsOpen W_orig) (hW_orig_conn : IsConnected W_orig)
    (hW_orig_sub_Q : W_orig ⊆ S.Q)
    (hq_base : (W_s ∩ W_orig).Nonempty)
    {Z_orig : VecField4} {Φ_orig : ℝ → Vec4 → Vec4}
    (horig_flow : IsStationaryEffectivePeriodicFlow4 Z_orig Φ_orig S.g (stationaryCylinder4 W_orig))
    (hag_orig : ∀ x ∈ stationaryCylinder4 (W_s ∩ W_orig), Z_orig x = C.Z_col x)
    (hOrb_orig : ∀ q ∈ W_orig,
      0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) →
      0 < orbitAreaInvariant4 stationaryVec4 Z_orig S.g (spacetimePoint4 0 q))
    (hU_target_open : IsOpen U_target) (hU_target_sub_Q : U_target ⊆ S.Q)
    (hDisj_Ws : Disjoint W_s U_target)
    {P_XY : ℝ → ℝ → Prop}
    (hC_eq : C_slice =
      {q ∈ frontier W_orig ∩ S.Q |
        P_XY (killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)) (Y₃ q)})
    (hC_cpt : IsCompact C_slice) (hC_target : C_slice ⊆ U_target)
    (h_union_convex : ∀ q₀ ∈ C_slice,
      ∃ (V_f : Set Vec3) (k_max : ℕ) (f : Fin (k_max + 1) → Vec4 → ℝ),
        IsOpen V_f ∧ q₀ ∈ V_f ∧ V_f ⊆ U_target ∧
        (∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (f k) (stationaryCylinder4 V_f)) ∧
        (∀ k, ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 (f k) x (stationaryVec4 x) = 0) ∧
        (∀ k, f k (spacetimePoint4 0 q₀) = 0) ∧
        (∀ k, IsStrictlyTNullConvexAt4 S.g stationaryVec4 (f k) (spacetimePoint4 0 q₀)) ∧
        (∀ q ∈ V_f, q ∈ W_orig ↔ ∃ k, f k (spacetimePoint4 0 q) < 0) ∧
        (∃ v : Vec3, ∀ k,
          dirDeriv4 (f k) (spacetimePoint4 0 q₀) (spacetimePoint4 0 v) < 0)) :
    ∃ (W_tube : Set Vec3) (Z_ext : VecField4) (Φ_ext : ℝ → Vec4 → Vec4),
      IsOpen W_tube ∧ C_slice ⊆ W_tube ∧ W_tube ⊆ U_target ∧
      IsConnected (W_orig ∪ W_tube) ∧
      IsStationaryEffectivePeriodicFlow4 Z_ext Φ_ext S.g
        (stationaryCylinder4 (W_orig ∪ W_tube)) ∧
      (∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_tube, Φ_ext θ x ∈ stationaryCylinder4 W_tube) ∧
      (∀ x ∈ stationaryCylinder4 W_orig,
        Z_ext x = Z_orig x ∧ ∀ θ : ℝ, Φ_ext θ x = Φ_orig θ x) ∧
      (∀ x ∈ stationaryCylinder4 (W_s ∩ (W_orig ∪ W_tube)), Z_ext x = C.Z_col x) ∧
      (∀ q ∈ W_orig ∪ W_tube,
        0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) →
        0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 q)) := by
  classical
  let X : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
  let X₃ : Vec3 → ℝ := fun q => X (spacetimePoint4 0 q)
  let Y : Vec4 → ℝ := fun z => Y₃ (spatialProj4 z)
  have hpt0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => spacetimePoint4 0 q) :=
    contDiff_spacetimePoint4_e4.comp (contDiff_const.prodMk contDiff_id)
  have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) X (stationaryCylinder4 S.Ω₃) := by
    have hfn : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
    rw [hfn]; exact S.horizon_data.vacuum.smooth 0 0
  have hY_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y (stationaryCylinder4 S.Ω₃) :=
    hY₃_cd.comp contDiff_spatialProj4_e4.contDiffOn fun _ hz => hz
  have hW_orig_sub_Ω : W_orig ⊆ S.Ω₃ := hW_orig_sub_Q.trans S.Q_sub_Ω₃
  have hU_target_sub_Ω : U_target ⊆ S.Ω₃ := hU_target_sub_Q.trans S.Q_sub_Ω₃
  have hW_s_sub_Ω : W_s ⊆ S.Ω₃ := hW_s_sub.trans C.W_col_sub
  have hC_cl : C_slice ⊆ closure W_orig := by
    rw [hC_eq]; exact fun _ hq => hq.1.1.1
  -- Step 1: Local Carleman extension `h_loc` around each `q₀ ∈ C_slice`
  have h_loc : ∀ q₀ ∈ C_slice, ∃ (W_q : Set Vec3) (Z_q : VecField4),
      IsOpen W_q ∧ q₀ ∈ W_q ∧ W_q ⊆ S.Ω₃ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Z_q (stationaryCylinder4 W_q) ∧
      IsKillingField4 Z_q S.g (stationaryCylinder4 W_q) ∧
      (∀ y ∈ W_q, ∀ t : ℝ, Z_q (spacetimePoint4 t y) = Z_q (spacetimePoint4 0 y)) ∧
      (∀ x ∈ stationaryCylinder4 (W_q ∩ W_orig), Z_q x = Z_orig x) := by
    intro q₀ hq₀
    obtain ⟨V_f, k_max, f, hVf_open, hq₀_Vf, hVf_sub, hf_cd, hf_stat, hf_zero,
      hf_conv, hunion, ⟨v, hv_cone⟩⟩ := h_union_convex q₀ hq₀
    obtain ⟨W_q, Z_q, hWq_open, hq₀_Wq, hWq_sub, hZq_sm, hZq_kill, hZq_time, _, hZq_ag⟩ :=
      local_killing_extension_of_union_strict_T_null_convex
        S.isOpen_Ω₃ hVf_open hW_orig_open (hVf_sub.trans hU_target_sub_Ω) hW_orig_sub_Ω
        S.horizon_data.vacuum S.horizon_data.killing_T hq₀_Vf
        (Finset.univ : Finset (Fin (k_max + 1))) ⟨0, Finset.mem_univ 0⟩
        (fun k _ => hf_cd k) (fun k _ => hf_stat k) (fun k _ => hf_zero k) (fun k _ => hf_conv k)
        (fun q hq => by
          rw [hunion q hq]
          exact ⟨fun ⟨k, hk⟩ => ⟨k, Finset.mem_univ k, hk⟩, fun ⟨k, _, hk⟩ => ⟨k, hk⟩⟩)
        ⟨v, fun k _ => hv_cone k⟩
        horig_flow.smooth_Z horig_flow.killing_Z horig_flow.commutes_stationary
    exact ⟨W_q, Z_q, hWq_open, hq₀_Wq, hWq_sub.trans (hVf_sub.trans hU_target_sub_Ω),
      hZq_sm, hZq_kill, hZq_time, hZq_ag⟩
  -- Step 2: Slice invariance `h_inv` via `frontier_invariant_of_complete_flow_pes` + circularity
  obtain ⟨x_ax, hx_ax_H, hZ_ax_col⟩ := h_axis_H
  have h_inv : ∀ (V : Set Vec3) (Z_loc : VecField4),
      IsOpen V → V ⊆ U_target → C_slice ⊆ V →
      ContDiffOn ℝ (⊤ : ℕ∞) Z_loc (stationaryCylinder4 V) →
      IsKillingField4 Z_loc S.g (stationaryCylinder4 V) →
      (∀ q ∈ V, ∀ t : ℝ, Z_loc (spacetimePoint4 t q) = Z_loc (spacetimePoint4 0 q)) →
      (∀ x ∈ stationaryCylinder4 (V ∩ W_orig), Z_loc x = Z_orig x) →
      ∀ (η : ℝ → Vec3) (T : ℝ), 0 ≤ T →
        η 0 ∈ C_slice →
        (∀ s ∈ Icc 0 T, η s ∈ V) →
        (∀ s ∈ Icc 0 T, ∀ i : Fin 3,
          HasDerivAt (fun u => η u i) (spatialProj4 (Z_loc (spacetimePoint4 0 (η s))) i) s) →
        ∀ s ∈ Icc 0 T, η s ∈ C_slice := by
    intro V Z_loc hV_open hV_sub _hC_V hZl_sm hZl_kill hZl_time hZl_ag η T hT hη0 hηV hη_hd
    have hη_vec_hd : ∀ s ∈ Icc 0 T,
        HasDerivAt η (spatialProj4 (Z_loc (spacetimePoint4 0 (η s)))) s := by
      intro s hs
      have hsum : HasDerivAt (fun u : ℝ => ∑ i : Fin 3, (η u i) • basisVec3 i)
          (∑ i : Fin 3, (spatialProj4 (Z_loc (spacetimePoint4 0 (η s))) i) • basisVec3 i) s :=
        HasDerivAt.fun_sum fun i _ => (hη_hd s hs i).smul_const (basisVec3 i)
      have hb : ∀ v : Vec3, (∑ i : Fin 3, (v i) • basisVec3 i) = v := by
        intro v; ext j
        have hbi : ∀ i : Fin 3, (basisVec3 i : Vec3) j = if i = j then 1 else 0 := by
          intro i; change (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j = _
          simp only [Pi.single_apply, eq_comm]
        change (∑ i : Fin 3, v i * (basisVec3 i : Vec3) j) = v j
        simp only [hbi, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simpa only [hb] using hsum
    have hη0_mem := hη0
    rw [hC_eq] at hη0_mem
    have hη_fr : ∀ s ∈ Icc 0 T, η s ∈ frontier W_orig :=
      frontier_invariant_of_complete_flow_pes hW_orig_open hV_open horig_flow hZl_sm hZl_ag
        hT hη0_mem.1.1 hηV hη_vec_hd
    -- Connected component `V_comp` of `V` containing `η 0` glues to `W_s ∪ W_orig` for circularity
    let V_comp : Set Vec3 := connectedComponentIn V (η 0)
    have hVc_open : IsOpen V_comp := isOpen_connectedComponentIn_vec3 hV_open (η 0)
    have hVc_sub_V : V_comp ⊆ V := connectedComponentIn_subset V (η 0)
    have hη0_Vc : η 0 ∈ V_comp := mem_connectedComponentIn (hηV 0 ⟨le_rfl, hT⟩)
    have hVc_conn : IsConnected V_comp := ⟨⟨η 0, hη0_Vc⟩, isPreconnected_connectedComponentIn⟩
    have hη_in_Vc : ∀ s ∈ Icc 0 T, η s ∈ V_comp := by
      have hη_cont : ContinuousOn η (Icc 0 T) :=
        fun s hs => (hη_vec_hd s hs).continuousAt.continuousWithinAt
      have himg_conn : IsPreconnected (η '' Icc 0 T) :=
        (convex_Icc 0 T).isPreconnected.image η hη_cont
      have hsub_cc := himg_conn.subset_connectedComponentIn
        ⟨0, ⟨le_rfl, hT⟩, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hηV s hs)
      exact fun s hs => hsub_cc ⟨s, hs, rfl⟩
    obtain ⟨q_hit, hq_hit_Vc, hq_hit_orig⟩ :=
      mem_closure_iff.mp hη0_mem.1.1.1 V_comp hVc_open hη0_Vc
    let W_so : Set Vec3 := W_s ∪ W_orig
    have hWso_conn : IsConnected W_so := by
      obtain ⟨q_b0, hqb_s0, hqb_o0⟩ := hq_base
      exact ⟨⟨q_b0, Or.inl hqb_s0⟩,
        hW_s_conn.isPreconnected.union' ⟨q_b0, hqb_s0, hqb_o0⟩ hW_orig_conn.isPreconnected⟩
    let W_ug : Set Vec3 := W_so ∪ V_comp
    have hWug_open : IsOpen W_ug := (hW_s_open.union hW_orig_open).union hVc_open
    have hWug_conn : IsConnected W_ug :=
      ⟨⟨q_hit, Or.inr hq_hit_Vc⟩,
       hWso_conn.isPreconnected.union' ⟨q_hit, Or.inr hq_hit_orig, hq_hit_Vc⟩
         hVc_conn.isPreconnected⟩
    have hWug_sub : W_ug ⊆ S.Ω₃ :=
      Set.union_subset (Set.union_subset hW_s_sub_Ω hW_orig_sub_Ω)
        (hVc_sub_V.trans (hV_sub.trans hU_target_sub_Ω))
    let Z_glue : VecField4 := fun x =>
      if spatialProj4 x ∈ W_s then C.Z_col x
      else if spatialProj4 x ∈ W_orig then Z_orig x
      else Z_loc x
    have hZg_on_Ws : ∀ x ∈ stationaryCylinder4 W_s, Z_glue x = C.Z_col x := by
      intro x hx
      have hx' : spatialProj4 x ∈ W_s := hx
      dsimp only [Z_glue]; simp only [hx', ↓reduceIte]
    have hZg_on_Wo : ∀ x ∈ stationaryCylinder4 W_orig, Z_glue x = Z_orig x := by
      intro x hx
      have hx' : spatialProj4 x ∈ W_orig := hx
      dsimp only [Z_glue]
      by_cases hxs : spatialProj4 x ∈ W_s
      · simp only [hxs, ↓reduceIte]; exact (hag_orig x ⟨hxs, hx⟩).symm
      · simp only [hxs, hx', ↓reduceIte]
    have hZg_on_Vc : ∀ x ∈ stationaryCylinder4 V_comp, Z_glue x = Z_loc x := by
      intro x hx
      have hnot_s : spatialProj4 x ∉ W_s :=
        fun hs => Set.disjoint_left.mp hDisj_Ws hs (hV_sub (hVc_sub_V hx))
      dsimp only [Z_glue]
      simp only [hnot_s, ↓reduceIte]
      by_cases hxo : spatialProj4 x ∈ W_orig
      · simp only [hxo, ↓reduceIte]; exact (hZl_ag x ⟨hVc_sub_V hx, hxo⟩).symm
      · simp only [hxo, ↓reduceIte]
    have hZl_comm_V : ∀ x ∈ stationaryCylinder4 V, lieBracket4 stationaryVec4 Z_loc x = 0 := by
      intro x hx
      have hq_V : spatialProj4 x ∈ V := hx
      have hp0_Zl : ∀ σ : Fin 4, pderiv4 0 (fun z => Z_loc z σ) x = 0 := by
        intro σ
        have hZd : DifferentiableAt ℝ (fun z => Z_loc z σ) x :=
          ((((EuclideanSpace.proj (𝕜 := ℝ) σ).contDiff.comp_contDiffOn hZl_sm).contDiffAt
            ((isOpen_stationaryCylinder4_e4 hV_open).mem_nhds hx)).of_le
            (by norm_num)).differentiableAt one_ne_zero
        have hcurve : HasDerivAt (fun t : ℝ => stationaryFlow4 t x) (basisVec4 0) 0 := by
          rw [vec4_hasDerivAt_iff_coords]
          intro μ
          exact S.horizon_data.flow_generator x (hU_target_sub_Ω (hV_sub hx)) μ
        have hat : HasFDerivAt (fun z => Z_loc z σ) (fderiv ℝ (fun z => Z_loc z σ) x)
            (stationaryFlow4 0 x) := by
          rw [S.horizon_data.flow_zero x (hU_target_sub_Ω (hV_sub hx))]; exact hZd.hasFDerivAt
        have hc := hat.comp_hasDerivAt (0 : ℝ) hcurve
        have hfn : ((fun z => Z_loc z σ) ∘ fun t : ℝ => stationaryFlow4 t x) =
            fun _ => Z_loc x σ := by
          funext t
          have hfl : stationaryFlow4 t x = spacetimePoint4 (x 0 + t) (spatialProj4 x) := by
            conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 x, stationaryFlow4_spacetimePoint4_e4]
          have hx_eq : x = spacetimePoint4 (x 0) (spatialProj4 x) :=
            (spacetimePoint4_spatialProj4_e4 x).symm
          change Z_loc (stationaryFlow4 t x) σ = Z_loc x σ
          rw [hfl, hZl_time _ hq_V _]
          conv_rhs => rw [hx_eq]
          exact congr_arg (fun v : Vec4 => v σ) (hZl_time (spatialProj4 x) hq_V (x 0)).symm
        rw [hfn] at hc
        exact hc.unique (hasDerivAt_const (0 : ℝ) (Z_loc x σ))
      ext σ
      change (∑ μ : Fin 4,
        ((basisVec4 0 : Vec4) μ * pderiv4 μ (fun z => Z_loc z σ) x -
          Z_loc x μ * pderiv4 μ (fun _ : Vec4 => (basisVec4 0 : Vec4) σ) x)) = 0
      have hcst : ∀ μ : Fin 4, pderiv4 μ (fun _ : Vec4 => (basisVec4 0 : Vec4) σ) x = 0 := by
        intro μ; unfold pderiv4; rw [(hasFDerivAt_const ((basisVec4 0 : Vec4) σ) x).fderiv, _root_.zero_apply]
      have hsum_eq : (∑ μ : Fin 4,
          ((basisVec4 0 : Vec4) μ * pderiv4 μ (fun z => Z_loc z σ) x -
            Z_loc x μ * pderiv4 μ (fun _ : Vec4 => (basisVec4 0 : Vec4) σ) x)) =
          ∑ μ : Fin 4, (basisVec4 0 : Vec4) μ * pderiv4 μ (fun z => Z_loc z σ) x :=
        Finset.sum_congr rfl fun μ _ => by rw [hcst μ, mul_zero, sub_zero]
      rw [hsum_eq, Fin.sum_univ_four]
      simp only [basisVec4_coord_ite, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        one_mul, zero_mul, add_zero]
      exact hp0_Zl σ
    -- Smoothness, Killing, and commutation of `Z_glue` on open `stationaryCylinder4 W_ug`
    have hZg_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_glue (stationaryCylinder4 W_ug) := by
      intro x hx
      rcases hx with (hxs | hxo) | hxv
      · have hev : Z_glue =ᶠ[𝓝 x] C.Z_col :=
          Filter.eventually_of_mem ((isOpen_stationaryCylinder4_e4 hW_s_open).mem_nhds hxs) hZg_on_Ws
        exact ((C.stationary_periodic_flow.smooth_Z.contDiffAt
          ((isOpen_stationaryCylinder4_e4 C.W_col_open).mem_nhds (hW_s_sub hxs))).congr_of_eventuallyEq
          hev).contDiffWithinAt
      · have hev : Z_glue =ᶠ[𝓝 x] Z_orig :=
          Filter.eventually_of_mem ((isOpen_stationaryCylinder4_e4 hW_orig_open).mem_nhds hxo) hZg_on_Wo
        exact ((horig_flow.smooth_Z.contDiffAt
          ((isOpen_stationaryCylinder4_e4 hW_orig_open).mem_nhds hxo)).congr_of_eventuallyEq
          hev).contDiffWithinAt
      · have hev : Z_glue =ᶠ[𝓝 x] Z_loc :=
          Filter.eventually_of_mem ((isOpen_stationaryCylinder4_e4 hVc_open).mem_nhds hxv) hZg_on_Vc
        exact ((hZl_sm.contDiffAt
          ((isOpen_stationaryCylinder4_e4 hV_open).mem_nhds (hVc_sub_V hxv))).congr_of_eventuallyEq
          hev).contDiffWithinAt
    have hZg_kill : IsKillingField4 Z_glue S.g (stationaryCylinder4 W_ug) := by
      intro x hx μ ν
      have hloc_kill : ∀ {O : Set Vec3} {K : VecField4},
          IsOpen O → x ∈ stationaryCylinder4 O →
          (∀ y ∈ stationaryCylinder4 O, Z_glue y = K y) →
          lieDerivMetric4 K S.g x μ ν = 0 →
          lieDerivMetric4 Z_glue S.g x μ ν = 0 := by
        intro O K hO hxO hag hK0
        have hev_v : ∀ σ : Fin 4, (fun y => Z_glue y σ) =ᶠ[𝓝 x] fun y => K y σ :=
          fun σ => Filter.eventually_of_mem ((isOpen_stationaryCylinder4_e4 hO).mem_nhds hxO)
            fun y hy => congr_arg (fun w : Vec4 => w σ) (hag y hy)
        have hpd_eq : ∀ α σ : Fin 4,
            pderiv4 α (fun y => Z_glue y σ) x = pderiv4 α (fun y => K y σ) x := by
          intro α σ; unfold pderiv4; rw [(hev_v σ).fderiv_eq]
        unfold lieDerivMetric4
        rw [hag x hxO]
        simp_rw [hpd_eq]
        exact hK0
      rcases hx with (hxs | hxo) | hxv
      · exact hloc_kill hW_s_open hxs hZg_on_Ws
          (C.stationary_periodic_flow.killing_Z x (hW_s_sub hxs) μ ν)
      · exact hloc_kill hW_orig_open hxo hZg_on_Wo (horig_flow.killing_Z x hxo μ ν)
      · exact hloc_kill hVc_open hxv hZg_on_Vc (hZl_kill x (hVc_sub_V hxv) μ ν)
    have hZg_comm : ∀ x ∈ stationaryCylinder4 W_ug, lieBracket4 stationaryVec4 Z_glue x = 0 := by
      intro x hx
      have hloc_comm : ∀ {O : Set Vec3} {K : VecField4},
          IsOpen O → x ∈ stationaryCylinder4 O →
          (∀ y ∈ stationaryCylinder4 O, Z_glue y = K y) →
          lieBracket4 stationaryVec4 K x = 0 →
          lieBracket4 stationaryVec4 Z_glue x = 0 := by
        intro O K hO hxO hag hK0
        have hev_v : ∀ τ : Fin 4, (fun y => Z_glue y τ) =ᶠ[𝓝 x] fun y => K y τ :=
          fun τ => Filter.eventually_of_mem ((isOpen_stationaryCylinder4_e4 hO).mem_nhds hxO)
            fun y hy => congr_arg (fun w : Vec4 => w τ) (hag y hy)
        have hpd_eq : ∀ α τ : Fin 4,
            pderiv4 α (fun y => Z_glue y τ) x = pderiv4 α (fun y => K y τ) x := by
          intro α τ; unfold pderiv4; rw [(hev_v τ).fderiv_eq]
        ext σ
        have h0 : (∑ μ : Fin 4,
            (stationaryVec4 x μ * pderiv4 μ (fun z => K z σ) x -
              K x μ * pderiv4 μ (fun z => stationaryVec4 z σ) x)) = 0 := by
          have hK0_σ : lieBracket4 stationaryVec4 K x σ = 0 := by rw [hK0]; rfl
          exact hK0_σ
        change (∑ μ : Fin 4,
          (stationaryVec4 x μ * pderiv4 μ (fun z => Z_glue z σ) x -
            Z_glue x μ * pderiv4 μ (fun z => stationaryVec4 z σ) x)) = 0
        rw [hag x hxO]
        simp_rw [hpd_eq _ σ]
        exact h0
      rcases hx with (hxs | hxo) | hxv
      · exact hloc_comm hW_s_open hxs hZg_on_Ws
          (C.stationary_periodic_flow.commutes_stationary x (hW_s_sub hxs))
      · exact hloc_comm hW_orig_open hxo hZg_on_Wo (horig_flow.commutes_stationary x hxo)
      · exact hloc_comm hVc_open hxv hZg_on_Vc (hZl_comm_V x (hVc_sub_V hxv))
    have hx_ax_ug : x_ax ∈ stationaryCylinder4 W_ug := Or.inl (Or.inl (hH_Ws hx_ax_H))
    have hZg_ax : Z_glue x_ax = 0 := (hZg_on_Ws x_ax (hH_Ws hx_ax_H)).trans hZ_ax_col
    have hZl_tw_Vc : ∀ x ∈ stationaryCylinder4 V_comp,
        ∑ σ : Fin 4, Z_loc x σ * twistOneForm4 S.g stationaryVec4 x σ = 0 := by
      intro x hx
      have htw := (S.circularity_of_connected_axis_zero hWug_open hWug_conn hWug_sub
        hZg_sm hZg_kill hZg_comm hx_ax_ug hZg_ax).2 x (Or.inr hx)
      rwa [hZg_on_Vc x hx] at htw
    -- Constancy of `X₃ (η s)` and `Y₃ (η s)` along `[0, T]`
    let pt0_clm : Vec3 →L[ℝ] Vec4 :=
      ContinuousLinearMap.mk
        { toFun := spacetimePoint4 0
          map_add' := fun a b => by
            ext μ; cases μ using Fin.cases with
            | zero => change (0 : ℝ) = 0 + 0; ring
            | succ i => rfl
          map_smul' := fun c a => by
            ext μ; cases μ using Fin.cases with
            | zero => change (0 : ℝ) = c * 0; ring
            | succ i => rfl }
        hpt0_cd.continuous
    have hXY_hd : ∀ s ∈ Icc 0 T,
        HasDerivAt (fun u => X₃ (η u)) 0 s ∧ HasDerivAt (fun u => Y₃ (η u)) 0 s := by
      intro s hs
      let q := η s
      have hq_Vc : q ∈ V_comp := hη_in_Vc s hs
      have hq_V : q ∈ V := hVc_sub_V hq_Vc
      have hq_Ω : q ∈ S.Ω₃ := hU_target_sub_Ω (hV_sub hq_V)
      let x₀ : Vec4 := spacetimePoint4 0 q
      have hx₀_Vc : x₀ ∈ stationaryCylinder4 V_comp := by
        change spatialProj4 x₀ ∈ V_comp; dsimp only [x₀]; rwa [spatialProj4_spacetimePoint4_e4]
      have hx₀_V : x₀ ∈ stationaryCylinder4 V := hVc_sub_V hx₀_Vc
      have hx₀_Ω : x₀ ∈ stationaryCylinder4 S.Ω₃ := hq_Ω
      have hp0_Zl : ∀ σ : Fin 4, pderiv4 0 (fun z => Z_loc z σ) x₀ = 0 := by
        intro σ
        have h0 : (∑ μ : Fin 4,
            ((basisVec4 0 : Vec4) μ * pderiv4 μ (fun z => Z_loc z σ) x₀ -
              Z_loc x₀ μ * pderiv4 μ (fun _ : Vec4 => (basisVec4 0 : Vec4) σ) x₀)) = 0 := by
          have hcomm_σ : lieBracket4 stationaryVec4 Z_loc x₀ σ = 0 := by rw [hZl_comm_V x₀ hx₀_V]; rfl
          exact hcomm_σ
        have hcst : ∀ μ : Fin 4, pderiv4 μ (fun _ : Vec4 => (basisVec4 0 : Vec4) σ) x₀ = 0 := by
          intro μ; unfold pderiv4; rw [(hasFDerivAt_const ((basisVec4 0 : Vec4) σ) x₀).fderiv, _root_.zero_apply]
        have h0' : (∑ μ : Fin 4, (basisVec4 0 : Vec4) μ * pderiv4 μ (fun z => Z_loc z σ) x₀) = 0 := by
          rw [← h0]; refine Finset.sum_congr rfl fun μ _ => ?_; rw [hcst μ, mul_zero, sub_zero]
        rw [Fin.sum_univ_four] at h0'
        simp only [basisVec4_coord_ite, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          one_mul, zero_mul, add_zero] at h0'
        exact h0'
      have hZX0 : (∑ i : Fin 3, spatialProj4 (Z_loc x₀) i * pderiv4 i.succ X x₀) = 0 := by
        have hk00 := hZl_kill x₀ hx₀_V 0 0
        unfold lieDerivMetric4 at hk00
        have h1 : (∑ σ : Fin 4, S.g x₀ σ 0 * pderiv4 0 (fun y => Z_loc y σ) x₀) = 0 := by
          simp_rw [hp0_Zl, mul_zero]; exact Finset.sum_const_zero
        have h2 : (∑ σ : Fin 4, S.g x₀ 0 σ * pderiv4 0 (fun y => Z_loc y σ) x₀) = 0 := by
          simp_rw [hp0_Zl, mul_zero]; exact Finset.sum_const_zero
        rw [h1, h2, add_zero, add_zero] at hk00
        have hfn : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
        rw [← hfn, Fin.sum_univ_succ, S.pderiv4_zero_killingNorm_stationary hx₀_Ω,
            mul_zero, zero_add] at hk00
        exact hk00
      have hZY0 : (∑ i : Fin 3, spatialProj4 (Z_loc x₀) i * pderiv4 i.succ Y x₀) = 0 := by
        have htw := hZl_tw_Vc x₀ hx₀_Vc
        have hpY0 : pderiv4 0 Y x₀ = 0 := by
          rw [hY_pd x₀ hx₀_Ω 0]
          have hself := twistOneForm4_self_contraction_eq_zero_e4 (g := S.g) stationaryVec4
            (S.horizon_data.vacuum.lorentzian x₀ hx₀_Ω).isSymm
          have hself' : (∑ σ : Fin 4, (basisVec4 0 : Vec4) σ * twistOneForm4 S.g stationaryVec4 x₀ σ) = 0 :=
            hself
          simpa only [basisVec4_coord_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte] using hself'
        simp_rw [← hY_pd x₀ hx₀_Ω] at htw
        rw [Fin.sum_univ_succ, hpY0, mul_zero, zero_add] at htw
        exact htw
      have hv_decomp : pt0_clm (spatialProj4 (Z_loc x₀)) =
          ∑ i : Fin 3, (spatialProj4 (Z_loc x₀) i) • basisVec4 i.succ := by
        ext μ; cases μ using Fin.cases with
        | zero =>
          change (0 : ℝ) = ∑ i : Fin 3, spatialProj4 (Z_loc x₀) i * (basisVec4 i.succ) 0
          simp only [basisVec4_coord_ite, eq_comm, Fin.succ_ne_zero, ↓reduceIte, mul_zero,
            Finset.sum_const_zero]
        | succ j =>
          change spatialProj4 (Z_loc x₀) j =
            ∑ i : Fin 3, spatialProj4 (Z_loc x₀) i * (basisVec4 i.succ) j.succ
          simp only [basisVec4_coord_ite, Fin.succ_inj, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hX_d : DifferentiableAt ℝ X x₀ :=
        ((hX_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx₀_Ω)).of_le
          (by norm_num)).differentiableAt one_ne_zero
      have hY_d : DifferentiableAt ℝ Y x₀ :=
        ((hY_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx₀_Ω)).of_le
          (by norm_num)).differentiableAt one_ne_zero
      have hcX := hX_d.hasFDerivAt.comp_hasDerivAt s
        (pt0_clm.hasFDerivAt.comp_hasDerivAt s (hη_vec_hd s hs))
      have hcY := hY_d.hasFDerivAt.comp_hasDerivAt s
        (pt0_clm.hasFDerivAt.comp_hasDerivAt s (hη_vec_hd s hs))
      have hfX0 : fderiv ℝ X x₀ (pt0_clm (spatialProj4 (Z_loc x₀))) = 0 := by
        rw [hv_decomp, map_sum]; simp_rw [map_smul, smul_eq_mul]; exact hZX0
      have hfY0 : fderiv ℝ Y x₀ (pt0_clm (spatialProj4 (Z_loc x₀))) = 0 := by
        rw [hv_decomp, map_sum]; simp_rw [map_smul, smul_eq_mul]; exact hZY0
      rw [hfX0] at hcX
      rw [hfY0] at hcY
      have hY_fn : (Y ∘ pt0_clm ∘ η) = fun u => Y₃ (η u) := by
        funext u
        change Y₃ (spatialProj4 (spacetimePoint4 0 (η u))) = Y₃ (η u)
        rw [spatialProj4_spacetimePoint4_e4]
      rw [hY_fn] at hcY
      exact ⟨hcX, hcY⟩
    intro s hs
    have hmvtX := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun u => X₃ (η u))
      (s := Icc 0 T) (C := 0) (fun u hu => (hXY_hd u hu).1.differentiableAt)
      (fun u hu => by rw [(hXY_hd u hu).1.deriv, norm_zero])
      (convex_Icc 0 T) ⟨le_rfl, hT⟩ hs
    have hmvtY := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun u => Y₃ (η u))
      (s := Icc 0 T) (C := 0) (fun u hu => (hXY_hd u hu).2.differentiableAt)
      (fun u hu => by rw [(hXY_hd u hu).2.deriv, norm_zero])
      (convex_Icc 0 T) ⟨le_rfl, hT⟩ hs
    rw [zero_mul] at hmvtX hmvtY
    have hX_eq : X₃ (η s) = X₃ (η 0) :=
      sub_eq_zero.mp (norm_le_zero_iff.mp hmvtX)
    have hY_eq : Y₃ (η s) = Y₃ (η 0) :=
      sub_eq_zero.mp (norm_le_zero_iff.mp hmvtY)
    rw [hC_eq]
    refine ⟨⟨hη_fr s hs, hU_target_sub_Q (hV_sub (hηV s hs))⟩, ?_⟩
    change P_XY (X₃ (η s)) (Y₃ (η s))
    rw [hX_eq, hY_eq]
    exact hη0_mem.2
  -- Step 3: Compact-slice periodic Killing extension across `C_slice`
  obtain ⟨W_tube0, Z_ext, Φ_ext, hWt0_open, hC_Wt0, hWt0_target, hFlow_ext0,
      hWt0_inv, hOrig_ag, hExt0_conn_fn, _⟩ :=
    compact_slice_periodic_killing_extension_e4
      S.isOpen_Ω₃ hW_orig_open hW_orig_sub_Ω hU_target_open hU_target_sub_Ω
      hC_cpt hC_target hC_cl
      S.horizon_data.vacuum.smooth S.horizon_data.vacuum.lorentzian
      horig_flow h_loc h_inv
  have hExt0_conn : IsConnected (W_orig ∪ W_tube0) := hExt0_conn_fn hW_orig_conn
  let W_ext0 : Set Vec3 := W_orig ∪ W_tube0
  have hWext0_open : IsOpen W_ext0 := hW_orig_open.union hWt0_open
  have hWext0_sub_Q : W_ext0 ⊆ S.Q :=
    Set.union_subset hW_orig_sub_Q (hWt0_target.trans hU_target_sub_Q)
  -- Glue `(C.Z_col, C.ΦZ_col)` on `W_s` with `(Z_ext, Φ_ext)` on `W_ext0` to obtain circularity & `{X = 0}` positivity
  have hFlow_Ws : IsStationaryEffectivePeriodicFlow4 C.Z_col C.ΦZ_col S.g (stationaryCylinder4 W_s) :=
    stationaryPeriodicFlow_restrict hW_s_sub C.stationary_periodic_flow hW_s_inv
      fun θ hθ => by
        obtain ⟨x, hxH, hne⟩ := C.effective_periodic_flow.flow_effective_on_horizon θ hθ
        exact ⟨x, hH_Ws hxH, hne⟩
  have hag_Ws_ext0 : ∀ x ∈ stationaryCylinder4 (W_s ∩ W_ext0), C.Z_col x = Z_ext x := by
    intro x hx
    rcases hx.2 with hxo | hxt
    · exact ((hOrig_ag x hxo).1.trans (hag_orig x ⟨hx.1, hxo⟩)).symm
    · exact False.elim (Set.disjoint_left.mp hDisj_Ws hx.1 (hWt0_target hxt))
  obtain ⟨Z_tot0, Φ_tot0, hFlow_tot0, hag_tot_Ws, hag_tot_ext0⟩ :=
    periodic_killing_flow_union_e4 hW_s_open hWext0_open hFlow_Ws hFlow_ext0 hag_Ws_ext0
  let W_tot0 : Set Vec3 := W_s ∪ W_ext0
  have hWtot0_open : IsOpen W_tot0 := hW_s_open.union hWext0_open
  have hWtot0_conn : IsConnected W_tot0 := by
    obtain ⟨q_b0, hqb_s0, hqb_o0⟩ := hq_base
    exact ⟨⟨q_b0, Or.inl hqb_s0⟩,
      hW_s_conn.isPreconnected.union' ⟨q_b0, hqb_s0, Or.inl hqb_o0⟩ hExt0_conn.isPreconnected⟩
  have hWtot0_sub_Ω : W_tot0 ⊆ S.Ω₃ :=
    Set.union_subset hW_s_sub_Ω (hWext0_sub_Q.trans S.Q_sub_Ω₃)
  have hx_ax_tot0 : x_ax ∈ stationaryCylinder4 W_tot0 := Or.inl (hH_Ws hx_ax_H)
  have hZ_ax_tot0 : Z_tot0 x_ax = 0 :=
    (hag_tot_Ws x_ax (hH_Ws hx_ax_H)).1.trans hZ_ax_col
  have hCirc_tot0 : SatisfiesPapapetrouCircularity4 stationaryVec4 Z_tot0 S.g
      (stationaryCylinder4 W_tot0) :=
    (S.circularity_of_connected_axis_zero hWtot0_open hWtot0_conn hWtot0_sub_Ω
      hFlow_tot0.smooth_Z hFlow_tot0.killing_Z hFlow_tot0.commutes_stationary
      hx_ax_tot0 hZ_ax_tot0).1
  have hCirc_ext0 : SatisfiesPapapetrouCircularity4 stationaryVec4 Z_ext S.g
      (stationaryCylinder4 W_ext0) := by
    intro x hx
    have h1 := hCirc_tot0 x (Or.inr hx)
    have hev : Z_tot0 =ᶠ[𝓝 x] Z_ext :=
      Filter.eventually_of_mem ((isOpen_stationaryCylinder4_e4 hWext0_open).mem_nhds hx)
        fun y hy => (hag_tot_ext0 y hy).1
    have hlow_eq : ∀ α : Fin 4,
        covectorLower4 S.g Z_tot0 x α = covectorLower4 S.g Z_ext x α := by
      intro α; unfold covectorLower4; rw [(hag_tot_ext0 x hx).1]
    have hcov_eq : ∀ γ δ : Fin 4,
        covDerivCovec4 S.g Z_tot0 x γ δ = covDerivCovec4 S.g Z_ext x γ δ := by
      intro γ δ
      have hev_low : (fun y => covectorLower4 S.g Z_tot0 y δ) =ᶠ[𝓝 x]
          fun y => covectorLower4 S.g Z_ext y δ := by
        filter_upwards [hev] with y hy
        unfold covectorLower4; rw [hy]
      unfold covDerivCovec4
      have hpd : pderiv4 γ (fun y => covectorLower4 S.g Z_tot0 y δ) x =
          pderiv4 γ (fun y => covectorLower4 S.g Z_ext y δ) x := by
        unfold pderiv4; rw [hev_low.fderiv_eq]
      rw [hpd]
      simp_rw [hlow_eq]
    unfold papapetrouFourForm4 at h1 ⊢
    simp_rw [hlow_eq, hcov_eq] at h1
    exact h1
  have hEff_tot0 : IsEffectivePeriodicKillingFlow4 S.g stationaryVec4 stationaryFlow4
      Z_tot0 Φ_tot0 (stationaryCylinder4 W_tot0) S.horizonCylinder :=
    hFlow_tot0.toEffectivePeriodicKillingFlow4 hWtot0_open
      (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono fun _ hz => hWtot0_sub_Ω hz)
      (fun x hx => S.horizon_data.vacuum.lorentzian x (hWtot0_sub_Ω hx))
      (fun _ hx => Or.inl (hH_Ws hx))
      (fun θ x hxH => by
        rw [(hag_tot_Ws x (hH_Ws hxH)).2 θ]
        exact C.effective_periodic_flow.horizon_mapsTo θ hxH)
      (fun θ hθ => by
        obtain ⟨x, hxH, hne⟩ := C.effective_periodic_flow.flow_effective_on_horizon θ hθ
        exact ⟨x, hxH, by rw [(hag_tot_Ws x (hH_Ws hxH)).2 θ]; exact hne⟩)
  -- Step 4: Verify `C_slice ⊆ W_good := {q' ∈ W_tube0 | X₃ q' < 0 ∨ 0 < W[T, Z_ext](0, q')}`
  let W_good : Set Vec3 :=
    {q' ∈ W_tube0 |
      X₃ q' < 0 ∨ 0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 q')}
  have hX₃_cont : ContinuousOn X₃ S.Ω₃ :=
    hX_cd.continuousOn.comp hpt0_cd.continuous.continuousOn fun q hq => hq
  have hOrb_cont : ContinuousOn
      (fun q : Vec3 => orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 q))
      W_ext0 := by
    have horb4_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (orbitAreaInvariant4 stationaryVec4 Z_ext S.g) (stationaryCylinder4 W_ext0) := by
      unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
      have hg_cd : ∀ μ ν : Fin 4,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.g z μ ν) (stationaryCylinder4 W_ext0) :=
        fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono fun _ hz => S.Q_sub_Ω₃ (hWext0_sub_Q hz)
      have hZ_c : ∀ μ : Fin 4,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z_ext z μ) (stationaryCylinder4 W_ext0) :=
        fun μ => (EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hFlow_ext0.smooth_Z
      refine (ContDiffOn.pow ?_ 2).sub (ContDiffOn.mul ?_ ?_)
      · exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ((hg_cd μ ν).mul contDiffOn_const).mul (hZ_c ν)
      · exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ((hg_cd μ ν).mul contDiffOn_const).mul contDiffOn_const
      · exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ((hg_cd μ ν).mul (hZ_c μ)).mul (hZ_c ν)
    exact horb4_cd.continuousOn.comp hpt0_cd.continuous.continuousOn fun q hq => by
      change spatialProj4 (spacetimePoint4 0 q) ∈ W_ext0
      rwa [spatialProj4_spacetimePoint4_e4]
  have hWgood_open : IsOpen W_good := by
    have h1 : IsOpen {q' ∈ W_tube0 | X₃ q' < 0} :=
      (hX₃_cont.mono (hWt0_target.trans hU_target_sub_Ω)).isOpen_inter_preimage hWt0_open isOpen_Iio
    have h2 : IsOpen {q' ∈ W_tube0 |
        0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 q')} :=
      (hOrb_cont.mono Set.subset_union_right).isOpen_inter_preimage hWt0_open isOpen_Ioi
    have heq : W_good = {q' ∈ W_tube0 | X₃ q' < 0} ∪
        {q' ∈ W_tube0 | 0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 q')} := by
      ext q'
      exact ⟨fun ⟨h0, h_or⟩ => h_or.elim (fun l => Or.inl ⟨h0, l⟩) (fun r => Or.inr ⟨h0, r⟩),
        fun h => h.elim (fun ⟨h0, l⟩ => ⟨h0, Or.inl l⟩) (fun ⟨h0, r⟩ => ⟨h0, Or.inr r⟩)⟩
    rw [heq]; exact h1.union h2
  have hW_orig_inv_ext : ∀ θ : ℝ,
      MapsTo (Φ_ext θ) (stationaryCylinder4 W_orig) (stationaryCylinder4 W_orig) := by
    intro θ x hx
    rw [(hOrig_ag x hx).2 θ]
    exact horig_flow.flow_maps θ hx
  have hOrb_orig_ext : ∀ q ∈ W_orig,
      0 ≤ X₃ q → 0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 q) := by
    intro q hq hX_nn
    have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 W_orig := by
      change spatialProj4 (spacetimePoint4 0 q) ∈ W_orig
      rwa [spatialProj4_spacetimePoint4_e4]
    unfold orbitAreaInvariant4 killingNorm4
    rw [(hOrig_ag _ hx).1]
    exact hOrb_orig q hq hX_nn
  have hC_sub_good : C_slice ⊆ W_good := by
    intro q_star hq_star
    refine ⟨hC_Wt0 hq_star, ?_⟩
    rcases lt_trichotomy (X₃ q_star) 0 with hneg | hzero | hpos
    · exact Or.inl hneg
    · right
      let x_star := spacetimePoint4 0 q_star
      have hx_star_ext0 : x_star ∈ stationaryCylinder4 W_ext0 := by
        change spatialProj4 x_star ∈ W_ext0; dsimp only [x_star]
        rw [spatialProj4_spacetimePoint4_e4]; exact Or.inr (hC_Wt0 hq_star)
      have hx_star_Q : x_star ∈ S.exteriorDomain := hWext0_sub_Q hx_star_ext0
      obtain ⟨_, _, _, horb_tot⟩ :=
        S.ergosurface_orbit_area_pos_of_periodic_flow hWtot0_open hWtot0_conn hWtot0_sub_Ω
          hEff_tot0 hx_ax_tot0 hZ_ax_tot0 ⟨Or.inr hx_star_ext0, hx_star_Q⟩ hzero
      unfold orbitAreaInvariant4 killingNorm4 at horb_tot ⊢
      rwa [(hag_tot_ext0 x_star hx_star_ext0).1] at horb_tot
    · right
      have hq_star_mem := hq_star
      rw [hC_eq] at hq_star_mem
      obtain ⟨V_f, k_max, f, hVf_open, hq_star_Vf, hVf_sub, hf_cd, hf_stat, hf_zero,
        hf_conv, hunion, _⟩ := h_union_convex q_star hq_star
      -- Restrict `V_f` to `V_f' := V_f ∩ W_ext0` so `V_f' ⊆ W_ext0`
      let V_f' : Set Vec3 := V_f ∩ W_ext0
      have hVf'_open : IsOpen V_f' := hVf_open.inter hWext0_open
      have hq_star_Vf' : q_star ∈ V_f' := ⟨hq_star_Vf, Or.inr (hC_Wt0 hq_star)⟩
      exact frontier_orbit_area_pos_of_union_strict_T_null_convex S
        hW_orig_open hWext0_open hVf'_open Set.subset_union_left hWext0_sub_Q Set.inter_subset_right
        hFlow_ext0 hW_orig_inv_ext hCirc_ext0
        (fun q hq hXp => hOrb_orig_ext q hq hXp.le)
        hq_star_Vf' hq_star_mem.1.1 hpos
        (Finset.univ : Finset (Fin (k_max + 1))) ⟨0, Finset.mem_univ 0⟩
        (fun k _ => (hf_cd k).mono fun _ hz => hz.1)
        (fun k _ x hx => hf_stat k x hx.1)
        (fun k _ => hf_zero k)
        (fun k _ => hf_conv k)
        (fun q hq => by
          rw [hunion q hq.1]
          exact ⟨fun ⟨k, hk⟩ => ⟨k, Finset.mem_univ k, hk⟩, fun ⟨k, _, hk⟩ => ⟨k, hk⟩⟩)
  -- Step 5: Define `W_tube := ⋃ q ∈ C_slice, connectedComponentIn W_good q` and verify all properties
  let W_tube : Set Vec3 := ⋃ q ∈ C_slice, connectedComponentIn W_good q
  have hWt_open : IsOpen W_tube :=
    isOpen_biUnion fun q _ => isOpen_connectedComponentIn_vec3 hWgood_open q
  have hC_Wt : C_slice ⊆ W_tube :=
    fun q hq => Set.mem_biUnion hq (mem_connectedComponentIn (hC_sub_good hq))
  have hWt_sub_good : W_tube ⊆ W_good :=
    Set.iUnion₂_subset fun q _ => connectedComponentIn_subset W_good q
  have hWt_sub_Wt0 : W_tube ⊆ W_tube0 := hWt_sub_good.trans fun _ h => h.1
  have hWt_target : W_tube ⊆ U_target := hWt_sub_Wt0.trans hWt0_target
  have hWgood_inv : ∀ θ : ℝ,
      MapsTo (Φ_ext θ) (stationaryCylinder4 W_good) (stationaryCylinder4 W_good) := by
    intro θ x hx
    have hx_ext0 : x ∈ stationaryCylinder4 W_ext0 := Or.inr hx.1
    obtain ⟨_, _, hX_eq, hOrb_eq⟩ :=
      S.orbitArea_and_killingNorm_along_stationaryPeriodicFlow hWext0_open hWext0_sub_Q
        hFlow_ext0 hx_ext0 θ
    have hx_sp : x = spacetimePoint4 (x 0) (spatialProj4 x) :=
      (spacetimePoint4_spatialProj4_e4 x).symm
    have hX_x : X x = X₃ (spatialProj4 x) := by
      conv_lhs => rw [hx_sp]
      exact S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ (hWext0_sub_Q hx_ext0)) (x 0)
    have hOrb_x : orbitAreaInvariant4 stationaryVec4 Z_ext S.g x =
        orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 (spatialProj4 x)) := by
      have h0 := S.orbitArea_and_killingNorm_along_stationaryPeriodicFlow hWext0_open hWext0_sub_Q
        hFlow_ext0 hx_ext0 0
      rw [hFlow_ext0.flow_zero x hx_ext0] at h0
      exact h0.2.2.2.symm
    refine ⟨hWt0_inv θ x hx.1, ?_⟩
    rcases hx.2 with hlt | hpos
    · left; dsimp only [X₃, X]; rw [hX_eq]; change X x < 0; rw [hX_x]; exact hlt
    · right; rw [hOrb_eq, hOrb_x]; exact hpos
  have hWt_inv : ∀ θ : ℝ,
      ∀ x ∈ stationaryCylinder4 W_tube, Φ_ext θ x ∈ stationaryCylinder4 W_tube := by
    intro θ x hx
    obtain ⟨q₀, hq₀_C, hq_cc⟩ := Set.mem_iUnion₂.mp hx
    have hx_good : x ∈ stationaryCylinder4 W_good := hWt_sub_good hx
    have hx_ext0 : x ∈ stationaryCylinder4 W_ext0 := Or.inr hx_good.1
    let γ_θ : ℝ → Vec3 := fun τ => spatialProj4 (Φ_ext τ x)
    have hγ_cont : Continuous γ_θ :=
      continuous_spatialProj4_e4.comp
        (hFlow_ext0.smooth_flow.continuousOn.comp_continuous
          (continuous_id.prodMk continuous_const) fun τ => ⟨trivial, hx_ext0⟩)
    have himg_conn : IsPreconnected (γ_θ '' Set.uIcc 0 θ) :=
      isPreconnected_uIcc.image γ_θ hγ_cont.continuousOn
    have h0_img : spatialProj4 x ∈ γ_θ '' Set.uIcc 0 θ :=
      ⟨0, Set.left_mem_uIcc, by dsimp only [γ_θ]; rw [hFlow_ext0.flow_zero x hx_ext0]⟩
    have hsub : γ_θ '' Set.uIcc 0 θ ⊆ connectedComponentIn W_good (spatialProj4 x) :=
      himg_conn.subset_connectedComponentIn h0_img
        (by rintro _ ⟨τ, _, rfl⟩; exact hWgood_inv τ hx_good)
    rw [← connectedComponentIn_eq hq_cc] at hsub
    exact Set.mem_biUnion hq₀_C (hsub ⟨θ, Set.right_mem_uIcc, rfl⟩)
  have hSub_ext : W_orig ∪ W_tube ⊆ W_ext0 :=
    Set.union_subset_union_right W_orig hWt_sub_Wt0
  have hMaps_union : ∀ θ : ℝ,
      MapsTo (Φ_ext θ) (stationaryCylinder4 (W_orig ∪ W_tube))
        (stationaryCylinder4 (W_orig ∪ W_tube)) := by
    intro θ x hx
    rcases hx with hxo | hxt
    · exact Or.inl (hW_orig_inv_ext θ hxo)
    · exact Or.inr (hWt_inv θ x hxt)
  have hUnion_conn : IsConnected (W_orig ∪ W_tube) := by
    refine ⟨hW_orig_conn.nonempty.mono Set.subset_union_left, ?_⟩
    have hfam : ∀ q ∈ C_slice, IsPreconnected (W_orig ∪ connectedComponentIn W_good q) := by
      intro q hq
      have hcc_open : IsOpen (connectedComponentIn W_good q) :=
        isOpen_connectedComponentIn_vec3 hWgood_open q
      have hq_cc : q ∈ connectedComponentIn W_good q :=
        mem_connectedComponentIn (hC_sub_good hq)
      obtain ⟨q_m, hqm_cc, hqm_orig⟩ :=
        mem_closure_iff.mp (hC_cl hq) _ hcc_open hq_cc
      exact hW_orig_conn.isPreconnected.union' ⟨q_m, hqm_orig, hqm_cc⟩
        isPreconnected_connectedComponentIn
    obtain ⟨q_b, _, hqb_orig⟩ := hq_base
    have hEq_sUnion : W_orig ∪ W_tube =
        ⋃₀ (insert W_orig ((fun q => W_orig ∪ connectedComponentIn W_good q) '' C_slice)) := by
      ext y; constructor
      · rintro (hyo | hyt)
        · exact Set.mem_sUnion.mpr ⟨W_orig, Set.mem_insert _ _, hyo⟩
        · obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp hyt
          exact Set.mem_sUnion.mpr ⟨W_orig ∪ connectedComponentIn W_good q,
            Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩, Or.inr hyq⟩
      · intro hy
        rcases Set.mem_sUnion.mp hy with ⟨U_m, hUm, hyU⟩
        rcases Set.mem_insert_iff.mp hUm with rfl | ⟨q, hq, rfl⟩
        · exact Or.inl hyU
        · exact hyU.elim Or.inl fun hcc => Or.inr (Set.mem_biUnion hq hcc)
    rw [hEq_sUnion]
    refine isPreconnected_sUnion q_b _ ?_ ?_
    · intro U_m hUm
      rcases Set.mem_insert_iff.mp hUm with rfl | ⟨q, _, rfl⟩
      · exact hqb_orig
      · exact Or.inl hqb_orig
    · intro U_m hUm
      rcases Set.mem_insert_iff.mp hUm with rfl | ⟨q, hq, rfl⟩
      · exact hW_orig_conn.isPreconnected
      · exact hfam q hq
  have hFlow_union : IsStationaryEffectivePeriodicFlow4 Z_ext Φ_ext S.g
      (stationaryCylinder4 (W_orig ∪ W_tube)) :=
    stationaryPeriodicFlow_restrict hSub_ext hFlow_ext0 hMaps_union
      (fun θ hθ => effective_on_nonempty_open_subset_of_connected
        hWext0_open hExt0_conn (hW_orig_open.union hWt_open)
        (hW_orig_conn.nonempty.mono Set.subset_union_left) hSub_ext
        (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono fun _ hz => S.Q_sub_Ω₃ (hWext0_sub_Q hz))
        (fun z hz => S.horizon_data.vacuum.lorentzian z (S.Q_sub_Ω₃ (hWext0_sub_Q hz)))
        hFlow_ext0 hθ)
  refine ⟨W_tube, Z_ext, Φ_ext, hWt_open, hC_Wt, hWt_target, hUnion_conn, hFlow_union,
    hWt_inv, hOrig_ag, fun x hx => ?_, fun q hq hX_nn => ?_⟩
  · rcases hx.2 with hxo | hxt
    · exact (hOrig_ag x hxo).1.trans (hag_orig x ⟨hx.1, hxo⟩)
    · exact False.elim (Set.disjoint_left.mp hDisj_Ws hx.1 (hWt_target hxt))
  · rcases hq with hqo | hqt
    · exact hOrb_orig_ext q hqo hX_nn
    · rcases (hWt_sub_good hqt).2 with hlt | hpos
      · linarith only [hX_nn, hlt]
      · exact hpos

end TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension

