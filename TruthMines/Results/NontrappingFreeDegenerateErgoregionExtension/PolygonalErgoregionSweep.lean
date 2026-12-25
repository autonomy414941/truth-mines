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

end TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension
