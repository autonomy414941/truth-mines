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

end TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension
