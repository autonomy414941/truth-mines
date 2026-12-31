module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.Interfaces
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.DegenerateHorizonBridge.EvenSmooth
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.DegenerateHorizonBridge.OrientedCollar
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.DegenerateHorizonBridge.HarmonicBridge
public import TruthMines.Results.VacuumBlackLensNonexistence.CollarInversion
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Seam C4: Degenerate Horizon (`κ = 0`) Collar-to-PolarBounds Bridge

Constructs `DegenerateHorizonData S c1 c2 c3` unconditionally from `(S, c1, c2, c3, hκ)` by:
1. Reorienting `c1.degCollar hκ` to the canonical `+x`/`-x` pole convention and `c2.basis`
   via `buildOrientedCollar`.
2. Building `CollarHarmonicData` and smooth pole-even collar extensions via
   `buildSmoothCollarBridge_exists`.
3. Lifting all right-pole (`u = s²`) and left-pole (`w = (L - s)²`) fields to `C¹`/`C²`
   charts via `evenSquareLift`, `divByFirstSub`, `divBySecond`, and unimodular Bézout pole
   bases to form `CollarPoleRegularity`.
4. Invoking `CollarPoleRegularity.end_to_end_B2_polarBounds_and_puncture` (feeding
   `c3.away_currentBound`) to discharge `puncture` and `polar`, and using
   `CollarPoleRegularity.exists_resolvedCollar` together with `lapseSq_of_stationaryGram`
   to discharge `horizonLapse`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction

open Filter Matrix Set Topology
open scoped ContDiff Matrix Matrix.Norms.Frobenius
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction.DegenerateHorizonBridge

noncomputable section

namespace DegenerateHorizonBridge

/-! ## Section 1: Unimodular Pole Bases and Stationary Gram Subblock -/

/-- Complete a primitive lattice vector `v = (v₁, v₂)` (`Int.gcd v₁ v₂ = 1`) to a unimodular
`2 × 2` real matrix pair `(P, Pinv)` with `P * Pinv = 1`, `Pinv * P = 1`, and first column of
`Pinv` equal to `(v₁, v₂)`. -/
lemma exists_unimodular_pole_basis {v : ℤ × ℤ} (hv : PrimitiveLatticeVec v) :
    ∃ P Pinv : Matrix (Fin 2) (Fin 2) ℝ,
      P * Pinv = 1 ∧ Pinv * P = 1 ∧
      Pinv 0 0 = (v.1 : ℝ) ∧ Pinv 1 0 = (v.2 : ℝ) := by
  let a : ℤ := Int.gcdA v.1 v.2
  let b : ℤ := Int.gcdB v.1 v.2
  have hbez_int : v.1 * a + v.2 * b = 1 := by
    have h := Int.gcd_eq_gcd_ab v.1 v.2
    have h1 : (Int.gcd v.1 v.2 : ℤ) = 1 := by exact_mod_cast hv
    linarith
  have hbez : (v.1 : ℝ) * (a : ℝ) + (v.2 : ℝ) * (b : ℝ) = 1 := by
    exact_mod_cast hbez_int
  refine ⟨!![(a : ℝ), (b : ℝ); (-(v.2 : ℝ)), (v.1 : ℝ)],
    !![(v.1 : ℝ), (-(b : ℝ)); (v.2 : ℝ), (a : ℝ)], ?_, ?_, rfl, rfl⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hbez | ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hbez | ring

/-- Row `0` of `Pinvᵀ * M * Pinv` vanishes when `M` is symmetric and annihilates the first
column `(v₁, v₂)` of `Pinv`. -/
lemma conj_pole_zero_row {M Pinv : Matrix (Fin 2) (Fin 2) ℝ} {v : ℤ × ℤ}
    (hM_symm : M 1 0 = M 0 1)
    (hker : M *ᵥ ![(v.1 : ℝ), (v.2 : ℝ)] = 0)
    (h00 : Pinv 0 0 = (v.1 : ℝ)) (h10 : Pinv 1 0 = (v.2 : ℝ)) (j : Fin 2) :
    (Pinvᵀ * M * Pinv) 0 j = 0 := by
  have hk0 := congrFun hker 0
  have hk1 := congrFun hker 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.zero_apply] at hk0 hk1
  rw [hM_symm] at hk1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, h00, h10, hM_symm]
  linear_combination Pinv 0 j * hk0 + Pinv 1 j * hk1

/-- Reconstruct a symmetric `2 × 2` matrix `M` from the upper-triangular entries of
`Pinvᵀ * M * Pinv` when `Pinv * P = 1`. -/
lemma recon_symm_of_conj {M P Pinv : Matrix (Fin 2) (Fin 2) ℝ}
    (hPinvP : Pinv * P = 1) (hM_symm : M 1 0 = M 0 1) :
    M = Pᵀ * !![(Pinvᵀ * M * Pinv) 0 0, (Pinvᵀ * M * Pinv) 0 1;
                (Pinvᵀ * M * Pinv) 0 1, (Pinvᵀ * M * Pinv) 1 1] * P := by
  have hsymm : (Pinvᵀ * M * Pinv) 1 0 = (Pinvᵀ * M * Pinv) 0 1 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hM_symm]
    ring
  have hmat : !![(Pinvᵀ * M * Pinv) 0 0, (Pinvᵀ * M * Pinv) 0 1;
                 (Pinvᵀ * M * Pinv) 0 1, (Pinvᵀ * M * Pinv) 1 1] = Pinvᵀ * M * Pinv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hsymm]
  rw [hmat]
  have hPt : Pᵀ * Pinvᵀ = 1 := by rw [← Matrix.transpose_mul, hPinvP, Matrix.transpose_one]
  calc M = 1 * M * 1 := by simp
    _ = (Pᵀ * Pinvᵀ) * M * (Pinv * P) := by rw [hPt, hPinvP]
    _ = Pᵀ * (Pinvᵀ * M * Pinv) * P := by simp only [Matrix.mul_assoc]

/-- The lower-right `2 × 2` block of `stationaryGram Ω L q f` is `f`. -/
lemma stationaryGram_subblock (Ω q : Fin 2 → ℝ) (L : ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) :
    stationaryGram Ω L q f i.succ j.succ = f i j := by
  fin_cases i <;> fin_cases j <;>
    simp [stationaryGram, ghat, Nmat, blockDiag3, corotBasisInv, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-! ## Section 2: Right-Pole and Left-Pole Regularity Charts -/

/-- Packaged right-pole (`u = s²`) `C¹`/`C²` chart fields for `CollarPoleRegularity`. -/
structure RightPolePack {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) (br : SmoothCollarBridgeData oc) (sR : ℝ) where
  XR : ℝ → ℝ → ℝ
  XR_c2 : C2Rect br.hd.r₀ (sR ^ 2) XR
  YR : ℝ → ℝ → ℝ
  YR_c2 : C2Rect br.hd.r₀ (sR ^ 2) YR
  X1R : ℝ → ℝ → ℝ
  X1R_c1 : C1Rect br.hd.r₀ (sR ^ 2) X1R
  Y1R : ℝ → ℝ → ℝ
  Y1R_c1 : C1Rect br.hd.r₀ (sR ^ 2) Y1R
  DR : ℝ → ℝ → ℝ
  DR_c1 : C1Rect br.hd.r₀ (sR ^ 2) DR
  q2R : ℝ → ℝ → Fin 2 → ℝ
  q2R_c1 : ∀ i : Fin 2, C1Rect br.hd.r₀ (sR ^ 2) (fun r u => q2R r u i)
  PR : Matrix (Fin 2) (Fin 2) ℝ
  PRinv : Matrix (Fin 2) (Fin 2) ℝ
  PR_mul : PR * PRinv = 1
  AR : ℝ → ℝ → ℝ
  AR_c1 : C1Rect br.hd.r₀ (sR ^ 2) AR
  BR : ℝ → ℝ → ℝ
  BR_c1 : C1Rect br.hd.r₀ (sR ^ 2) BR
  CR : ℝ → ℝ → ℝ
  CR_c1 : C1Rect br.hd.r₀ (sR ^ 2) CR
  XR_eq : ∀ r ∈ Icc 0 br.hd.r₀, ∀ s ∈ Icc 0 sR,
    (oc.gn.toNormalizedCollar br.hd).X r s = XR r (s ^ 2)
  YR_eq : ∀ r ∈ Icc 0 br.hd.r₀, ∀ s ∈ Icc 0 sR,
    (oc.gn.toNormalizedCollar br.hd).Y r s = s * YR r (s ^ 2)
  X1R_eq : ∀ r ∈ Icc 0 br.hd.r₀, ∀ u ∈ Icc 0 (sR ^ 2), XR r u - XR 0 u = r * X1R r u
  Y1R_eq : ∀ r ∈ Icc 0 br.hd.r₀, ∀ u ∈ Icc 0 (sR ^ 2), YR r u - YR 0 u = r * Y1R r u
  DR_eq : ∀ r ∈ Icc 0 br.hd.r₀, ∀ s ∈ Icc 0 sR,
    oc.gn.Γ s ^ 2 * oc.gn.D (oc.gn.Γ s * r) s = DR r (s ^ 2)
  q2R_eq : ∀ r ∈ Icc 0 br.hd.r₀, ∀ s ∈ Icc 0 sR, ∀ i : Fin 2,
    oc.gn.Γ s * oc.gn.a (oc.gn.Γ s * r) s i - oc.gn.kConst i = r * q2R r (s ^ 2) i
  fR_eq : ∀ r ∈ Icc 0 br.hd.r₀, ∀ s ∈ Icc 0 sR,
    oc.gn.f (oc.gn.Γ s * r) s =
      PRᵀ * !![s ^ 2 * AR r (s ^ 2), s ^ 2 * BR r (s ^ 2);
               s ^ 2 * BR r (s ^ 2), CR r (s ^ 2)] * PR

/-- Packaged left-pole (`w = (L - s)²`) `C¹`/`C²` chart fields for `CollarPoleRegularity`. -/
structure LeftPolePack {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) (br : SmoothCollarBridgeData oc) (sL : ℝ) where
  XL : ℝ → ℝ → ℝ
  XL_c2 : C2Rect br.hd.r₀ ((oc.gn.L - sL) ^ 2) XL
  YL : ℝ → ℝ → ℝ
  YL_c2 : C2Rect br.hd.r₀ ((oc.gn.L - sL) ^ 2) YL
  X1L : ℝ → ℝ → ℝ
  X1L_c1 : C1Rect br.hd.r₀ ((oc.gn.L - sL) ^ 2) X1L
  Y1L : ℝ → ℝ → ℝ
  Y1L_c1 : C1Rect br.hd.r₀ ((oc.gn.L - sL) ^ 2) Y1L
  DL : ℝ → ℝ → ℝ
  DL_c1 : C1Rect br.hd.r₀ ((oc.gn.L - sL) ^ 2) DL
  q2L : ℝ → ℝ → Fin 2 → ℝ
  q2L_c1 : ∀ i : Fin 2, C1Rect br.hd.r₀ ((oc.gn.L - sL) ^ 2) (fun r w => q2L r w i)
  PL : Matrix (Fin 2) (Fin 2) ℝ
  PLinv : Matrix (Fin 2) (Fin 2) ℝ
  PL_mul : PL * PLinv = 1
  AL : ℝ → ℝ → ℝ
  AL_c1 : C1Rect br.hd.r₀ ((oc.gn.L - sL) ^ 2) AL
  BL : ℝ → ℝ → ℝ
  BL_c1 : C1Rect br.hd.r₀ ((oc.gn.L - sL) ^ 2) BL
  CL : ℝ → ℝ → ℝ
  CL_c1 : C1Rect br.hd.r₀ ((oc.gn.L - sL) ^ 2) CL
  XL_eq : ∀ r ∈ Icc 0 br.hd.r₀, ∀ s ∈ Icc sL oc.gn.L,
    (oc.gn.toNormalizedCollar br.hd).X r s = XL r ((oc.gn.L - s) ^ 2)
  YL_eq : ∀ r ∈ Icc 0 br.hd.r₀, ∀ s ∈ Icc sL oc.gn.L,
    (oc.gn.toNormalizedCollar br.hd).Y r s = (oc.gn.L - s) * YL r ((oc.gn.L - s) ^ 2)
  X1L_eq : ∀ r ∈ Icc 0 br.hd.r₀, ∀ w ∈ Icc 0 ((oc.gn.L - sL) ^ 2), XL r w - XL 0 w = r * X1L r w
  Y1L_eq : ∀ r ∈ Icc 0 br.hd.r₀, ∀ w ∈ Icc 0 ((oc.gn.L - sL) ^ 2), YL r w - YL 0 w = r * Y1L r w
  DL_eq : ∀ r ∈ Icc 0 br.hd.r₀, ∀ s ∈ Icc sL oc.gn.L,
    oc.gn.Γ s ^ 2 * oc.gn.D (oc.gn.Γ s * r) s = DL r ((oc.gn.L - s) ^ 2)
  q2L_eq : ∀ r ∈ Icc 0 br.hd.r₀, ∀ s ∈ Icc sL oc.gn.L, ∀ i : Fin 2,
    oc.gn.Γ s * oc.gn.a (oc.gn.Γ s * r) s i - oc.gn.kConst i = r * q2L r ((oc.gn.L - s) ^ 2) i
  fL_eq : ∀ r ∈ Icc 0 br.hd.r₀, ∀ s ∈ Icc sL oc.gn.L,
    oc.gn.f (oc.gn.Γ s * r) s =
      PLᵀ * !![(oc.gn.L - s) ^ 2 * AL r ((oc.gn.L - s) ^ 2),
               (oc.gn.L - s) ^ 2 * BL r ((oc.gn.L - s) ^ 2);
               (oc.gn.L - s) ^ 2 * BL r ((oc.gn.L - s) ^ 2),
               CL r ((oc.gn.L - s) ^ 2)] * PL

/-- Construct the right-pole (`u = s²`) `C¹`/`C²` chart pack on `[0, r₀] × [0, sR²]`. -/
lemma buildRightPolePack_exists {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) (br : SmoothCollarBridgeData oc)
    {sR : ℝ} (hsR_pos : 0 < sR) (hsR_lt : sR < oc.gn.L) :
    Nonempty (RightPolePack oc br sR) := by
  let r₀ := br.hd.r₀
  have hr₀ : 0 < r₀ := br.hd.r₀_pos
  have hsR_sq : 0 < sR ^ 2 := sq_pos_of_pos hsR_pos
  -- Shrink open box around `[0, r₀] × [0, sR]` so `detDivS2_0 > 0` throughout.
  set δs0 := min br.δ_s ((oc.gn.L - sR) / 2)
  have hδs0 : 0 < δs0 := lt_min br.δ_s_pos (half_pos (sub_pos.mpr hsR_lt))
  have hbox0_sub : Ioo (-br.δ_r) (r₀ + br.δ_r) ×ˢ Ioo (-δs0) (sR + δs0) ⊆
      Ioo (-br.δ_r) (r₀ + br.δ_r) ×ˢ Ioo (-br.δ_s) (oc.gn.L + br.δ_s) :=
    prod_mono Subset.rfl (Ioo_subset_Ioo (by linarith [min_le_left br.δ_s ((oc.gn.L - sR) / 2)])
      (by linarith [min_le_right br.δ_s ((oc.gn.L - sR) / 2), br.δ_s_pos]))
  obtain ⟨δr, hδr, δs, hδs, hdet_pos⟩ := exists_pos_box_around_rect hr₀ hsR_pos br.δ_r_pos hδs0
    (br.detDivS2_0_smooth.continuousOn.mono hbox0_sub)
    (fun r hr s hs => br.detDivS2_0_pos r hr s ⟨hs.1, hs.2.trans_lt hsR_lt⟩)
  let UR : Set (ℝ × ℝ) := Ioo (-δr) (r₀ + δr) ×ˢ Ioo (-δs) (sR + δs)
  have hUR_sub : UR ⊆ Ioo (-br.δ_r) (r₀ + br.δ_r) ×ˢ Ioo (-br.δ_s) (oc.gn.L + br.δ_s) :=
    (Set.prod_mono (Ioo_subset_Ioo (by linarith [hδr.2]) (by linarith [hδr.2]))
      (Ioo_subset_Ioo (by linarith [hδs.2]) (by linarith [hδs.2]))).trans hbox0_sub
  have hδs_le_br : δs ≤ br.δ_s := hδs.2.trans (min_le_left _ _)
  have hδs_le_ε : δs ≤ oc.ε_s := hδs_le_br.trans br.δ_s_le
  have hUR_maps : MapsTo (fun p : ℝ × ℝ => (oc.gn.Γ p.2 * p.1, p.2)) UR
      (Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) ×ˢ Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s)) :=
    fun p hp => br.U_rs_maps p (hUR_sub hp)
  have hΓ_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.Γ p.2) UR :=
    br.Γ_smooth.comp contDiffOn_snd (fun p hp => (hUR_sub hp).2)
  have hmap_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (oc.gn.Γ p.2 * p.1, p.2)) UR :=
    (hΓ_cd.mul contDiffOn_fst).prodMk contDiffOn_snd
  -- Smoothness on `UR` of `F, a, f, D`.
  have hF_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.F (oc.gn.Γ p.2 * p.1) p.2) UR :=
    oc.F_smooth.comp hmap_cd hUR_maps
  have ha_cd : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.a (oc.gn.Γ p.2 * p.1) p.2 i) UR :=
    fun i => (oc.a_smooth i).comp hmap_cd hUR_maps
  have hf_cd : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.f (oc.gn.Γ p.2 * p.1) p.2 i j) UR :=
    fun i j => (oc.f_smooth i j).comp hmap_cd hUR_maps
  have hD_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.D (oc.gn.Γ p.2 * p.1) p.2) UR := by
    unfold SmoothGaussianNullCollar.D
    exact (((ha_cd 0).mul (((hf_cd 0 0).mul (ha_cd 0)).add ((hf_cd 0 1).mul (ha_cd 1)))).add
      ((ha_cd 1).mul (((hf_cd 1 0).mul (ha_cd 0)).add ((hf_cd 1 1).mul (ha_cd 1))))).sub hF_cd
  -- Evenness helper at `s = 0`.
  have hpar : ∀ r ∈ Ioo (-δr) (r₀ + δr), ∀ s ∈ Ioo (-δs) δs,
      oc.gn.Γ (-s) = oc.gn.Γ s ∧
      oc.gn.F (oc.gn.Γ s * r) (-s) = oc.gn.F (oc.gn.Γ s * r) s ∧
      oc.gn.a (oc.gn.Γ s * r) (-s) = oc.gn.a (oc.gn.Γ s * r) s ∧
      oc.gn.f (oc.gn.Γ s * r) (-s) = oc.gn.f (oc.gn.Γ s * r) s := by
    intro r hr s hs
    have habs_br : |s| < br.δ_s := (abs_lt.mpr hs).trans_le hδs_le_br
    have habs_ε : |s| < oc.ε_s := (abs_lt.mpr hs).trans_le hδs_le_ε
    have hpt : (r, s) ∈ UR := ⟨hr, ⟨hs.1, by linarith [hs.2, hsR_pos]⟩⟩
    have hl := (hUR_maps hpt).1
    have hp := oc.gn_parity_zero (oc.gn.Γ s * r) hl s habs_ε
    exact ⟨br.Γ_even_zero s habs_br, hp.1, hp.2.2.1, hp.2.2.2.2.2⟩
  -- 1. `XR` and `X1R`.
  have hX_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => br.X_sm p.1 p.2) UR :=
    br.X_sm_smooth.mono hUR_sub
  have hX_ev : ∀ r ∈ Ioo (-δr) (r₀ + δr), ∀ s ∈ Ioo (-δs) δs, br.X_sm r (-s) = br.X_sm r s :=
    fun r hr s hs => br.X_sm_even_zero r ⟨by linarith [hr.1, hδr.2], by linarith [hr.2, hδr.2]⟩
      s ⟨by linarith [hs.1, hδs_le_br], by linarith [hs.2, hδs_le_br]⟩
  let XR_c2 := evenSquareLift hr₀ hsR_pos hδr.1 hδs.1 hX_cd hX_ev
  obtain ⟨X1R_c1, hX1R_eq⟩ := divByFirstSub hr₀ hsR_sq XR_c2
  -- 2. `YR` and `Y1R`.
  let YR_sm (r s : ℝ) : ℝ :=
    2 * oc.gn.Γ s * Real.sqrt (oc.gn.D (oc.gn.Γ s * r) s * br.detDivS2_0 r s)
  have hYR_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => YR_sm p.1 p.2) UR := by
    have hprod_cd : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ => oc.gn.D (oc.gn.Γ p.2 * p.1) p.2 * br.detDivS2_0 p.1 p.2) UR :=
      hD_cd.mul (br.detDivS2_0_smooth.mono hUR_sub)
    have hsqrt_cd : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ => Real.sqrt (oc.gn.D (oc.gn.Γ p.2 * p.1) p.2 * br.detDivS2_0 p.1 p.2)) UR :=
      fun p hp =>
        (Real.contDiffAt_sqrt (mul_pos (br.D_pos_box p.1 (hUR_sub hp).1 p.2 (hUR_sub hp).2)
          (hdet_pos p.1 hp.1 p.2 hp.2)).ne').comp_contDiffWithinAt p (hprod_cd p hp)
    exact (contDiffOn_const.mul hΓ_cd).mul hsqrt_cd
  have hYR_ev : ∀ r ∈ Ioo (-δr) (r₀ + δr), ∀ s ∈ Ioo (-δs) δs, YR_sm r (-s) = YR_sm r s := by
    intro r hr s hs
    obtain ⟨hΓ, hF, ha, hf⟩ := hpar r hr s hs
    have hdet := br.detDivS2_0_even r ⟨by linarith [hr.1, hδr.2], by linarith [hr.2, hδr.2]⟩
      s ⟨by linarith [hs.1, hδs_le_br], by linarith [hs.2, hδs_le_br]⟩
    have hD : oc.gn.D (oc.gn.Γ s * r) (-s) = oc.gn.D (oc.gn.Γ s * r) s := by
      simp only [SmoothGaussianNullCollar.D, hF, ha, hf]
    dsimp only [YR_sm]
    rw [hΓ, hD, hdet]
  let YR_c2 := evenSquareLift hr₀ hsR_pos hδr.1 hδs.1 hYR_cd hYR_ev
  obtain ⟨Y1R_c1, hY1R_eq⟩ := divByFirstSub hr₀ hsR_sq YR_c2
  -- 3. `DR`.
  let DR_sm (r s : ℝ) : ℝ := oc.gn.Γ s ^ 2 * oc.gn.D (oc.gn.Γ s * r) s
  have hDR_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => DR_sm p.1 p.2) UR := (hΓ_cd.pow 2).mul hD_cd
  have hDR_ev : ∀ r ∈ Ioo (-δr) (r₀ + δr), ∀ s ∈ Ioo (-δs) δs, DR_sm r (-s) = DR_sm r s := by
    intro r hr s hs
    obtain ⟨hΓ, hF, ha, hf⟩ := hpar r hr s hs
    simp only [DR_sm, SmoothGaussianNullCollar.D, hΓ, hF, ha, hf]
  let DR_c1 := (evenSquareLift hr₀ hsR_pos hδr.1 hδs.1 hDR_cd hDR_ev).toC1
  -- 4. `q2R`.
  let qaR_sm (i : Fin 2) (r s : ℝ) : ℝ := oc.gn.Γ s * oc.gn.a (oc.gn.Γ s * r) s i
  have hqaR_cd : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => qaR_sm i p.1 p.2) UR :=
    fun i => hΓ_cd.mul (ha_cd i)
  have hqaR_ev : ∀ i, ∀ r ∈ Ioo (-δr) (r₀ + δr), ∀ s ∈ Ioo (-δs) δs,
      qaR_sm i r (-s) = qaR_sm i r s := by
    intro i r hr s hs
    obtain ⟨hΓ, _, ha, _⟩ := hpar r hr s hs
    simp only [qaR_sm, hΓ, ha]
  let qaR_c2 : ∀ i : Fin 2, C2Rect r₀ (sR ^ 2) (fun r u => qaR_sm i r (Real.sqrt u)) :=
    fun i => evenSquareLift hr₀ hsR_pos hδr.1 hδs.1 (hqaR_cd i) (hqaR_ev i)
  let q2R_pair : ∀ i : Fin 2,
      { _c : C1Rect r₀ (sR ^ 2) (fun r u => ∫ t in (0 : ℝ)..1, (qaR_c2 i).Gr (t * r) u) //
        ∀ r ∈ Icc 0 r₀, ∀ u ∈ Icc 0 (sR ^ 2),
          qaR_sm i r (Real.sqrt u) - qaR_sm i 0 (Real.sqrt u) =
            r * ∫ t in (0 : ℝ)..1, (qaR_c2 i).Gr (t * r) u } :=
    fun i => divByFirstSub hr₀ hsR_sq (qaR_c2 i)
  -- 5. Unimodular basis `PR, PRinv` and `AR, BR, CR`.
  obtain ⟨PR, PRinv, hPR_mul, hPRinv_mul, hPR00, hPR10⟩ := exists_unimodular_pole_basis oc.v0_prim
  let FR_sm (a b : Fin 2) (r s : ℝ) : ℝ := (PRinvᵀ * oc.gn.f (oc.gn.Γ s * r) s * PRinv) a b
  have hFR_cd : ∀ a b, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => FR_sm a b p.1 p.2) UR := by
    intro a b
    have hEq : (fun p : ℝ × ℝ => FR_sm a b p.1 p.2) = fun p : ℝ × ℝ =>
        ∑ k : Fin 2, ∑ m : Fin 2, PRinv k a * oc.gn.f (oc.gn.Γ p.2 * p.1) p.2 k m * PRinv m b := by
      funext p
      simp only [FR_sm, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      ring
    rw [hEq]
    refine ContDiffOn.sum fun k _ => ContDiffOn.sum fun m _ => ?_
    exact (contDiffOn_const.mul (hf_cd k m)).mul contDiffOn_const
  have hFR_ev : ∀ a b, ∀ r ∈ Ioo (-δr) (r₀ + δr), ∀ s ∈ Ioo (-δs) δs,
      FR_sm a b r (-s) = FR_sm a b r s := by
    intro a b r hr s hs
    obtain ⟨hΓ, _, _, hf⟩ := hpar r hr s hs
    simp only [FR_sm, hΓ, hf]
  let FR00_c2 := evenSquareLift hr₀ hsR_pos hδr.1 hδs.1 (hFR_cd 0 0) (hFR_ev 0 0)
  let FR01_c2 := evenSquareLift hr₀ hsR_pos hδr.1 hδs.1 (hFR_cd 0 1) (hFR_ev 0 1)
  let CR_c1 := (evenSquareLift hr₀ hsR_pos hδr.1 hδs.1 (hFR_cd 1 1) (hFR_ev 1 1)).toC1
  have hFR_zero : ∀ j : Fin 2, ∀ r ∈ Icc 0 r₀, FR_sm 0 j r (Real.sqrt 0) = 0 := by
    intro j r hr
    rw [Real.sqrt_zero]
    have hl : oc.gn.Γ 0 * r ∈ Icc 0 oc.gn.l₀ :=
      ⟨mul_nonneg (oc.gn.Γ_pos 0).le hr.1, br.hd.Γr_le r hr 0 ⟨le_rfl, oc.gn.L_pos.le⟩⟩
    exact conj_pole_zero_row (oc.gn.f_symm _ 0) (oc.f_kernel_zero _ hl) hPR00 hPR10 j
  obtain ⟨AR_c1, hAR_eq⟩ := divBySecond hr₀ hsR_sq FR00_c2 (hFR_zero 0)
  obtain ⟨BR_c1, hBR_eq⟩ := divBySecond hr₀ hsR_sq FR01_c2 (hFR_zero 1)
  exact ⟨{
    XR := fun r u => br.X_sm r (Real.sqrt u)
    XR_c2 := XR_c2
    YR := fun r u => YR_sm r (Real.sqrt u)
    YR_c2 := YR_c2
    X1R := fun r u => ∫ t in (0 : ℝ)..1, XR_c2.Gr (t * r) u
    X1R_c1 := X1R_c1
    Y1R := fun r u => ∫ t in (0 : ℝ)..1, YR_c2.Gr (t * r) u
    Y1R_c1 := Y1R_c1
    DR := fun r u => DR_sm r (Real.sqrt u)
    DR_c1 := DR_c1
    q2R := fun r u i => ∫ t in (0 : ℝ)..1, (qaR_c2 i).Gr (t * r) u
    q2R_c1 := fun i => (q2R_pair i).1
    PR := PR
    PRinv := PRinv
    PR_mul := hPR_mul
    AR := fun r u => ∫ t in (0 : ℝ)..1, FR00_c2.Gu r (t * u)
    AR_c1 := AR_c1
    BR := fun r u => ∫ t in (0 : ℝ)..1, FR01_c2.Gu r (t * u)
    BR_c1 := BR_c1
    CR := fun r u => FR_sm 1 1 r (Real.sqrt u)
    CR_c1 := CR_c1
    XR_eq := fun r hr s hs => by
      rw [Real.sqrt_sq hs.1]
      exact br.X_sm_eq r hr s ⟨hs.1, hs.2.trans hsR_lt.le⟩
    YR_eq := fun r hr s hs => by
      rw [Real.sqrt_sq hs.1]
      dsimp only [SmoothGaussianNullCollar.toNormalizedCollar, YR_sm]
      have hdet := br.detDivS2_0_eq r hr s ⟨hs.1, hs.2.trans hsR_lt.le⟩
      have hD_nn : 0 ≤ oc.gn.D (oc.gn.Γ s * r) s :=
        (br.hd.D_pos r hr s ⟨hs.1, hs.2.trans hsR_lt.le⟩).le
      have hdet_nn : 0 ≤ br.detDivS2_0 r s :=
        (br.detDivS2_0_pos r hr s ⟨hs.1, hs.2.trans_lt hsR_lt⟩).le
      rw [hdet]
      have hmul : oc.gn.D (oc.gn.Γ s * r) s * (s ^ 2 * br.detDivS2_0 r s) =
          s ^ 2 * (oc.gn.D (oc.gn.Γ s * r) s * br.detDivS2_0 r s) := by ring
      rw [hmul, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.1]
      ring
    X1R_eq := hX1R_eq
    Y1R_eq := hY1R_eq
    DR_eq := fun r _ s hs => by rw [Real.sqrt_sq hs.1]
    q2R_eq := fun r hr s hs i => by
      have hs_sq : s ^ 2 ∈ Icc 0 (sR ^ 2) := ⟨sq_nonneg s, pow_le_pow_left₀ hs.1 hs.2 2⟩
      have h1 := (q2R_pair i).2 r hr (s ^ 2) hs_sq
      rw [Real.sqrt_sq hs.1] at h1
      dsimp only [qaR_sm] at h1
      rw [mul_zero] at h1
      have hconst := oc.gn.horizon_constancy_and_positivity.1 s ⟨hs.1, hs.2.trans hsR_lt.le⟩ i
      rw [hconst] at h1
      exact h1
    fR_eq := fun r hr s hs => by
      have hs_sq : s ^ 2 ∈ Icc 0 (sR ^ 2) := ⟨sq_nonneg s, pow_le_pow_left₀ hs.1 hs.2 2⟩
      have hA := hAR_eq r hr (s ^ 2) hs_sq
      have hB := hBR_eq r hr (s ^ 2) hs_sq
      rw [Real.sqrt_sq hs.1] at hA hB
      have hrec := recon_symm_of_conj hPRinv_mul (oc.gn.f_symm (oc.gn.Γ s * r) s)
      rw [Real.sqrt_sq hs.1]
      simpa only [FR_sm, ← hA, ← hB] using hrec }⟩

/-- Construct the left-pole (`w = (L - s)²`) `C¹`/`C²` chart pack on `[0, r₀] × [0, (L - sL)²]`. -/
lemma buildLeftPolePack_exists {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) (br : SmoothCollarBridgeData oc)
    {sL : ℝ} (hsL_pos : 0 < sL) (hsL_lt : sL < oc.gn.L) :
    Nonempty (LeftPolePack oc br sL) := by
  let r₀ := br.hd.r₀
  let tMax := oc.gn.L - sL
  have hr₀ : 0 < r₀ := br.hd.r₀_pos
  have htMax_pos : 0 < tMax := sub_pos.mpr hsL_lt
  have htMax_lt : tMax < oc.gn.L := by dsimp [tMax]; linarith
  have htMax_sq : 0 < tMax ^ 2 := sq_pos_of_pos htMax_pos
  -- Shrink open box around `[0, r₀] × [0, tMax]` so `detDivS2_L > 0` throughout.
  set δs0 := min br.δ_s (sL / 2)
  have hδs0 : 0 < δs0 := lt_min br.δ_s_pos (half_pos hsL_pos)
  have hbox0_sub : Ioo (-br.δ_r) (r₀ + br.δ_r) ×ˢ Ioo (-δs0) (tMax + δs0) ⊆
      Ioo (-br.δ_r) (r₀ + br.δ_r) ×ˢ Ioo (-br.δ_s) (oc.gn.L + br.δ_s) :=
    prod_mono Subset.rfl (Ioo_subset_Ioo (by linarith [min_le_left br.δ_s (sL / 2)])
      (by dsimp [tMax]; linarith [min_le_right br.δ_s (sL / 2), br.δ_s_pos]))
  obtain ⟨δr, hδr, δs, hδs, hdet_pos⟩ := exists_pos_box_around_rect hr₀ htMax_pos br.δ_r_pos hδs0
    (br.detDivS2_L_smooth.continuousOn.mono hbox0_sub)
    (fun r hr t ht => br.detDivS2_L_pos r hr t ⟨ht.1, ht.2.trans_lt htMax_lt⟩)
  let UL : Set (ℝ × ℝ) := Ioo (-δr) (r₀ + δr) ×ˢ Ioo (-δs) (tMax + δs)
  have hUL_sub : UL ⊆ Ioo (-br.δ_r) (r₀ + br.δ_r) ×ˢ Ioo (-br.δ_s) (oc.gn.L + br.δ_s) :=
    (Set.prod_mono (Ioo_subset_Ioo (by linarith [hδr.2]) (by linarith [hδr.2]))
      (Ioo_subset_Ioo (by linarith [hδs.2]) (by linarith [hδs.2]))).trans hbox0_sub
  have hδs_le_br : δs ≤ br.δ_s := hδs.2.trans (min_le_left _ _)
  have hδs_le_ε : δs ≤ oc.ε_s := hδs_le_br.trans br.δ_s_le
  have hrev_maps : MapsTo (fun p : ℝ × ℝ => (p.1, oc.gn.L - p.2)) UL
      (Ioo (-br.δ_r) (r₀ + br.δ_r) ×ˢ Ioo (-br.δ_s) (oc.gn.L + br.δ_s)) := by
    rintro ⟨r, t⟩ ⟨hr, ht⟩
    have ht_br := (hUL_sub ⟨hr, ht⟩).2
    refine ⟨⟨by linarith [hr.1, hδr.2], by linarith [hr.2, hδr.2]⟩,
      ⟨by dsimp [tMax] at ht; linarith [ht.2, hδs.2, min_le_right br.δ_s (sL / 2), br.δ_s_pos],
       by linarith [ht_br.1]⟩⟩
  have hrev_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1, oc.gn.L - p.2)) UL :=
    contDiffOn_fst.prodMk (contDiffOn_const.sub contDiffOn_snd)
  have hUL_maps : MapsTo (fun p : ℝ × ℝ => (oc.gn.Γ (oc.gn.L - p.2) * p.1, oc.gn.L - p.2)) UL
      (Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) ×ˢ Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s)) :=
    fun p hp => br.U_rs_maps (p.1, oc.gn.L - p.2) (hrev_maps hp)
  have hΓL_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.Γ (oc.gn.L - p.2)) UL :=
    br.Γ_smooth.comp (contDiffOn_const.sub contDiffOn_snd) (fun p hp => (hrev_maps hp).2)
  have hmap_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => (oc.gn.Γ (oc.gn.L - p.2) * p.1, oc.gn.L - p.2)) UL :=
    (hΓL_cd.mul contDiffOn_fst).prodMk (contDiffOn_const.sub contDiffOn_snd)
  -- Smoothness on `UL` of `F, a, f, D`.
  have hF_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => oc.gn.F (oc.gn.Γ (oc.gn.L - p.2) * p.1) (oc.gn.L - p.2)) UL :=
    oc.F_smooth.comp hmap_cd hUL_maps
  have ha_cd : ∀ i, ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => oc.gn.a (oc.gn.Γ (oc.gn.L - p.2) * p.1) (oc.gn.L - p.2) i) UL :=
    fun i => (oc.a_smooth i).comp hmap_cd hUL_maps
  have hf_cd : ∀ i j, ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => oc.gn.f (oc.gn.Γ (oc.gn.L - p.2) * p.1) (oc.gn.L - p.2) i j) UL :=
    fun i j => (oc.f_smooth i j).comp hmap_cd hUL_maps
  have hD_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => oc.gn.D (oc.gn.Γ (oc.gn.L - p.2) * p.1) (oc.gn.L - p.2)) UL := by
    unfold SmoothGaussianNullCollar.D
    exact (((ha_cd 0).mul (((hf_cd 0 0).mul (ha_cd 0)).add ((hf_cd 0 1).mul (ha_cd 1)))).add
      ((ha_cd 1).mul (((hf_cd 1 0).mul (ha_cd 0)).add ((hf_cd 1 1).mul (ha_cd 1))))).sub hF_cd
  -- Evenness helper at `s = L` (`t = 0`).
  have hpar : ∀ r ∈ Ioo (-δr) (r₀ + δr), ∀ t ∈ Ioo (-δs) δs,
      oc.gn.Γ (oc.gn.L - -t) = oc.gn.Γ (oc.gn.L - t) ∧
      oc.gn.F (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - -t) =
        oc.gn.F (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t) ∧
      oc.gn.a (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - -t) =
        oc.gn.a (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t) ∧
      oc.gn.f (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - -t) =
        oc.gn.f (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t) := by
    intro r hr t ht
    have habs_br : |t| < br.δ_s := (abs_lt.mpr ht).trans_le hδs_le_br
    have habs_ε : |t| < oc.ε_s := (abs_lt.mpr ht).trans_le hδs_le_ε
    have hpt : (r, t) ∈ UL := ⟨hr, ⟨ht.1, by linarith [ht.2, htMax_pos]⟩⟩
    have hl := (hUL_maps hpt).1
    have hp := oc.gn_parity_L (oc.gn.Γ (oc.gn.L - t) * r) hl t habs_ε
    simp only [sub_neg_eq_add]
    exact ⟨br.Γ_even_L t habs_br, hp.1, hp.2.2.1, hp.2.2.2.2.2⟩
  -- 1. `XL` and `X1L`.
  let XL_sm (r t : ℝ) : ℝ := br.X_sm r (oc.gn.L - t)
  have hX_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => XL_sm p.1 p.2) UL :=
    br.X_sm_smooth.comp hrev_cd hrev_maps
  have hX_ev : ∀ r ∈ Ioo (-δr) (r₀ + δr), ∀ t ∈ Ioo (-δs) δs, XL_sm r (-t) = XL_sm r t := by
    intro r hr t ht
    dsimp only [XL_sm]
    rw [sub_neg_eq_add]
    exact br.X_sm_even_L r ⟨by linarith [hr.1, hδr.2], by linarith [hr.2, hδr.2]⟩
      t ⟨by linarith [ht.1, hδs_le_br], by linarith [ht.2, hδs_le_br]⟩
  let XL_c2 := evenSquareLift hr₀ htMax_pos hδr.1 hδs.1 hX_cd hX_ev
  obtain ⟨X1L_c1, hX1L_eq⟩ := divByFirstSub hr₀ htMax_sq XL_c2
  -- 2. `YL` and `Y1L`.
  let YL_sm (r t : ℝ) : ℝ :=
    2 * oc.gn.Γ (oc.gn.L - t) *
      Real.sqrt (oc.gn.D (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t) * br.detDivS2_L r t)
  have hYL_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => YL_sm p.1 p.2) UL := by
    have hprod_cd : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ =>
          oc.gn.D (oc.gn.Γ (oc.gn.L - p.2) * p.1) (oc.gn.L - p.2) * br.detDivS2_L p.1 p.2) UL :=
      hD_cd.mul (br.detDivS2_L_smooth.mono hUL_sub)
    have hsqrt_cd : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ =>
          Real.sqrt (oc.gn.D (oc.gn.Γ (oc.gn.L - p.2) * p.1) (oc.gn.L - p.2) *
            br.detDivS2_L p.1 p.2)) UL :=
      fun p hp =>
        (Real.contDiffAt_sqrt
          (mul_pos (br.D_pos_box p.1 (hrev_maps hp).1 (oc.gn.L - p.2) (hrev_maps hp).2)
            (hdet_pos p.1 hp.1 p.2 hp.2)).ne').comp_contDiffWithinAt p (hprod_cd p hp)
    exact (contDiffOn_const.mul hΓL_cd).mul hsqrt_cd
  have hYL_ev : ∀ r ∈ Ioo (-δr) (r₀ + δr), ∀ t ∈ Ioo (-δs) δs, YL_sm r (-t) = YL_sm r t := by
    intro r hr t ht
    obtain ⟨hΓ, hF, ha, hf⟩ := hpar r hr t ht
    have hdet := br.detDivS2_L_even r ⟨by linarith [hr.1, hδr.2], by linarith [hr.2, hδr.2]⟩
      t ⟨by linarith [ht.1, hδs_le_br], by linarith [ht.2, hδs_le_br]⟩
    have hD : oc.gn.D (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - -t) =
        oc.gn.D (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t) := by
      simp only [SmoothGaussianNullCollar.D, hF, ha, hf]
    dsimp only [YL_sm]
    rw [hΓ, hD, hdet]
  let YL_c2 := evenSquareLift hr₀ htMax_pos hδr.1 hδs.1 hYL_cd hYL_ev
  obtain ⟨Y1L_c1, hY1L_eq⟩ := divByFirstSub hr₀ htMax_sq YL_c2
  -- 3. `DL`.
  let DL_sm (r t : ℝ) : ℝ :=
    oc.gn.Γ (oc.gn.L - t) ^ 2 * oc.gn.D (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t)
  have hDL_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => DL_sm p.1 p.2) UL := (hΓL_cd.pow 2).mul hD_cd
  have hDL_ev : ∀ r ∈ Ioo (-δr) (r₀ + δr), ∀ t ∈ Ioo (-δs) δs, DL_sm r (-t) = DL_sm r t := by
    intro r hr t ht
    obtain ⟨hΓ, hF, ha, hf⟩ := hpar r hr t ht
    simp only [DL_sm, SmoothGaussianNullCollar.D, hΓ, hF, ha, hf]
  let DL_c1 := (evenSquareLift hr₀ htMax_pos hδr.1 hδs.1 hDL_cd hDL_ev).toC1
  -- 4. `q2L`.
  let qaL_sm (i : Fin 2) (r t : ℝ) : ℝ :=
    oc.gn.Γ (oc.gn.L - t) * oc.gn.a (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t) i
  have hqaL_cd : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => qaL_sm i p.1 p.2) UL :=
    fun i => hΓL_cd.mul (ha_cd i)
  have hqaL_ev : ∀ i, ∀ r ∈ Ioo (-δr) (r₀ + δr), ∀ t ∈ Ioo (-δs) δs,
      qaL_sm i r (-t) = qaL_sm i r t := by
    intro i r hr t ht
    obtain ⟨hΓ, _, ha, _⟩ := hpar r hr t ht
    simp only [qaL_sm, hΓ, ha]
  let qaL_c2 : ∀ i : Fin 2, C2Rect r₀ (tMax ^ 2) (fun r w => qaL_sm i r (Real.sqrt w)) :=
    fun i => evenSquareLift hr₀ htMax_pos hδr.1 hδs.1 (hqaL_cd i) (hqaL_ev i)
  let q2L_pair : ∀ i : Fin 2,
      { _c : C1Rect r₀ (tMax ^ 2) (fun r w => ∫ u in (0 : ℝ)..1, (qaL_c2 i).Gr (u * r) w) //
        ∀ r ∈ Icc 0 r₀, ∀ w ∈ Icc 0 (tMax ^ 2),
          qaL_sm i r (Real.sqrt w) - qaL_sm i 0 (Real.sqrt w) =
            r * ∫ u in (0 : ℝ)..1, (qaL_c2 i).Gr (u * r) w } :=
    fun i => divByFirstSub hr₀ htMax_sq (qaL_c2 i)
  -- 5. Unimodular basis `PL, PLinv` and `AL, BL, CL`.
  obtain ⟨PL, PLinv, hPL_mul, hPLinv_mul, hPL00, hPL10⟩ := exists_unimodular_pole_basis oc.vL_prim
  let FL_sm (a b : Fin 2) (r t : ℝ) : ℝ :=
    (PLinvᵀ * oc.gn.f (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t) * PLinv) a b
  have hFL_cd : ∀ a b, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => FL_sm a b p.1 p.2) UL := by
    intro a b
    have hEq : (fun p : ℝ × ℝ => FL_sm a b p.1 p.2) = fun p : ℝ × ℝ =>
        ∑ k : Fin 2, ∑ m : Fin 2,
          PLinv k a * oc.gn.f (oc.gn.Γ (oc.gn.L - p.2) * p.1) (oc.gn.L - p.2) k m * PLinv m b := by
      funext p
      simp only [FL_sm, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      ring
    rw [hEq]
    refine ContDiffOn.sum fun k _ => ContDiffOn.sum fun m _ => ?_
    exact (contDiffOn_const.mul (hf_cd k m)).mul contDiffOn_const
  have hFL_ev : ∀ a b, ∀ r ∈ Ioo (-δr) (r₀ + δr), ∀ t ∈ Ioo (-δs) δs,
      FL_sm a b r (-t) = FL_sm a b r t := by
    intro a b r hr t ht
    obtain ⟨hΓ, _, _, hf⟩ := hpar r hr t ht
    simp only [FL_sm, hΓ, hf]
  let FL00_c2 := evenSquareLift hr₀ htMax_pos hδr.1 hδs.1 (hFL_cd 0 0) (hFL_ev 0 0)
  let FL01_c2 := evenSquareLift hr₀ htMax_pos hδr.1 hδs.1 (hFL_cd 0 1) (hFL_ev 0 1)
  let CL_c1 := (evenSquareLift hr₀ htMax_pos hδr.1 hδs.1 (hFL_cd 1 1) (hFL_ev 1 1)).toC1
  have hFL_zero : ∀ j : Fin 2, ∀ r ∈ Icc 0 r₀, FL_sm 0 j r (Real.sqrt 0) = 0 := by
    intro j r hr
    rw [Real.sqrt_zero]
    dsimp only [FL_sm]
    rw [sub_zero]
    have hl : oc.gn.Γ oc.gn.L * r ∈ Icc 0 oc.gn.l₀ :=
      ⟨mul_nonneg (oc.gn.Γ_pos oc.gn.L).le hr.1, br.hd.Γr_le r hr oc.gn.L ⟨oc.gn.L_pos.le, le_rfl⟩⟩
    exact conj_pole_zero_row (oc.gn.f_symm _ oc.gn.L) (oc.f_kernel_L _ hl) hPL00 hPL10 j
  obtain ⟨AL_c1, hAL_eq⟩ := divBySecond hr₀ htMax_sq FL00_c2 (hFL_zero 0)
  obtain ⟨BL_c1, hBL_eq⟩ := divBySecond hr₀ htMax_sq FL01_c2 (hFL_zero 1)
  exact ⟨{
    XL := fun r w => XL_sm r (Real.sqrt w)
    XL_c2 := XL_c2
    YL := fun r w => YL_sm r (Real.sqrt w)
    YL_c2 := YL_c2
    X1L := fun r w => ∫ u in (0 : ℝ)..1, XL_c2.Gr (u * r) w
    X1L_c1 := X1L_c1
    Y1L := fun r w => ∫ u in (0 : ℝ)..1, YL_c2.Gr (u * r) w
    Y1L_c1 := Y1L_c1
    DL := fun r w => DL_sm r (Real.sqrt w)
    DL_c1 := DL_c1
    q2L := fun r w i => ∫ u in (0 : ℝ)..1, (qaL_c2 i).Gr (u * r) w
    q2L_c1 := fun i => (q2L_pair i).1
    PL := PL
    PLinv := PLinv
    PL_mul := hPL_mul
    AL := fun r w => ∫ u in (0 : ℝ)..1, FL00_c2.Gu r (u * w)
    AL_c1 := AL_c1
    BL := fun r w => ∫ u in (0 : ℝ)..1, FL01_c2.Gu r (u * w)
    BL_c1 := BL_c1
    CL := fun r w => FL_sm 1 1 r (Real.sqrt w)
    CL_c1 := CL_c1
    XL_eq := fun r hr s hs => by
      have hLs_nn : 0 ≤ oc.gn.L - s := sub_nonneg.mpr hs.2
      rw [Real.sqrt_sq hLs_nn]
      dsimp only [XL_sm]
      rw [sub_sub_cancel]
      exact br.X_sm_eq r hr s ⟨hsL_pos.le.trans hs.1, hs.2⟩
    YL_eq := fun r hr s hs => by
      have hLs_nn : 0 ≤ oc.gn.L - s := sub_nonneg.mpr hs.2
      have hLs_lt : oc.gn.L - s < oc.gn.L := by linarith [hs.1, hsL_pos]
      rw [Real.sqrt_sq hLs_nn]
      dsimp only [SmoothGaussianNullCollar.toNormalizedCollar, YL_sm]
      rw [sub_sub_cancel]
      have hdet := br.detDivS2_L_eq r hr (oc.gn.L - s) ⟨hLs_nn, hLs_lt.le⟩
      rw [sub_sub_cancel] at hdet
      rw [hdet]
      have hmul : oc.gn.D (oc.gn.Γ s * r) s * ((oc.gn.L - s) ^ 2 * br.detDivS2_L r (oc.gn.L - s)) =
          (oc.gn.L - s) ^ 2 * (oc.gn.D (oc.gn.Γ s * r) s * br.detDivS2_L r (oc.gn.L - s)) := by ring
      rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hLs_nn]
      ring
    X1L_eq := hX1L_eq
    Y1L_eq := hY1L_eq
    DL_eq := fun r _ s hs => by
      have hLs_nn : 0 ≤ oc.gn.L - s := sub_nonneg.mpr hs.2
      rw [Real.sqrt_sq hLs_nn]
      dsimp only [DL_sm]
      rw [sub_sub_cancel]
    q2L_eq := fun r hr s hs i => by
      have hLs_nn : 0 ≤ oc.gn.L - s := sub_nonneg.mpr hs.2
      have hLs_le : oc.gn.L - s ≤ tMax := by dsimp [tMax]; linarith [hs.1]
      have hw_mem : (oc.gn.L - s) ^ 2 ∈ Icc 0 (tMax ^ 2) :=
        ⟨sq_nonneg _, pow_le_pow_left₀ hLs_nn hLs_le 2⟩
      have h1 := (q2L_pair i).2 r hr ((oc.gn.L - s) ^ 2) hw_mem
      rw [Real.sqrt_sq hLs_nn] at h1
      dsimp only [qaL_sm] at h1
      rw [sub_sub_cancel, mul_zero] at h1
      have hconst := oc.gn.horizon_constancy_and_positivity.1 s ⟨hsL_pos.le.trans hs.1, hs.2⟩ i
      rw [hconst] at h1
      exact h1
    fL_eq := fun r hr s hs => by
      have hLs_nn : 0 ≤ oc.gn.L - s := sub_nonneg.mpr hs.2
      have hLs_le : oc.gn.L - s ≤ tMax := by dsimp [tMax]; linarith [hs.1]
      have hw_mem : (oc.gn.L - s) ^ 2 ∈ Icc 0 (tMax ^ 2) :=
        ⟨sq_nonneg _, pow_le_pow_left₀ hLs_nn hLs_le 2⟩
      have hA := hAL_eq r hr ((oc.gn.L - s) ^ 2) hw_mem
      have hB := hBL_eq r hr ((oc.gn.L - s) ^ 2) hw_mem
      rw [Real.sqrt_sq hLs_nn] at hA hB
      dsimp only [FL_sm] at hA hB
      rw [sub_sub_cancel] at hA hB
      have hrec := recon_symm_of_conj hPLinv_mul (oc.gn.f_symm (oc.gn.Γ s * r) s)
      rw [Real.sqrt_sq hLs_nn]
      dsimp only [FL_sm]
      rw [sub_sub_cancel]
      simpa only [← hA, ← hB] using hrec }⟩

/-! ## Section 3: Full `CollarPoleRegularity` Assembly and Near-Puncture Lapse Bound -/

/-- Assemble `CollarPoleRegularity oc.gn br.hd` from `SmoothCollarBridgeData oc`. -/
lemma buildCollarPoleRegularity_exists {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) (br : SmoothCollarBridgeData oc) :
    Nonempty (CollarPoleRegularity oc.gn br.hd) := by
  let col := oc.gn.toNormalizedCollar br.hd
  have h_harm : col.Harmonic := oc.gn.toNormalizedCollar_harmonic br.hd
  have hU_open : IsOpen (Ioo (-br.δ_r) (br.hd.r₀ + br.δ_r) ×ˢ Ioo (-br.δ_s) (oc.gn.L + br.δ_s)) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hX0_cont : ∀ s ∈ Icc 0 oc.gn.L, ContinuousAt (fun t => br.X_sm 0 t) s := by
    intro s hs
    have hc : ContinuousAt (fun p : ℝ × ℝ => br.X_sm p.1 p.2) (0, s) :=
      br.X_sm_smooth.continuousOn.continuousAt
        (hU_open.mem_nhds ⟨⟨neg_lt_zero.mpr br.δ_r_pos, by linarith [br.hd.r₀_pos, br.δ_r_pos]⟩,
          ⟨by linarith [hs.1, br.δ_s_pos], by linarith [hs.2, br.δ_s_pos]⟩⟩)
    exact hc.comp (f := fun t : ℝ => (0, t)) (continuous_const.prodMk continuous_id).continuousAt
  -- Pick `sL ∈ (0, L/2)` with `0 < col.X 0 sL`.
  have hX0_0_pos : 0 < br.X_sm 0 0 := by
    rw [← br.X_sm_eq 0 ⟨le_rfl, br.hd.r₀_pos.le⟩ 0 ⟨le_rfl, oc.gn.L_pos.le⟩,
      col.X_zero 0, col.Q_horizon ⟨le_rfl, col.L_pos.le⟩]
    exact col.cStar_pos
  have hev_L : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < br.X_sm 0 s :=
    (hX0_cont 0 ⟨le_rfl, oc.gn.L_pos.le⟩).tendsto.eventually (Ioi_mem_nhds hX0_0_pos)
  obtain ⟨sL, hsL_pos_X, hsL_oo⟩ :=
    ((hev_L.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (half_pos oc.gn.L_pos))).exists
  -- Pick `sR ∈ (L/2, L)` with `col.X 0 sR < 0`.
  have hX0_L_neg : br.X_sm 0 oc.gn.L < 0 := by
    rw [← br.X_sm_eq 0 ⟨le_rfl, br.hd.r₀_pos.le⟩ oc.gn.L ⟨oc.gn.L_pos.le, le_rfl⟩]
    change col.X 0 col.L < 0
    rw [(NormalizedCollar.horizon_semicircle_endpoint h_harm).2]
    exact neg_lt_zero.mpr col.cStar_pos
  have hev_R : ∀ᶠ s in 𝓝 oc.gn.L, br.X_sm 0 s < 0 :=
    (hX0_cont oc.gn.L ⟨oc.gn.L_pos.le, le_rfl⟩).tendsto.eventually (Iio_mem_nhds hX0_L_neg)
  obtain ⟨sR, hsR_neg_X, hsR_oo⟩ :=
    ((hev_R.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (half_lt_self oc.gn.L_pos))).exists
  have hsL_lt_sR : sL < sR := hsL_oo.2.trans hsR_oo.1
  have hsR_pos : 0 < sR := hsL_oo.1.trans hsL_lt_sR
  have hsL_lt_L : sL < oc.gn.L := hsL_lt_sR.trans hsR_oo.2
  obtain ⟨rp⟩ := buildRightPolePack_exists oc br hsR_pos hsR_oo.2
  obtain ⟨lp⟩ := buildLeftPolePack_exists oc br hsL_oo.1 hsL_lt_L
  exact ⟨{
    sL := sL
    sR := sR
    sL_pos := hsL_oo.1
    sL_lt_sR := hsL_lt_sR
    sR_lt_L := hsR_oo.2
    X0_sL_pos := by
      rw [br.X_sm_eq 0 ⟨le_rfl, br.hd.r₀_pos.le⟩ sL ⟨hsL_oo.1.le, hsL_lt_L.le⟩]
      exact hsL_pos_X
    X0_sR_neg := by
      rw [br.X_sm_eq 0 ⟨le_rfl, br.hd.r₀_pos.le⟩ sR ⟨hsR_pos.le, hsR_oo.2.le⟩]
      exact hsR_neg_X
    XR := rp.XR
    XRr := rp.XR_c2.Gr
    XRu := rp.XR_c2.Gu
    YR := rp.YR
    YRr := rp.YR_c2.Gr
    YRu := rp.YR_c2.Gu
    X1R := rp.X1R
    X1Rr := rp.X1R_c1.Gr
    X1Ru := rp.X1R_c1.Gu
    Y1R := rp.Y1R
    Y1Rr := rp.Y1R_c1.Gr
    Y1Ru := rp.Y1R_c1.Gu
    DR := rp.DR
    DRr := rp.DR_c1.Gr
    DRu := rp.DR_c1.Gu
    q2R := rp.q2R
    q2Rr := fun r u i => (rp.q2R_c1 i).Gr r u
    q2Ru := fun r u i => (rp.q2R_c1 i).Gu r u
    PR := rp.PR
    PRinv := rp.PRinv
    PR_mul := rp.PR_mul
    AR := rp.AR
    ARr := rp.AR_c1.Gr
    ARu := rp.AR_c1.Gu
    BR := rp.BR
    BRr := rp.BR_c1.Gr
    BRu := rp.BR_c1.Gu
    CR := rp.CR
    CRr := rp.CR_c1.Gr
    CRu := rp.CR_c1.Gu
    XL := lp.XL
    XLr := lp.XL_c2.Gr
    XLw := lp.XL_c2.Gu
    YL := lp.YL
    YLr := lp.YL_c2.Gr
    YLw := lp.YL_c2.Gu
    X1L := lp.X1L
    X1Lr := lp.X1L_c1.Gr
    X1Lw := lp.X1L_c1.Gu
    Y1L := lp.Y1L
    Y1Lr := lp.Y1L_c1.Gr
    Y1Lw := lp.Y1L_c1.Gu
    DL := lp.DL
    DLr := lp.DL_c1.Gr
    DLw := lp.DL_c1.Gu
    q2L := lp.q2L
    q2Lr := fun r w i => (lp.q2L_c1 i).Gr r w
    q2Lw := fun r w i => (lp.q2L_c1 i).Gu r w
    PL := lp.PL
    PLinv := lp.PLinv
    PL_mul := lp.PL_mul
    AL := lp.AL
    ALr := lp.AL_c1.Gr
    ALw := lp.AL_c1.Gu
    BL := lp.BL
    BLr := lp.BL_c1.Gr
    BLw := lp.BL_c1.Gu
    CL := lp.CL
    CLr := lp.CL_c1.Gr
    CLw := lp.CL_c1.Gu
    XR_eq := rp.XR_eq
    YR_eq := rp.YR_eq
    X1R_eq := rp.X1R_eq
    Y1R_eq := rp.Y1R_eq
    DR_eq := rp.DR_eq
    q2R_eq := rp.q2R_eq
    fR_eq := rp.fR_eq
    XL_eq := lp.XL_eq
    YL_eq := lp.YL_eq
    X1L_eq := lp.X1L_eq
    Y1L_eq := lp.Y1L_eq
    DL_eq := lp.DL_eq
    q2L_eq := lp.q2L_eq
    fL_eq := lp.fL_eq
    XR_cont := rp.XR_c2.G_cont
    XRr_cont := rp.XR_c2.Gr_cont
    XRu_cont := rp.XR_c2.Gu_cont
    XR_dr := rp.XR_c2.G_dr
    XR_du := rp.XR_c2.G_du
    YR_cont := rp.YR_c2.G_cont
    YRr_cont := rp.YR_c2.Gr_cont
    YRu_cont := rp.YR_c2.Gu_cont
    YR_dr := rp.YR_c2.G_dr
    YR_du := rp.YR_c2.G_du
    X1R_cont := rp.X1R_c1.G_cont
    X1Rr_cont := rp.X1R_c1.Gr_cont
    X1Ru_cont := rp.X1R_c1.Gu_cont
    X1R_dr := rp.X1R_c1.G_dr
    X1R_du := rp.X1R_c1.G_du
    Y1R_cont := rp.Y1R_c1.G_cont
    Y1Rr_cont := rp.Y1R_c1.Gr_cont
    Y1Ru_cont := rp.Y1R_c1.Gu_cont
    Y1R_dr := rp.Y1R_c1.G_dr
    Y1R_du := rp.Y1R_c1.G_du
    DR_cont := rp.DR_c1.G_cont
    DRr_cont := rp.DR_c1.Gr_cont
    DRu_cont := rp.DR_c1.Gu_cont
    DR_dr := rp.DR_c1.G_dr
    DR_du := rp.DR_c1.G_du
    q2R_cont := fun i => (rp.q2R_c1 i).G_cont
    q2Rr_cont := fun i => (rp.q2R_c1 i).Gr_cont
    q2Ru_cont := fun i => (rp.q2R_c1 i).Gu_cont
    q2R_dr := fun r hr u hu i => (rp.q2R_c1 i).G_dr r hr u hu
    q2R_du := fun r hr u hu i => (rp.q2R_c1 i).G_du r hr u hu
    AR_cont := rp.AR_c1.G_cont
    ARr_cont := rp.AR_c1.Gr_cont
    ARu_cont := rp.AR_c1.Gu_cont
    AR_dr := rp.AR_c1.G_dr
    AR_du := rp.AR_c1.G_du
    BR_cont := rp.BR_c1.G_cont
    BRr_cont := rp.BR_c1.Gr_cont
    BRu_cont := rp.BR_c1.Gu_cont
    BR_dr := rp.BR_c1.G_dr
    BR_du := rp.BR_c1.G_du
    CR_cont := rp.CR_c1.G_cont
    CRr_cont := rp.CR_c1.Gr_cont
    CRu_cont := rp.CR_c1.Gu_cont
    CR_dr := rp.CR_c1.G_dr
    CR_du := rp.CR_c1.G_du
    XL_cont := lp.XL_c2.G_cont
    XLr_cont := lp.XL_c2.Gr_cont
    XLw_cont := lp.XL_c2.Gu_cont
    XL_dr := lp.XL_c2.G_dr
    XL_dw := lp.XL_c2.G_du
    YL_cont := lp.YL_c2.G_cont
    YLr_cont := lp.YL_c2.Gr_cont
    YLw_cont := lp.YL_c2.Gu_cont
    YL_dr := lp.YL_c2.G_dr
    YL_dw := lp.YL_c2.G_du
    X1L_cont := lp.X1L_c1.G_cont
    X1Lr_cont := lp.X1L_c1.Gr_cont
    X1Lw_cont := lp.X1L_c1.Gu_cont
    X1L_dr := lp.X1L_c1.G_dr
    X1L_dw := lp.X1L_c1.G_du
    Y1L_cont := lp.Y1L_c1.G_cont
    Y1Lr_cont := lp.Y1L_c1.Gr_cont
    Y1Lw_cont := lp.Y1L_c1.Gu_cont
    Y1L_dr := lp.Y1L_c1.G_dr
    Y1L_dw := lp.Y1L_c1.G_du
    DL_cont := lp.DL_c1.G_cont
    DLr_cont := lp.DL_c1.Gr_cont
    DLw_cont := lp.DL_c1.Gu_cont
    DL_dr := lp.DL_c1.G_dr
    DL_dw := lp.DL_c1.G_du
    q2L_cont := fun i => (lp.q2L_c1 i).G_cont
    q2Lr_cont := fun i => (lp.q2L_c1 i).Gr_cont
    q2Lw_cont := fun i => (lp.q2L_c1 i).Gu_cont
    q2L_dr := fun r hr w hw i => (lp.q2L_c1 i).G_dr r hr w hw
    q2L_dw := fun r hr w hw i => (lp.q2L_c1 i).G_du r hr w hw
    AL_cont := lp.AL_c1.G_cont
    ALr_cont := lp.AL_c1.Gr_cont
    ALw_cont := lp.AL_c1.Gu_cont
    AL_dr := lp.AL_c1.G_dr
    AL_dw := lp.AL_c1.G_du
    BL_cont := lp.BL_c1.G_cont
    BLr_cont := lp.BL_c1.Gr_cont
    BLw_cont := lp.BL_c1.Gu_cont
    BL_dr := lp.BL_c1.G_dr
    BL_dw := lp.BL_c1.G_du
    CL_cont := lp.CL_c1.G_cont
    CLr_cont := lp.CL_c1.Gr_cont
    CLw_cont := lp.CL_c1.Gu_cont
    CL_dr := lp.CL_c1.G_dr
    CL_dw := lp.CL_c1.G_du }⟩

/-- Near-puncture squared lapse bound `w.lapseSq (Weyl.meridian 0 p) ≤ 1 / 2` from the resolved
degenerate collar `exists_resolvedCollar`. -/
lemma horizonLapse_of_collar {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) (br : SmoothCollarBridgeData oc)
    (reg : CollarPoleRegularity oc.gn br.hd) :
    ∃ R : ℝ, 0 < R ∧ ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
      p.1 < R → c2.w.lapseSq (Weyl.meridian 0 p) ≤ 1 / 2 := by
  obtain ⟨col_res, _, _, hinv⟩ := reg.exists_resolvedCollar oc.Ω
  obtain ⟨Md, hMd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn col_res.d_cont
  set M := max Md 0 + 1
  have hM_pos : 0 < M := by positivity
  set R_max := min col_res.R₀ (1 / Real.sqrt (2 * M))
  have hR_pos : 0 < R_max := lt_min col_res.R₀_pos (by positivity)
  refine ⟨R_max, hR_pos, fun p hp1 hp2 hpR => ?_⟩
  set q : Plane := Weyl.meridian 0 p
  have h1mt2 : 0 < 1 - p.2 ^ 2 := by nlinarith [hp2.1, hp2.2]
  have hq1_pos : 0 < q.1 := by
    dsimp only [q, Weyl.meridian]
    exact mul_pos hp1 (Real.sqrt_pos.mpr h1mt2)
  have hq2_eq : q.2 = p.1 * p.2 := by simp [q, Weyl.meridian]
  have hrad_eq : rad 0 q = p.1 := by
    unfold rad
    rw [sub_zero, hq2_eq]
    dsimp only [q, Weyl.meridian]
    have hsq : (p.1 * Real.sqrt (1 - p.2 ^ 2)) ^ 2 + (p.1 * p.2) ^ 2 = p.1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1mt2.le, mul_pow]
      ring
    rw [hsq, Real.sqrt_sq hp1.le]
  have hcs_eq : cs 0 q = p.2 := by
    unfold cs
    rw [sub_zero, hq2_eq, hrad_eq, mul_div_cancel_left₀ _ hp1.ne']
  have hrad_lt : rad 0 q < col_res.R₀ := by
    rw [hrad_eq]
    exact hpR.trans_le (min_le_left _ _)
  obtain ⟨r, hr, s, hs, hy_eq, hx_eq, hgram_res⟩ := hinv q hq1_pos hrad_lt
  have hwg_gn := br.hg_col r hr s (Ioo_subset_Icc_self hs)
  rw [hy_eq, hx_eq] at hwg_gn
  have hwg_res : c2.w.g q = col_res.gram p.1 p.2 := by
    rw [hwg_gn, ← hgram_res, hrad_eq, hcs_eq]
  -- Extract `col_res.f p.1 p.2 = oc.gn.f (oc.gn.Γ s * r) s` from the lower-right `2 × 2` block.
  have hf_eq : col_res.f p.1 p.2 = oc.gn.f (oc.gn.Γ s * r) s := by
    rw [hrad_eq, hcs_eq] at hgram_res
    ext i j
    have h1 := congrFun (congrFun hgram_res i.succ) j.succ
    change stationaryGram col_res.Ω (p.1 ^ 2 * col_res.d p.1 p.2)
        (fun k => p.1 * col_res.b k + p.1 ^ 2 * col_res.c p.1 p.2 k)
        (col_res.f p.1 p.2) i.succ j.succ =
      stationaryGram oc.Ω (oc.gn.Γ s ^ 2 * r ^ 2 * oc.gn.D (oc.gn.Γ s * r) s)
        (fun k => oc.gn.Γ s * r * oc.gn.a (oc.gn.Γ s * r) s k)
        (oc.gn.f (oc.gn.Γ s * r) s) i.succ j.succ at h1
    rwa [stationaryGram_subblock, stationaryGram_subblock] at h1
  have hL_pos : 0 < p.1 ^ 2 * col_res.d p.1 p.2 :=
    mul_pos (sq_pos_of_pos hp1)
      (col_res.d_pos p.1 ⟨hp1.le, (hpR.trans_le (min_le_left _ _)).le⟩ p.2 (Ioo_subset_Icc_self hp2))
  have hf_det : (col_res.f p.1 p.2).det ≠ 0 := by
    rw [hf_eq, br.detDivS2_0_eq r (Ioo_subset_Icc_self hr) s (Ioo_subset_Icc_self hs)]
    exact (mul_pos (sq_pos_of_pos hs.1)
      (br.detDivS2_0_pos r (Ioo_subset_Icc_self hr) s ⟨hs.1.le, hs.2⟩)).ne'
  have hf_symm : col_res.f p.1 p.2 1 0 = col_res.f p.1 p.2 0 1 := by
    rw [hf_eq]
    exact oc.gn.f_symm _ s
  have hlapse_eq : c2.w.lapseSq q = p.1 ^ 2 * col_res.d p.1 p.2 :=
    lapseSq_of_stationaryGram hL_pos.ne' hf_symm hf_det hwg_res
  have hd_le : col_res.d p.1 p.2 ≤ M := by
    have h1 := hMd (p.1, p.2)
      ⟨⟨hp1.le, (hpR.trans_le (min_le_left _ _)).le⟩, Ioo_subset_Icc_self hp2⟩
    rw [Real.norm_eq_abs] at h1
    have h2 : col_res.d p.1 p.2 ≤ Md := (le_abs_self _).trans h1
    have h3 : Md ≤ max Md 0 := le_max_left _ _
    linarith
  have hp1_le : p.1 ≤ 1 / Real.sqrt (2 * M) := hpR.le.trans (min_le_right _ _)
  have hp1_sq : p.1 ^ 2 ≤ 1 / (2 * M) := by
    calc p.1 ^ 2 ≤ (1 / Real.sqrt (2 * M)) ^ 2 := pow_le_pow_left₀ hp1.le hp1_le 2
      _ = 1 / (2 * M) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rw [hlapse_eq]
  calc p.1 ^ 2 * col_res.d p.1 p.2 ≤ (1 / (2 * M)) * M :=
        mul_le_mul hp1_sq hd_le
          (col_res.d_pos p.1 ⟨hp1.le, (hpR.trans_le (min_le_left _ _)).le⟩ p.2
            (Ioo_subset_Icc_self hp2)).le (by positivity)
    _ = 1 / 2 := by field_simp [hM_pos.ne']

end DegenerateHorizonBridge

/-! ## Section 4: Seam C4 Exported Theorem -/

/-- **Seam C4 (`degenerateHorizonData_exists`)**:
In the degenerate surface-gravity regime (`S.κ = 0`), unconditionally constructs
`DegenerateHorizonData S c1 c2 c3` (one-sided Gram puncture limits, `w.PolarBounds`,
and near-puncture squared lapse bound `≤ 1 / 2`). -/
theorem degenerateHorizonData_exists (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1)
    (c3 : InfinityAndCornersData S c1 c2) (hκ : S.κ = 0) :
    Nonempty (DegenerateHorizonData S c1 c2 c3) := by
  have hh0 : c2.e.h = 0 := c2.degenerate_iff.mpr hκ
  let oc := buildOrientedCollar S c1 c2 hκ
  obtain ⟨br⟩ := buildSmoothCollarBridge_exists oc
  obtain ⟨reg⟩ := buildCollarPoleRegularity_exists oc br
  have hbound_away : ∀ r_ext > 0, ∀ C : ℝ, ∃ M : ℝ, ∀ p : Plane,
      0 ≤ p.1 → p.1 ≤ C → |p.2| ≤ C → r_ext < rad 0 p →
      ‖c2.w.U p‖ ≤ M ∧ ‖c2.w.V p‖ ≤ M := by
    intro r_ext hr_ext C
    obtain ⟨M, hM⟩ := c3.away_currentBound r_ext hr_ext C
    refine ⟨M, fun p hp1 hp1C hp2C hrad => hM p hp1 hp1C hp2C fun x_H hxH => ?_⟩
    rw [hh0, Icc_self, mem_singleton_iff] at hxH
    rwa [hxH]
  obtain ⟨K, hPB, hpunct⟩ :=
    reg.end_to_end_B2_polarBounds_and_puncture oc.Ω c2.w c2.e.endpoints c2.chart
      br.hg_col hbound_away
  have hpolar : ∃ K, c2.w.PolarBounds c2.e.generator K :=
    ⟨K, oc.generator_eq.symm ▸ hPB⟩
  have hlapse := horizonLapse_of_collar oc br reg
  exact ⟨{
    puncture := hpunct
    polar := hpolar
    horizonLapse := hlapse }⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction
