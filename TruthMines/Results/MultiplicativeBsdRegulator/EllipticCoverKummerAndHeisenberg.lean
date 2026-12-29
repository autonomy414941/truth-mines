module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.FiniteLevelLifting
public import TruthMines.Core.NumberTheory.EllipticArithmetic.GaloisTorsionCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ComplexUniformization
public import TruthMines.Results.MultiplicativeBsdRegulator.EllipticDivisionCoverAndIsolation

/-!
# Elliptic and `𝔾_m` Period Frames, `4 × 4` Heisenberg Shift, and Arbitrary-Rank Regulator Transcendence

Completes Sections 3 and 4 of the arbitrary-rank transcendence proof for the Birch–Swinnerton-Dyer
regulator on elliptic curves over `ℚ` with multiplicative reduction:

1. **Section 3 (`EllipticPathFramesAndHeisenbergShift`)**:
   Depth-1 `PathFrame`s on `puncturedEllipticCover K_gauss A B x_S` (`b.refPath = p_S`) and on
   `GM.R K_gauss`, de Rham reduction matrix `R_mat` via `iteratedIntegral_reduction`, `4 × 4`
   period factorization through `AnalyticPointData.periodMat`, `LoopD.DQual.assembled` Heisenberg
   block determination (`GHom_eq_heisenberg4_of_fix_torsion`, `GHom_heisenberg_pow`), and `GM`
   double-commutator triviality (`exists_gm_log_vertex_trivial_on_double_commutator`).
2. **Section 4 (`ArbitraryRankRegulatorTranscendence`)**:
   Direct-sum `Drive.Vertex K_gauss ι_tot`, polynomial determinant identity for
   `(8 ω₁)^r det H_BSD(Q)`, rank-1 `(0, 0)`-entry linear shift under `γ_heis^m`, and
   `transcendental_bsdRegulator_shortIntegral`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Matrix WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Transcendence.Curves
open scoped Topology MatrixGroups

open TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

open TruthMines.Core.NumberTheory.EllipticArithmetic

namespace TruthMines.Results.MultiplicativeBsdRegulator

/-! ## Section 3: Depth-1 Elliptic and `𝔾_m` PathFrames and `4 × 4` Heisenberg Shift -/

section EllipticPathFramesAndHeisenbergShift

open MvPolynomial Analytic

local instance instCurveTopoAssembled3 : CurveTopo := CurveTopo.assembled
local instance instPerfectAssembled3 : Perfect := Perfect.assembled
local instance instFreeLineAssembled3 : FreeLine := FreeLine.assembled
local instance instFreeCoverAssembled3 : FreeCover := FreeCover.assembled
local instance instProGaloisAssembled3 : ProGalois := ProGalois.assembled
local instance instCoverReadyQualAssembled3 : CoverReadyQual := CoverReadyQual.assembled
attribute [local instance] analyticCurve

/-- Eliminate a word `w : Word α 1` (which has length `0` or `1`) without `Classical.choose`. -/
def word1Elim {α X : Type*} (x₀ : X) (f : α → X) (w : Word α 1) : X :=
  match w.val with
  | [] => x₀
  | a :: _ => f a

/-- Empty word `[]` in `Word α 1`. -/
def wordEmpty (α : Type*) : Word α 1 := ⟨[], Nat.zero_le 1⟩

/-- Single-letter word `[a]` in `Word α 1`. -/
def wordSingle {α : Type*} (a : α) : Word α 1 := ⟨[a], le_rfl⟩

@[simp] theorem word1Elim_empty {α X : Type*} (x₀ : X) (f : α → X) :
    word1Elim x₀ f (wordEmpty α) = x₀ := rfl

@[simp] theorem word1Elim_single {α X : Type*} (x₀ : X) (f : α → X) (a : α) :
    word1Elim x₀ f (wordSingle a) = f a := rfl

theorem word1_cases {α : Type*} (w : Word α 1) :
    w = wordEmpty α ∨ ∃ a : α, w = wordSingle a := by
  rcases w with ⟨_ | ⟨a, _ | ⟨b, l⟩⟩, hw⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a, rfl⟩
  · simp at hw

theorem AnalyticPointData.hy_S {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) :
    YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (D.z_S : ℂ) = (D.y_S : ℂ) := by
  let _ := shortComplex_isElliptic A B
  obtain ⟨hns₁, hpt₁⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ D.hz_S
  obtain ⟨hns₂, hpt₂⟩ := mapShortRatPoint_some A B ℂ D.x_S D.y_S D.hns_S
  have hS_map : mapShortRatPoint A B ℂ S =
      mapShortRatPoint A B ℂ (Point.some D.x_S D.y_S D.hns_S) :=
    congrArg (mapShortRatPoint A B ℂ) D.hS_eq
  have heq : Point.some _ _ hns₁ = Point.some (algebraMap ℚ ℂ D.x_S) (algebraMap ℚ ℂ D.y_S) hns₂ :=
    hpt₁.symm.trans (D.hS_param.trans (hS_map.trans hpt₂))
  simpa using (Point.some.inj heq).2

theorem AnalyticPointData.pt2_extend_ne_pt3_extend {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) :
    D.pt2.extend (algebraMap K_gauss ℂ) ≠ D.pt3.extend (algebraMap K_gauss ℂ) := by
  intro heq
  have hφ_eq : ellCoverMap (algebraMap K_gauss ℂ) hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.u₃ =
      ellCoverMap (algebraMap K_gauss ℂ) hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.u₂ := by
    rw [D.hφ_3, D.hφ_2, heq]
  obtain ⟨⟨m₁, m₂⟩, hm⟩ :=
    (isAddQuotientCoveringMap_ellCoverMap (algebraMap K_gauss ℂ) hω₁ τ hA_τ hB_τ
      D.hz_S D.hx_S).apply_eq_iff_mem_orbit.mp hφ_eq
  have hm_val := congrArg Subtype.val hm
  rw [coe_vadd_ellUniformDomain, D.hu₂, D.hu₃] at hm_val
  exact D.hz_S ⟨m₁, m₂, by linear_combination -hm_val⟩

theorem AnalyticPointData.divPt2_zero_eq_two_nsmul {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) (m : ℕ) [NeZero m] :
    D.divPt2 m 0 0 = (2 : ℕ) • D.divPt m := by
  apply qbarToComplexPoint_injective A B
  rw [map_nsmul, D.qbarToComplexPoint_divPt2, D.qbarToComplexPoint_divPt,
    ← ellipticParamPoint_nsmul]
  congr 1; push_cast; ring

theorem AnalyticPointData.divPt3_zero_eq_three_nsmul {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) (m : ℕ) [NeZero m] :
    D.divPt3 m 0 0 = (3 : ℕ) • D.divPt m := by
  apply qbarToComplexPoint_injective A B
  rw [map_nsmul, D.qbarToComplexPoint_divPt3, D.qbarToComplexPoint_divPt,
    ← ellipticParamPoint_nsmul]
  congr 1; push_cast; ring

/-- Basepoint-independent fiber extensionality on `ellDivFinEt`: two fiber points over the same
base solution `pt` are equal whenever they agree on `AdjoinRoot.root`. -/
theorem ellDivFiber_ext {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : ℚ}
    {ι : k →+* ℂ} {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {m : ℕ} {hm : 1 ≤ m}
    {pt : Sol ι (puncturedEllipticCover k A B x_S)}
    {v₁ v₂ : (ellDivFinEt k x_S hω₁ τ hA_τ hB_τ hm).Fiber pt}
    (hroot : v₁ (AdjoinRoot.root (ellDivPoly k A B x_S m)) =
      v₂ (AdjoinRoot.root (ellDivPoly k A B x_S m))) :
    v₁ = v₂ := by
  let B_m := ellDivFinEt k x_S hω₁ τ hA_τ hB_τ hm
  have hpt : B_m.point v₁ = B_m.point v₂ :=
    ellDivPoint_ext ((B_m.proj_point v₁).trans (B_m.proj_point v₂).symm) hroot
  exact Sol.ext fun b ↦ DFunLike.congr_fun hpt b

theorem finEt_tr_cast_ofEq {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (B : FinEt k A) {ι : k →+* ℂ} {x₀ y₀ x₁ y₁ : Sol ι A}
    (p : ProPath x₀ y₀) (hx : x₁ = x₀) (hy : y₁ = y₀) (u : B.Fiber x₀) :
    B.tr (p.cast hx hy) (u.ofEq (congrArg Sol.toRingHom hx.symm)) =
      (B.tr p u).ofEq (congrArg Sol.toRingHom hy.symm) := by
  subst hx hy; rfl

/-- **Residue-`1` Puncture Loop Around `+S` on `puncturedEllipticCover`**:
Constructs a loop `γ_res` at `D.pt2.extend (algebraMap K_gauss ℂ)` lifting to a contractible loop
in `ℂ \ Λ` around `D.z_S` so that its first- and second-kind integrals vanish (`= 0`) while its
third-kind integral equals `+2 π i`. -/
theorem AnalyticPointData.exists_residue_one_loop {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) :
    ∃ γ_res : πpath (D.pt2.extend (algebraMap K_gauss ℂ)) (D.pt2.extend (algebraMap K_gauss ℂ)),
      regularWord γ_res [ellFormInv K_gauss A B D.x_S] = 0 ∧
      regularWord γ_res [ellFormX K_gauss A B D.x_S] = 0 ∧
      regularWord γ_res [ellFormThird K_gauss A B D.x_S D.y_S] = 2 * Real.pi * I := by
  let ι₀ := algebraMap K_gauss ℂ
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  let z₀ : ℂ := (D.z_S : ℂ)
  let C := EllUniformDomain ω₁ τ z₀
  have : IsAnalyticCurve C := isAnalyticCurve_ellUniformDomain hω₁ τ z₀
  have : PathConnectedSpace C := pathConnectedSpace_ellUniformDomain hω₁ τ z₀
  let φ := ellCoverContMap ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S
  let hφ := holAt_ellCoverMap (k := K_gauss) ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have h2z₀_not_Λ : 2 * z₀ ∉ Λ := D.hu₂ ▸ (mem_ellUniformDomain_iff.mp D.u₂.2).1
  -- Pull back `ellFormThird` to `OneForm.dlog f_psi`:
  let f_psi : C → ℂ := fun u ↦ psiTheta ω₁ q z₀ u.1 * cexp (-2 * ZE ω₁ q z₀ * u.1)
  have hne_psi : ∀ u : C, f_psi u ≠ 0 := fun u ↦
    mul_ne_zero (hasDerivAt_psiTheta_of_not_mem_ellBadSet hω₁ τ D.hz_S D.hx_S D.hy_S u.2).1
      (Complex.exp_ne_zero _)
  have hU_open : IsOpen (ellBadSet ω₁ τ z₀)ᶜ := (isClosed_ellBadSet hω₁ τ z₀).isOpen_compl
  have hdiff_psi : DifferentiableOn ℂ (psiTheta ω₁ q z₀) (ellBadSet ω₁ τ z₀)ᶜ :=
    fun _ hw ↦ (hasDerivAt_psiTheta_of_not_mem_ellBadSet hω₁ τ D.hz_S D.hx_S D.hy_S
      hw).2.differentiableAt.differentiableWithinAt
  have hpsi_hol : ∀ v : C, HolAt (fun u : C ↦ psiTheta ω₁ q z₀ u.1) v := fun v ↦
    (holAt_iff.mpr (hdiff_psi.analyticAt (hU_open.mem_nhds v.2))).comp regAt_subtype_val
  have hexp_entire : Differentiable ℂ (fun w : ℂ ↦ cexp (-2 * ZE ω₁ q z₀ * w)) :=
    ((differentiable_id.const_mul (-2 * ZE ω₁ q z₀)).cexp)
  have hexp_hol : ∀ v : C, HolAt (fun u : C ↦ cexp (-2 * ZE ω₁ q z₀ * u.1)) v := fun v ↦
    (holAt_iff.mpr (hexp_entire.analyticAt v.1)).comp regAt_subtype_val
  have hf_psi : ∀ v : C, HolAt f_psi v := fun v ↦ (hpsi_hol v).mul (hexp_hol v)
  have hpull_dlog :
      OneForm.pull φ hφ (oneForm ι₀ (ellFormThird K_gauss A B D.x_S D.y_S)) =
        OneForm.dlog f_psi hf_psi hne_psi := by
    ext p t hp
    rw [OneForm.dlog_eval f_psi hf_psi hne_psi hp]
    unfold ellFormThird
    rw [pull_smul_D_ellCoordX_eval ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S _ hp,
      map_mul, map_mul, Sol.commutes, map_mul, map_ofNat, map_ratCast,
      ellCoverMap_invSubXs, ellCoverMap_invTwoY]
    have h2y : 2 * YE ω₁ q (p t).1 ≠ 0 :=
      mul_ne_zero two_ne_zero
        (hasDerivAt_YE hω₁ τ hA_τ hB_τ (mem_ellUniformDomain_iff.mp (p t).2).1
          (mem_ellUniformDomain_iff.mp (p t).2).2.1).1
    have hp_der : HasDerivAt (fun s : ℂ ↦ (p s).1) (deriv (fun s : ℂ ↦ (p s).1) t) t :=
      (hp.subtype_val).analyticAt.differentiableAt.hasDerivAt
    have hpsi_der : HasDerivAt (psiTheta ω₁ q z₀)
        ((2 * (D.y_S : ℂ) * (XE ω₁ q (p t).1 - (D.x_S : ℂ))⁻¹ + 2 * ZE ω₁ q z₀) *
          psiTheta ω₁ q z₀ (p t).1) (p t).1 :=
      (hasDerivAt_psiTheta_of_not_mem_ellBadSet hω₁ τ D.hz_S D.hx_S D.hy_S (p t).2).2
    have hexp_der : HasDerivAt (fun w : ℂ ↦ cexp (-2 * ZE ω₁ q z₀ * w))
        (cexp (-2 * ZE ω₁ q z₀ * (p t).1) * (-2 * ZE ω₁ q z₀ * 1)) (p t).1 :=
      ((hasDerivAt_id (p t).1).const_mul (-2 * ZE ω₁ q z₀)).cexp
    have hf_w_der := hpsi_der.mul hexp_der
    have hcomp_der : HasDerivAt (f_psi ∘ p)
        (((2 * (D.y_S : ℂ) * (XE ω₁ q (p t).1 - (D.x_S : ℂ))⁻¹ + 2 * ZE ω₁ q z₀) *
            psiTheta ω₁ q z₀ (p t).1 * cexp (-2 * ZE ω₁ q z₀ * (p t).1) +
          psiTheta ω₁ q z₀ (p t).1 *
            (cexp (-2 * ZE ω₁ q z₀ * (p t).1) * (-2 * ZE ω₁ q z₀ * 1))) *
          deriv (fun s : ℂ ↦ (p s).1) t) t :=
      HasDerivAt.comp (h := fun s : ℂ ↦ (p s).1) t hf_w_der hp_der
    rw [hcomp_der.deriv]
    have hf_ne : f_psi (p t) ≠ 0 := hne_psi (p t)
    dsimp [f_psi, q] at h2y hf_ne ⊢
    have hnum :
        ((2 * (D.y_S : ℂ) * (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1 - (D.x_S : ℂ))⁻¹ +
              2 * ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₀) *
            psiTheta ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₀ (p t).1 *
            cexp (-2 * ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₀ * (p t).1) +
          psiTheta ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₀ (p t).1 *
            (cexp (-2 * ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₀ * (p t).1) *
              (-2 * ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₀ * 1))) *
          deriv (fun s : ℂ ↦ (p s).1) t =
        (2 * (D.y_S : ℂ) * (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1 - (D.x_S : ℂ))⁻¹ *
          deriv (fun s : ℂ ↦ (p s).1) t) *
          (psiTheta ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₀ (p t).1 *
            cexp (-2 * ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₀ * (p t).1)) := by
      ring
    rw [hnum, mul_div_cancel_right₀ _ hf_ne]
    have h_lhs :
        2 * (D.y_S : ℂ) *
            (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1 - (D.x_S : ℂ))⁻¹ *
            (2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1)⁻¹ *
            (2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1 *
              deriv (fun s : ℂ ↦ (p s).1) t) =
          2 * (D.y_S : ℂ) *
            (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1 - (D.x_S : ℂ))⁻¹ *
            ((2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1)⁻¹ *
              (2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1)) *
            deriv (fun s : ℂ ↦ (p s).1) t := by ring
    rw [h_lhs, inv_mul_cancel₀ h2y, mul_one]
  -- Lattice isolation radius `δ_lat` around `0`:
  have hH_pos : 0 < ω₁ * τ.im := mul_pos hω₁ τ.im_pos
  let δ_lat : ℝ := min ω₁ (ω₁ * τ.im) / 3
  have hδ_lat_pos : 0 < δ_lat := by dsimp [δ_lat]; positivity
  have hnot_mem_Λ_of_small : ∀ {h : ℂ}, h ≠ 0 → ‖h‖ < δ_lat → h ∉ Λ := by
    rintro h hh_ne hh_lt ⟨m₁, m₂, hm⟩
    have hm₂_0 : m₂ = 0 := by
      by_contra hm₂_ne
      have hm₂_ge1 : (1 : ℝ) ≤ |(m₂ : ℝ)| := by
        have ha : 1 ≤ m₂.natAbs := Int.natAbs_pos.mpr hm₂_ne
        have hc : ((m₂.natAbs : ℕ) : ℝ) = |(m₂ : ℝ)| := by simp
        rw [← hc]; exact_mod_cast ha
      have him_h : |h.im| = |(m₂ : ℝ)| * (ω₁ * τ.im) := by
        have hli : h.im = (m₂ : ℝ) * (ω₁ * τ.im) := by
          rw [hm]
          simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
            Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im,
            mul_zero, zero_mul, add_zero, zero_add]
        rw [hli, abs_mul, abs_of_pos hH_pos]
      have h1 : ω₁ * τ.im ≤ ‖h‖ :=
        calc ω₁ * τ.im = 1 * (ω₁ * τ.im) := (one_mul _).symm
          _ ≤ |(m₂ : ℝ)| * (ω₁ * τ.im) := mul_le_mul_of_nonneg_right hm₂_ge1 hH_pos.le
          _ = |h.im| := him_h.symm
          _ ≤ ‖h‖ := Complex.abs_im_le_norm h
      have h2 : δ_lat ≤ (ω₁ * τ.im) / 3 := by
        dsimp [δ_lat]; linarith [min_le_right ω₁ (ω₁ * τ.im)]
      linarith
    have hm₁_ne : m₁ ≠ 0 := by
      intro hm₁_0; apply hh_ne; rw [hm, hm₁_0, hm₂_0]; simp
    have hm₁_ge1 : (1 : ℝ) ≤ |(m₁ : ℝ)| := by
      have ha : 1 ≤ m₁.natAbs := Int.natAbs_pos.mpr hm₁_ne
      have hc : ((m₁.natAbs : ℕ) : ℝ) = |(m₁ : ℝ)| := by simp
      rw [← hc]; exact_mod_cast ha
    have hnorm_h : ‖h‖ = |(m₁ : ℝ)| * ω₁ := by
      rw [hm, hm₂_0]; simp [abs_of_pos hω₁]
    have h1 : ω₁ ≤ ‖h‖ := by rw [hnorm_h]; nlinarith
    have h2 : δ_lat ≤ ω₁ / 3 := by dsimp [δ_lat]; linarith [min_le_left ω₁ (ω₁ * τ.im)]
    linarith
  -- Open neighborhood of `z₀` avoiding the remaining three bad conditions:
  have hΛ_open : IsOpen Λᶜ := (isClosed_periodLattice hω₁ τ).isOpen_compl
  let U_z₀ : Set ℂ := Λᶜ ∩ ((fun w : ℂ ↦ 2 * w) ⁻¹' Λᶜ) ∩ ((fun w : ℂ ↦ w + z₀) ⁻¹' Λᶜ)
  have hUz₀_open : IsOpen U_z₀ :=
    (hΛ_open.inter (hΛ_open.preimage (by fun_prop))).inter (hΛ_open.preimage (by fun_prop))
  have hz₀_mem : z₀ ∈ U_z₀ :=
    ⟨⟨D.hz_S, h2z₀_not_Λ⟩, by change z₀ + z₀ ∉ Λ; rwa [← two_mul]⟩
  obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.isOpen_iff.mp hUz₀_open z₀ hz₀_mem
  -- First-order zero asymptotic of `psiTheta ω₁ q z₀ (z₀ + h)` at `h = 0`:
  let F_loc : ℂ → ℂ := fun h ↦ psiTheta ω₁ q z₀ (z₀ + h) * cexp (-2 * ZE ω₁ q z₀ * (z₀ + h))
  let L₀ : ℂ := (deriv (thetaSym ω₁ q) 0 / thetaSym ω₁ q (2 * z₀)) *
    cexp (-2 * ZE ω₁ q z₀ * z₀)
  have hth_2z₀_ne : thetaSym ω₁ q (2 * z₀) ≠ 0 :=
    fun h0 ↦ h2z₀_not_Λ ((thetaSym_eq_zero_iff hω₁ τ _).mp h0)
  have hL₀_ne : L₀ ≠ 0 :=
    mul_ne_zero (div_ne_zero (deriv_thetaSym_zero_ne_zero hω₁ hq1) hth_2z₀_ne)
      (Complex.exp_ne_zero _)
  have hth0 : thetaSym ω₁ q 0 = 0 :=
    (thetaSym_eq_zero_iff hω₁ τ 0).mpr ⟨0, 0, by simp⟩
  have hslope : Tendsto (fun h : ℂ ↦ thetaSym ω₁ q h / h) (𝓝[≠] 0)
      (𝓝 (deriv (thetaSym ω₁ q) 0)) := by
    have hs := (hasDerivAt_thetaSym_zero ω₁ hq1).tendsto_slope_zero
    rw [← (hasDerivAt_thetaSym_zero ω₁ hq1).deriv] at hs
    refine hs.congr' (Eventually.of_forall fun h ↦ ?_)
    simp [hth0, smul_eq_mul, div_eq_inv_mul]
  have hden_cont : Continuous (fun h : ℂ ↦ thetaSym ω₁ q (z₀ + h + z₀)) :=
    (differentiable_thetaSym ω₁ hq1).continuous.comp (by fun_prop)
  have hden_lim : Tendsto (fun h : ℂ ↦ thetaSym ω₁ q (z₀ + h + z₀)) (𝓝[≠] 0)
      (𝓝 (thetaSym ω₁ q (2 * z₀))) := by
    have h0 : z₀ + (0 : ℂ) + z₀ = 2 * z₀ := by ring
    exact h0 ▸ hden_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hexp_lim : Tendsto (fun h : ℂ ↦ cexp (-2 * ZE ω₁ q z₀ * (z₀ + h))) (𝓝[≠] 0)
      (𝓝 (cexp (-2 * ZE ω₁ q z₀ * z₀))) := by
    have hc : Continuous (fun h : ℂ ↦ cexp (-2 * ZE ω₁ q z₀ * (z₀ + h))) := by fun_prop
    have h0 : -2 * ZE ω₁ q z₀ * (z₀ + (0 : ℂ)) = -2 * ZE ω₁ q z₀ * z₀ := by ring
    exact h0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hquot_lim : Tendsto (fun h : ℂ ↦ F_loc h / (L₀ * h)) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : Tendsto
        (fun h : ℂ ↦ (((thetaSym ω₁ q h / h) / thetaSym ω₁ q (z₀ + h + z₀)) *
          cexp (-2 * ZE ω₁ q z₀ * (z₀ + h))) / L₀)
        (𝓝[≠] 0) (𝓝 (L₀ / L₀)) :=
      ((hslope.div hden_lim hth_2z₀_ne).mul hexp_lim).div_const L₀
    rw [div_self hL₀_ne] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh_ne
    dsimp [F_loc, psiTheta]
    have hsub : z₀ + h - z₀ = h := by ring
    rw [hsub]
    field_simp [hL₀_ne, hh_ne]
  have hev_ball := hquot_lim.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ball
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := hev_ball
  -- Small circle `z₀ + r e^{2 π i t}`:
  let r : ℝ := min (min δ₁ δ₂) δ_lat / 2
  have hr_pos : 0 < r := by
    dsimp [r]; exact half_pos (lt_min (lt_min hδ₁_pos hδ₂_pos) hδ_lat_pos)
  have hr_lt₁ : r < δ₁ :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hδ₁_pos hδ₂_pos) hδ_lat_pos))
      ((min_le_left _ _).trans (min_le_left _ _))
  have hr_lt₂ : r < δ₂ :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hδ₁_pos hδ₂_pos) hδ_lat_pos))
      ((min_le_left _ _).trans (min_le_right _ _))
  have hr_lt_lat : r < δ_lat :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hδ₁_pos hδ₂_pos) hδ_lat_pos))
      (min_le_right _ _)
  let h_c : ℝ → ℂ := fun t ↦ (r : ℂ) * cexp (2 * Real.pi * I * (t : ℂ))
  have hnorm_hc : ∀ t : ℝ, ‖h_c t‖ = r := by
    intro t
    dsimp [h_c]
    have hexp_eq : 2 * Real.pi * I * (t : ℂ) = (((2 * Real.pi * t : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [norm_mul, hexp_eq, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr_pos]
  have hhc_ne : ∀ t : ℝ, h_c t ≠ 0 := fun t h0 ↦
    hr_pos.ne' (by rw [← hnorm_hc t, h0, norm_zero])
  have hcirc_mem : ∀ t : ℝ, z₀ + h_c t ∉ ellBadSet ω₁ τ z₀ := by
    intro t
    have hdist₂ : dist (z₀ + h_c t) z₀ < δ₂ := by
      rw [dist_eq_norm, add_sub_cancel_left, hnorm_hc t]; exact hr_lt₂
    obtain ⟨⟨h1, h2⟩, h4⟩ := hball₂ hdist₂
    have h3 : (z₀ + h_c t) - z₀ ∉ Λ := by
      rw [add_sub_cancel_left]
      exact hnot_mem_Λ_of_small (hhc_ne t) (by rw [hnorm_hc t]; exact hr_lt_lat)
    exact mem_ellUniformDomain_iff.mpr ⟨h1, h2, h3, h4⟩
  let c_pt : ℝ → C := fun t ↦ ⟨z₀ + h_c t, hcirc_mem t⟩
  have hc_cont : Continuous c_pt := by
    refine Continuous.subtype_mk ?_ _
    dsimp [h_c]; fun_prop
  have hc_endpoints : c_pt 1 = c_pt 0 := by
    apply Subtype.ext
    dsimp [c_pt, h_c]
    simp [Complex.exp_two_pi_mul_I]
  let c₀ : C := c_pt 0
  let p_circ : Path c₀ c₀ :=
    { toFun := fun t : unitInterval ↦ c_pt (t : ℝ)
      continuous_toFun := hc_cont.comp continuous_subtype_val
      source' := rfl
      target' := hc_endpoints }
  let g_t : unitInterval → ℂ := fun t ↦ F_loc (h_c (t : ℝ)) / (L₀ * h_c (t : ℝ))
  have hgt_ball : ∀ t : unitInterval, ‖g_t t - 1‖ < 1 / 2 := by
    intro t
    have hd : dist (h_c (t : ℝ)) 0 < δ₁ := by
      rw [dist_zero_right, hnorm_hc]; exact hr_lt₁
    have hb := hball₁ hd (hhc_ne (t : ℝ))
    rwa [dist_eq_norm] at hb
  have hgt_ne : ∀ t : unitInterval, g_t t ≠ 0 := by
    intro t h0
    have hb := hgt_ball t
    rw [h0] at hb; norm_num at hb
  have hgt_cont : Continuous g_t := by
    have hpsi_c : Continuous (fun t : unitInterval ↦ psiTheta ω₁ q z₀ (p_circ t).1) :=
      hdiff_psi.continuousOn.comp_continuous (continuous_subtype_val.comp p_circ.continuous)
        (fun t ↦ (p_circ t).2)
    have hexp_c : Continuous (fun t : unitInterval ↦ cexp (-2 * ZE ω₁ q z₀ * (p_circ t).1)) := by
      have hp1 : Continuous (fun t : unitInterval ↦ (p_circ t).1) :=
        continuous_subtype_val.comp p_circ.continuous
      exact ((hp1.const_mul (-2 * ZE ω₁ q z₀)).cexp)
    have hFloc_c : Continuous (fun t : unitInterval ↦ F_loc (h_c (t : ℝ))) := hpsi_c.mul hexp_c
    have hden_c : Continuous (fun t : unitInterval ↦ L₀ * h_c (t : ℝ)) := by
      dsimp [h_c]; fun_prop
    exact hFloc_c.div hden_c (fun t ↦ mul_ne_zero hL₀_ne (hhc_ne (t : ℝ)))
  let l_branch : unitInterval → ℂ :=
    fun t ↦ 2 * Real.pi * I * ((t : ℝ) : ℂ) + Complex.log (g_t t)
  have hl_cont : Continuous l_branch := by
    refine Continuous.add (by fun_prop) (hgt_cont.clog fun t ↦ ?_)
    have hlt1 : ‖g_t t - 1‖ < 1 := lt_trans (hgt_ball t) (by norm_num)
    exact Complex.ball_one_subset_slitPlane (by rwa [Metric.mem_ball, dist_eq_norm])
  have hl_exp : ∀ t : unitInterval,
      cexp (l_branch t - l_branch 0) = f_psi (p_circ t) / f_psi (p_circ 0) := by
    intro t
    have hl0 : l_branch 0 = Complex.log (g_t 0) := by
      dsimp [l_branch]; simp
    have hdiff_l : l_branch t - l_branch 0 =
        2 * Real.pi * I * ((t : ℝ) : ℂ) + (Complex.log (g_t t) - Complex.log (g_t 0)) := by
      rw [hl0]; dsimp [l_branch]; ring
    rw [hdiff_l, Complex.exp_add, Complex.exp_sub,
      Complex.exp_log (hgt_ne t), Complex.exp_log (hgt_ne 0)]
    have hhc0 : h_c 0 = (r : ℂ) := by dsimp [h_c]; simp
    have hhct : cexp (2 * Real.pi * I * ((t : ℝ) : ℂ)) = h_c (t : ℝ) / h_c 0 := by
      rw [hhc0]; dsimp [h_c]
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
    rw [hhct]
    have hF_eq : ∀ s : unitInterval, F_loc (h_c (s : ℝ)) = f_psi (p_circ s) := fun _ ↦ rfl
    have hF_0 : F_loc (h_c 0) = f_psi (p_circ 0) := rfl
    dsimp [g_t]
    rw [hF_eq t, hF_0]
    have hd_t : L₀ * h_c (t : ℝ) ≠ 0 := mul_ne_zero hL₀_ne (hhc_ne (t : ℝ))
    have hd_0 : L₀ * h_c 0 ≠ 0 := mul_ne_zero hL₀_ne (hhc_ne 0)
    have hf0_ne : f_psi (p_circ 0) ≠ 0 := hne_psi (p_circ 0)
    have hgt0_ne : f_psi (p_circ 0) / (L₀ * h_c 0) ≠ 0 := div_ne_zero hf0_ne hd_0
    have hhc0_ne : h_c 0 ≠ 0 := hhc_ne 0
    field_simp [hd_t, hd_0, hf0_ne, hgt0_ne, hhc0_ne]
    exact mul_div_cancel_left₀ _ (hhc_ne (t : ℝ))
  have hint_circ : iteratedIntegral (.mk p_circ) [OneForm.dlog f_psi hf_psi hne_psi] =
      2 * Real.pi * I := by
    rw [OneForm.integral_dlog f_psi hf_psi hne_psi p_circ l_branch hl_cont hl_exp]
    have hgt1 : g_t 1 = g_t 0 := by
      dsimp [g_t, h_c]
      simp [Complex.exp_two_pi_mul_I]
    dsimp [l_branch]
    rw [hgt1]
    simp
  let η : πpath D.u₂ c₀ := .mk (PathConnectedSpace.somePath D.u₂ c₀)
  let δ_res : πpath D.u₂ D.u₂ := (η.trans (.mk p_circ)).trans η.symm
  let γ_res : πpath (D.pt2.extend ι₀) (D.pt2.extend ι₀) :=
    (δ_res.map φ).cast D.hφ_2.symm D.hφ_2.symm
  refine ⟨γ_res, ?_, ?_, ?_⟩
  · dsimp [γ_res]
    rw [regularWord.cast, regularWord_map_ellFormInv ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S δ_res,
      sub_self]
  · dsimp [γ_res]
    rw [regularWord.cast, regularWord_map_ellFormX ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S δ_res,
      sub_self]
  · dsimp [γ_res]
    rw [regularWord.cast, regularWord, List.map_singleton,
      iteratedIntegral_map δ_res φ hφ, List.map_singleton, hpull_dlog]
    dsimp [δ_res]
    rw [Curves.single_conjugate, hint_circ]

/-- Canonical `4 × 4` period matrix `Π_S` attached to `D : AnalyticPointData`, satisfying the
Legendre relation `Π_{0,0} Π_{1,1} - Π_{0,1} Π_{1,0} - Π_{2,2} = 0` and the two quasi-period loop
identities `Π_{2,a} + 2 (Π_{1,3} + lam_S Π_{3,3}) Π_{0,a} - 2 Π_{0,3} Π_{1,a} = 0` (`a ∈ {0, 1}`). -/
def AnalyticPointData.periodMat {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let g1_0 := regularWord D.γ₁ [ellFormInv K_gauss A B D.x_S]
  let g2_0 := regularWord D.γ₂ [ellFormInv K_gauss A B D.x_S]
  let p_0 := regularWord D.p_S [ellFormInv K_gauss A B D.x_S]
  let g1_1 := regularWord D.γ₁ [ellFormX K_gauss A B D.x_S]
  let g2_1 := regularWord D.γ₂ [ellFormX K_gauss A B D.x_S]
  let p_1 := regularWord D.p_S [ellFormX K_gauss A B D.x_S]
  let p_2 := regularWord D.p_S [ellFormThird K_gauss A B D.x_S D.y_S]
  let g1_2 := -2 * (p_1 + (D.lam_S : ℂ)) * g1_0 + 2 * p_0 * g1_1
  let g2_2 := -2 * (p_1 + (D.lam_S : ℂ)) * g2_0 + 2 * p_0 * g2_1
  !![g1_0, g2_0, 0, p_0;
     g1_1, g2_1, 0, p_1;
     g1_2, g2_2, 2 * Real.pi * I, p_2;
     0, 0, 0, 1]

theorem AnalyticPointData.det_periodMat {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) :
    D.periodMat.det = (2 * Real.pi * I) ^ 2 := by
  have hcalc : D.periodMat.det =
      (regularWord D.γ₁ [ellFormInv K_gauss A B D.x_S] *
          regularWord D.γ₂ [ellFormX K_gauss A B D.x_S] -
        regularWord D.γ₂ [ellFormInv K_gauss A B D.x_S] *
          regularWord D.γ₁ [ellFormX K_gauss A B D.x_S]) *
      (2 * Real.pi * I) := by
    simp only [AnalyticPointData.periodMat, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.succAbove, Fin.lt_def, Fin.coe_ofNat_eq_mod, Nat.mod_succ]
    dsimp
    norm_num
    ring
  rw [hcalc, D.hlegendre, sq]

theorem AnalyticPointData.isUnit_periodMat {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) :
    IsUnit D.periodMat := by
  rw [Matrix.isUnit_iff_isUnit_det, D.det_periodMat]
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact (pow_ne_zero 2 h2pi).isUnit

/-- Invertible `4 × 4` period matrix `Π_S ∈ GL (Fin 4) ℂ` of `D`. -/
def AnalyticPointData.periodGL {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) :
    GL (Fin 4) ℂ :=
  D.isUnit_periodMat.unit

@[simp] theorem AnalyticPointData.periodGL_val {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) :
    D.periodGL.val = D.periodMat := rfl

/-- Packaged depth-`1` `PathFrame` on `puncturedEllipticCover K_gauss A B D.x_S` together with its
`4 × d` de Rham reduction matrix `R_mat` and split integer Betti factorization `Z_mat * W_mat = 1`. -/
structure EllipticPeriodFrame {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) where
  α : Type
  instFin : Finite α
  instDec : DecidableEq α
  b : PathBasis (Sol (algebraMap K_gauss ℂ) (puncturedEllipticCover K_gauss A B D.x_S)) α
  ω : α → KaehlerDifferential K_gauss (puncturedEllipticCover K_gauss A B D.x_S)
  hbasis : IsFormBasis ω
  hb_ref : b.refPath (D.pt2.extend (algebraMap K_gauss ℂ))
    (D.pt3.extend (algebraMap K_gauss ℂ)) = D.p_S
  γ_res : πpath (D.pt2.extend (algebraMap K_gauss ℂ)) (D.pt2.extend (algebraMap K_gauss ℂ))
  w₁ : ℤ
  w₂ : ℤ
  R_mat : Matrix (Fin 4) (Word α 1) K_gauss
  Z_mat : Matrix (Fin 4) (Word α 1) ℤ
  W_mat : Matrix (Word α 1) (Fin 4) ℤ
  hZW :
    let _ := instFin
    let _ := instDec
    Z_mat * W_mat = 1
  hZ_row3 : ∀ w : Word α 1, Z_mat 3 w = word1Elim 1 (fun _ ↦ 0) w
  hRP :
    let _ := instFin
    let _ := instDec
    (R_mat.map (algebraMap K_gauss ℂ)) *
      (b.compGL ω 1 (D.pt2.extend (algebraMap K_gauss ℂ))
        (D.pt3.extend (algebraMap K_gauss ℂ))).val =
      D.periodMat * (Z_mat.map (Int.cast : ℤ → ℂ))
  hW_col0 :
    let _ := instFin
    let _ := instDec
    ∀ w : Word α 1,
      W_mat w 0 =
        ((b.betti ℤ 1 (D.γ₁.trans D.p_S)).coeff w - (b.betti ℤ 1 D.p_S).coeff w) -
          w₁ * ((b.betti ℤ 1 (γ_res.trans D.p_S)).coeff w - (b.betti ℤ 1 D.p_S).coeff w)
  hW_col1 :
    let _ := instFin
    let _ := instDec
    ∀ w : Word α 1,
      W_mat w 1 =
        ((b.betti ℤ 1 (D.γ₂.trans D.p_S)).coeff w - (b.betti ℤ 1 D.p_S).coeff w) -
          w₂ * ((b.betti ℤ 1 (γ_res.trans D.p_S)).coeff w - (b.betti ℤ 1 D.p_S).coeff w)
  hW_col2 :
    let _ := instFin
    let _ := instDec
    ∀ w : Word α 1,
      W_mat w 2 = (b.betti ℤ 1 (γ_res.trans D.p_S)).coeff w - (b.betti ℤ 1 D.p_S).coeff w
  hW_col3 :
    let _ := instFin
    let _ := instDec
    ∀ w : Word α 1,
      W_mat w 3 = (b.betti ℤ 1 D.p_S).coeff w
  hZ_betti_p :
    let _ := instFin
    let _ := instDec
    Z_mat *ᵥ (b.betti ℤ 1 D.p_S).coeff = ![0, 0, 0, 1]
  hZ_betti_γ₁ :
    let _ := instFin
    let _ := instDec
    Z_mat *ᵥ (b.betti ℤ 1 (D.γ₁.trans D.p_S)).coeff = ![1, 0, w₁, 1]
  hZ_betti_γ₂ :
    let _ := instFin
    let _ := instDec
    Z_mat *ᵥ (b.betti ℤ 1 (D.γ₂.trans D.p_S)).coeff = ![0, 1, w₂, 1]
  hZ_betti_res :
    let _ := instFin
    let _ := instDec
    Z_mat *ᵥ (b.betti ℤ 1 (γ_res.trans D.p_S)).coeff = ![0, 0, 1, 1]
  hZ_betti_any :
    let _ := instFin
    let _ := instDec
    ∀ (γ : πpath (D.pt2.extend (algebraMap K_gauss ℂ)) (D.pt2.extend (algebraMap K_gauss ℂ)))
      (a₀ a₁ a₂ : ℤ),
      regularWord γ [ellFormInv K_gauss A B D.x_S] =
        (a₀ : ℂ) * regularWord D.γ₁ [ellFormInv K_gauss A B D.x_S] +
          (a₁ : ℂ) * regularWord D.γ₂ [ellFormInv K_gauss A B D.x_S] →
      regularWord γ [ellFormX K_gauss A B D.x_S] =
        (a₀ : ℂ) * regularWord D.γ₁ [ellFormX K_gauss A B D.x_S] +
          (a₁ : ℂ) * regularWord D.γ₂ [ellFormX K_gauss A B D.x_S] →
      regularWord γ [ellFormThird K_gauss A B D.x_S D.y_S] =
        -2 * (regularWord D.p_S [ellFormX K_gauss A B D.x_S] + (D.lam_S : ℂ)) *
          regularWord γ [ellFormInv K_gauss A B D.x_S] +
          2 * regularWord D.p_S [ellFormInv K_gauss A B D.x_S] *
            regularWord γ [ellFormX K_gauss A B D.x_S] +
          (a₂ : ℂ) * (2 * Real.pi * I) →
      Z_mat *ᵥ (b.betti ℤ 1 (γ.trans D.p_S)).coeff = ![a₀, a₁, a₂, 1]

attribute [instance] EllipticPeriodFrame.instFin EllipticPeriodFrame.instDec

/-- Associated `PathFrame` with endpoints definitionally equal to `D.pt2` and `D.pt3`. -/
abbrev EllipticPeriodFrame.frame {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    {D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S}
    (EF : EllipticPeriodFrame D) :
    PathFrame K_gauss (puncturedEllipticCover K_gauss A B D.x_S) EF.α where
  x := D.pt2
  y := D.pt3
  b := EF.b
  ω := EF.ω
  basis := EF.hbasis

theorem period_coords_unique {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {m₁ m₂ n₁ n₂ : ℤ}
    (heq : (m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
      (n₁ : ℂ) * (ω₁ : ℂ) + (n₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) :
    m₁ = n₁ ∧ m₂ = n₂ := by
  have him := congrArg Complex.im heq
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im,
    mul_zero, zero_mul, add_zero, zero_add] at him
  have hω₂_im : ω₁ * τ.im ≠ 0 := (mul_pos hω₁ τ.im_pos).ne'
  have hm₂_R : (m₂ : ℝ) = (n₂ : ℝ) := mul_right_cancel₀ hω₂_im (by linarith)
  have hm₂ : m₂ = n₂ := by exact_mod_cast hm₂_R
  subst hm₂
  have hm₁_C : (m₁ : ℂ) * (ω₁ : ℂ) = (n₁ : ℂ) * (ω₁ : ℂ) := by linear_combination heq
  have hm₁ : m₁ = n₁ := by
    have hc := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hω₁.ne') hm₁_C
    exact_mod_cast hc
  exact ⟨hm₁, rfl⟩

theorem matrix_map_intCast_mul {m₁ m₂ m₃ R : Type*} [Fintype m₂] [CommRing R]
    (M₁ : Matrix m₁ m₂ ℤ) (M₂ : Matrix m₂ m₃ ℤ) :
    (M₁.map (Int.cast : ℤ → R)) * (M₂.map (Int.cast : ℤ → R)) =
      (M₁ * M₂).map (Int.cast : ℤ → R) := by
  ext i k
  simp [Matrix.mul_apply]

private theorem periodMat_mulVec_eq {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) (a₀ a₁ a₂ a₃ : ℂ) :
    D.periodMat *ᵥ ![a₀, a₁, a₂, a₃] =
      ![a₀ * regularWord D.γ₁ [ellFormInv K_gauss A B D.x_S] +
          a₁ * regularWord D.γ₂ [ellFormInv K_gauss A B D.x_S] +
          a₃ * regularWord D.p_S [ellFormInv K_gauss A B D.x_S],
        a₀ * regularWord D.γ₁ [ellFormX K_gauss A B D.x_S] +
          a₁ * regularWord D.γ₂ [ellFormX K_gauss A B D.x_S] +
          a₃ * regularWord D.p_S [ellFormX K_gauss A B D.x_S],
        -2 * (regularWord D.p_S [ellFormX K_gauss A B D.x_S] + (D.lam_S : ℂ)) *
            (a₀ * regularWord D.γ₁ [ellFormInv K_gauss A B D.x_S] +
              a₁ * regularWord D.γ₂ [ellFormInv K_gauss A B D.x_S]) +
          2 * regularWord D.p_S [ellFormInv K_gauss A B D.x_S] *
            (a₀ * regularWord D.γ₁ [ellFormX K_gauss A B D.x_S] +
              a₁ * regularWord D.γ₂ [ellFormX K_gauss A B D.x_S]) +
          a₂ * (2 * Real.pi * I) +
          a₃ * regularWord D.p_S [ellFormThird K_gauss A B D.x_S D.y_S],
        a₃] := by
  ext r
  fin_cases r <;>
    (simp [AnalyticPointData.periodMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try ring)

set_option maxHeartbeats 1600000 in
/-- Construct `EllipticPeriodFrame D` for any `D : AnalyticPointData`. -/
theorem AnalyticPointData.exists_periodFrame {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) :
    Nonempty (EllipticPeriodFrame D) := by
  let ι₀ := algebraMap K_gauss ℂ
  let A_S := puncturedEllipticCover K_gauss A B D.x_S
  let pt2c : Sol ι₀ A_S := D.pt2.extend ι₀
  let pt3c : Sol ι₀ A_S := D.pt3.extend ι₀
  have : PathConnectedSpace (EllUniformDomain ω₁ τ (D.z_S : ℂ)) :=
    pathConnectedSpace_ellUniformDomain hω₁ τ (D.z_S : ℂ)
  have hQ_cov := isAddQuotientCoveringMap_ellCoverMap (k := K_gauss) ι₀ hω₁ τ hA_τ hB_τ
    D.hz_S D.hx_S
  have : ConnectedSpace (A_S.Pt ι₀) := by
    rw [connectedSpace_iff_univ, ← Set.image_univ_of_surjective hQ_cov.toIsQuotientMap.surjective]
    exact isConnected_univ.image _ (continuous_ellCoverMap ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S).continuousOn
  obtain ⟨α, hfin_α, ⟨b₀⟩, _, _⟩ := FreeCover.basis_card A_S ι₀
  let instDecα : DecidableEq α := Classical.decEq α
  let _ : Finite α := hfin_α
  let _ : DecidableEq α := instDecα
  obtain ⟨b_S, _, hb_ref⟩ := b₀.exists_adjusted D.pt2_extend_ne_pt3_extend D.p_S
  have : Nonempty (Sol ι₀ A_S) := ⟨pt2c⟩
  obtain ⟨ω_S, hω_S⟩ := b_S.exists_isFormBasis
  -- Construct `R_mat` via `iteratedIntegral_reduction`:
  have hx_rng : ∀ a : A_S, pt2c a ∈ Set.range ι₀ := fun a ↦ ⟨D.pt2 a, rfl⟩
  have hy_rng : ∀ a : A_S, pt3c a ∈ Set.range ι₀ := fun a ↦ ⟨D.pt3 a, rfl⟩
  obtain ⟨c₀, hc₀⟩ := iteratedIntegral_reduction hx_rng hy_rng hω_S.span 1
    [ellFormInv K_gauss A B D.x_S] le_rfl
  obtain ⟨c₁, hc₁⟩ := iteratedIntegral_reduction hx_rng hy_rng hω_S.span 1
    [ellFormX K_gauss A B D.x_S] le_rfl
  obtain ⟨c₂, hc₂⟩ := iteratedIntegral_reduction hx_rng hy_rng hω_S.span 1
    [ellFormThird K_gauss A B D.x_S D.y_S] le_rfl
  let c₃ : Word α 1 → K_gauss := word1Elim 1 (fun _ ↦ 0)
  obtain ⟨R_mat, hR_mat⟩ : ∃ M : Matrix (Fin 4) (Word α 1) K_gauss,
      M = Matrix.of ![c₀, c₁, c₂, c₃] := ⟨_, rfl⟩
  have hRP_betti : ∀ γ : πpath pt2c pt3c,
      ((R_mat.map ι₀) * (b_S.compGL ω_S 1 pt2c pt3c).val) *ᵥ (b_S.betti ℂ 1 γ).coeff =
        ![regularWord γ [ellFormInv K_gauss A B D.x_S],
          regularWord γ [ellFormX K_gauss A B D.x_S],
          regularWord γ [ellFormThird K_gauss A B D.x_S D.y_S],
          1] := by
    intro γ
    rw [← Matrix.mulVec_mulVec, b_S.compGL_betti hω_S 1 γ, hR_mat]
    ext r
    fin_cases r
    · change ∑ w : Word α 1, ι₀ (c₀ w) * (regularHolonomy ω_S (.fin 1) γ).coeff w =
        regularWord γ [ellFormInv K_gauss A B D.x_S]
      dsimp [regularWord, regularHolonomy]
      simp only [Series.coeff_eq]
      exact (hc₀ γ).symm
    · change ∑ w : Word α 1, ι₀ (c₁ w) * (regularHolonomy ω_S (.fin 1) γ).coeff w =
        regularWord γ [ellFormX K_gauss A B D.x_S]
      dsimp [regularWord, regularHolonomy]
      simp only [Series.coeff_eq]
      exact (hc₁ γ).symm
    · change ∑ w : Word α 1, ι₀ (c₂ w) * (regularHolonomy ω_S (.fin 1) γ).coeff w =
        regularWord γ [ellFormThird K_gauss A B D.x_S D.y_S]
      dsimp [regularWord, regularHolonomy]
      simp only [Series.coeff_eq]
      exact (hc₂ γ).symm
    · change ∑ w : Word α 1, ι₀ (c₃ w) * (regularHolonomy ω_S (.fin 1) γ).coeff w = 1
      rw [Finset.sum_eq_single (wordEmpty α)]
      · simp [c₃, word1Elim, wordEmpty, Series.coeff_eq]
      · intro w _ hw_ne
        rcases word1_cases w with rfl | ⟨i, rfl⟩
        · exact (hw_ne rfl).elim
        · simp [c₃]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  -- Construct `Z_mat` from `D.hloops (b_S.gen pt2c i)`:
  choose mFn wFn hmFn using fun i : α ↦ D.hloops (b_S.gen pt2c i)
  obtain ⟨Z_mat, hZ_mat⟩ : ∃ M : Matrix (Fin 4) (Word α 1) ℤ,
      M = Matrix.of fun r w ↦
        ![word1Elim 0 (fun i ↦ (mFn i).1) w,
          word1Elim 0 (fun i ↦ (mFn i).2) w,
          word1Elim 0 (fun i ↦ wFn i) w,
          word1Elim 1 (fun _ ↦ 0) w] r := ⟨_, rfl⟩
  have hbetti_p_single : ∀ (R₀ : Type) [CommRing R₀],
      (b_S.betti R₀ 1 D.p_S).coeff = Pi.single (wordEmpty α) 1 := by
    intro R₀ _
    rw [← hb_ref, b_S.betti_refPath]
    ext w
    rcases word1_cases w with rfl | ⟨i, rfl⟩
    · simp [wordEmpty, Series.coeff_eq]
    · have hne : wordSingle i ≠ wordEmpty α := fun h ↦ by cases congrArg BWord.val h
      rw [Pi.single_eq_of_ne hne]
      simp [wordSingle, Series.coeff_eq]
  have hbetti_gen_diff : ∀ (R₀ : Type) [CommRing R₀] (i : α),
      (b_S.betti R₀ 1 ((b_S.gen pt2c i).trans D.p_S)).coeff - (b_S.betti R₀ 1 D.p_S).coeff =
        Pi.single (wordSingle i) 1 := by
    intro R₀ _ i
    conv_lhs => rw [← hb_ref]
    rw [b_S.betti_trans, b_S.betti_refPath, one_mul, b_S.betti_gen]
    ext w
    rw [Pi.sub_apply, Series.coeff_eq, Series.coeff_eq, Series.add_apply, add_sub_cancel_left]
    rcases word1_cases w with rfl | ⟨j, rfl⟩
    · have hne : wordEmpty α ≠ wordSingle i := fun h ↦ by cases congrArg BWord.val h
      rw [Pi.single_eq_of_ne hne]
      simp [wordEmpty]
    · by_cases hij : j = i
      · subst hij; simp [wordSingle]
      · have hne : wordSingle j ≠ wordSingle i :=
          fun h ↦ hij (by simpa [wordSingle] using congrArg BWord.val h)
        have hlist : ([i] : List α) ≠ [j] := fun h ↦ hij (List.singleton_inj.mp h).symm
        rw [Pi.single_eq_of_ne hne]
        simp [wordSingle, hlist]
  have hvec4_sub : ∀ (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℂ),
      (![x₀, x₁, x₂, x₃] : Fin 4 → ℂ) - ![y₀, y₁, y₂, y₃] =
        ![x₀ - y₀, x₁ - y₁, x₂ - y₂, x₃ - y₃] := by
    intros; ext r; fin_cases r <;> rfl
  have hRP : (R_mat.map ι₀) * (b_S.compGL ω_S 1 pt2c pt3c).val =
      D.periodMat * (Z_mat.map (Int.cast : ℤ → ℂ)) := by
    refine Matrix.ext_of_mulVec_single fun w ↦ ?_
    rcases word1_cases w with rfl | ⟨i, rfl⟩
    · rw [← hbetti_p_single ℂ, hRP_betti D.p_S, hbetti_p_single ℂ,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
      have hz_col : (Z_mat.map (Int.cast : ℤ → ℂ)).col (wordEmpty α) = ![0, 0, 0, 1] := by
        ext r; fin_cases r <;> simp [hZ_mat, Matrix.col]
      rw [hz_col]
      ext r; fin_cases r <;> simp [AnalyticPointData.periodMat]
    · rw [← hbetti_gen_diff ℂ i, Matrix.mulVec_sub,
        hRP_betti ((b_S.gen pt2c i).trans D.p_S), hRP_betti D.p_S,
        hbetti_gen_diff ℂ i, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
      have hz_col : (Z_mat.map (Int.cast : ℤ → ℂ)).col (wordSingle i) =
          ![((mFn i).1 : ℂ), ((mFn i).2 : ℂ), (wFn i : ℂ), 0] := by
        ext r; fin_cases r <;> simp [hZ_mat, Matrix.col]
      rw [hz_col, periodMat_mulVec_eq, hvec4_sub]
      obtain ⟨_, h0, h1, h2⟩ := hmFn i
      have htr : ∀ η : KaehlerDifferential K_gauss A_S,
          regularWord ((b_S.gen pt2c i).trans D.p_S) [η] - regularWord D.p_S [η] =
            regularWord (b_S.gen pt2c i) [η] := fun η ↦ by
        dsimp [regularWord, pt2c, pt3c, ι₀]
        rw [List.map_singleton, Curves.single_trans, add_sub_cancel_right]
      refine congrArg₂ Matrix.vecCons ?_ (congrArg₂ Matrix.vecCons ?_
        (congrArg₂ Matrix.vecCons ?_ (congrArg₂ Matrix.vecCons (sub_self 1) rfl)))
      · rw [htr, h0]; ring
      · rw [htr, h1]; ring
      · rw [htr, h2, h0, h1]; ring
  -- Deduce `Z_mat *ᵥ betti` for any path `γ.trans D.p_S`:
  have hZ_loop_betti : ∀ (γ : πpath pt2c pt2c) (a₀ a₁ a₂ : ℤ),
      regularWord γ [ellFormInv K_gauss A B D.x_S] =
        (a₀ : ℂ) * regularWord D.γ₁ [ellFormInv K_gauss A B D.x_S] +
          (a₁ : ℂ) * regularWord D.γ₂ [ellFormInv K_gauss A B D.x_S] →
      regularWord γ [ellFormX K_gauss A B D.x_S] =
        (a₀ : ℂ) * regularWord D.γ₁ [ellFormX K_gauss A B D.x_S] +
          (a₁ : ℂ) * regularWord D.γ₂ [ellFormX K_gauss A B D.x_S] →
      regularWord γ [ellFormThird K_gauss A B D.x_S D.y_S] =
        -2 * (regularWord D.p_S [ellFormX K_gauss A B D.x_S] + (D.lam_S : ℂ)) *
          regularWord γ [ellFormInv K_gauss A B D.x_S] +
          2 * regularWord D.p_S [ellFormInv K_gauss A B D.x_S] *
            regularWord γ [ellFormX K_gauss A B D.x_S] +
          (a₂ : ℂ) * (2 * Real.pi * I) →
      Z_mat *ᵥ (b_S.betti ℤ 1 (γ.trans D.p_S)).coeff = ![a₀, a₁, a₂, 1] := by
    intro γ a₀ a₁ a₂ h0 h1 h2
    have hcast_eq : (Int.castRingHom ℂ) ∘ (Z_mat *ᵥ (b_S.betti ℤ 1 (γ.trans D.p_S)).coeff) =
        ![(a₀ : ℂ), (a₁ : ℂ), (a₂ : ℂ), 1] := by
      have hmap_v : (Int.castRingHom ℂ) ∘ (Z_mat *ᵥ (b_S.betti ℤ 1 (γ.trans D.p_S)).coeff) =
          (Z_mat.map (Int.cast : ℤ → ℂ)) *ᵥ (b_S.betti ℂ 1 (γ.trans D.p_S)).coeff := by
        have he : (b_S.betti ℂ 1 (γ.trans D.p_S)).coeff =
            (Int.castRingHom ℂ) ∘ (b_S.betti ℤ 1 (γ.trans D.p_S)).coeff := by
          ext w
          rw [Series.coeff_eq, Function.comp_apply, Series.coeff_eq,
            ← b_S.map_betti (Int.castRingHom ℂ) (γ.trans D.p_S), Series.map_apply]
        rw [he]
        ext r
        simp [Matrix.mulVec, dotProduct]
      rw [hmap_v]
      suffices hmul : D.periodMat *ᵥ ((Z_mat.map (Int.cast : ℤ → ℂ)) *ᵥ
          (b_S.betti ℂ 1 (γ.trans D.p_S)).coeff) =
          D.periodMat *ᵥ ![(a₀ : ℂ), (a₁ : ℂ), (a₂ : ℂ), 1] by
        have hinv := congrArg (fun v ↦ D.periodGL⁻¹.val *ᵥ v) hmul
        simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Units.val_mul,
          ← AnalyticPointData.periodGL_val, inv_mul_cancel, Units.val_one,
          Matrix.one_mul, Matrix.one_mulVec] using hinv
      rw [Matrix.mulVec_mulVec, ← hRP, hRP_betti (γ.trans D.p_S), periodMat_mulVec_eq]
      have htr : ∀ η : KaehlerDifferential K_gauss A_S,
          regularWord (γ.trans D.p_S) [η] = regularWord γ [η] + regularWord D.p_S [η] :=
        fun η ↦ by dsimp [regularWord, pt2c, pt3c, ι₀]; rw [List.map_singleton, Curves.single_trans]
      refine congrArg₂ Matrix.vecCons ?_ (congrArg₂ Matrix.vecCons ?_
        (congrArg₂ Matrix.vecCons ?_ rfl))
      · rw [htr, h0]; ring
      · rw [htr, h1]; ring
      · rw [htr, h2, h0, h1]; ring
    ext r
    exact Int.cast_injective (α := ℂ) (by
      have hr := congrFun hcast_eq r
      fin_cases r <;> simpa using hr)
  have hZ_p : Z_mat *ᵥ (b_S.betti ℤ 1 D.p_S).coeff = ![0, 0, 0, 1] := by
    rw [hbetti_p_single ℤ, Matrix.mulVec_single_one]
    ext r; fin_cases r <;> simp [hZ_mat]
  obtain ⟨γ_res, hres0, hres1, hres2⟩ := D.exists_residue_one_loop
  have hZ_res : Z_mat *ᵥ (b_S.betti ℤ 1 (γ_res.trans D.p_S)).coeff = ![0, 0, 1, 1] :=
    hZ_loop_betti γ_res 0 0 1 (by simp [hres0]) (by simp [hres1])
      (by simp [hres0, hres1, hres2])
  obtain ⟨m_γ₁, w₁, _, hγ₁_0, hγ₁_1, hγ₁_2⟩ := D.hloops D.γ₁
  have hm_γ₁ : m_γ₁ = (1, 0) := by
    have heq : (m_γ₁.1 : ℂ) * (ω₁ : ℂ) + (m_γ₁.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
        ((1 : ℤ) : ℂ) * (ω₁ : ℂ) + ((0 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
      have h := hγ₁_0
      rw [D.hγ₁_inv, D.hγ₂_inv] at h
      simpa using h.symm
    obtain ⟨h1, h2⟩ := period_coords_unique hω₁ τ heq
    exact Prod.ext h1 h2
  rw [hm_γ₁] at hγ₁_0 hγ₁_1
  have hZ_γ₁ : Z_mat *ᵥ (b_S.betti ℤ 1 (D.γ₁.trans D.p_S)).coeff = ![1, 0, w₁, 1] :=
    hZ_loop_betti D.γ₁ 1 0 w₁ hγ₁_0 hγ₁_1 hγ₁_2
  obtain ⟨m_γ₂, w₂, _, hγ₂_0, hγ₂_1, hγ₂_2⟩ := D.hloops D.γ₂
  have hm_γ₂ : m_γ₂ = (0, 1) := by
    have heq : (m_γ₂.1 : ℂ) * (ω₁ : ℂ) + (m_γ₂.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
        ((0 : ℤ) : ℂ) * (ω₁ : ℂ) + ((1 : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
      have h := hγ₂_0
      rw [D.hγ₁_inv, D.hγ₂_inv] at h
      simpa using h.symm
    obtain ⟨h1, h2⟩ := period_coords_unique hω₁ τ heq
    exact Prod.ext h1 h2
  rw [hm_γ₂] at hγ₂_0 hγ₂_1
  have hZ_γ₂ : Z_mat *ᵥ (b_S.betti ℤ 1 (D.γ₂.trans D.p_S)).coeff = ![0, 1, w₂, 1] :=
    hZ_loop_betti D.γ₂ 0 1 w₂ hγ₂_0 hγ₂_1 hγ₂_2
  -- Define right-inverse `W_mat : Matrix (Word α 1) (Fin 4) ℤ`:
  let v₂ : Word α 1 → ℤ :=
    (b_S.betti ℤ 1 (γ_res.trans D.p_S)).coeff - (b_S.betti ℤ 1 D.p_S).coeff
  let v₀ : Word α 1 → ℤ :=
    ((b_S.betti ℤ 1 (D.γ₁.trans D.p_S)).coeff - (b_S.betti ℤ 1 D.p_S).coeff) - w₁ • v₂
  let v₁ : Word α 1 → ℤ :=
    ((b_S.betti ℤ 1 (D.γ₂.trans D.p_S)).coeff - (b_S.betti ℤ 1 D.p_S).coeff) - w₂ • v₂
  let v₃ : Word α 1 → ℤ := (b_S.betti ℤ 1 D.p_S).coeff
  obtain ⟨W_mat, hW_mat⟩ : ∃ M : Matrix (Word α 1) (Fin 4) ℤ,
      M = Matrix.of fun w j ↦ ![v₀ w, v₁ w, v₂ w, v₃ w] j := ⟨_, rfl⟩
  have hZv₂ : Z_mat *ᵥ v₂ = ![0, 0, 1, 0] := by
    dsimp [v₂]
    rw [Matrix.mulVec_sub, hZ_res, hZ_p]
    ext r; fin_cases r <;> simp
  have hZv₀ : Z_mat *ᵥ v₀ = ![1, 0, 0, 0] := by
    dsimp [v₀]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, hZ_γ₁, hZ_p, hZv₂]
    ext r; fin_cases r <;> simp
  have hZv₁ : Z_mat *ᵥ v₁ = ![0, 1, 0, 0] := by
    dsimp [v₁]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, hZ_γ₂, hZ_p, hZv₂]
    ext r; fin_cases r <;> simp
  have hZW : Z_mat * W_mat = 1 := by
    have hW0 : (fun w ↦ W_mat w 0) = v₀ := by ext w; simp [hW_mat]
    have hW1 : (fun w ↦ W_mat w 1) = v₁ := by ext w; simp [hW_mat]
    have hW2 : (fun w ↦ W_mat w 2) = v₂ := by ext w; simp [hW_mat]
    have hW3 : (fun w ↦ W_mat w 3) = v₃ := by ext w; simp [hW_mat]
    ext r j
    have hcol : (Z_mat * W_mat) r j = (Z_mat *ᵥ (fun w ↦ W_mat w j)) r := rfl
    rw [hcol]
    fin_cases j
    · dsimp; rw [hW0, hZv₀]; fin_cases r <;> simp
    · dsimp; rw [hW1, hZv₁]; fin_cases r <;> simp
    · dsimp; rw [hW2, hZv₂]; fin_cases r <;> simp
    · dsimp; rw [hW3, hZ_p]; fin_cases r <;> simp
  have hZ_row3 : ∀ w : Word α 1, Z_mat 3 w = word1Elim 1 (fun _ ↦ 0) w :=
    fun w ↦ by simp [hZ_mat]
  have hW_col0 : ∀ w : Word α 1,
      W_mat w 0 =
        ((b_S.betti ℤ 1 (D.γ₁.trans D.p_S)).coeff w - (b_S.betti ℤ 1 D.p_S).coeff w) -
          w₁ * ((b_S.betti ℤ 1 (γ_res.trans D.p_S)).coeff w - (b_S.betti ℤ 1 D.p_S).coeff w) :=
    fun w ↦ by simp [hW_mat, v₀, v₂]
  have hW_col1 : ∀ w : Word α 1,
      W_mat w 1 =
        ((b_S.betti ℤ 1 (D.γ₂.trans D.p_S)).coeff w - (b_S.betti ℤ 1 D.p_S).coeff w) -
          w₂ * ((b_S.betti ℤ 1 (γ_res.trans D.p_S)).coeff w - (b_S.betti ℤ 1 D.p_S).coeff w) :=
    fun w ↦ by simp [hW_mat, v₁, v₂]
  have hW_col2 : ∀ w : Word α 1,
      W_mat w 2 = (b_S.betti ℤ 1 (γ_res.trans D.p_S)).coeff w - (b_S.betti ℤ 1 D.p_S).coeff w :=
    fun w ↦ by simp [hW_mat, v₂]
  have hW_col3 : ∀ w : Word α 1, W_mat w 3 = (b_S.betti ℤ 1 D.p_S).coeff w :=
    fun w ↦ by simp [hW_mat, v₃]
  exact ⟨{
    α := α
    instFin := hfin_α
    instDec := instDecα
    b := b_S
    ω := ω_S
    hbasis := hω_S
    hb_ref := hb_ref
    γ_res := γ_res
    w₁ := w₁
    w₂ := w₂
    R_mat := R_mat
    Z_mat := Z_mat
    W_mat := W_mat
    hZW := hZW
    hZ_row3 := hZ_row3
    hRP := hRP
    hW_col0 := hW_col0
    hW_col1 := hW_col1
    hW_col2 := hW_col2
    hW_col3 := hW_col3
    hZ_betti_p := hZ_p
    hZ_betti_γ₁ := hZ_γ₁
    hZ_betti_γ₂ := hZ_γ₂
    hZ_betti_res := hZ_res
    hZ_betti_any := hZ_loop_betti }⟩

namespace EllipticPeriodFrame

variable {A B : ℤ}
  [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
  {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
  {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
  {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
  {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
  {D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S}

theorem ready_qual (EF : EllipticPeriodFrame D) : (EF.frame.vertex 1).Ready False :=
  CoverReady.ready dense_K_gauss (puncturedEllipticCover K_gauss A B D.x_S) EF.frame 1

theorem continuous_gal (EF : EllipticPeriodFrame D) : Continuous (EF.frame.vertex 1).gal :=
  EF.b.continuous_gal 1 D.pt2 D.pt3

/-- `[M]`-division fiber point over `D.pt2.extend (algebraMap K_gauss ℂ)` parameterized by
`v : Fin 2 → ZMod M`. -/
def fiberPt2 (_EF : EllipticPeriodFrame D) (M : ℕ) [NeZero M] (v : Fin 2 → ZMod M) :
    (ellDivFinEt K_gauss D.x_S hω₁ τ hA_τ hB_τ
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))).Fiber (D.pt2.extend (algebraMap K_gauss ℂ)) :=
  (ellDivFiberPt (algebraMap K_gauss ℂ) hω₁ τ hA_τ hB_τ D.hz_S D.hx_S
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)) D.u₂
    (D.param2_mem_sub M ((v 0).val : ℤ) ((v 1).val : ℤ))).ofEq (congrArg Sol.toRingHom D.hφ_2)

/-- `[M]`-division fiber point over `D.pt3.extend (algebraMap K_gauss ℂ)` parameterized by
`v : Fin 2 → ZMod M`. -/
def fiberPt3 (_EF : EllipticPeriodFrame D) (M : ℕ) [NeZero M] (v : Fin 2 → ZMod M) :
    (ellDivFinEt K_gauss D.x_S hω₁ τ hA_τ hB_τ
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))).Fiber (D.pt3.extend (algebraMap K_gauss ℂ)) :=
  (ellDivFiberPt (algebraMap K_gauss ℂ) hω₁ τ hA_τ hB_τ D.hz_S D.hx_S
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)) D.u₃
    (D.param3_mem_sub M ((v 0).val : ℤ) ((v 1).val : ℤ))).ofEq (congrArg Sol.toRingHom D.hφ_3)

theorem fiberPt3_injective (EF : EllipticPeriodFrame D) (M : ℕ) [NeZero M] :
    Function.Injective (EF.fiberPt3 M) := by
  let _ := shortComplex_isElliptic A B
  intro v w hvw
  let hm : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hroot := congrArg (fun u ↦ u (AdjoinRoot.root (ellDivPoly K_gauss A B D.x_S M))) hvw
  have hyalg := congrArg (fun u ↦ u (ellDivYAlg K_gauss D.x_S hω₁ τ hA_τ hB_τ hm)) hvw
  dsimp [fiberPt3] at hroot hyalg
  rw [ellDivFiberPt_root, ellDivFiberPt_root] at hroot
  rw [ellDivFiberPt_yAlg, ellDivFiberPt_yAlg] at hyalg
  have hz_v := (ellDiv_coords_mem_qbar hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt3 D.u₃ D.hφ_3 hm
    (D.param3_mem_sub M ((v 0).val : ℤ) ((v 1).val : ℤ))).1
  have hz_w := (ellDiv_coords_mem_qbar hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt3 D.u₃ D.hφ_3 hm
    (D.param3_mem_sub M ((w 0).val : ℤ) ((w 1).val : ℤ))).1
  obtain ⟨hns_v, hpt_v⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz_v
  obtain ⟨hns_w, hpt_w⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz_w
  have hparam_eq :
      ellipticParamPoint hω₁ τ hA_τ hB_τ
        ((3 * (D.z_S : ℂ) + (((v 0).val : ℤ) : ℂ) * (ω₁ : ℂ) +
          (((v 1).val : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (M : ℂ)) =
      ellipticParamPoint hω₁ τ hA_τ hB_τ
        ((3 * (D.z_S : ℂ) + (((w 0).val : ℤ) : ℂ) * (ω₁ : ℂ) +
          (((w 1).val : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (M : ℂ)) := by
    rw [hpt_v, hpt_w, Point.some.injEq]
    exact ⟨hroot, hyalg⟩
  have hdiv3_eq : D.divPt3 M ((v 0).val : ℤ) ((v 1).val : ℤ) =
      D.divPt3 M ((w 0).val : ℤ) ((w 1).val : ℤ) := by
    apply qbarToComplexPoint_injective A B
    rw [D.qbarToComplexPoint_divPt3, D.qbarToComplexPoint_divPt3]
    exact hparam_eq
  rw [D.divPt3_eq_add_torsionHom M ((v 0).val : ℤ) ((v 1).val : ℤ),
    D.divPt3_eq_add_torsionHom M ((w 0).val : ℤ) ((w 1).val : ℤ)] at hdiv3_eq
  have htors_eq : D.torsionHom M ![(((v 0).val : ℤ) : ZMod M), (((v 1).val : ℤ) : ZMod M)] =
      D.torsionHom M ![(((w 0).val : ℤ) : ZMod M), (((w 1).val : ℤ) : ZMod M)] :=
    Subtype.ext (add_left_cancel hdiv3_eq)
  have hvec := D.torsionHom_injective M htors_eq
  ext j
  fin_cases j
  · change v 0 = w 0
    have h0 := congrFun hvec 0
    simpa only [Matrix.cons_val_zero, Int.cast_natCast, ZMod.natCast_zmod_val] using h0
  · change v 1 = w 1
    have h1 := congrFun hvec 1
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_natCast,
      ZMod.natCast_zmod_val] using h1

/-- First two mod-`M` Betti-period coordinates `(c₀(p'), c₁(p')) ∈ Fin 2 → ZMod M` of a profinite
path `p' : ProPath (D.pt2.extend ι₀) (D.pt3.extend ι₀)`. -/
def cVec (EF : EllipticPeriodFrame D) (M : ℕ) [NeZero M]
    (p' : ProPath (D.pt2.extend (algebraMap K_gauss ℂ))
      (D.pt3.extend (algebraMap K_gauss ℂ))) :
    Fin 2 → ZMod M :=
  fun b ↦
    ((EF.Z_mat.map (Int.cast : ℤ → ZMod M)) *ᵥ (EF.b.proBetti (ZMod M) 1 p').coeff)
      ⟨b.1, by omega⟩

/-- **Profinite Monodromy Formula on `ProPath pt2c pt3c`**:
Transporting `EF.fiberPt2 M v` along any profinite path `p'` shifts the mod-`M` torsion index by
`EF.cVec M p'`. -/
theorem proPath_tr_fiberPt2 (EF : EllipticPeriodFrame D) (M : ℕ) [NeZero M]
    (p' : ProPath (D.pt2.extend (algebraMap K_gauss ℂ))
      (D.pt3.extend (algebraMap K_gauss ℂ)))
    (v : Fin 2 → ZMod M) :
    (ellDivFinEt K_gauss D.x_S hω₁ τ hA_τ hB_τ
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))).tr p' (EF.fiberPt2 M v) =
      EF.fiberPt3 M (v + EF.cVec M p') := by
  let ι₀ := algebraMap K_gauss ℂ
  let hm : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  let B_M := ellDivFinEt K_gauss D.x_S hω₁ τ hA_τ hB_τ hm
  let φ := ellCoverContMap (k := K_gauss) ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  induction p' using ProPath.induction with
  | closed =>
    have hc_tr : Continuous
        (fun p'' : ProPath (D.pt2.extend ι₀) (D.pt3.extend ι₀) ↦
          B_M.tr p'' (EF.fiberPt2 M v)) :=
      (B_M.lc (D.pt2.extend ι₀) (D.pt3.extend ι₀) (EF.fiberPt2 M v)).continuous
    have hc_vec : Continuous (EF.cVec M) := by
      refine continuous_pi fun b ↦ ?_
      dsimp [cVec, Matrix.mulVec, dotProduct]
      refine continuous_finsetSum _ fun w _ ↦ continuous_const.mul ?_
      exact (_root_.continuous_apply w).comp
        (Series.continuous_coeff.comp EF.b.continuous_proBetti)
    have hc_rhs : Continuous
        (fun p'' : ProPath (D.pt2.extend ι₀) (D.pt3.extend ι₀) ↦
          EF.fiberPt3 M (v + EF.cVec M p'')) :=
      (continuous_of_discreteTopology (f := fun u : Fin 2 → ZMod M ↦ EF.fiberPt3 M (v + u))).comp
        hc_vec
    exact isClosed_eq hc_tr hc_rhs
  | of q' =>
    let γ : πpath (D.pt2.extend ι₀) (D.pt2.extend ι₀) := q'.trans D.p_S.symm
    have hq'_eq : q' = γ.trans D.p_S := by
      dsimp [γ]; rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    obtain ⟨m, w_S, ⟨δ_γ, hδ_γ⟩, h0, h1, h2⟩ := D.hloops γ
    obtain ⟨δ_p, hδ_p⟩ := D.hp_S_lift
    have hZ_q' : EF.Z_mat *ᵥ (EF.b.betti ℤ 1 q').coeff = ![m.1, m.2, w_S, 1] := by
      rw [hq'_eq]
      exact EF.hZ_betti_any γ m.1 m.2 w_S h0 h1 h2
    have hcVec_q' : EF.cVec M (.of q') = ![(m.1 : ZMod M), (m.2 : ZMod M)] := by
      ext b
      dsimp [cVec]
      rw [EF.b.proBetti_of]
      have hmap : (EF.Z_mat.map (Int.cast : ℤ → ZMod M)) *ᵥ
          (EF.b.betti (ZMod M) 1 q').coeff =
          (Int.castRingHom (ZMod M)) ∘ (EF.Z_mat *ᵥ (EF.b.betti ℤ 1 q').coeff) := by
        ext r
        have he : (EF.b.betti (ZMod M) 1 q').coeff =
            (Int.castRingHom (ZMod M)) ∘ (EF.b.betti ℤ 1 q').coeff := by
          ext w
          rw [Series.coeff_eq, Function.comp_apply, Series.coeff_eq,
            ← EF.b.map_betti (Int.castRingHom (ZMod M)) q', Series.map_apply]
        rw [he]
        exact (RingHom.map_mulVec (Int.castRingHom (ZMod M)) EF.Z_mat
          (EF.b.betti ℤ 1 q').coeff r).symm
      rw [hmap, Function.comp_apply, hZ_q']
      fin_cases b <;> simp
    rw [hcVec_q', hq'_eq, ProPath.of_trans, B_M.tr_trans]
    -- Step 1: transport along `.of γ` via `δ_γ`:
    have hφ_m : φ (m +ᵥ D.u₂) = D.pt2.extend ι₀ :=
      ((isAddQuotientCoveringMap_ellCoverMap ι₀ hω₁ τ hA_τ hB_τ D.hz_S
        D.hx_S).apply_eq_iff_mem_orbit.mpr ⟨m, rfl⟩).trans D.hφ_2
    have htr_γ : B_M.tr (.of γ) (EF.fiberPt2 M v) =
        EF.fiberPt2 M (v + ![(m.1 : ZMod M), (m.2 : ZMod M)]) := by
      set v' := v + ![(m.1 : ZMod M), (m.2 : ZMod M)]
      rw [← hδ_γ, ProPath.of_cast]
      dsimp [fiberPt2]
      rw [finEt_tr_cast_ofEq B_M (.of (δ_γ.map φ)) D.hφ_2.symm hφ_m.symm]
      have hmon := ellDivFinEt_tr_of_map ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S hm δ_γ
        (D.param2_mem_sub M ((v 0).val : ℤ) ((v 1).val : ℤ))
      change B_M.tr (.of (δ_γ.map φ))
          (ellDivFiberPt ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S hm D.u₂
            (D.param2_mem_sub M ((v 0).val : ℤ) ((v 1).val : ℤ))) = _ at hmon
      rw [hmon]
      refine ellDivFiber_ext ?_
      dsimp [fiberPt2]
      rw [ellDivFiberPt_root, ellDivFiberPt_root]
      let z_lhs := (2 * (D.z_S : ℂ) + (((v 0).val : ℤ) : ℂ) * (ω₁ : ℂ) +
        (((v 1).val : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (M : ℂ) +
        (D.u₂.1 + ((m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) - D.u₂.1) / (M : ℂ)
      let z_rhs := (2 * (D.z_S : ℂ) + (((v' 0).val : ℤ) : ℂ) * (ω₁ : ℂ) +
        (((v' 1).val : ℤ) : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (M : ℂ)
      have hdiff_lat : z_lhs - z_rhs ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
        obtain ⟨q₀, hq₀⟩ : (M : ℤ) ∣ (((v 0).val : ℤ) + m.1) - ((v' 0).val : ℤ) := by
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp ?_
          dsimp [v']; push_cast; simp
        obtain ⟨q₁, hq₁⟩ : (M : ℤ) ∣ (((v 1).val : ℤ) + m.2) - ((v' 1).val : ℤ) := by
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp ?_
          dsimp [v']; push_cast; simp
        refine ⟨q₀, q₁, ?_⟩
        have hq₀C : (((v 0).val : ℤ) : ℂ) + (m.1 : ℂ) - (((v' 0).val : ℤ) : ℂ) = (M : ℂ) * (q₀ : ℂ) := by
          exact_mod_cast hq₀
        have hq₁C : (((v 1).val : ℤ) : ℂ) + (m.2 : ℂ) - (((v' 1).val : ℤ) : ℂ) = (M : ℂ) * (q₁ : ℂ) := by
          exact_mod_cast hq₁
        dsimp [z_lhs, z_rhs]
        field_simp [hM_ne]
        linear_combination (ω₁ : ℂ) * hq₀C + ((ω₁ : ℂ) * (τ : ℂ)) * hq₁C
      have heq_z : z_lhs = z_rhs + (z_lhs - z_rhs) := by ring
      change XE ω₁ q z_lhs = XE ω₁ q z_rhs
      rw [heq_z, XE_add_period hω₁ τ z_rhs hdiff_lat]
    rw [htr_γ]
    -- Step 2: transport along `.of D.p_S` via `δ_p`:
    set v' := v + ![(m.1 : ZMod M), (m.2 : ZMod M)]
    rw [← hδ_p, ProPath.of_cast]
    dsimp [fiberPt2, fiberPt3]
    rw [finEt_tr_cast_ofEq B_M (.of (δ_p.map φ)) D.hφ_2.symm D.hφ_3.symm]
    have hmon_p := ellDivFinEt_tr_of_map ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S hm δ_p
      (D.param2_mem_sub M ((v' 0).val : ℤ) ((v' 1).val : ℤ))
    change B_M.tr (.of (δ_p.map φ))
        (ellDivFiberPt ι₀ hω₁ τ hA_τ hB_τ D.hz_S D.hx_S hm D.u₂
          (D.param2_mem_sub M ((v' 0).val : ℤ) ((v' 1).val : ℤ))) = _ at hmon_p
    rw [hmon_p]
    refine ellDivFiber_ext ?_
    dsimp [fiberPt3]
    rw [ellDivFiberPt_root, ellDivFiberPt_root, D.hu₂, D.hu₃]
    congr 1
    field_simp [hM_ne]; ring

/-- **Kummer Shift of `cVec` Under Any `σ : GK K_gauss` Fixing `E(qbar)[M]` Pointwise**:
If `σ` fixes `E(qbar)[M]` pointwise and shifts `D.divPt M` by `(D.torsionHom M u_kum).1`, then for
every ordinary path `q : πpath pt2c pt3c`,
`EF.cVec M (ProPath.galK D.pt2 D.pt3 σ (.of q)) = EF.cVec M (.of q) + u_kum`. -/
theorem cVec_galK_of_fix_torsion (EF : EllipticPeriodFrame D) (M : ℕ) [NeZero M]
    (σ : GK K_gauss)
    (hfix_tors : ∀ T ∈ torsionAddSubgroup
        (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar) M,
      Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
        (σ : GQ).toAlgHom T = T)
    (u_kum : Fin 2 → ZMod M)
    (hdiv_shift : Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
        (σ : GQ).toAlgHom (D.divPt M) = D.divPt M + (D.torsionHom M u_kum).1)
    (q_path : πpath (D.pt2.extend (algebraMap K_gauss ℂ))
      (D.pt3.extend (algebraMap K_gauss ℂ))) :
    EF.cVec M (ProPath.galK D.pt2 D.pt3 σ (.of q_path)) = EF.cVec M (.of q_path) + u_kum := by
  let ι₀ := algebraMap K_gauss ℂ
  let hm : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  let B_M := ellDivFinEt K_gauss D.x_S hω₁ τ hA_τ hB_τ hm
  let hrel := ProPath.galK_rel D.pt2 D.pt3 σ (.of q_path) (galRes_liftGQ (σ : GQ))
  -- Action of `Sol.conj (liftGQ σ)` on `EF.fiberPt2 M 0`:
  have hconj2 : Sol.conj (liftGQ (σ : GQ)) hrel.source (EF.fiberPt2 M 0) =
      EF.fiberPt2 M ((2 : ZMod M) • u_kum) := by
    refine ellDivFiber_ext ?_
    change liftGQ (σ : GQ) (EF.fiberPt2 M 0 _) = _
    dsimp [fiberPt2]
    rw [ellDivFiberPt_root, ellDivFiberPt_root]
    have hq_0 := ellDiv_coords_mem_qbar hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt2 D.u₂ D.hφ_2 hm
      (D.param2_mem_sub M ((0 : ZMod M).val : ℤ) ((0 : ZMod M).val : ℤ))
    have hq_2 := ellDiv_coords_mem_qbar hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt2 D.u₂ D.hφ_2 hm
      (D.param2_mem_sub M ((((2 : ZMod M) • u_kum) 0).val : ℤ)
        ((((2 : ZMod M) • u_kum) 1).val : ℤ))
    have hpt_map : Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
        (σ : GQ).toAlgHom (D.divPt2 M 0 0) =
        D.divPt2 M ((((2 : ZMod M) • u_kum) 0).val : ℤ)
          ((((2 : ZMod M) • u_kum) 1).val : ℤ) := by
      rw [D.divPt2_eq_add_torsionHom M ((((2 : ZMod M) • u_kum) 0).val : ℤ)
          ((((2 : ZMod M) • u_kum) 1).val : ℤ),
        D.divPt2_zero_eq_two_nsmul M, map_nsmul, hdiv_shift, nsmul_add]
      congr 1
      have h2t : (2 : ℕ) • (D.torsionHom M u_kum).1 =
          (D.torsionHom M ((2 : ℕ) • u_kum)).1 := by
        rw [map_nsmul, AddSubgroup.coe_nsmul]
      rw [h2t]
      refine congrArg Subtype.val (congrArg (D.torsionHom M) ?_)
      ext b; fin_cases b <;> simp [two_smul] <;> ring
    have h0_zero : ((0 : ZMod M).val : ℤ) = 0 := by simp
    have hpt_iff := (point_map_liftAnalyticQbarPoint_eq_iff hω₁ τ hA_τ hB_τ (σ : GQ)
      hq_0.1 hq_0.2.1 hq_0.2.2 hq_2.1 hq_2.2.1 hq_2.2.2).mp (by
        simpa only [AnalyticPointData.divPt2, h0_zero] using hpt_map)
    rw [← liftGQ_apply (σ : GQ) ⟨_, hq_0.2.1⟩] at hpt_iff
    exact hpt_iff.1
  -- Action of `Sol.conj (liftGQ σ)` on `EF.fiberPt3 M w` for any `w`:
  have hconj3 : ∀ w : Fin 2 → ZMod M,
      Sol.conj (liftGQ (σ : GQ)) hrel.target (EF.fiberPt3 M w) =
        EF.fiberPt3 M ((3 : ZMod M) • u_kum + w) := by
    intro w
    refine ellDivFiber_ext ?_
    change liftGQ (σ : GQ) (EF.fiberPt3 M w _) = _
    dsimp [fiberPt3]
    rw [ellDivFiberPt_root, ellDivFiberPt_root]
    have hq_w := ellDiv_coords_mem_qbar hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt3 D.u₃ D.hφ_3 hm
      (D.param3_mem_sub M ((w 0).val : ℤ) ((w 1).val : ℤ))
    let w' := (3 : ZMod M) • u_kum + w
    have hq_w' := ellDiv_coords_mem_qbar hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt3 D.u₃ D.hφ_3 hm
      (D.param3_mem_sub M ((w' 0).val : ℤ) ((w' 1).val : ℤ))
    have hpt_map : Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
        (σ : GQ).toAlgHom (D.divPt3 M ((w 0).val : ℤ) ((w 1).val : ℤ)) =
        D.divPt3 M ((w' 0).val : ℤ) ((w' 1).val : ℤ) := by
      rw [D.divPt3_eq_add_torsionHom M ((w 0).val : ℤ) ((w 1).val : ℤ),
        D.divPt3_eq_add_torsionHom M ((w' 0).val : ℤ) ((w' 1).val : ℤ),
        D.divPt3_zero_eq_three_nsmul M, map_add, map_nsmul, hdiv_shift,
        hfix_tors _ (D.torsionHom M _).2, nsmul_add, add_assoc]
      congr 1
      have h3t : (3 : ℕ) • (D.torsionHom M u_kum).1 +
          (D.torsionHom M ![(((w 0).val : ℤ) : ZMod M), (((w 1).val : ℤ) : ZMod M)]).1 =
          (D.torsionHom M ((3 : ℕ) • u_kum +
            ![(((w 0).val : ℤ) : ZMod M), (((w 1).val : ℤ) : ZMod M)])).1 := by
        rw [map_add, map_nsmul, AddSubgroup.coe_add, AddSubgroup.coe_nsmul]
      rw [h3t]
      refine congrArg Subtype.val (congrArg (D.torsionHom M) ?_)
      ext b; fin_cases b <;> dsimp [w'] <;> simp [nsmul_eq_mul]
    have hpt_iff := (point_map_liftAnalyticQbarPoint_eq_iff hω₁ τ hA_τ hB_τ (σ : GQ)
      hq_w.1 hq_w.2.1 hq_w.2.2 hq_w'.1 hq_w'.2.1 hq_w'.2.2).mp (by
        simpa only [AnalyticPointData.divPt3] using hpt_map)
    rw [← liftGQ_apply (σ : GQ) ⟨_, hq_w.2.1⟩] at hpt_iff
    exact hpt_iff.1
  -- Equate transports via `hrel.tr_conj`:
  have htr_eq := hrel.tr_conj B_M (EF.fiberPt2 M 0)
  rw [hconj2, EF.proPath_tr_fiberPt2 M (.of q_path) 0, zero_add,
    EF.proPath_tr_fiberPt2 M (ProPath.galK D.pt2 D.pt3 σ (.of q_path)) ((2 : ZMod M) • u_kum),
    hconj3 (EF.cVec M (.of q_path))] at htr_eq
  have hinj := EF.fiberPt3_injective M htr_eq
  ext b
  have hb := congrFun hinj b
  dsimp at hb ⊢
  linear_combination hb

end EllipticPeriodFrame

/-- `4 × 4` unipotent Heisenberg shift matrix over any commutative ring `R`:
`!![1, 0, 0, u; 0, 1, 0, v; -2 * v, 2 * u, 1, r; 0, 0, 0, 1]`. -/
def heisenberg4 {R : Type*} [CommRing R] (u v r : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, u;
     0, 1, 0, v;
     -2 * v, 2 * u, 1, r;
     0, 0, 0, 1]

@[simp] theorem heisenberg4_zero {R : Type*} [CommRing R] :
    heisenberg4 (0 : R) 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [heisenberg4]

theorem heisenberg4_mul {R : Type*} [CommRing R] (u₁ v₁ r₁ u₂ v₂ r₂ : R) :
    heisenberg4 u₁ v₁ r₁ * heisenberg4 u₂ v₂ r₂ =
      heisenberg4 (u₁ + u₂) (v₁ + v₂) (r₁ + r₂ + 2 * (u₁ * v₂ - v₁ * u₂)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [heisenberg4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem heisenberg4_neg_mul {R : Type*} [CommRing R] (u v r : R) :
    heisenberg4 (-u) (-v) (-r) * heisenberg4 u v r = 1 := by
  rw [heisenberg4_mul]
  convert heisenberg4_zero (R := R) using 2 <;> ring

theorem heisenberg4_center_pow {R : Type*} [CommRing R] (c : R) :
    ∀ m : ℕ, (heisenberg4 (0 : R) 0 c) ^ m = heisenberg4 0 0 ((m : R) * c)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, heisenberg4_center_pow c m, heisenberg4_mul]
    congr 1 <;> push_cast <;> ring

/-- Canonical reduction ring homomorphism `ℤ_[ℓ] →+* ZMod (ellLvl ℓ n)` compatible with
`PadicInt.toZModPow (n + 1)` and `ZHat.mod (ellLvl ℓ n)`. -/
def toZModEllLvl (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) : ℤ_[ℓ] →+* ZMod (ellLvl ℓ n) :=
  (ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ n)) (ZMod (ellLvl ℓ n))).comp
    (PadicInt.toZModPow (n + 1))

theorem toZModEllLvl_comp_proj (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [NeZero ℓ] (n : ℕ) :
    (toZModEllLvl ℓ n).comp (ZHat.proj ⟨ℓ, hℓ.out⟩) = ZHat.mod (ellLvl ℓ n) :=
  ZHat.eq_mod (ellLvl ℓ n) _

theorem padicInt_ext_of_toZModEllLvl {ℓ : ℕ} [Fact ℓ.Prime] {x y : ℤ_[ℓ]}
    (h : ∀ n : ℕ, toZModEllLvl ℓ n x = toZModEllLvl ℓ n y) :
    x = y := by
  refine PadicInt.ext_of_toZModPow.mp fun k ↦ ?_
  cases k with
  | zero =>
    have : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ n =>
    let ψ : ZMod (ellLvl ℓ n) →+* ZMod (ℓ ^ (n + 1)) :=
      ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ n).symm) (ZMod (ℓ ^ (n + 1)))
    have hn := congrArg ψ (h n)
    simpa [toZModEllLvl, ψ] using hn

namespace EllipticPeriodFrame

variable {A B : ℤ}
  [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
  {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
  {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
  {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
  {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
  {D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S}

/-- `ℓ`-adic Galois matrix `N_S(σ) ∈ Matrix (Word α 1) (Word α 1) ℤ_[ℓ]`. -/
def galPadic (EF : EllipticPeriodFrame D) (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (σ : GK K_gauss) :
    Matrix (Word EF.α 1) (Word EF.α 1) ℤ_[ℓ] :=
  (GeneralLinearGroup.map (ZHat.proj ⟨ℓ, hℓ.out⟩) ((EF.frame.vertex 1).gal σ)).val

/-- Projected `4 × 4` `ℓ`-adic Galois matrix `G_S(σ) = Z_S * N_S(σ) * W_S`. -/
def GMat (EF : EllipticPeriodFrame D) (ℓ : ℕ) [Fact ℓ.Prime] (σ : GK K_gauss) :
    Matrix (Fin 4) (Fin 4) ℤ_[ℓ] :=
  (EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) * EF.galPadic ℓ σ *
    (EF.W_mat.map (Int.cast : ℤ → ℤ_[ℓ]))

/-- **`LoopD.DQual` Semi-Conjugacy Theorem**:
For every prime `ℓ` and every `σ ∈ GK K_gauss`, `Z_{S,ℓ} * N_S(σ) = G_S(σ) * Z_{S,ℓ}`, so `G_S`
is a monoid homomorphism `GK K_gauss →* Matrix (Fin 4) (Fin 4) ℤ_[ℓ]`. -/
theorem Z_mul_galPadic (EF : EllipticPeriodFrame D) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (σ : GK K_gauss) :
    (EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) * EF.galPadic ℓ σ =
      EF.GMat ℓ σ * (EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) := by
  let ι₀ := algebraMap K_gauss ℂ
  let p_ℓ : Nat.Primes := ⟨ℓ, hℓ.out⟩
  let e_ℓ := TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt ℓ
  let E_proj : Matrix (Word EF.α 1) (Word EF.α 1) ℤ := 1 - EF.W_mat * EF.Z_mat
  have hZE : EF.Z_mat * E_proj = 0 := by
    dsimp [E_proj]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, EF.hZW, Matrix.one_mul, sub_self]
  have hRPE_zero :
      (EF.R_mat.map ι₀) * (EF.frame.vertex 1).P.val * (E_proj.map (Int.cast : ℤ → ℂ)) = 0 := by
    have hRP' : (EF.R_mat.map ι₀) * (EF.frame.vertex 1).P.val =
        D.periodMat * (EF.Z_mat.map (Int.cast : ℤ → ℂ)) := EF.hRP
    rw [hRP', Matrix.mul_assoc, matrix_map_intCast_mul, hZE]
    ext a w; simp
  have hgal_zero :
      (EF.R_mat.map ι₀) * ((EF.frame.vertex 1).P.val * (EF.galPadic ℓ σ).map e_ℓ) *
        (E_proj.map (Int.cast : ℤ → ℂ)) = 0 := by
    ext a w
    let f_aw : MvPolynomial (Word EF.α 1 × Word EF.α 1) K_gauss :=
      ∑ u : Word EF.α 1, ∑ v : Word EF.α 1,
        C (EF.R_mat a u * (E_proj v w : K_gauss)) * X (u, v)
    have heval : ∀ M : Matrix (Word EF.α 1) (Word EF.α 1) ℂ,
        aeval (fun ij : Word EF.α 1 × Word EF.α 1 ↦ M ij.1 ij.2) f_aw =
          ((EF.R_mat.map ι₀) * M * (E_proj.map (Int.cast : ℤ → ℂ))) a w := by
      intro M
      dsimp [f_aw]
      simp only [map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Matrix.map_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_intCast]; ring
    have hf0 : aeval (fun ij ↦ (EF.frame.vertex 1).P.val ij.1 ij.2) f_aw = 0 := by
      rw [heval, hRPE_zero]; rfl
    have hD := TruthMines.Core.NumberTheory.Transcendence.LoopD.DQual.assembled
      (EF.frame.vertex 1) EF.ready_qual EF.continuous_gal f_aw hf0 p_ℓ e_ℓ σ
    have hmat_eq :
        ((EF.frame.vertex 1).P *
          GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ)) ((EF.frame.vertex 1).gal σ)).val =
        (EF.frame.vertex 1).P.val * (EF.galPadic ℓ σ).map e_ℓ := by
      ext u v; dsimp [galPadic, p_ℓ, Matrix.mul_apply]; simp
    rw [hmat_eq, heval] at hD
    exact hD
  have hPi_cancel :
      (EF.Z_mat.map (Int.cast : ℤ → ℂ)) * ((EF.galPadic ℓ σ).map e_ℓ) *
        (E_proj.map (Int.cast : ℤ → ℂ)) = 0 := by
    have hRP' : (EF.R_mat.map ι₀) * (EF.frame.vertex 1).P.val =
        D.periodMat * (EF.Z_mat.map (Int.cast : ℤ → ℂ)) := EF.hRP
    have h1 : D.periodMat *
        ((EF.Z_mat.map (Int.cast : ℤ → ℂ)) * ((EF.galPadic ℓ σ).map e_ℓ) *
          (E_proj.map (Int.cast : ℤ → ℂ))) = 0 := by
      calc D.periodMat *
            ((EF.Z_mat.map (Int.cast : ℤ → ℂ)) * ((EF.galPadic ℓ σ).map e_ℓ) *
              (E_proj.map (Int.cast : ℤ → ℂ)))
          = (D.periodMat * (EF.Z_mat.map (Int.cast : ℤ → ℂ))) * ((EF.galPadic ℓ σ).map e_ℓ) *
              (E_proj.map (Int.cast : ℤ → ℂ)) := by simp only [Matrix.mul_assoc]
        _ = (EF.R_mat.map ι₀) * ((EF.frame.vertex 1).P.val * (EF.galPadic ℓ σ).map e_ℓ) *
              (E_proj.map (Int.cast : ℤ → ℂ)) := by
              rw [← hRP']; simp only [Matrix.mul_assoc]
        _ = 0 := hgal_zero
    have h2 := congrArg (fun M ↦ D.periodGL⁻¹.val * M) h1
    simpa only [← Matrix.mul_assoc, ← AnalyticPointData.periodGL_val, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_zero] using h2
  have hpadic_zero :
      (EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) * EF.galPadic ℓ σ *
        (E_proj.map (Int.cast : ℤ → ℤ_[ℓ])) = 0 := by
    have hint_map : ∀ {m₁ m₂ : Type} (M : Matrix m₁ m₂ ℤ),
        (M.map (Int.cast : ℤ → ℤ_[ℓ])).map e_ℓ = M.map (Int.cast : ℤ → ℂ) := by
      intro _ _ M; ext i j; simp
    have hm : (((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) * EF.galPadic ℓ σ *
        (E_proj.map (Int.cast : ℤ → ℤ_[ℓ]))).map e_ℓ) = 0 := by
      rw [Matrix.map_mul, Matrix.map_mul, hint_map EF.Z_mat, hint_map E_proj]
      exact hPi_cancel
    refine Matrix.ext fun a w ↦ ?_
    apply TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt_injective ℓ
    simpa using congrFun (congrFun hm a) w
  have hsub :
      (EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) * EF.galPadic ℓ σ -
        EF.GMat ℓ σ * (EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) = 0 := by
    have hE_cast : E_proj.map (Int.cast : ℤ → ℤ_[ℓ]) =
        1 - (EF.W_mat.map (Int.cast : ℤ → ℤ_[ℓ])) * (EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) := by
      ext u v
      simp [E_proj, Matrix.one_apply, Matrix.mul_apply, apply_ite (Int.cast : ℤ → ℤ_[ℓ])]
    rw [hE_cast, Matrix.mul_sub, Matrix.mul_one] at hpadic_zero
    simpa only [GMat, Matrix.mul_assoc] using hpadic_zero
  exact sub_eq_zero.mp hsub

/-- `G_S` as a multiplicative monoid homomorphism `GK K_gauss →* Matrix (Fin 4) (Fin 4) ℤ_[ℓ]`. -/
def GHom (EF : EllipticPeriodFrame D) (ℓ : ℕ) [Fact ℓ.Prime] :
    GK K_gauss →* Matrix (Fin 4) (Fin 4) ℤ_[ℓ] where
  toFun := EF.GMat ℓ
  map_one' := by
    dsimp [GMat, galPadic]
    rw [map_one, map_one, Units.val_one, Matrix.mul_one, matrix_map_intCast_mul, EF.hZW]
    refine Matrix.ext fun a b ↦ ?_
    simp [Matrix.one_apply, apply_ite (Int.cast : ℤ → ℤ_[ℓ])]
  map_mul' σ₁ σ₂ := by
    have hgal_mul : EF.galPadic ℓ (σ₁ * σ₂) = EF.galPadic ℓ σ₁ * EF.galPadic ℓ σ₂ := by
      dsimp [galPadic]; rw [map_mul, map_mul, Units.val_mul]
    calc EF.GMat ℓ (σ₁ * σ₂)
        = ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) * EF.galPadic ℓ σ₁) *
            EF.galPadic ℓ σ₂ * (EF.W_mat.map (Int.cast : ℤ → ℤ_[ℓ])) := by
            dsimp [GMat]; rw [hgal_mul]; simp only [Matrix.mul_assoc]
      _ = EF.GMat ℓ σ₁ * ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) * EF.galPadic ℓ σ₂ *
            (EF.W_mat.map (Int.cast : ℤ → ℤ_[ℓ]))) := by
            rw [EF.Z_mul_galPadic ℓ σ₁]; simp only [Matrix.mul_assoc]
      _ = EF.GMat ℓ σ₁ * EF.GMat ℓ σ₂ := rfl

@[simp] theorem GHom_apply (EF : EllipticPeriodFrame D) (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : GK K_gauss) : EF.GHom ℓ σ = EF.GMat ℓ σ := rfl

/-- Linear `MvPolynomial` entries `Y_{a, b}` representing `(R_S * P_S * W_S)_{a, b}`. -/
def YPoly (EF : EllipticPeriodFrame D) (a b : Fin 4) :
    MvPolynomial (Word EF.α 1 × Word EF.α 1) K_gauss :=
  ∑ u : Word EF.α 1, ∑ v : Word EF.α 1,
    C (EF.R_mat a u * (EF.W_mat v b : K_gauss)) * X (u, v)

theorem aeval_YPoly_matrix (EF : EllipticPeriodFrame D)
    (M : Matrix (Word EF.α 1) (Word EF.α 1) ℂ) (a b : Fin 4) :
    aeval (fun ij : Word EF.α 1 × Word EF.α 1 ↦ M ij.1 ij.2) (EF.YPoly a b) =
      ((EF.R_mat.map (algebraMap K_gauss ℂ)) * M * (EF.W_mat.map (Int.cast : ℤ → ℂ))) a b := by
  dsimp [YPoly]
  simp only [map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_intCast]; ring

theorem aeval_YPoly_P (EF : EllipticPeriodFrame D) (a b : Fin 4) :
    aeval (fun ij ↦ (EF.frame.vertex 1).P.val ij.1 ij.2) (EF.YPoly a b) =
      D.periodMat a b := by
  rw [EF.aeval_YPoly_matrix]
  have hRP' : (EF.R_mat.map (algebraMap K_gauss ℂ)) * (EF.frame.vertex 1).P.val =
      D.periodMat * (EF.Z_mat.map (Int.cast : ℤ → ℂ)) := EF.hRP
  rw [hRP', Matrix.mul_assoc, matrix_map_intCast_mul, EF.hZW]
  have hone : (1 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℂ) = 1 := by
    ext i j; simp [Matrix.one_apply, apply_ite (Int.cast : ℤ → ℂ)]
  rw [hone, Matrix.mul_one]

theorem aeval_YPoly_gal (EF : EllipticPeriodFrame D) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (σ : GK K_gauss) (a b : Fin 4) :
    let e_ℓ := TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt ℓ
    let p_ℓ : Nat.Primes := ⟨ℓ, hℓ.out⟩
    aeval (fun ij ↦
      ((EF.frame.vertex 1).P *
        GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ))
          ((EF.frame.vertex 1).gal σ)).val ij.1 ij.2) (EF.YPoly a b) =
      (D.periodMat * (EF.GHom ℓ σ).map e_ℓ) a b := by
  intro e_ℓ p_ℓ
  rw [EF.aeval_YPoly_matrix]
  have hmat : ((EF.frame.vertex 1).P *
      GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ))
        ((EF.frame.vertex 1).gal σ)).val =
      (EF.frame.vertex 1).P.val * (EF.galPadic ℓ σ).map e_ℓ := by
    ext u v; dsimp [galPadic, p_ℓ]; simp [Matrix.mul_apply]
  have hRP' : (EF.R_mat.map (algebraMap K_gauss ℂ)) * (EF.frame.vertex 1).P.val =
      D.periodMat * (EF.Z_mat.map (Int.cast : ℤ → ℂ)) := EF.hRP
  rw [hmat, ← Matrix.mul_assoc, hRP']
  have hint_Z : EF.Z_mat.map (Int.cast : ℤ → ℂ) =
      (EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])).map e_ℓ := by
    ext i j; simp
  have hint_W : EF.W_mat.map (Int.cast : ℤ → ℂ) =
      (EF.W_mat.map (Int.cast : ℤ → ℤ_[ℓ])).map e_ℓ := by
    ext i j; simp
  rw [hint_Z, hint_W, GHom_apply, GMat, Matrix.map_mul, Matrix.map_mul]
  simp only [Matrix.mul_assoc]

set_option maxHeartbeats 1600000 in
/-- **Exact `4 × 4` Heisenberg Form of `EF.GHom ℓ τ` for Any `τ` Fixing All `ℓ^{n+1}`-Torsion**:
Combining profinite monodromy (`cVec_galK_of_fix_torsion`) on rows `{0, 1}`, augmentation invariance
on row `3`, and `LoopD.DQual.assembled` on the Legendre and quasi-period loop polynomials on row `2`
proves `EF.GHom ℓ τ = heisenberg4 (EF.GHom ℓ τ 0 3) (EF.GHom ℓ τ 1 3) (EF.GHom ℓ τ 2 3)`, together
with exact Kummer characterization of `(EF.GHom ℓ τ 0 3, EF.GHom ℓ τ 1 3)` at every level
`ellLvl ℓ n`. -/
theorem GHom_eq_heisenberg4_of_fix_torsion (EF : EllipticPeriodFrame D)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hΨ_hom : ∀ n : ℕ, (Ψ_an n).toAddMonoidHom = D.torsionHom (ellLvl ℓ n))
    (τ_g : GK K_gauss)
    (hfix : ∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ_g : GQ) = 1) :
    EF.GHom ℓ τ_g =
      heisenberg4 (EF.GHom ℓ τ_g 0 3) (EF.GHom ℓ τ_g 1 3) (EF.GHom ℓ τ_g 2 3) ∧
    (∀ (n : ℕ) (u_n : Fin 2 → ZMod (ellLvl ℓ n)),
      Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
          (τ_g : GQ).toAlgHom (D.divPt (ellLvl ℓ n)) =
        D.divPt (ellLvl ℓ n) + (Ψ_an n u_n).1 →
      toZModEllLvl ℓ n (EF.GHom ℓ τ_g 0 3) = u_n 0 ∧
        toZModEllLvl ℓ n (EF.GHom ℓ τ_g 1 3) = u_n 1) := by
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let p_ℓ : Nat.Primes := ⟨ℓ, hℓ.out⟩
  let e_ℓ := TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt ℓ
  -- Torsion pointwise-fixation at every level `n`:
  have hfix_pt : ∀ (n : ℕ) (T : (Affine.baseChange E.toAffine qbar).Point),
      T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) →
      Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom T = T := by
    intro n T hT
    obtain ⟨v, hv⟩ := (Ψ_an n).surjective ⟨T, hT⟩
    have hv1 : (Ψ_an n v).1 = T := congrArg Subtype.val hv
    rw [← hv1]
    apply (galoisTorsionRep_mulVec_iff (Ψ_an n) (τ_g : GQ) v v).mp
    rw [hfix n, Units.val_one, Matrix.one_mulVec]
  -- Existence of Kummer vector `u_kum n` at every level `n`:
  have hex_kum : ∀ n : ℕ, ∃ u_n : Fin 2 → ZMod (ellLvl ℓ n),
      Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D.divPt (ellLvl ℓ n)) =
        D.divPt (ellLvl ℓ n) + (D.torsionHom (ellLvl ℓ n) u_n).1 := by
    intro n
    let T_n := Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D.divPt (ellLvl ℓ n)) -
      D.divPt (ellLvl ℓ n)
    have hTn : T_n ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) := by
      change (ellLvl ℓ n) • T_n = 0
      have h1 : (ellLvl ℓ n) • Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom
          (D.divPt (ellLvl ℓ n)) = (ellLvl ℓ n) • D.divPt (ellLvl ℓ n) := by
        rw [← map_nsmul, D.nsmul_divPt, point_map_toBaseChangePoint E (τ_g : GQ).toAlgHom S]
      have hsplit : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D.divPt (ellLvl ℓ n)) =
          T_n + D.divPt (ellLvl ℓ n) := by dsimp [T_n]; abel
      have h2 := congrArg (fun X ↦ (ellLvl ℓ n) • X) hsplit
      rw [nsmul_add, h1] at h2
      exact add_right_cancel (h2.symm.trans (zero_add _).symm)
    let u_n := (Ψ_an n).symm ⟨T_n, hTn⟩
    refine ⟨u_n, ?_⟩
    have hΨu : (D.torsionHom (ellLvl ℓ n) u_n).1 = T_n := by
      have hc : Ψ_an n u_n = D.torsionHom (ellLvl ℓ n) u_n :=
        DFunLike.congr_fun (hΨ_hom n) u_n
      rw [← hc]
      exact congrArg Subtype.val ((Ψ_an n).apply_symm_apply ⟨T_n, hTn⟩)
    rw [hΨu]; dsimp [T_n]; abel
  -- Mod-`ellLvl ℓ n` evaluation of rows `0` and `1` of `EF.GHom ℓ τ_g`:
  have hmod_rows01 : ∀ (n : ℕ) (u_n : Fin 2 → ZMod (ellLvl ℓ n)),
      Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D.divPt (ellLvl ℓ n)) =
        D.divPt (ellLvl ℓ n) + (D.torsionHom (ellLvl ℓ n) u_n).1 →
      (∀ b : Fin 2,
        toZModEllLvl ℓ n (EF.GHom ℓ τ_g ⟨b.1, by omega⟩ 0) = (![1, 0] : Fin 2 → ZMod (ellLvl ℓ n)) b ∧
        toZModEllLvl ℓ n (EF.GHom ℓ τ_g ⟨b.1, by omega⟩ 1) = (![0, 1] : Fin 2 → ZMod (ellLvl ℓ n)) b ∧
        toZModEllLvl ℓ n (EF.GHom ℓ τ_g ⟨b.1, by omega⟩ 2) = 0 ∧
        toZModEllLvl ℓ n (EF.GHom ℓ τ_g ⟨b.1, by omega⟩ 3) = u_n b) := by
    intro n u_n hu_n b
    let M := ellLvl ℓ n
    have hmap_G : (EF.GHom ℓ τ_g).map (toZModEllLvl ℓ n) =
        (EF.Z_mat.map (Int.cast : ℤ → ZMod M)) *
          (GeneralLinearGroup.map (ZHat.mod M) ((EF.frame.vertex 1).gal τ_g)).val *
          (EF.W_mat.map (Int.cast : ℤ → ZMod M)) := by
      rw [GHom_apply, GMat, Matrix.map_mul, Matrix.map_mul]
      congr 1
      · congr 1
        · ext r w; simp
        · ext u v
          change toZModEllLvl ℓ n (ZHat.proj p_ℓ (((EF.frame.vertex 1).gal τ_g).val u v)) =
            ZHat.mod M (((EF.frame.vertex 1).gal τ_g).val u v)
          exact DFunLike.congr_fun (toZModEllLvl_comp_proj ℓ n) _
      · ext w j; simp
    let N_mod := (GeneralLinearGroup.map (ZHat.mod M) ((EF.frame.vertex 1).gal τ_g)).val
    let Z_mod := EF.Z_mat.map (Int.cast : ℤ → ZMod M)
    have hpath_row : ∀ (q_path : πpath (D.pt2.extend (algebraMap K_gauss ℂ))
          (D.pt3.extend (algebraMap K_gauss ℂ))) (a₀ a₁ a₂ : ℤ),
        EF.Z_mat *ᵥ (EF.b.betti ℤ 1 q_path).coeff = ![a₀, a₁, a₂, 1] →
        (Z_mod *ᵥ (N_mod *ᵥ (Int.cast ∘ (EF.b.betti ℤ 1 q_path).coeff)))
          ⟨b.1, by omega⟩ =
          (![(a₀ : ZMod M), (a₁ : ZMod M)] : Fin 2 → ZMod M) b + u_n b := by
      intro q_path a₀ a₁ a₂ hZq
      have hfn_eq : (Int.cast ∘ (EF.b.betti ℤ 1 q_path).coeff : Word EF.α 1 → ZMod M) =
          (EF.b.proBetti (ZMod M) 1 (.of q_path)).coeff := by
        rw [EF.b.proBetti_of]
        ext w
        rw [Function.comp_apply, Series.coeff_eq, Series.coeff_eq,
          ← EF.b.map_betti (Int.castRingHom (ZMod M)) q_path, Series.map_apply]
        rfl
      have hN_act : N_mod *ᵥ (EF.b.proBetti (ZMod M) 1 (.of q_path)).coeff =
          (EF.b.proBetti (ZMod M) 1 (ProPath.galK D.pt2 D.pt3 τ_g (.of q_path))).coeff :=
        EF.b.map_gal_proBetti 1 D.pt2 D.pt3 (ZHat.continuous_mod M) τ_g (.of q_path)
      rw [hfn_eq, hN_act]
      have hc_gal := congrFun (EF.cVec_galK_of_fix_torsion M τ_g (hfix_pt n) u_n hu_n q_path) b
      dsimp [cVec] at hc_gal
      rw [hc_gal]
      congr 1
      rw [← hfn_eq]
      have hmap_Z : (Z_mod *ᵥ (Int.cast ∘ (EF.b.betti ℤ 1 q_path).coeff)) =
          (Int.castRingHom (ZMod M)) ∘ (EF.Z_mat *ᵥ (EF.b.betti ℤ 1 q_path).coeff) := by
        ext r
        exact (RingHom.map_mulVec (Int.castRingHom (ZMod M)) EF.Z_mat
          (EF.b.betti ℤ 1 q_path).coeff r).symm
      rw [hmap_Z, Function.comp_apply, hZq]
      fin_cases b <;> simp
    have hp := hpath_row D.p_S 0 0 0 EF.hZ_betti_p
    have hres := hpath_row (EF.γ_res.trans D.p_S) 0 0 1 EF.hZ_betti_res
    have hγ₁ := hpath_row (D.γ₁.trans D.p_S) 1 0 EF.w₁ EF.hZ_betti_γ₁
    have hγ₂ := hpath_row (D.γ₂.trans D.p_S) 0 1 EF.w₂ EF.hZ_betti_γ₂
    have hcol_eval : ∀ j : Fin 4,
        toZModEllLvl ℓ n (EF.GHom ℓ τ_g ⟨b.1, by omega⟩ j) =
          (Z_mod *ᵥ (N_mod *ᵥ (fun w ↦ (EF.W_mat w j : ZMod M)))) ⟨b.1, by omega⟩ := by
      intro j
      have h := congrFun (congrFun hmap_G ⟨b.1, by omega⟩) j
      rw [Matrix.map_apply] at h
      rw [h]
      dsimp [Z_mod, N_mod, Matrix.mulVec, dotProduct]
      simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcol_eval 0]
      have hw0 : (fun w ↦ (EF.W_mat w 0 : ZMod M)) =
          ((Int.cast ∘ (EF.b.betti ℤ 1 (D.γ₁.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) -
          (EF.w₁ : ZMod M) •
            ((Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
              (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) := by
        ext w; simp [EF.hW_col0 w]
      rw [hw0, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      erw [hγ₁, hp, hres]
      fin_cases b <;> simp
    · rw [hcol_eval 1]
      have hw1 : (fun w ↦ (EF.W_mat w 1 : ZMod M)) =
          ((Int.cast ∘ (EF.b.betti ℤ 1 (D.γ₂.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) -
          (EF.w₂ : ZMod M) •
            ((Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
              (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) := by
        ext w; simp [EF.hW_col1 w]
      rw [hw1, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      erw [hγ₂, hp, hres]
      fin_cases b <;> simp
    · rw [hcol_eval 2]
      have hw2 : (fun w ↦ (EF.W_mat w 2 : ZMod M)) =
          (Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff) := by
        ext w; simp [EF.hW_col2 w]
      rw [hw2, Matrix.mulVec_sub, Matrix.mulVec_sub]
      simp only [Pi.sub_apply]
      erw [hres, hp]
      fin_cases b <;> simp
    · rw [hcol_eval 3]
      have hw3 : (fun w ↦ (EF.W_mat w 3 : ZMod M)) =
          (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff) := by
        ext w; simp [EF.hW_col3 w]
      rw [hw3]
      erw [hp]
      fin_cases b <;> simp
  -- Deduce rows `0` and `1` of `EF.GHom ℓ τ_g` in `ℤ_[ℓ]`:
  have hG00 : EF.GHom ℓ τ_g 0 0 = 1 :=
    padicInt_ext_of_toZModEllLvl fun n ↦ by
      obtain ⟨u_n, hu_n⟩ := hex_kum n
      simpa using (hmod_rows01 n u_n hu_n 0).1
  have hG01 : EF.GHom ℓ τ_g 0 1 = 0 :=
    padicInt_ext_of_toZModEllLvl fun n ↦ by
      obtain ⟨u_n, hu_n⟩ := hex_kum n
      simpa using (hmod_rows01 n u_n hu_n 0).2.1
  have hG02 : EF.GHom ℓ τ_g 0 2 = 0 :=
    padicInt_ext_of_toZModEllLvl fun n ↦ by
      obtain ⟨u_n, hu_n⟩ := hex_kum n
      simpa using (hmod_rows01 n u_n hu_n 0).2.2.1
  have hG10 : EF.GHom ℓ τ_g 1 0 = 0 :=
    padicInt_ext_of_toZModEllLvl fun n ↦ by
      obtain ⟨u_n, hu_n⟩ := hex_kum n
      simpa using (hmod_rows01 n u_n hu_n 1).1
  have hG11 : EF.GHom ℓ τ_g 1 1 = 1 :=
    padicInt_ext_of_toZModEllLvl fun n ↦ by
      obtain ⟨u_n, hu_n⟩ := hex_kum n
      simpa using (hmod_rows01 n u_n hu_n 1).2.1
  have hG12 : EF.GHom ℓ τ_g 1 2 = 0 :=
    padicInt_ext_of_toZModEllLvl fun n ↦ by
      obtain ⟨u_n, hu_n⟩ := hex_kum n
      simpa using (hmod_rows01 n u_n hu_n 1).2.2.1
  -- Row `3` of `EF.GHom ℓ τ_g` in `ℤ_[ℓ]` by augmentation invariance:
  have hrow3_path : ∀ q_path : πpath (D.pt2.extend (algebraMap K_gauss ℂ))
        (D.pt3.extend (algebraMap K_gauss ℂ)),
      ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
        (EF.galPadic ℓ τ_g *ᵥ (Int.cast ∘ (EF.b.betti ℤ 1 q_path).coeff))) 3 = 1 := by
    intro q_path
    have hfn : (Int.cast ∘ (EF.b.betti ℤ 1 q_path).coeff : Word EF.α 1 → ℤ_[ℓ]) =
        (EF.b.proBetti ℤ_[ℓ] 1 (.of q_path)).coeff := by
      rw [EF.b.proBetti_of]
      ext w
      rw [Function.comp_apply, Series.coeff_eq, Series.coeff_eq,
        ← EF.b.map_betti (Int.castRingHom ℤ_[ℓ]) q_path, Series.map_apply]
      rfl
    rw [hfn]
    have hact : EF.galPadic ℓ τ_g *ᵥ (EF.b.proBetti ℤ_[ℓ] 1 (.of q_path)).coeff =
        (EF.b.proBetti ℤ_[ℓ] 1 (ProPath.galK D.pt2 D.pt3 τ_g (.of q_path))).coeff :=
      EF.b.map_gal_proBetti 1 D.pt2 D.pt3 (ZHat.continuous_proj p_ℓ) τ_g (.of q_path)
    rw [hact]
    dsimp [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (wordEmpty EF.α)]
    · rw [EF.hZ_row3 (wordEmpty EF.α), word1Elim_empty, Int.cast_one, one_mul,
        Series.coeff_eq]
      exact EF.b.aug_proBetti (R := ℤ_[ℓ]) (n := 1) _
    · intro w _ hw_ne
      rcases word1_cases w with rfl | ⟨i, rfl⟩
      · exact (hw_ne rfl).elim
      · simp [EF.hZ_row3 (wordSingle i)]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hG3 : ∀ j : Fin 4, EF.GHom ℓ τ_g 3 j = (![0, 0, 0, 1] : Fin 4 → ℤ_[ℓ]) j := by
    intro j
    have hcol : EF.GHom ℓ τ_g 3 j =
        ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
          (EF.galPadic ℓ τ_g *ᵥ (fun w ↦ (EF.W_mat w j : ℤ_[ℓ])))) 3 := by
      rw [GHom_apply, GMat]
      dsimp [Matrix.mulVec, dotProduct]
      simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hcol]
    fin_cases j
    · change ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
          (EF.galPadic ℓ τ_g *ᵥ (fun w ↦ (EF.W_mat w 0 : ℤ_[ℓ])))) 3 = 0
      have hw0 : (fun w ↦ (EF.W_mat w 0 : ℤ_[ℓ])) =
          ((Int.cast ∘ (EF.b.betti ℤ 1 (D.γ₁.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) -
          (EF.w₁ : ℤ_[ℓ]) •
            ((Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
              (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) := by
        ext w; simp [EF.hW_col0 w]
      rw [hw0, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hrow3_path]
      ring
    · change ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
          (EF.galPadic ℓ τ_g *ᵥ (fun w ↦ (EF.W_mat w 1 : ℤ_[ℓ])))) 3 = 0
      have hw1 : (fun w ↦ (EF.W_mat w 1 : ℤ_[ℓ])) =
          ((Int.cast ∘ (EF.b.betti ℤ 1 (D.γ₂.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) -
          (EF.w₂ : ℤ_[ℓ]) •
            ((Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
              (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) := by
        ext w; simp [EF.hW_col1 w]
      rw [hw1, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hrow3_path]
      ring
    · change ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
          (EF.galPadic ℓ τ_g *ᵥ (fun w ↦ (EF.W_mat w 2 : ℤ_[ℓ])))) 3 = 0
      have hw2 : (fun w ↦ (EF.W_mat w 2 : ℤ_[ℓ])) =
          (Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff) := by
        ext w; simp [EF.hW_col2 w]
      rw [hw2, Matrix.mulVec_sub, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, hrow3_path, sub_self]
    · change ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
          (EF.galPadic ℓ τ_g *ᵥ (fun w ↦ (EF.W_mat w 3 : ℤ_[ℓ])))) 3 = 1
      have hw3 : (fun w ↦ (EF.W_mat w 3 : ℤ_[ℓ])) =
          (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff) := by
        ext w; simp [EF.hW_col3 w]
      rw [hw3]; exact hrow3_path D.p_S
  -- Row `2` of `EF.GHom ℓ τ_g` via `LoopD.DQual.assembled`:
  have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  set u_g : ℤ_[ℓ] := EF.GHom ℓ τ_g 0 3
  set v_g : ℤ_[ℓ] := EF.GHom ℓ τ_g 1 3
  set r_g : ℤ_[ℓ] := EF.GHom ℓ τ_g 2 3
  -- 1. Legendre relation gives `EF.GHom ℓ τ_g 2 2 = 1`:
  let F_leg : MvPolynomial (Word EF.α 1 × Word EF.α 1) K_gauss :=
    EF.YPoly 0 0 * EF.YPoly 1 1 - EF.YPoly 0 1 * EF.YPoly 1 0 - EF.YPoly 2 2
  have hF_leg0 : aeval (fun ij ↦ (EF.frame.vertex 1).P.val ij.1 ij.2) F_leg = 0 := by
    dsimp [F_leg]
    simp only [map_sub, map_mul, EF.aeval_YPoly_P]
    simp only [AnalyticPointData.periodMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [D.hlegendre, sub_self]
  have hF_leg_gal :
      aeval (fun ij ↦
        ((EF.frame.vertex 1).P *
          GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj ⟨ℓ, hℓ.out⟩))
            ((EF.frame.vertex 1).gal τ_g)).val ij.1 ij.2)
        (EF.YPoly 0 0 * EF.YPoly 1 1 - EF.YPoly 0 1 * EF.YPoly 1 0 - EF.YPoly 2 2) = 0 :=
    TruthMines.Core.NumberTheory.Transcendence.LoopD.DQual.assembled
      (EF.frame.vertex 1) EF.ready_qual EF.continuous_gal F_leg hF_leg0 ⟨ℓ, hℓ.out⟩ e_ℓ τ_g
  rw [map_sub, map_sub, map_mul, map_mul,
    EF.aeval_YPoly_gal ℓ τ_g 0 0, EF.aeval_YPoly_gal ℓ τ_g 1 1,
    EF.aeval_YPoly_gal ℓ τ_g 0 1, EF.aeval_YPoly_gal ℓ τ_g 1 0,
    EF.aeval_YPoly_gal ℓ τ_g 2 2] at hF_leg_gal
  have hG22 : EF.GHom ℓ τ_g 2 2 = 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply,
      AnalyticPointData.periodMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hF_leg_gal
    rw [hG00, hG01, hG02, hG10, hG11, hG12, hG3 0, hG3 1, hG3 2] at hF_leg_gal
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, map_one, mul_zero, zero_mul, mul_one, add_zero, zero_add] at hF_leg_gal
    have h1 : (2 * Real.pi * I) * (1 - e_ℓ (EF.GHom ℓ τ_g 2 2)) = 0 := by
      linear_combination hF_leg_gal - D.hlegendre
    have h2 : e_ℓ (EF.GHom ℓ τ_g 2 2) = e_ℓ 1 := by
      rw [map_one]; exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h2pi_ne)).symm
    exact TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt_injective ℓ h2
  -- 2. Quasi-period loop relations give `EF.GHom ℓ τ_g 2 0 = -2 * v_g` and `EF.GHom ℓ τ_g 2 1 = 2 * u_g`:
  let F_loop (a : Fin 2) : MvPolynomial (Word EF.α 1 × Word EF.α 1) K_gauss :=
    EF.YPoly 2 ⟨a.1, by omega⟩ +
      C (2 : K_gauss) * (EF.YPoly 1 3 + C (D.lam_S : K_gauss) * EF.YPoly 3 3) *
        EF.YPoly 0 ⟨a.1, by omega⟩ -
      C (2 : K_gauss) * EF.YPoly 0 3 * EF.YPoly 1 ⟨a.1, by omega⟩
  have hF_loop0 : ∀ a : Fin 2,
      aeval (fun ij ↦ (EF.frame.vertex 1).P.val ij.1 ij.2) (F_loop a) = 0 := by
    intro a
    fin_cases a <;>
    · dsimp [F_loop]
      simp only [map_sub, map_add, map_mul, aeval_C, EF.aeval_YPoly_P, map_ofNat, map_ratCast]
      simp only [AnalyticPointData.periodMat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
  have hG20 : EF.GHom ℓ τ_g 2 0 = -2 * v_g := by
    have hD0 :
        aeval (fun ij ↦
          ((EF.frame.vertex 1).P *
            GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj ⟨ℓ, hℓ.out⟩))
              ((EF.frame.vertex 1).gal τ_g)).val ij.1 ij.2)
          (EF.YPoly 2 0 +
            C (2 : K_gauss) * (EF.YPoly 1 3 + C (D.lam_S : K_gauss) * EF.YPoly 3 3) *
              EF.YPoly 0 0 -
            C (2 : K_gauss) * EF.YPoly 0 3 * EF.YPoly 1 0) = 0 :=
      TruthMines.Core.NumberTheory.Transcendence.LoopD.DQual.assembled
        (EF.frame.vertex 1) EF.ready_qual EF.continuous_gal (F_loop 0) (hF_loop0 0)
        ⟨ℓ, hℓ.out⟩ e_ℓ τ_g
    rw [map_sub, map_add, map_mul, map_mul, map_mul, map_add, map_mul, map_mul,
      aeval_C, aeval_C,
      EF.aeval_YPoly_gal ℓ τ_g 2 0, EF.aeval_YPoly_gal ℓ τ_g 1 3,
      EF.aeval_YPoly_gal ℓ τ_g 3 3, EF.aeval_YPoly_gal ℓ τ_g 0 0,
      EF.aeval_YPoly_gal ℓ τ_g 0 3, EF.aeval_YPoly_gal ℓ τ_g 1 0] at hD0
    simp only [map_ofNat, map_ratCast, Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply,
      AnalyticPointData.periodMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val] at hD0
    rw [hG00, hG10, hG3 0, hG3 3] at hD0
    simp only [Matrix.cons_val_zero, Matrix.cons_val,
      map_zero, map_one, mul_zero, zero_mul, mul_one, add_zero, zero_add] at hD0
    have h1 : (2 * Real.pi * I) * (e_ℓ (EF.GHom ℓ τ_g 2 0) + 2 * e_ℓ v_g) = 0 := by
      have hleg := D.hlegendre
      dsimp -zeta only [u_g, v_g, e_ℓ]
      linear_combination hD0 - (2 * e_ℓ v_g) * hleg
    have h2 : e_ℓ (EF.GHom ℓ τ_g 2 0) = e_ℓ (-2 * v_g) := by
      rw [map_mul, map_neg, map_ofNat]
      have h0 := (mul_eq_zero.mp h1).resolve_left h2pi_ne
      linear_combination h0
    exact TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt_injective ℓ h2
  have hG21 : EF.GHom ℓ τ_g 2 1 = 2 * u_g := by
    have hD1 :
        aeval (fun ij ↦
          ((EF.frame.vertex 1).P *
            GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj ⟨ℓ, hℓ.out⟩))
              ((EF.frame.vertex 1).gal τ_g)).val ij.1 ij.2)
          (EF.YPoly 2 1 +
            C (2 : K_gauss) * (EF.YPoly 1 3 + C (D.lam_S : K_gauss) * EF.YPoly 3 3) *
              EF.YPoly 0 1 -
            C (2 : K_gauss) * EF.YPoly 0 3 * EF.YPoly 1 1) = 0 :=
      TruthMines.Core.NumberTheory.Transcendence.LoopD.DQual.assembled
        (EF.frame.vertex 1) EF.ready_qual EF.continuous_gal (F_loop 1) (hF_loop0 1)
        ⟨ℓ, hℓ.out⟩ e_ℓ τ_g
    rw [map_sub, map_add, map_mul, map_mul, map_mul, map_add, map_mul, map_mul,
      aeval_C, aeval_C,
      EF.aeval_YPoly_gal ℓ τ_g 2 1, EF.aeval_YPoly_gal ℓ τ_g 1 3,
      EF.aeval_YPoly_gal ℓ τ_g 3 3, EF.aeval_YPoly_gal ℓ τ_g 0 1,
      EF.aeval_YPoly_gal ℓ τ_g 0 3, EF.aeval_YPoly_gal ℓ τ_g 1 1] at hD1
    simp only [map_ofNat, map_ratCast, Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply,
      AnalyticPointData.periodMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hD1
    rw [hG01, hG11, hG3 1, hG3 3] at hD1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, map_one, mul_zero, zero_mul, mul_one, add_zero, zero_add] at hD1
    have h1 : (2 * Real.pi * I) * (e_ℓ (EF.GHom ℓ τ_g 2 1) - 2 * e_ℓ u_g) = 0 := by
      have hleg := D.hlegendre
      dsimp -zeta only [u_g, v_g, e_ℓ]
      linear_combination hD1 + (2 * e_ℓ u_g) * hleg
    have h2 : e_ℓ (EF.GHom ℓ τ_g 2 1) = e_ℓ (2 * u_g) := by
      rw [map_mul, map_ofNat]
      have h0 := (mul_eq_zero.mp h1).resolve_left h2pi_ne
      linear_combination h0
    exact TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt_injective ℓ h2
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [heisenberg4, u_g, v_g, r_g, hG00, hG01, hG02, hG10, hG11, hG12,
        hG20, hG21, hG22, hG3 0, hG3 1, hG3 2, hG3 3]
  · intro n u_n hu_n
    have hc : (Ψ_an n u_n).1 = (D.torsionHom (ellLvl ℓ n) u_n).1 :=
      congrArg Subtype.val (DFunLike.congr_fun (hΨ_hom n) u_n)
    rw [hc] at hu_n
    exact ⟨(hmod_rows01 n u_n hu_n 0).2.2.2, (hmod_rows01 n u_n hu_n 1).2.2.2⟩

/-- **Central Heisenberg Power Action of `γ_heis ^ m`**:
When `τ₁, τ₀ ∈ GK K_gauss` both fix `E(qbar)[ellLvl ℓ n]` for all `n : ℕ` and
`γ_heis = τ₁ * τ₀ * τ₁⁻¹ * τ₀⁻¹`, for every `m : ℕ`:
`EF.GHom ℓ (γ_heis ^ m) = heisenberg4 0 0 (4 * (m : ℤ_[ℓ]) * (u₁ * v₀ - v₁ * u₀))`
where `u_k = EF.GHom ℓ τ_k 0 3` and `v_k = EF.GHom ℓ τ_k 1 3`. -/
theorem GHom_heisenberg_pow (EF : EllipticPeriodFrame D)
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hΨ_hom : ∀ n : ℕ, (Ψ_an n).toAddMonoidHom = D.torsionHom (ellLvl ℓ n))
    {τ₁ τ₀ γ_heis : GK K_gauss}
    (hγ : γ_heis = τ₁ * τ₀ * τ₁⁻¹ * τ₀⁻¹)
    (hfix₁ : ∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ₁ : GQ) = 1)
    (hfix₀ : ∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ₀ : GQ) = 1)
    (m : ℕ) :
    let u₁ := EF.GHom ℓ τ₁ 0 3
    let v₁ := EF.GHom ℓ τ₁ 1 3
    let u₀ := EF.GHom ℓ τ₀ 0 3
    let v₀ := EF.GHom ℓ τ₀ 1 3
    EF.GHom ℓ (γ_heis ^ m) =
      heisenberg4 0 0 (4 * (m : ℤ_[ℓ]) * (u₁ * v₀ - v₁ * u₀)) := by
  intro u₁ v₁ u₀ v₀
  set r₁ := EF.GHom ℓ τ₁ 2 3
  set r₀ := EF.GHom ℓ τ₀ 2 3
  have h1 := (EF.GHom_eq_heisenberg4_of_fix_torsion ℓ Ψ_an hΨ_hom τ₁ hfix₁).1
  have h0 := (EF.GHom_eq_heisenberg4_of_fix_torsion ℓ Ψ_an hΨ_hom τ₀ hfix₀).1
  change EF.GHom ℓ τ₁ = heisenberg4 u₁ v₁ r₁ at h1
  change EF.GHom ℓ τ₀ = heisenberg4 u₀ v₀ r₀ at h0
  have h1_inv : EF.GHom ℓ τ₁⁻¹ = heisenberg4 (-u₁) (-v₁) (-r₁) := by
    have hmul : EF.GHom ℓ τ₁ * EF.GHom ℓ τ₁⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    calc EF.GHom ℓ τ₁⁻¹
        = (heisenberg4 (-u₁) (-v₁) (-r₁) * EF.GHom ℓ τ₁) * EF.GHom ℓ τ₁⁻¹ := by
          rw [h1, heisenberg4_neg_mul, Matrix.one_mul]
      _ = heisenberg4 (-u₁) (-v₁) (-r₁) * (EF.GHom ℓ τ₁ * EF.GHom ℓ τ₁⁻¹) :=
          Matrix.mul_assoc _ _ _
      _ = heisenberg4 (-u₁) (-v₁) (-r₁) := by rw [hmul, Matrix.mul_one]
  have h0_inv : EF.GHom ℓ τ₀⁻¹ = heisenberg4 (-u₀) (-v₀) (-r₀) := by
    have hmul : EF.GHom ℓ τ₀ * EF.GHom ℓ τ₀⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    calc EF.GHom ℓ τ₀⁻¹
        = (heisenberg4 (-u₀) (-v₀) (-r₀) * EF.GHom ℓ τ₀) * EF.GHom ℓ τ₀⁻¹ := by
          rw [h0, heisenberg4_neg_mul, Matrix.one_mul]
      _ = heisenberg4 (-u₀) (-v₀) (-r₀) * (EF.GHom ℓ τ₀ * EF.GHom ℓ τ₀⁻¹) :=
          Matrix.mul_assoc _ _ _
      _ = heisenberg4 (-u₀) (-v₀) (-r₀) := by rw [hmul, Matrix.mul_one]
  have hcomm : EF.GHom ℓ γ_heis = heisenberg4 0 0 (4 * (u₁ * v₀ - v₁ * u₀)) := by
    rw [hγ, map_mul, map_mul, map_mul, h1, h0, h1_inv, h0_inv,
      heisenberg4_mul, heisenberg4_mul, heisenberg4_mul]
    congr 1 <;> ring
  rw [map_pow, hcomm, heisenberg4_center_pow]
  congr 1; ring

end EllipticPeriodFrame

/-- **Multiplicative-Group `𝔾_m` PathFrame With Double-Commutator Galois Triviality**:
For any positive rational `r_val : ℚ` (`0 < r_val`), constructs a `Drive.Vertex K_gauss (Word Unit 1)`
which is `Ready False`, has `Continuous gal`, carries `Real.log r_val` in entry `(GM.letter, GM.empty)`
of its comparison matrix, and acts trivially (`= 1` in `GL (Word Unit 1) ZHat`) on any 2-step
commutator power `γ_heis ^ m` (`τ₁ = [g₁, σ₁]`, `τ₀ = [g₀, σ₁]`, `γ_heis = [τ₁, τ₀]`). -/
theorem exists_gm_log_vertex_trivial_on_double_commutator
    (r_val : ℚ) (hr_pos : 0 < r_val) :
    ∃ V_gm : Drive.Vertex K_gauss (Word Unit 1),
      V_gm.Ready False ∧
      Continuous V_gm.gal ∧
      V_gm.P.val GM.letter GM.empty = (Real.log (r_val : ℝ) : ℂ) ∧
      ∀ {g₁ g₀ σ₁ τ₁ τ₀ γ_heis : GK K_gauss},
        τ₁ = g₁ * σ₁ * g₁⁻¹ * σ₁⁻¹ →
        τ₀ = g₀ * σ₁ * g₀⁻¹ * σ₁⁻¹ →
        γ_heis = τ₁ * τ₀ * τ₁⁻¹ * τ₀⁻¹ →
        ∀ m : ℕ, V_gm.gal (γ_heis ^ m) = 1 := by
  have hr_real_pos : (0 : ℝ) < (r_val : ℝ) := Rat.cast_pos.mpr hr_pos
  let L_gm : PadicLogarithms.LogData K_gauss Unit :=
    { alpha := fun _ ↦ (r_val : qbar)
      mem := fun _ ↦ by
        simp
      ell := fun _ ↦ (Real.log (r_val : ℝ) : ℂ)
      exp_ell := fun _ ↦ by
        rw [← Complex.ofReal_exp, Real.exp_log hr_real_pos]
        simp }
  have h1_zero : L_gm.alpha () = 1 → L_gm.ell () = 0 := by
    intro h1
    have hC : (r_val : ℂ) = 1 := by simp [L_gm] at h1; exact_mod_cast h1
    have hR : (r_val : ℝ) = 1 := by exact_mod_cast hC
    dsimp [L_gm]; rw [hR, Real.log_one, Complex.ofReal_zero]
  obtain ⟨F_gm, _, _, _, hP_gm, hgal_gm⟩ := GM.exists_frame L_gm () h1_zero
  let V_gm : Drive.Vertex K_gauss (Word Unit 1) := F_gm.vertex 1
  have hReady : V_gm.Ready False :=
    CoverReady.ready dense_K_gauss (Cover.unit (GM.line K_gauss)) F_gm 1
  have hCont : Continuous V_gm.gal :=
    F_gm.b.continuous_gal 1 F_gm.x F_gm.y
  have hP_entry : V_gm.P.val GM.letter GM.empty = (Real.log (r_val : ℝ) : ℂ) := by
    dsimp [V_gm]
    rw [hP_gm, GM.matrix_apply, GM.wordEquiv_symm_letter, GM.wordEquiv_symm_empty]
    rfl
  refine ⟨V_gm, hReady, hCont, hP_entry, ?_⟩
  intro g₁ g₀ σ₁ τ₁ τ₀ γ_heis hτ₁ hτ₀ hγ m
  suffices hγ1 : V_gm.gal γ_heis = 1 by
    rw [map_pow, hγ1, one_pow]
  apply Units.ext
  refine Matrix.ext fun u v ↦ ?_
  refine ZHat.eq_of_mod fun n _ ↦ ?_
  have hmod_mat : ∀ σ : GK K_gauss,
      (V_gm.gal σ).val.map (ZHat.mod n) =
        Matrix.reindex GM.wordEquiv GM.wordEquiv !![(modCyc n σ).val, L_gm.kum n σ (); 0, 1] :=
    fun σ ↦ hgal_gm n σ
  have hcyc_comm : ∀ a b : GK K_gauss, modCyc n ((a * b * a⁻¹ * b⁻¹ : GK K_gauss) : GQ) = 1 := by
    intro a b
    push_cast
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    have hc : modCyc n (a : GQ) * modCyc n (b : GQ) = modCyc n (b : GQ) * modCyc n (a : GQ) :=
      mul_comm _ _
    rw [hc, mul_assoc (modCyc n (b : GQ)), mul_inv_cancel, mul_one, mul_inv_cancel]
  have hcyc1 : modCyc n (τ₁ : GQ) = 1 := hτ₁ ▸ hcyc_comm g₁ σ₁
  have hcyc0 : modCyc n (τ₀ : GQ) = 1 := hτ₀ ▸ hcyc_comm g₀ σ₁
  have hkum_inv : ∀ τ : GK K_gauss, modCyc n (τ : GQ) = 1 →
      L_gm.kum n τ⁻¹ () = -L_gm.kum n τ () := by
    intro τ hcyc
    have h0 : L_gm.kum n (τ * τ⁻¹) () = 0 := by rw [mul_inv_cancel, L_gm.kum_one]; rfl
    have hm := congrFun (L_gm.kum_mul n τ τ⁻¹) ()
    rw [h0, hcyc, Units.val_one] at hm
    simp only [Pi.add_apply, one_smul] at hm
    exact eq_neg_of_add_eq_zero_right hm.symm
  have hkum_γ : L_gm.kum n γ_heis () = 0 := by
    rw [hγ]
    have hm1 := congrFun (L_gm.kum_mul n (τ₁ * τ₀ * τ₁⁻¹) τ₀⁻¹) ()
    have hm2 := congrFun (L_gm.kum_mul n (τ₁ * τ₀) τ₁⁻¹) ()
    have hm3 := congrFun (L_gm.kum_mul n τ₁ τ₀) ()
    have hc_prod1 : modCyc n ((τ₁ * τ₀ : GK K_gauss) : GQ) = 1 := by
      push_cast; rw [map_mul, hcyc1, hcyc0, one_mul]
    have hc_prod2 : modCyc n ((τ₁ * τ₀ * τ₁⁻¹ : GK K_gauss) : GQ) = 1 := by
      rw [Subgroup.coe_mul, map_mul, hc_prod1, Subgroup.coe_inv, map_inv, hcyc1, inv_one, mul_one]
    simp only [Pi.add_apply, Pi.smul_apply] at hm1 hm2 hm3
    rw [hm1, hm2, hm3, hc_prod2, hc_prod1, hcyc1, Units.val_one,
      hkum_inv τ₁ hcyc1, hkum_inv τ₀ hcyc0]
    simp only [one_smul]
    ring
  have hcyc_γ : modCyc n (γ_heis : GQ) = 1 := hγ ▸ hcyc_comm τ₁ τ₀
  have hentry := congrFun (congrFun (hmod_mat γ_heis) u) v
  rw [hcyc_γ, hkum_γ, Units.val_one] at hentry
  have hreindex_one :
      (Matrix.reindex GM.wordEquiv GM.wordEquiv !![(1 : ZMod n), 0; 0, 1]) u v =
        (1 : GL (Word Unit 1) ZHat).val.map (ZHat.mod n) u v := by
    cases u using GM.casesWord <;> cases v using GM.casesWord <;>
      simp [Matrix.reindex_apply, show GM.empty ≠ GM.letter by decide,
        show GM.letter ≠ GM.empty by decide]
  exact hentry.trans hreindex_one

end EllipticPathFramesAndHeisenbergShift

/-! ## Section 4: Arbitrary-Rank BSD Regulator Transcendence on Integral Short Weierstrass Models -/

section ArbitraryRankRegulatorTranscendence

open MvPolynomial

local instance instDriveClosureAssembled4 : Drive.Closure := Drive.Closure.assembled
attribute [local instance] analyticCurve

private theorem periodMat_mul_heisenberg4_center {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) (z : ℂ) (a b : Fin 4) :
    (D.periodMat * heisenberg4 (0 : ℂ) 0 z) a b =
      D.periodMat a b + if a = 2 ∧ b = 3 then (2 * Real.pi * I) * z else 0 := by
  (fin_cases a <;> fin_cases b <;>
    simp [AnalyticPointData.periodMat, heisenberg4, Matrix.mul_apply, Fin.sum_univ_four]); ring

private theorem map_heisenberg4_center {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (c : R) :
    (heisenberg4 (0 : R) 0 c).map φ = heisenberg4 (0 : S) 0 (φ c) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [heisenberg4]

private theorem aeval_rename_comp {σ τ R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (f : σ → τ) (g : τ → A) (p : MvPolynomial σ R) :
    aeval g (MvPolynomial.rename f p) = aeval (g ∘ f) p := by
  have h : (aeval g).comp (MvPolynomial.rename (R := R) f) = aeval (g ∘ f) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp
  exact DFunLike.congr_fun h p

private theorem eq_zero_of_infinite_nat_linear_roots (p : Polynomial ℂ)
    (z₀ slope : ℂ) (hslope : slope ≠ 0)
    (hroots : ∀ m : ℕ, p.eval (z₀ + (m : ℂ) * slope) = 0) :
    p = 0 := by
  classical
  by_contra hp_ne
  let f : ℕ → ℂ := fun m ↦ z₀ + (m : ℂ) * slope
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ h
    have hmul : (m₁ : ℂ) * slope = (m₂ : ℂ) * slope := add_left_cancel h
    have hcast : (m₁ : ℂ) = (m₂ : ℂ) := mul_right_cancel₀ hslope hmul
    exact Nat.cast_injective hcast
  let S : Finset ℂ := (Finset.range (p.natDegree + 1)).image f
  have hS_sub : S ⊆ p.roots.toFinset := by
    intro z hz
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
    exact hroots m
  have hcard1 : S.card = p.natDegree + 1 := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hcard2 : S.card ≤ p.natDegree :=
    (Finset.card_le_card hS_sub).trans
      ((Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p))
  omega

private theorem exists_common_shortDen_clearing_multiple (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) {n : ℕ}
    {P : Fin n → (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (hP_inf : ∀ i : Fin n, ¬ IsOfFinAddOrder (P i)) :
    ∃ M : ℕ, 1 ≤ M ∧
      (∀ (i : Fin n) (q' : ℕ), q'.Prime → (q' : ℤ) ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2) →
        (2 : ℕ) • (M • P i) = 0 ∨ q' ∣ shortDen A B ((2 : ℕ) • (M • P i))) ∧
      (∀ (i j : Fin n) (q' : ℕ), q'.Prime → (q' : ℤ) ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2) →
        (2 : ℕ) • (M • P i + M • P j) = 0 ∨
          q' ∣ shortDen A B ((2 : ℕ) • (M • P i + M • P j))) := by
  classical
  let B_int : ℤ := 2 * (4 * A ^ 3 + 27 * B ^ 2)
  have hB_ne0 : B_int ≠ 0 := mul_ne_zero two_ne_zero hΔ
  have hB_nat_ne0 : B_int.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB_ne0
  let mFactor (q' : ℕ) (i : Fin n) : ℕ :=
    if hq' : q'.Prime then
      letI : Fact q'.Prime := ⟨hq'⟩
      (exists_nsmul_mem_shortDenPrimeSubgroup A B q' (hP_inf i)).choose
    else 1
  have hmFactor_ge1 : ∀ (q' : ℕ) (i : Fin n), 1 ≤ mFactor q' i := by
    intro q' i
    dsimp [mFactor]
    split_ifs with hq'
    · let _ : Fact q'.Prime := ⟨hq'⟩
      exact (exists_nsmul_mem_shortDenPrimeSubgroup A B q' (hP_inf i)).choose_spec.1
    · exact le_rfl
  let M : ℕ := ∏ q' ∈ B_int.natAbs.primeFactors, ∏ i : Fin n, mFactor q' i
  have hM_ge1 : 1 ≤ M :=
    Finset.one_le_prod fun q' _ ↦ Finset.one_le_prod fun i _ ↦ hmFactor_ge1 q' i
  have hM_mem : ∀ (q' : ℕ) (hq' : q'.Prime), (q' : ℤ) ∣ B_int →
      letI : Fact q'.Prime := ⟨hq'⟩
      ∀ i : Fin n, M • P i ∈ shortDenPrimeSubgroup A B q' := by
    intro q' hq' hdvd
    let _ : Fact q'.Prime := ⟨hq'⟩
    intro i
    have hdvd_nat : q' ∣ B_int.natAbs := Int.ofNat_dvd_left.mp hdvd
    have hq'_mem : q' ∈ B_int.natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq', hdvd_nat, hB_nat_ne0⟩
    have hdvd_M : mFactor q' i ∣ M :=
      dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
        (Finset.dvd_prod_of_mem _ hq'_mem)
    obtain ⟨k, hk⟩ := hdvd_M
    have hbase : mFactor q' i • P i ∈ shortDenPrimeSubgroup A B q' := by
      have hm_eq : mFactor q' i =
          (exists_nsmul_mem_shortDenPrimeSubgroup A B q' (hP_inf i)).choose := by
        simp [mFactor, hq']
      rw [hm_eq]
      exact (exists_nsmul_mem_shortDenPrimeSubgroup A B q' (hP_inf i)).choose_spec.2
    rw [hk, mul_nsmul]
    exact (shortDenPrimeSubgroup A B q').nsmul_mem hbase k
  refine ⟨M, hM_ge1, ?_, ?_⟩
  · intro i q' hq' hdvd
    let _ : Fact q'.Prime := ⟨hq'⟩
    exact (shortDenPrimeSubgroup A B q').nsmul_mem (hM_mem q' hq' hdvd i) 2
  · intro i j q' hq' hdvd
    let _ : Fact q'.Prime := ⟨hq'⟩
    exact (shortDenPrimeSubgroup A B q').nsmul_mem
      ((shortDenPrimeSubgroup A B q').add_mem (hM_mem q' hq' hdvd i) (hM_mem q' hq' hdvd j)) 2

set_option maxHeartbeats 1200000 in
/-- **Arbitrary-Rank BSD Regulator Transcendence on Integral Short Weierstrass Models**:
For any integral short Weierstrass elliptic curve `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)`
(`A, B ∈ ℤ`) having multiplicative reduction (`1 < ‖(E.map (algebraMap ℚ ℚ_[p])).j‖`) at some
prime `p`, and any `ℤ`-linearly independent `r`-tuple `P : Fin r → E.toAffine.Point` (`0 < r`),
the Néron–Tate height Gram determinant `bsdRegulator E P` is transcendental over `ℚ`. -/
theorem transcendental_bsdRegulator_shortIntegral
    (A B : ℤ) [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (p : ℕ) [Fact p.Prime]
    (hE_mult : 1 < ‖((shortWeierstrassCurve (A : ℚ) (B : ℚ)).map (algebraMap ℚ ℚ_[p])).j‖)
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (hP : LinearIndependent ℤ P) :
    Transcendental ℚ (bsdRegulator (shortWeierstrassCurve (A : ℚ) (B : ℚ)) P) := by
  classical
  rcases r with _ | r'
  · omega
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  obtain ⟨hΔ_ne0, hA_ne0, hB_ne0⟩ :=
    shortIntegralA_ne_zero_and_B_ne_zero_of_mult A B p hE_mult
  obtain ⟨τ, q_r, ω₁, hq0, hq1, hω₁, hq_eq, hA_qr, hB_qr⟩ :=
    exists_real_tate_uniformization_params A B hΔ_ne0 hA_ne0 hB_ne0
  have hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ) := by
    rw [hq_eq]; exact hA_qr
  have hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ) := by
    rw [hq_eq]; exact hB_qr
  let singleZ (idx : Fin (r' + 1)) (v : ℤ) : Fin (r' + 1) → ℤ := Pi.single idx v
  have hP_inf : ∀ i : Fin (r' + 1), ¬ IsOfFinAddOrder (P i) := by
    intro i hfin
    obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    have hsum : ∑ j : Fin (r' + 1), singleZ i (k : ℤ) j • P j = 0 := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [singleZ, Pi.single_eq_of_ne hji])
        (fun hnot ↦ (hnot (Finset.mem_univ i)).elim)]
      simpa [singleZ, natCast_zsmul] using hk0
    have hi0 := Fintype.linearIndependent_iff.mp hP (singleZ i (k : ℤ)) hsum i
    simp [singleZ] at hi0; omega
  obtain ⟨M, hM_ge1, hM_bad1, hM_bad2⟩ :=
    exists_common_shortDen_clearing_multiple A B hΔ_ne0 hP_inf
  let PairIdx := {ij : Fin (r' + 1) × Fin (r' + 1) // ij.1 < ij.2}
  let Idx := Fin (r' + 1) ⊕ PairIdx
  let halfPt : Idx → E.toAffine.Point
    | .inl i => M • P i
    | .inr ij => M • P ij.1.1 + M • P ij.1.2
  let ptOf (s : Idx) : E.toAffine.Point := (2 : ℕ) • halfPt s
  let Q : Fin (r' + 1) → E.toAffine.Point := fun i ↦ ptOf (.inl i)
  have hQ_eq_nsmul : ∀ i : Fin (r' + 1), Q i = (2 * M) • P i :=
    fun i ↦ (mul_nsmul' (P i) 2 M).symm
  have h2M_ne0 : ((2 * M : ℕ) : ℤ) ≠ 0 := by omega
  have hQ_indep : LinearIndependent ℤ Q := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : ∑ j : Fin (r' + 1), (c j * ((2 * M : ℕ) : ℤ)) • P j = 0 := by
      have heq : (∑ j : Fin (r' + 1), (c j * ((2 * M : ℕ) : ℤ)) • P j) =
          ∑ j : Fin (r' + 1), c j • Q j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hQ_eq_nsmul j, ← natCast_zsmul, smul_smul]
      exact heq.trans hc
    have hci := Fintype.linearIndependent_iff.mp hP (fun j ↦ c j * ((2 * M : ℕ) : ℤ)) hsum i
    exact (mul_eq_zero.mp hci).resolve_right h2M_ne0
  have hpt_inf : ∀ s : Idx, ¬ IsOfFinAddOrder (ptOf s) := by
    rintro (i | ij) hfin
    · obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
      have hsum : ∑ j : Fin (r' + 1), singleZ i (k : ℤ) j • Q j = 0 := by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [singleZ, Pi.single_eq_of_ne hji])
          (fun hnot ↦ (hnot (Finset.mem_univ i)).elim)]
        simpa [singleZ, natCast_zsmul] using hk0
      have hi0 := Fintype.linearIndependent_iff.mp hQ_indep (singleZ i (k : ℤ)) hsum i
      simp [singleZ] at hi0; omega
    · obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
      have hpt_add : ptOf (.inr ij) = Q ij.1.1 + Q ij.1.2 := nsmul_add _ _ 2
      rw [hpt_add, nsmul_add] at hk0
      let c : Fin (r' + 1) → ℤ := singleZ ij.1.1 (k : ℤ) + singleZ ij.1.2 (k : ℤ)
      have hsum : ∑ j : Fin (r' + 1), c j • Q j = 0 := by
        have hsplit : (∑ j : Fin (r' + 1), c j • Q j) =
            (∑ j : Fin (r' + 1), singleZ ij.1.1 (k : ℤ) j • Q j) +
              (∑ j : Fin (r' + 1), singleZ ij.1.2 (k : ℤ) j • Q j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ add_smul (singleZ ij.1.1 (k : ℤ) j) (singleZ ij.1.2 (k : ℤ) j) (Q j)
        rw [hsplit,
          Finset.sum_eq_single ij.1.1 (fun j _ hji ↦ by simp [singleZ, Pi.single_eq_of_ne hji])
            (fun hnot ↦ (hnot (Finset.mem_univ _)).elim),
          Finset.sum_eq_single ij.1.2 (fun j _ hji ↦ by simp [singleZ, Pi.single_eq_of_ne hji])
            (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
        simpa [singleZ, natCast_zsmul] using hk0
      have hi0 := Fintype.linearIndependent_iff.mp hQ_indep c hsum ij.1.1
      have hne : ij.1.1 ≠ ij.1.2 := ij.2.ne
      dsimp [c, singleZ] at hi0
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero] at hi0
      omega
  have hpt_bad : ∀ (s : Idx) (q' : ℕ), q'.Prime →
      (q' : ℤ) ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2) → q' ∣ shortDen A B ((2 : ℕ) • halfPt s) := by
    intro s q' hq' hdvd
    have hpt_ne0 : (2 : ℕ) • halfPt s ≠ 0 := fun h0 ↦
      hpt_inf s (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, by simpa using h0⟩)
    cases s with
    | inl i => exact (hM_bad1 i q' hq' hdvd).resolve_left hpt_ne0
    | inr ij => exact (hM_bad2 ij.1.1 ij.1.2 q' hq' hdvd).resolve_left hpt_ne0
  let D_all (s : Idx) : AnalyticPointData A B hω₁ τ hA_τ hB_τ (ptOf s) :=
    (exists_analyticPointData_of_two_nsmul hq0 hq1 hq_eq hω₁ hA_τ hB_τ
      (hpt_inf s) (hpt_bad s)).some
  let EF_all (s : Idx) : EllipticPeriodFrame (D_all s) :=
    (D_all s).exists_periodFrame.some
  let V_gm (s : Idx) : Drive.Vertex K_gauss (Word Unit 1) :=
    (exists_gm_log_vertex_trivial_on_double_commutator
      (D_all s).r_S (D_all s).hr_S_pos).choose
  have hV_gm_spec : ∀ s : Idx,
      (V_gm s).Ready False ∧
      Continuous (V_gm s).gal ∧
      (V_gm s).P.val GM.letter GM.empty = (Real.log ((D_all s).r_S : ℝ) : ℂ) ∧
      ∀ {g₁ g₀ σ₁ τ₁ τ₀ γ_heis : GK K_gauss},
        τ₁ = g₁ * σ₁ * g₁⁻¹ * σ₁⁻¹ →
        τ₀ = g₀ * σ₁ * g₀⁻¹ * σ₁⁻¹ →
        γ_heis = τ₁ * τ₀ * τ₁⁻¹ * τ₀⁻¹ →
        ∀ m : ℕ, (V_gm s).gal (γ_heis ^ m) = 1 :=
    fun s ↦ (exists_gm_log_vertex_trivial_on_double_commutator
      (D_all s).r_S (D_all s).hr_S_pos).choose_spec
  -- Step 3: Bashmakov–Sah Heisenberg commutator & Kummer shifts across all `s : Idx`.
  let i₀ : Fin (r' + 1) := ⟨0, Nat.succ_pos r'⟩
  have hi₀_eq : i₀ = 0 := rfl
  obtain ⟨ℓ, hℓ_fact, hℓ_ne, hℓ_ge5, _, Ψ_an, hΨ_hom0,
      g₁, g₀, σ₁, τ₁, τ₀, γ_heis, hτ₁, hτ₀, hγ, hfix, hfix_ne0, hshift0⟩ :=
    exists_bashmakov_sah_heisenberg_elements p hE_mult hω₁ τ hA_τ hB_τ
      (Nat.succ_pos r') hQ_indep (fun i ↦ D_all (.inl i)) 0
  have hΨ_hom_s : ∀ (s : Idx) (n : ℕ),
      (Ψ_an n).toAddMonoidHom = (D_all s).torsionHom (ellLvl ℓ n) :=
    fun s n ↦ (hΨ_hom0 n).trans ((D_all (.inl i₀)).torsionHom_eq (D_all s) (ellLvl ℓ n))
  have hadd_tors : ∀ (ij : PairIdx) (n : ℕ),
      (D_all (.inr ij)).divPt (ellLvl ℓ n) -
        ((D_all (.inl ij.1.1)).divPt (ellLvl ℓ n) +
          (D_all (.inl ij.1.2)).divPt (ellLvl ℓ n)) ∈
      torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) := by
    intro ij n
    let M_n := ellLvl ℓ n
    change M_n • ((D_all (.inr ij)).divPt M_n -
      ((D_all (.inl ij.1.1)).divPt M_n + (D_all (.inl ij.1.2)).divPt M_n)) = 0
    have hpt_map : toBaseChangePoint E qbar (ptOf (.inr ij)) =
        toBaseChangePoint E qbar (ptOf (.inl ij.1.1)) +
          toBaseChangePoint E qbar (ptOf (.inl ij.1.2)) := by
      dsimp only [ptOf]; rw [nsmul_add, map_add]
    have hsplit : (D_all (.inr ij)).divPt M_n =
        ((D_all (.inr ij)).divPt M_n -
          ((D_all (.inl ij.1.1)).divPt M_n + (D_all (.inl ij.1.2)).divPt M_n)) +
        ((D_all (.inl ij.1.1)).divPt M_n + (D_all (.inl ij.1.2)).divPt M_n) := by abel
    have hmul := congrArg (fun X ↦ M_n • X) hsplit
    rw [nsmul_add, nsmul_add, (D_all (.inr ij)).nsmul_divPt,
      (D_all (.inl ij.1.1)).nsmul_divPt, (D_all (.inl ij.1.2)).nsmul_divPt,
      hpt_map] at hmul
    exact add_right_cancel (hmul.symm.trans (zero_add _).symm)
  have hkum_ne0 : ∀ (τ_g : GK K_gauss),
      (∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ_g : GQ) = 1) →
      (∀ (n : ℕ) (i : Fin (r' + 1)), i.1 ≠ 0 →
        Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom ((D_all (.inl i)).divPt (ellLvl ℓ n)) =
          (D_all (.inl i)).divPt (ellLvl ℓ n)) →
      ∀ (i : Fin (r' + 1)), i.1 ≠ 0 →
        (EF_all (.inl i)).GHom ℓ τ_g 0 3 = 0 ∧ (EF_all (.inl i)).GHom ℓ τ_g 1 3 = 0 := by
    intro τ_g hfix_g hfix_div i hi
    have hmod : ∀ n : ℕ,
        toZModEllLvl ℓ n ((EF_all (.inl i)).GHom ℓ τ_g 0 3) = 0 ∧
          toZModEllLvl ℓ n ((EF_all (.inl i)).GHom ℓ τ_g 1 3) = 0 := by
      intro n
      have h0 : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom
          ((D_all (.inl i)).divPt (ellLvl ℓ n)) =
          (D_all (.inl i)).divPt (ellLvl ℓ n) + (Ψ_an n 0).1 := by
        rw [map_zero, AddSubgroup.coe_zero, add_zero]; exact hfix_div n i hi
      exact ((EF_all (.inl i)).GHom_eq_heisenberg4_of_fix_torsion
        ℓ Ψ_an (hΨ_hom_s (.inl i)) τ_g hfix_g).2 n 0 h0
    exact ⟨padicInt_ext_of_toZModEllLvl fun n ↦ by simpa using (hmod n).1,
      padicInt_ext_of_toZModEllLvl fun n ↦ by simpa using (hmod n).2⟩
  have hkum_pair : ∀ (τ_g : GK K_gauss),
      (∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ_g : GQ) = 1) →
      ∀ (ij : PairIdx),
        (EF_all (.inr ij)).GHom ℓ τ_g 0 3 =
          (EF_all (.inl ij.1.1)).GHom ℓ τ_g 0 3 + (EF_all (.inl ij.1.2)).GHom ℓ τ_g 0 3 ∧
        (EF_all (.inr ij)).GHom ℓ τ_g 1 3 =
          (EF_all (.inl ij.1.1)).GHom ℓ τ_g 1 3 + (EF_all (.inl ij.1.2)).GHom ℓ τ_g 1 3 := by
    intro τ_g hfix_g ij
    have hfix_pt : ∀ (n : ℕ) (T : (Affine.baseChange E.toAffine qbar).Point),
        T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) →
        Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom T = T := by
      intro n T hT
      obtain ⟨v, hv⟩ := (Ψ_an n).surjective ⟨T, hT⟩
      have hv1 : (Ψ_an n v).1 = T := congrArg Subtype.val hv
      rw [← hv1]
      apply (galoisTorsionRep_mulVec_iff (Ψ_an n) (τ_g : GQ) v v).mp
      rw [hfix_g n, Units.val_one, Matrix.one_mulVec]
    have hex_u : ∀ (s : Idx) (n : ℕ), ∃ u_n : Fin 2 → ZMod (ellLvl ℓ n),
        Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom ((D_all s).divPt (ellLvl ℓ n)) =
          (D_all s).divPt (ellLvl ℓ n) + (Ψ_an n u_n).1 := by
      intro s n
      let T_n := Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom
        ((D_all s).divPt (ellLvl ℓ n)) - (D_all s).divPt (ellLvl ℓ n)
      have hTn : T_n ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) := by
        change (ellLvl ℓ n) • T_n = 0
        have h1 : (ellLvl ℓ n) • Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom
            ((D_all s).divPt (ellLvl ℓ n)) = (ellLvl ℓ n) • (D_all s).divPt (ellLvl ℓ n) := by
          rw [← map_nsmul, (D_all s).nsmul_divPt,
            point_map_toBaseChangePoint E (τ_g : GQ).toAlgHom (ptOf s)]
        have hsp : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom
            ((D_all s).divPt (ellLvl ℓ n)) = T_n + (D_all s).divPt (ellLvl ℓ n) := by
          dsimp [T_n]; abel
        have h2 := congrArg (fun X ↦ (ellLvl ℓ n) • X) hsp
        rw [nsmul_add, h1] at h2
        exact add_right_cancel (h2.symm.trans (zero_add _).symm)
      refine ⟨(Ψ_an n).symm ⟨T_n, hTn⟩, ?_⟩
      have hΨu : (Ψ_an n ((Ψ_an n).symm ⟨T_n, hTn⟩)).1 = T_n :=
        congrArg Subtype.val ((Ψ_an n).apply_symm_apply ⟨T_n, hTn⟩)
      rw [hΨu]; dsimp [T_n]; abel
    have hmod : ∀ n : ℕ,
        toZModEllLvl ℓ n ((EF_all (.inr ij)).GHom ℓ τ_g 0 3) =
          toZModEllLvl ℓ n ((EF_all (.inl ij.1.1)).GHom ℓ τ_g 0 3 +
            (EF_all (.inl ij.1.2)).GHom ℓ τ_g 0 3) ∧
        toZModEllLvl ℓ n ((EF_all (.inr ij)).GHom ℓ τ_g 1 3) =
          toZModEllLvl ℓ n ((EF_all (.inl ij.1.1)).GHom ℓ τ_g 1 3 +
            (EF_all (.inl ij.1.2)).GHom ℓ τ_g 1 3) := by
      intro n
      obtain ⟨u₁_n, hu₁_n⟩ := hex_u (.inl ij.1.1) n
      obtain ⟨u₂_n, hu₂_n⟩ := hex_u (.inl ij.1.2) n
      have h1 := ((EF_all (.inl ij.1.1)).GHom_eq_heisenberg4_of_fix_torsion
        ℓ Ψ_an (hΨ_hom_s (.inl ij.1.1)) τ_g hfix_g).2 n u₁_n hu₁_n
      have h2 := ((EF_all (.inl ij.1.2)).GHom_eq_heisenberg4_of_fix_torsion
        ℓ Ψ_an (hΨ_hom_s (.inl ij.1.2)) τ_g hfix_g).2 n u₂_n hu₂_n
      set T_add := (D_all (.inr ij)).divPt (ellLvl ℓ n) -
        ((D_all (.inl ij.1.1)).divPt (ellLvl ℓ n) + (D_all (.inl ij.1.2)).divPt (ellLvl ℓ n))
      have hT_fix : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom T_add = T_add :=
        hfix_pt n T_add (hadd_tors ij n)
      have hdecomp : (D_all (.inr ij)).divPt (ellLvl ℓ n) =
          (D_all (.inl ij.1.1)).divPt (ellLvl ℓ n) +
            (D_all (.inl ij.1.2)).divPt (ellLvl ℓ n) + T_add := by
        dsimp [T_add]; abel
      have hu12 : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom
          ((D_all (.inr ij)).divPt (ellLvl ℓ n)) =
          (D_all (.inr ij)).divPt (ellLvl ℓ n) + (Ψ_an n (u₁_n + u₂_n)).1 := by
        conv_lhs => rw [hdecomp]
        rw [map_add, map_add, hu₁_n, hu₂_n, hT_fix, map_add (Ψ_an n), AddSubgroup.coe_add, hdecomp]
        abel
      have h12 := ((EF_all (.inr ij)).GHom_eq_heisenberg4_of_fix_torsion
        ℓ Ψ_an (hΨ_hom_s (.inr ij)) τ_g hfix_g).2 n (u₁_n + u₂_n) hu12
      rw [map_add, map_add, h1.1, h1.2, h2.1, h2.2]
      exact h12
    exact ⟨padicInt_ext_of_toZModEllLvl fun n ↦ (hmod n).1,
      padicInt_ext_of_toZModEllLvl fun n ↦ (hmod n).2⟩
  let Δ_heis (s : Idx) : ℤ_[ℓ] :=
    (EF_all s).GHom ℓ τ₁ 0 3 * (EF_all s).GHom ℓ τ₀ 1 3 -
      (EF_all s).GHom ℓ τ₁ 1 3 * (EF_all s).GHom ℓ τ₀ 0 3
  have hΔ_inl_ne0 : ∀ i : Fin (r' + 1), i ≠ 0 → Δ_heis (.inl i) = 0 := by
    intro i hi
    have hi_val : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
    obtain ⟨hu1, hv1⟩ := hkum_ne0 τ₁ (fun n ↦ (hfix n).1) (fun n j hj ↦ (hfix_ne0 n j hj).1) i hi_val
    obtain ⟨hu0, hv0⟩ := hkum_ne0 τ₀ (fun n ↦ (hfix n).2) (fun n j hj ↦ (hfix_ne0 n j hj).2) i hi_val
    dsimp -zeta only [Δ_heis]; rw [hu1, hv1, hu0, hv0]; ring
  have hΔ_pair : ∀ ij : PairIdx, Δ_heis (.inr ij) = Δ_heis (.inl ij.1.1) := by
    intro ij
    have hj_ne0 : ij.1.2.1 ≠ 0 := by have hlt : ij.1.1.1 < ij.1.2.1 := ij.2; omega
    obtain ⟨hu1_j, hv1_j⟩ :=
      hkum_ne0 τ₁ (fun n ↦ (hfix n).1) (fun n j hj ↦ (hfix_ne0 n j hj).1) ij.1.2 hj_ne0
    obtain ⟨hu0_j, hv0_j⟩ :=
      hkum_ne0 τ₀ (fun n ↦ (hfix n).2) (fun n j hj ↦ (hfix_ne0 n j hj).2) ij.1.2 hj_ne0
    obtain ⟨h1_0, h1_1⟩ := hkum_pair τ₁ (fun n ↦ (hfix n).1) ij
    obtain ⟨h0_0, h0_1⟩ := hkum_pair τ₀ (fun n ↦ (hfix n).2) ij
    dsimp -zeta only [Δ_heis]
    rw [h1_0, h1_1, h0_0, h0_1, hu1_j, hv1_j, hu0_j, hv0_j, add_zero, add_zero, add_zero, add_zero]
  have hΔ0_ne0 : Δ_heis (.inl 0) ≠ 0 := by
    have h1 := ((EF_all (.inl i₀)).GHom_eq_heisenberg4_of_fix_torsion
      ℓ Ψ_an (hΨ_hom_s (.inl i₀)) τ₁ (fun n ↦ (hfix n).1)).2 0 ![(2 : ZMod ℓ), 0] hshift0.1
    have h0 := ((EF_all (.inl i₀)).GHom_eq_heisenberg4_of_fix_torsion
      ℓ Ψ_an (hΨ_hom_s (.inl i₀)) τ₀ (fun n ↦ (hfix n).2)).2 0 ![0, (2 : ZMod ℓ)] hshift0.2
    rw [hi₀_eq] at h1 h0
    have hmod4 : toZModEllLvl ℓ 0 (Δ_heis (.inl 0)) = (4 : ZMod ℓ) := by
      dsimp -zeta only [Δ_heis]
      rw [map_sub, map_mul, map_mul, h1.1, h1.2, h0.1, h0.2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have h4_ne0 : (4 : ZMod ℓ) ≠ 0 := by
      intro hz
      have hnat : ((4 : ℕ) : ZMod ℓ) = 0 := by simpa using hz
      have hdvd : ℓ ∣ 4 := (ZMod.natCast_eq_zero_iff 4 ℓ).mp hnat
      have hle : ℓ ≤ 4 := Nat.le_of_dvd (by omega) hdvd
      omega
    intro hzero
    rw [hzero, map_zero] at hmod4
    exact h4_ne0 hmod4.symm
  -- Step 4: Combined `Drive.Vertex.sigma`, `HPoly`, and `(r' + 1) × (r' + 1)` matrix `M_poly`.
  let Comp := Idx ⊕ Idx
  let δ : Comp → Type
    | .inl s => Word (EF_all s).α 1
    | .inr _ => Word Unit 1
  let _ : ∀ k : Comp, Fintype (δ k) := fun k ↦ by cases k <;> dsimp [δ] <;> infer_instance
  let _ : ∀ k : Comp, DecidableEq (δ k) := fun k ↦ by cases k <;> dsimp [δ] <;> infer_instance
  let V_comp : ∀ k : Comp, Drive.Vertex K_gauss (δ k)
    | .inl s => (EF_all s).frame.vertex 1
    | .inr s => V_gm s
  let ι_tot := Σ k : Comp, δ k
  let V_tot : Drive.Vertex K_gauss ι_tot := Drive.Vertex.sigma V_comp
  have hV_tot_ready : V_tot.Ready False :=
    Drive.Vertex.Ready.sigma fun k ↦ by
      cases k with
      | inl s => exact (EF_all s).ready_qual
      | inr s => exact (hV_gm_spec s).1
  have hV_tot_cont : Continuous V_tot.gal :=
    Drive.Vertex.continuous_gal_sigma fun k ↦ by
      cases k with
      | inl s => exact (EF_all s).continuous_gal
      | inr s => exact (hV_gm_spec s).2.1
  let e_ℓ := TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt ℓ
  let p_ℓ : Nat.Primes := ⟨ℓ, hℓ_fact.out⟩
  let φ_ℓ : ZHat →+* ℂ := e_ℓ.comp (ZHat.proj p_ℓ)
  let evalP : ι_tot × ι_tot → ℂ := fun ij ↦ V_tot.P.val ij.1 ij.2
  let evalGal (m : ℕ) : ι_tot × ι_tot → ℂ := fun ij ↦
    (V_tot.P * GeneralLinearGroup.map φ_ℓ (V_tot.gal (γ_heis ^ m))).val ij.1 ij.2
  let liftComp (k : Comp) (f : MvPolynomial (δ k × δ k) K_gauss) :
      MvPolynomial (ι_tot × ι_tot) K_gauss :=
    MvPolynomial.rename (fun uv : δ k × δ k ↦ ((⟨k, uv.1⟩ : ι_tot), (⟨k, uv.2⟩ : ι_tot))) f
  have haeval_lift_P : ∀ (k : Comp) (f : MvPolynomial (δ k × δ k) K_gauss),
      aeval evalP (liftComp k f) = aeval (fun uv : δ k × δ k ↦ (V_comp k).P.val uv.1 uv.2) f := by
    intro k f
    rw [aeval_rename_comp]
    refine congrFun (congrArg DFunLike.coe (MvPolynomial.algHom_ext fun uv ↦ ?_)) f
    simp only [aeval_X, Function.comp_apply]
    change (Drive.Vertex.sigma V_comp).P.val ⟨k, uv.1⟩ ⟨k, uv.2⟩ = _
    rw [Drive.Vertex.sigma_P, Groups.glBlock_val, Matrix.blockDiagonal'_apply_eq]
  have haeval_lift_gal : ∀ (m : ℕ) (k : Comp) (f : MvPolynomial (δ k × δ k) K_gauss),
      aeval (evalGal m) (liftComp k f) =
        aeval (fun uv : δ k × δ k ↦
          ((V_comp k).P * GeneralLinearGroup.map φ_ℓ ((V_comp k).gal (γ_heis ^ m))).val
            uv.1 uv.2) f := by
    intro m k f
    rw [aeval_rename_comp]
    refine congrFun (congrArg DFunLike.coe (MvPolynomial.algHom_ext fun uv ↦ ?_)) f
    simp only [aeval_X, Function.comp_apply]
    change ((Drive.Vertex.sigma V_comp).P *
      GeneralLinearGroup.map φ_ℓ ((Drive.Vertex.sigma V_comp).gal (γ_heis ^ m))).val
      ⟨k, uv.1⟩ ⟨k, uv.2⟩ = _
    rw [Drive.Vertex.sigma_P, Drive.Vertex.sigma_gal, Groups.map_glBlock,
      ← map_mul Groups.glBlock, Groups.glBlock_val, Matrix.blockDiagonal'_apply_eq]; rfl
  let Y_ell (s : Idx) (a b : Fin 4) : MvPolynomial (ι_tot × ι_tot) K_gauss :=
    liftComp (.inl s) ((EF_all s).YPoly a b)
  let L_log (s : Idx) : MvPolynomial (ι_tot × ι_tot) K_gauss :=
    liftComp (.inr s) (X (GM.letter, GM.empty))
  have hY_P : ∀ (s : Idx) (a b : Fin 4), aeval evalP (Y_ell s a b) = (D_all s).periodMat a b :=
    fun s a b ↦ (haeval_lift_P (.inl s) ((EF_all s).YPoly a b)).trans ((EF_all s).aeval_YPoly_P a b)
  have hY_gal : ∀ (m : ℕ) (s : Idx) (a b : Fin 4),
      aeval (evalGal m) (Y_ell s a b) =
        (D_all s).periodMat a b +
          if a = 2 ∧ b = 3 then
            (2 * Real.pi * I) * e_ℓ (4 * (m : ℤ_[ℓ]) * Δ_heis s)
          else 0 := by
    intro m s a b
    rw [haeval_lift_gal m (.inl s) ((EF_all s).YPoly a b)]
    change aeval (fun uv ↦ (((EF_all s).frame.vertex 1).P *
        GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ))
          (((EF_all s).frame.vertex 1).gal (γ_heis ^ m))).val uv.1 uv.2)
      ((EF_all s).YPoly a b) = _
    rw [(EF_all s).aeval_YPoly_gal ℓ (γ_heis ^ m) a b]
    have hpow := (EF_all s).GHom_heisenberg_pow ℓ Ψ_an (hΨ_hom_s s) hγ
      (fun n ↦ (hfix n).1) (fun n ↦ (hfix n).2) m
    change (EF_all s).GHom ℓ (γ_heis ^ m) = heisenberg4 0 0 (4 * (m : ℤ_[ℓ]) * Δ_heis s) at hpow
    rw [hpow, map_heisenberg4_center, periodMat_mul_heisenberg4_center]
  have hL_P : ∀ s : Idx, aeval evalP (L_log s) = (Real.log ((D_all s).r_S : ℝ) : ℂ) := by
    intro s
    rw [haeval_lift_P (.inr s) (X (GM.letter, GM.empty)), aeval_X]
    exact (hV_gm_spec s).2.2.1
  have hL_gal : ∀ (m : ℕ) (s : Idx),
      aeval (evalGal m) (L_log s) = (Real.log ((D_all s).r_S : ℝ) : ℂ) := by
    intro m s
    rw [haeval_lift_gal m (.inr s) (X (GM.letter, GM.empty)), aeval_X]
    change ((V_gm s).P * GeneralLinearGroup.map φ_ℓ ((V_gm s).gal (γ_heis ^ m))).val
      GM.letter GM.empty = _
    rw [(hV_gm_spec s).2.2.2 hτ₁ hτ₀ hγ m, map_one, mul_one]
    exact (hV_gm_spec s).2.2.1
  let HPoly (s : Idx) : MvPolynomial (ι_tot × ι_tot) K_gauss :=
    C (2 : K_gauss) * Y_ell s 0 0 * Y_ell s 2 3 +
      C (4 : K_gauss) * Y_ell s 0 0 * Y_ell s 1 3 * Y_ell s 0 3 -
      C (4 : K_gauss) * Y_ell s 1 0 * Y_ell s 0 3 * Y_ell s 0 3 +
      C (4 * (D_all s).lam_S : K_gauss) * Y_ell s 0 0 * Y_ell s 0 3 +
      C (2 : K_gauss) * Y_ell s 0 0 * L_log s -
      C ((D_all s).k_S : K_gauss) * Y_ell s 0 0 * Y_ell s 2 2
  have hH_P : ∀ s : Idx,
      aeval evalP (HPoly s) = 8 * (ω₁ : ℂ) * (neronTateHeight E (ptOf s) : ℂ) := by
    intro s
    dsimp [HPoly]
    simp only [map_sub, map_add, map_mul, aeval_C, map_ofNat, map_ratCast, map_intCast,
      hY_P, hL_P]
    simp only [AnalyticPointData.periodMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [(D_all s).hheight]
    ring
  have hH_gal : ∀ (m : ℕ) (s : Idx),
      aeval (evalGal m) (HPoly s) =
        aeval evalP (HPoly s) +
          (m : ℂ) * (8 * (ω₁ : ℂ) * (2 * Real.pi * I) * e_ℓ (Δ_heis s)) := by
    intro m s
    have hdiff : aeval (evalGal m) (HPoly s) - aeval evalP (HPoly s) =
        2 * (D_all s).periodMat 0 0 * ((2 * Real.pi * I) * e_ℓ (4 * (m : ℤ_[ℓ]) * Δ_heis s)) := by
      dsimp [HPoly]
      simp only [map_sub, map_add, map_mul, aeval_C, map_ofNat, map_ratCast, map_intCast,
        hY_gal, hY_P, hL_gal, hL_P]
      norm_num
      ring
    have h00 : (D_all s).periodMat 0 0 = (ω₁ : ℂ) := (D_all s).hγ₁_inv
    have he_mul : e_ℓ (4 * (m : ℤ_[ℓ]) * Δ_heis s) = 4 * (m : ℂ) * e_ℓ (Δ_heis s) := by
      rw [map_mul, map_mul, map_ofNat, map_natCast]
    rw [h00, he_mul] at hdiff
    linear_combination hdiff
  let M_poly : Matrix (Fin (r' + 1)) (Fin (r' + 1)) (MvPolynomial (ι_tot × ι_tot) K_gauss) :=
    Matrix.of fun i j ↦
      if hlt : i < j then
        HPoly (.inr ⟨(i, j), hlt⟩) - HPoly (.inl i) - HPoly (.inl j)
      else if hgt : j < i then
        HPoly (.inr ⟨(j, i), hgt⟩) - HPoly (.inl j) - HPoly (.inl i)
      else
        C (2 : K_gauss) * HPoly (.inl i)
  let Ω_base : ℂ := 8 * (ω₁ : ℂ)
  have hΩ_base_ne : Ω_base ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hω₁.ne')
  have hmap_sub_P : ∀ f g : MvPolynomial (ι_tot × ι_tot) K_gauss,
      aeval evalP (f - g) = aeval evalP f - aeval evalP g :=
    map_sub _
  have hmap_sub_G : ∀ (m : ℕ) (f g : MvPolynomial (ι_tot × ι_tot) K_gauss),
      aeval (evalGal m) (f - g) = aeval (evalGal m) f - aeval (evalGal m) g :=
    fun _ ↦ map_sub _
  have hM_P_entry : ∀ i j : Fin (r' + 1),
      aeval evalP (M_poly i j) = Ω_base * (bsdHeightMatrix E Q i j : ℂ) := by
    intro i j
    dsimp -zeta only [M_poly, Ω_base]
    rw [Matrix.of_apply]
    change aeval evalP
        (if hlt : i < j then
          HPoly (.inr ⟨(i, j), hlt⟩) - HPoly (.inl i) - HPoly (.inl j)
        else if hgt : j < i then
          HPoly (.inr ⟨(j, i), hgt⟩) - HPoly (.inl j) - HPoly (.inl i)
        else
          C (2 : K_gauss) * HPoly (.inl i)) =
      8 * (ω₁ : ℂ) * (neronTatePairing E (Q i) (Q j) : ℂ)
    split_ifs with hlt hgt
    · rw [hmap_sub_P, hmap_sub_P,
        hH_P (.inr ⟨(i, j), hlt⟩), hH_P (.inl i), hH_P (.inl j)]
      have hpt : ptOf (.inr ⟨(i, j), hlt⟩) = Q i + Q j := nsmul_add _ _ 2
      rw [hpt]
      unfold neronTatePairing
      push_cast; ring
    · rw [hmap_sub_P, hmap_sub_P,
        hH_P (.inr ⟨(j, i), hgt⟩), hH_P (.inl j), hH_P (.inl i)]
      have hpt : ptOf (.inr ⟨(j, i), hgt⟩) = Q j + Q i := nsmul_add _ _ 2
      rw [hpt, neronTatePairing_comm E (Q i) (Q j)]
      unfold neronTatePairing
      push_cast; ring
    · have hij : i = j := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hij
      rw [map_mul, aeval_C, map_ofNat, hH_P (.inl i), neronTatePairing_self]
      push_cast; ring
  let κ : ℂ := 8 * (ω₁ : ℂ) * (2 * Real.pi * I) * e_ℓ (Δ_heis (.inl 0))
  have hM_gal_00 : ∀ m : ℕ,
      aeval (evalGal m) (M_poly 0 0) = aeval evalP (M_poly 0 0) + 2 * (m : ℂ) * κ := by
    intro m
    have hm00 : M_poly 0 0 = C (2 : K_gauss) * HPoly (.inl 0) := by
      simp [M_poly]
    rw [hm00, map_mul, map_mul, aeval_C, aeval_C, map_ofNat, hH_gal m (.inl 0)]
    dsimp -zeta only [κ]; ring
  have hM_gal_other : ∀ (m : ℕ) (i j : Fin (r' + 1)), ¬ (i = 0 ∧ j = 0) →
      aeval (evalGal m) (M_poly i j) = aeval evalP (M_poly i j) := by
    intro m i j hnot00
    dsimp -zeta only [M_poly]
    rw [Matrix.of_apply]
    split_ifs with hlt hgt
    · rw [hmap_sub_G m, hmap_sub_G m, hmap_sub_P, hmap_sub_P,
        hH_gal m (.inr ⟨(i, j), hlt⟩), hH_gal m (.inl i), hH_gal m (.inl j),
        hΔ_pair ⟨(i, j), hlt⟩]
      have hj0 : j ≠ 0 := by intro h0; subst h0; exact Fin.not_lt_zero i hlt
      rw [hΔ_inl_ne0 j hj0, map_zero]
      ring
    · rw [hmap_sub_G m, hmap_sub_G m, hmap_sub_P, hmap_sub_P,
        hH_gal m (.inr ⟨(j, i), hgt⟩), hH_gal m (.inl j), hH_gal m (.inl i),
        hΔ_pair ⟨(j, i), hgt⟩]
      have hi0 : i ≠ 0 := by intro h0; subst h0; exact Fin.not_lt_zero j hgt
      rw [hΔ_inl_ne0 i hi0, map_zero]
      ring
    · have hij : i = j := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hij
      have hi0 : i ≠ 0 := fun h0 ↦ hnot00 ⟨h0, h0⟩
      rw [map_mul, map_mul, aeval_C, aeval_C, map_ofNat,
        hH_gal m (.inl i), hΔ_inl_ne0 i hi0, map_zero]
      ring
  -- Step 5: Determinant evaluation & transcendence contradiction.
  let Ω : ℂ := Ω_base ^ (r' + 1)
  have hΩ_ne : Ω ≠ 0 := pow_ne_zero (r' + 1) hΩ_base_ne
  let H_C : Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℂ :=
    (bsdHeightMatrix E Q).map Complex.ofRealHom
  have hH_C_det : H_C.det = (bsdRegulator E Q : ℂ) := by
    dsimp [H_C, bsdRegulator]
    exact (RingHom.map_det Complex.ofRealHom (bsdHeightMatrix E Q)).symm
  have hdet_P : aeval evalP M_poly.det = Ω * (bsdRegulator E Q : ℂ) := by
    rw [AlgHom.map_det]
    have hmat : (aeval evalP).mapMatrix M_poly = Ω_base • H_C := by
      ext i j; exact hM_P_entry i j
    rw [hmat, Matrix.det_smul, Fintype.card_fin, hH_C_det]
  let Q_sub : Fin r' → E.toAffine.Point := Q ∘ Fin.succ
  have hQ_sub_indep : LinearIndependent ℤ Q_sub := hQ_indep.comp _ (Fin.succ_injective r')
  have hreg_sub_pos : 0 < bsdRegulator E Q_sub := bsdRegulator_pos E hQ_sub_indep
  have hsub_det : ((Ω_base • H_C).submatrix Fin.succ Fin.succ).det =
      Ω_base ^ r' * (bsdRegulator E Q_sub : ℂ) := by
    have hsub_eq : (Ω_base • H_C).submatrix Fin.succ Fin.succ =
        Ω_base • ((bsdHeightMatrix E Q_sub).map Complex.ofRealHom) := by
      ext i j; rfl
    rw [hsub_eq, Matrix.det_smul, Fintype.card_fin]
    congr 1
    exact (RingHom.map_det Complex.ofRealHom (bsdHeightMatrix E Q_sub)).symm
  let slope : ℂ :=
    2 * (2 * Real.pi * I) * e_ℓ (Δ_heis (.inl 0)) * (bsdRegulator E Q_sub : ℂ)
  have hslope_ne : slope ≠ 0 := by
    have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have heΔ_ne : e_ℓ (Δ_heis (.inl 0)) ≠ 0 := by
      intro h0
      apply hΔ0_ne0
      apply TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt_injective ℓ
      rw [h0, map_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h2pi_ne) heΔ_ne)
      (Complex.ofReal_ne_zero.mpr hreg_sub_pos.ne')
  have hdet_gal : ∀ m : ℕ,
      aeval (evalGal m) M_poly.det = Ω * ((bsdRegulator E Q : ℂ) + (m : ℂ) * slope) := by
    intro m
    rw [AlgHom.map_det]
    let A_mat := Ω_base • H_C
    let B_mat := (aeval (evalGal m)).mapMatrix M_poly
    have hA_entry : ∀ i j, A_mat i j = aeval evalP (M_poly i j) :=
      fun i j ↦ (hM_P_entry i j).symm
    have hB00 : B_mat 0 0 = A_mat 0 0 + 2 * (m : ℂ) * κ := by
      change aeval (evalGal m) (M_poly 0 0) = A_mat 0 0 + 2 * (m : ℂ) * κ
      rw [hA_entry 0 0]; exact hM_gal_00 m
    have hBother : ∀ i j : Fin (r' + 1), ¬ (i = 0 ∧ j = 0) → B_mat i j = A_mat i j := by
      intro i j hnot
      change aeval (evalGal m) (M_poly i j) = A_mat i j
      rw [hA_entry i j]; exact hM_gal_other m i j hnot
    have hdetB := det_add_single_zero_zero A_mat B_mat (2 * (m : ℂ) * κ) hB00 hBother
    have hAdet : A_mat.det = Ω * (bsdRegulator E Q : ℂ) := by
      dsimp -zeta only [A_mat]; rw [Matrix.det_smul, Fintype.card_fin, hH_C_det]
    change B_mat.det = Ω * ((bsdRegulator E Q : ℂ) + (m : ℂ) * slope)
    rw [hdetB, hAdet, hsub_det]
    dsimp -zeta only [Ω, Ω_base, κ, slope]
    rw [pow_succ']
    ring
  have hTrans_Q : Transcendental ℚ (bsdRegulator E Q) := by
    intro halg_Q
    obtain ⟨P_rat, hP_ne0, hP_aeval⟩ := halg_Q
    let Ω_poly : MvPolynomial (ι_tot × ι_tot) K_gauss :=
      (C (8 : K_gauss) * Y_ell (.inl 0) 0 0) ^ (r' + 1)
    have h00_0 : (D_all (.inl 0)).periodMat 0 0 = (ω₁ : ℂ) := (D_all (.inl 0)).hγ₁_inv
    have hΩ_P : aeval evalP Ω_poly = Ω := by
      dsimp -zeta only [Ω_poly, Ω, Ω_base]
      rw [map_pow, map_mul, aeval_C, map_ofNat, hY_P (.inl 0) 0 0, h00_0]
    have hΩ_gal : ∀ m : ℕ, aeval (evalGal m) Ω_poly = Ω := by
      intro m
      dsimp -zeta only [Ω_poly, Ω, Ω_base]
      rw [map_pow, map_mul, aeval_C, map_ofNat, hY_gal m (.inl 0) 0 0, h00_0]
      norm_num
    let N_deg := P_rat.natDegree
    let F_ann : MvPolynomial (ι_tot × ι_tot) K_gauss :=
      ∑ d ∈ P_rat.support,
        C (P_rat.coeff d : K_gauss) * (M_poly.det) ^ d * Ω_poly ^ (N_deg - d)
    let p_C : Polynomial ℂ := P_rat.map (algebraMap ℚ ℂ)
    have hpC_eval_formula : ∀ (f : ι_tot × ι_tot → ℂ) (z : ℂ),
        aeval f Ω_poly = Ω →
        aeval f M_poly.det = Ω * z →
        aeval f F_ann = Ω ^ N_deg * p_C.eval z := by
      intro f z hfΩ hfM
      dsimp [F_ann, p_C]
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
        Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_le : d ≤ N_deg := Polynomial.le_natDegree_of_mem_supp d hd
      rw [map_mul, map_mul, aeval_C, map_pow, map_pow, hfM, hfΩ]
      have hcast : (algebraMap K_gauss ℂ) (P_rat.coeff d : K_gauss) =
          (algebraMap ℚ ℂ) (P_rat.coeff d) := by simp
      rw [hcast, mul_pow]
      have hpow : Ω ^ d * Ω ^ (N_deg - d) = Ω ^ N_deg := by
        rw [← pow_add, Nat.add_sub_of_le hd_le]
      calc (algebraMap ℚ ℂ) (P_rat.coeff d) * (Ω ^ d * z ^ d) * Ω ^ (N_deg - d)
          = (Ω ^ d * Ω ^ (N_deg - d)) * ((algebraMap ℚ ℂ) (P_rat.coeff d) * z ^ d) := by ring
        _ = Ω ^ N_deg * ((algebraMap ℚ ℂ) (P_rat.coeff d) * z ^ d) := by rw [hpow]
    have hpC_at_Q : p_C.eval (bsdRegulator E Q : ℂ) = 0 := by
      dsimp [p_C]
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      have hR : ∑ d ∈ P_rat.support, (P_rat.coeff d : ℝ) * (bsdRegulator E Q) ^ d = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] using hP_aeval
      have hC := congrArg Complex.ofReal hR
      push_cast at hC
      simpa using hC
    have hF_ann0 : aeval evalP F_ann = 0 := by
      rw [hpC_eval_formula evalP (bsdRegulator E Q : ℂ) hΩ_P hdet_P, hpC_at_Q, mul_zero]
    have hroots : ∀ m : ℕ, p_C.eval ((bsdRegulator E Q : ℂ) + (m : ℂ) * slope) = 0 := by
      intro m
      have hD := TruthMines.Core.NumberTheory.Transcendence.LoopD.DQual.assembled
        V_tot hV_tot_ready hV_tot_cont F_ann hF_ann0 p_ℓ e_ℓ (γ_heis ^ m)
      change aeval (evalGal m) F_ann = 0 at hD
      rw [hpC_eval_formula (evalGal m) _ (hΩ_gal m) (hdet_gal m)] at hD
      exact (mul_eq_zero.mp hD).resolve_left (pow_ne_zero N_deg hΩ_ne)
    have hpC_zero : p_C = 0 :=
      eq_zero_of_infinite_nat_linear_roots p_C (bsdRegulator E Q : ℂ) slope hslope_ne hroots
    have hlead_ne : P_rat.coeff N_deg ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne0
    have hcoeff0 : (P_rat.coeff N_deg : ℂ) = 0 := by
      have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff N_deg) hpC_zero
      simpa [p_C, Polynomial.coeff_map] using hc
    exact hlead_ne (Rat.cast_injective (α := ℂ) (by simpa using hcoeff0))
  -- Step 6: Scale back from `Q i = (2 * M) • P i` to `P`.
  have hmat_scale : bsdHeightMatrix E Q = (((2 * M : ℕ) : ℝ) ^ 2) • bsdHeightMatrix E P := by
    ext i j
    dsimp [bsdHeightMatrix]
    rw [hQ_eq_nsmul i, hQ_eq_nsmul j, neronTatePairing_nsmul_left,
      neronTatePairing_comm E (P i), neronTatePairing_nsmul_left, neronTatePairing_comm E (P j)]
    ring
  have hreg_scale :
      bsdRegulator E Q = (((2 * M : ℕ) ^ (2 * (r' + 1)) : ℕ) : ℚ) • bsdRegulator E P := by
    dsimp [bsdRegulator]
    rw [hmat_scale, Matrix.det_smul, Fintype.card_fin, ← pow_mul, Rat.smul_def]
    push_cast; rfl
  intro halg_P
  exact hTrans_Q (hreg_scale ▸ halg_P.smul (((2 * M : ℕ) ^ (2 * (r' + 1)) : ℕ) : ℚ))

end ArbitraryRankRegulatorTranscendence

end TruthMines.Results.MultiplicativeBsdRegulator

end
