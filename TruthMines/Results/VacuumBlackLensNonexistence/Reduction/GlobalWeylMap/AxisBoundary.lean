module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.OpenAxisExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Axis-Axis Corner Extension and Global Exterior Properties of `orbitMapRaw`

Completes the exterior axis-boundary analysis for `raw : RawGlobalWeylDiffeo S c1`:

1. **Axis-axis corner local Weyl extension** (`axisCorner_weyl_extension`):
   At every torus fixed point `p₀ ∈ axisCorners S` with `AxisCornerBochnerChart S p₀ vL vR`,
   the circularity vanishing `cc.map_circular` gives a smooth diagonal-at-zero metric `q_c` and
   smooth factored Gram `H_c` with `det H_c(0, 0) < 0` via `neg_of_orth_spacelike_frame`.
   Applying `quadrant_hodgeStar_extend` and `quadrant_halfDisk_surj` yields 5D continuity of
   `orbitMapRaw raw`, `gramRaw raw (0, x₀) = S.killingGram p₀`, half-disk coverage from every
   open neighborhood of `p₀`, and open-axis points on both sides `(x₀ - η, x₀)` and
   `(x₀, x₀ + η)` realizing the adjacent unimodular stabilizers `{vL, vR}`.
2. **Global exterior properties of `orbitMapRaw raw` and `gramRaw raw`**:
   - Continuity on `S.exterior`, density of `regularExterior S`, agreement on `regularExterior S`,
     `ℝ_t × U(1)²` invariance, `(orbitMapRaw raw p).1 = yM S p`, positivity characterization,
     surjectivity onto `ℍ₊`, and open half-disk coverage from every neighborhood of any
     `p ∈ S.exterior`.
   - Global orbit injectivity `orbitMapRaw_fiber_eq` via `exists_disjoint_invariant_nhds`.
   - Global Gram matching `gramRaw_eq_killingGram_exterior`.
   - Properness at spatial infinity `orbitMapRaw_proper_end` via `weylMapB_far_rad_ge`.
   - Asymptotic far-axis identification `orbitMapRaw_far_axes` (`-∞` stabilizer `(0, 1)`,
     `+∞` stabilizer `(1, 0)`) and stabilizer uniqueness up to sign `openAxis_stabilizer_unique`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap

open Filter Finset Matrix Metric Set Topology
open scoped ContDiff Manifold Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-! ## 1. Axis-Axis Corner Setup (`AxisCornerBochnerChart`) -/

/-- 5D local coordinate map `(t, x₁, x₂, x₃, x₄) ↦ S.stationFlow t (cc.map ![x₁, x₂, x₃, x₄])`. -/
def axisCornerF5 {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {vL vR : ℤ × ℤ}
    (cc : AxisCornerBochnerChart S p₀ vL vR) (x : Coord5) : S.M :=
  S.stationFlow (x 0) (cc.map ![x 1, x 2, x 3, x 4])

/-- Open domain of `axisCornerF5 cc` inside `Coord5`. -/
def axisCornerDom {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {vL vR : ℤ × ℤ}
    (cc : AxisCornerBochnerChart S p₀ vL vR) : Set Coord5 :=
  {x : Coord5 | ‖(![x 1, x 2, x 3, x 4] : Coord4)‖ < cc.δ}

/-- 2D transverse quadrant slice `(p, q₀) ↦ cc.map ![p, 0, q₀, 0]`. -/
def axisCornerSigma {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {vL vR : ℤ × ℤ}
    (cc : AxisCornerBochnerChart S p₀ vL vR) (u : Plane) : S.M :=
  cc.map ![u.1, 0, u.2, 0]

/-- Unimodular basis-change matrix taking `(T, Φ₁, Φ₂)` to `(T, vL · Φ, vR · Φ)`. -/
def axisCornerM (vL vR : ℤ × ℤ) : Mat :=
  !![1, 0, 0;
     0, (vL.1 : ℝ), (vR.1 : ℝ);
     0, (vL.2 : ℝ), (vR.2 : ℝ)]

/-- 5×5 pullback metric of `axisCornerF5 cc` along the quadrant slice `![0, u.1, 0, u.2, 0]`. -/
def axisCornerG5 {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {vL vR : ℤ × ℤ}
    (cc : AxisCornerBochnerChart S p₀ vL vR) (u : Plane) : Matrix (Fin 5) (Fin 5) ℝ :=
  let x : Coord5 := ![0, u.1, 0, u.2, 0]
  Matrix.of fun i j =>
    S.g.form (axisCornerF5 cc x)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x (Pi.single i 1))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x (Pi.single j 1))

/-- 2×2 base metric `q_c` along `axisCornerSigma cc`. -/
def axisCornerQc {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {vL vR : ℤ × ℤ}
    (cc : AxisCornerBochnerChart S p₀ vL vR) (u : Plane) : WeylMap.BaseMat :=
  !![axisCornerG5 cc u 1 1, axisCornerG5 cc u 1 3;
     axisCornerG5 cc u 3 1, axisCornerG5 cc u 3 3]

/-- 3×3 factored symmetry Gram matrix `H_c` along `axisCornerSigma cc`. -/
def axisCornerHc {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {vL vR : ℤ × ℤ}
    (cc : AxisCornerBochnerChart S p₀ vL vR) (u : Plane) : Mat :=
  Matrix.of fun a b : Fin 3 => axisCornerG5 cc u (![0, 2, 4] a) (![0, 2, 4] b)

private def axisCornerSgnL : Fin 5 → ℝ := ![1, -1, -1, 1, 1]
private def axisCornerSgnR : Fin 5 → ℝ := ![1, 1, 1, -1, -1]

private def cornerReflLCLM : Coord5 →L[ℝ] Coord5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ![w 0, -w 1, -w 2, w 3, w 4]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

private def cornerReflRCLM : Coord5 →L[ℝ] Coord5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ![w 0, w 1, w 2, -w 3, -w 4]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

private lemma axisCornerM_det_sq {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {vL vR : ℤ × ℤ}
    (cc : AxisCornerBochnerChart S p₀ vL vR) :
    (axisCornerM vL vR).det ^ 2 = 1 := by
  have hdet : (axisCornerM vL vR).det = ((vL.1 * vR.2 - vL.2 * vR.1 : ℤ) : ℝ) := by
    simp [axisCornerM, Matrix.det_fin_three]; ring
  rw [hdet]
  have h1 : (vL.1 * vR.2 - vL.2 * vR.1 : ℤ) ^ 2 = 1 := by
    have hnat : ((vL.1 * vR.2 - vL.2 * vR.1).natAbs : ℤ) ^ 2 = 1 := by
      rw [cc.unimodular]; norm_num
    simpa [Int.natAbs_sq] using hnat
  exact_mod_cast h1

private lemma axisCornerM_det_ne {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {vL vR : ℤ × ℤ}
    (cc : AxisCornerBochnerChart S p₀ vL vR) :
    (axisCornerM vL vR).det ≠ 0 := fun h0 => by
  have h := axisCornerM_det_sq cc; rw [h0] at h; norm_num at h

private lemma norm_coord4_slice_lt {p q₀ δ : ℝ} (hδ : 0 < δ) (hp : |p| < δ) (hq : |q₀| < δ) :
    ‖(![p, 0, q₀, 0] : Coord4)‖ < δ := by
  rw [pi_norm_lt_iff hδ]
  intro i; fin_cases i <;> simp [Real.norm_eq_abs, hδ, hp, hq]

private lemma isOpen_axisCornerDom {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {vL vR : ℤ × ℤ}
    (cc : AxisCornerBochnerChart S p₀ vL vR) : IsOpen (axisCornerDom cc) := by
  have hcont : Continuous (fun x : Coord5 => ‖(![x 1, x 2, x 3, x 4] : Coord4)‖) := by
    refine continuous_norm.comp (continuous_pi fun i => ?_)
    fin_cases i <;> exact continuous_apply _
  exact isOpen_lt hcont continuous_const

private lemma axisCornerF5_smooth {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {vL vR : ℤ × ℤ}
    (cc : AxisCornerBochnerChart S p₀ vL vR) :
    ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (axisCornerF5 cc) (axisCornerDom cc) := by
  have hproj4 : ContDiff ℝ ∞ (fun x : Coord5 => (![x 1, x 2, x 3, x 4] : Coord4)) := by
    rw [contDiff_pi]; intro i; fin_cases i <;> exact contDiff_apply ℝ (fun _ : Fin 5 => ℝ) _
  have hmap : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞
      (fun x : Coord5 => cc.map ![x 1, x 2, x 3, x 4]) (axisCornerDom cc) :=
    cc.map_smooth.comp hproj4.contMDiff.contMDiffOn (fun _ hx => hx)
  have h0 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => x 0) (axisCornerDom cc) :=
    (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) 0).contMDiff.contMDiffOn
  exact S.station_smooth.comp_contMDiffOn (h0.prodMk hmap)

private lemma axisCornerF5_diffeo {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {vL vR : ℤ × ℤ}
    (cc : AxisCornerBochnerChart S p₀ vL vR) {x : Coord5} (hx : x ∈ axisCornerDom cc) :
    Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x) := by
  let x₀ : Coord5 := ![0, x 1, x 2, x 3, x 4]
  let c : Coord5 := ![x 0, 0, 0, 0, 0]
  have hx0_eq : x₀ + c = x := by ext i; fin_cases i <;> simp [x₀, c]
  have hx0_dom : x₀ ∈ axisCornerDom cc := hx
  let Φ_iso : S.M → S.M := S.stationFlow (x 0)
  let Φ_inv : S.M → S.M := S.stationFlow (-x 0)
  have hΦ_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ Φ_iso :=
    S.station_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hΦinv_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ Φ_inv :=
    S.station_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hΦ_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Φ_iso (axisCornerF5 cc x₀)) := by
    have hlr : Φ_inv ∘ Φ_iso = id := funext fun q => by
      simp [Φ_iso, Φ_inv, ← S.station_add, S.station_zero]
    have hrl : Φ_iso ∘ Φ_inv = id := funext fun q => by
      simp [Φ_iso, Φ_inv, ← S.station_add, S.station_zero]
    have hc1 := mfderiv_comp (axisCornerF5 cc x₀)
      ((hΦinv_sm (Φ_iso (axisCornerF5 cc x₀))).mdifferentiableAt (by simp))
      ((hΦ_sm (axisCornerF5 cc x₀)).mdifferentiableAt (by simp))
    have hc2 := mfderiv_comp (Φ_iso (axisCornerF5 cc x₀))
      ((hΦ_sm (Φ_inv (Φ_iso (axisCornerF5 cc x₀)))).mdifferentiableAt (by simp))
      ((hΦinv_sm (Φ_iso (axisCornerF5 cc x₀))).mdifferentiableAt (by simp))
    rw [hlr, mfderiv_id] at hc1
    rw [hrl, mfderiv_id, show Φ_inv (Φ_iso (axisCornerF5 cc x₀)) = axisCornerF5 cc x₀ by
      simp [Φ_iso, Φ_inv, ← S.station_add, S.station_zero]] at hc2
    exact ⟨Function.LeftInverse.injective
        (g := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Φ_inv (Φ_iso (axisCornerF5 cc x₀)))
        (fun w => DFunLike.congr_fun hc1.symm w),
      Function.RightInverse.surjective
        (g := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Φ_inv (Φ_iso (axisCornerF5 cc x₀)))
        (fun w => DFunLike.congr_fun hc2.symm w)⟩
  have heq : (fun y : Coord5 => axisCornerF5 cc (y + c)) = Φ_iso ∘ axisCornerF5 cc :=
    funext fun y => by
      have harg : (![(y + c) 1, (y + c) 2, (y + c) 3, (y + c) 4] : Coord4) =
          ![y 1, y 2, y 3, y 4] := by ext i; fin_cases i <;> simp [c]
      simp only [Function.comp_def, axisCornerF5, Φ_iso, harg, ← S.station_add]
      congr 1; simp [c]; ring
  have htr_d : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (fun y : Coord5 => y + c) x₀ :=
    (((contDiff_id.add contDiff_const : ContDiff ℝ ∞ (fun y : Coord5 => y + c)).contMDiff) x₀).mdifferentiableAt (by simp)
  have hF_d_x : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) (x₀ + c) := by
    rw [hx0_eq]
    exact ((axisCornerF5_smooth cc).contMDiffAt ((isOpen_axisCornerDom cc).mem_nhds hx)).mdifferentiableAt (by simp)
  have hF_d_x0 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x₀ :=
    ((axisCornerF5_smooth cc).contMDiffAt ((isOpen_axisCornerDom cc).mem_nhds hx0_dom)).mdifferentiableAt (by simp)
  have hcL := mfderiv_comp x₀ hF_d_x htr_d
  have hcR := mfderiv_comp x₀ ((hΦ_sm (axisCornerF5 cc x₀)).mdifferentiableAt (by simp)) hF_d_x0
  have htr_id : ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (fun y : Coord5 => y + c) x₀ w = w := fun w => by
    rw [mfderiv_eq_fderiv]
    have hfd : HasFDerivAt (fun y : Coord5 => y + c) (ContinuousLinearMap.id ℝ Coord5) x₀ :=
      (hasFDerivAt_id x₀).add_const c
    change fderiv ℝ (fun y : Coord5 => y + c) x₀ w = w
    rw [hfd.fderiv]; rfl
  have hcomp_eq : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x =
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Φ_iso (axisCornerF5 cc x₀)).comp
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x₀) := by
    ext w
    have h1 := DFunLike.congr_fun hcL w
    have h2 := DFunLike.congr_fun hcR w
    have h3 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc ∘ fun y : Coord5 => y + c) x₀ w =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ_iso ∘ axisCornerF5 cc) x₀ w := by
      have hheq : (axisCornerF5 cc ∘ fun y : Coord5 => y + c) = Φ_iso ∘ axisCornerF5 cc := heq
      rw [hheq]
    have h1' : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) (x₀ + c) w =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc ∘ fun y : Coord5 => y + c) x₀ w := by
      have h1s : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) (x₀ + c)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (fun y : Coord5 => y + c) x₀ w) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc ∘ fun y : Coord5 => y + c) x₀ w :=
        h1.symm
      rw [htr_id w] at h1s
      exact h1s
    have htr_x : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x w =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) (x₀ + c) w := by
      have : ∀ (y : Coord5) (_ : y = x₀ + c),
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) y w =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) (x₀ + c) w := by rintro _ rfl; rfl
      exact this x hx0_eq.symm
    exact htr_x.trans (h1'.trans (h3.trans h2))
  rw [hcomp_eq]
  exact hΦ_bij.comp (cc.map_diffeo ![x 1, x 2, x 3, x 4] hx)

private lemma axisCornerG5_refl_parity {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M}
    {vL vR : ℤ × ℤ} (cc : AxisCornerBochnerChart S p₀ vL vR)
    {u : Plane} (hp : |u.1| < cc.δ) (hq : |u.2| < cc.δ) (i j : Fin 5) :
    axisCornerG5 cc (-u.1, u.2) i j = axisCornerSgnL i * axisCornerSgnL j * axisCornerG5 cc u i j ∧
    axisCornerG5 cc (u.1, -u.2) i j = axisCornerSgnR i * axisCornerSgnR j * axisCornerG5 cc u i j := by
  have hδ := cc.δ_pos
  have hdom_x : (![0, u.1, 0, u.2, 0] : Coord5) ∈ axisCornerDom cc := norm_coord4_slice_lt hδ hp hq
  have hrefl_mem : ∀ (R : Coord5 →L[ℝ] Coord5)
      (_hR : ∀ w : Coord5,
        ‖(![(R w) 1, (R w) 2, (R w) 3, (R w) 4] : Coord4)‖ = ‖(![w 1, w 2, w 3, w 4] : Coord4)‖)
      (a₁ a₂ : ℝ)
      (_hact : ∀ w ∈ axisCornerDom cc,
        S.axialFlow a₁ a₂ (axisCornerF5 cc w) = axisCornerF5 cc (R w))
      (sgn : Fin 5 → ℝ)
      (_hsgn : ∀ k : Fin 5, R (Pi.single k 1) = sgn k • Pi.single k 1)
      (_hsgn_pm : ∀ k : Fin 5, sgn k = 1 ∨ sgn k = -1),
      let x : Coord5 := ![0, u.1, 0, u.2, 0]
      S.g.form (axisCornerF5 cc (R x))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) (R x) (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) (R x) (Pi.single j 1)) =
      sgn i * sgn j * axisCornerG5 cc u i j := by
    intro R hR a₁ a₂ hact sgn hsgn hsgn_pm x
    have hRx_dom : R x ∈ axisCornerDom cc := by
      change ‖(![(R x) 1, (R x) 2, (R x) 3, (R x) 4] : Coord4)‖ < cc.δ
      rw [hR x]; exact hdom_x
    have hax_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (S.axialFlow a₁ a₂) :=
      S.axial_smooth.comp ((contMDiff_const (c := (a₁, a₂))).prodMk (contMDiff_id (I := 𝓘(ℝ, Coord5))))
    have hev : (S.axialFlow a₁ a₂ ∘ axisCornerF5 cc) =ᶠ[𝓝 x] (axisCornerF5 cc ∘ R) :=
      Filter.eventually_of_mem ((isOpen_axisCornerDom cc).mem_nhds hdom_x) hact
    have hpush : ∀ k : Fin 5,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow a₁ a₂) (axisCornerF5 cc x)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x (Pi.single k 1)) =
        sgn k • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) (R x) (Pi.single k 1) := by
      intro k
      have hc1 := DFunLike.congr_fun (mfderiv_comp x
        ((hax_sm (axisCornerF5 cc x)).mdifferentiableAt (by simp))
        (((axisCornerF5_smooth cc).contMDiffAt ((isOpen_axisCornerDom cc).mem_nhds hdom_x)).mdifferentiableAt (by simp)))
        (Pi.single k 1)
      have hc2 := DFunLike.congr_fun (mfderiv_comp x
        (((axisCornerF5_smooth cc).contMDiffAt ((isOpen_axisCornerDom cc).mem_nhds hRx_dom)).mdifferentiableAt (by simp))
        (((R.contDiff (n := ∞)).contMDiff x).mdifferentiableAt (by simp))) (Pi.single k 1)
      have hRmf : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) R x = R := by
        rw [mfderiv_eq_fderiv]; exact R.hasFDerivAt.fderiv
      rw [hRmf] at hc2
      change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc ∘ R) x (Pi.single k 1) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) (R x) (R (Pi.single k 1)) at hc2
      rw [hsgn k, map_smul] at hc2
      exact hc1.symm.trans ((DFunLike.congr_fun
        (hev.mfderiv_eq (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5))) (Pi.single k 1)).trans hc2)
    have hiso := S.axial_isom a₁ a₂ (axisCornerF5 cc x)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x (Pi.single i 1))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x (Pi.single j 1))
    have htr_g : ∀ (pt : S.M) (_ : pt = axisCornerF5 cc (R x)) (v₁ v₂ : Coord5),
        S.g.form pt v₁ v₂ = S.g.form (axisCornerF5 cc (R x)) v₁ v₂ := by rintro _ rfl _ _; rfl
    rw [hpush i, hpush j] at hiso
    rw [htr_g _ (hact x hdom_x)] at hiso
    simp only [map_smul, _root_.smul_apply, smul_eq_mul] at hiso
    change sgn j * (sgn i * S.g.form (axisCornerF5 cc (R x))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) (R x) (Pi.single i 1))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) (R x) (Pi.single j 1))) =
      axisCornerG5 cc u i j at hiso
    rcases hsgn_pm i with hi | hi <;> rcases hsgn_pm j with hj | hj <;>
      simp only [hi, hj] at hiso ⊢ <;> linarith [hiso]
  have htr_x : ∀ (y₁ y₂ : Coord5) (_ : y₁ = y₂),
      S.g.form (axisCornerF5 cc y₁)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) y₁ (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) y₁ (Pi.single j 1)) =
      S.g.form (axisCornerF5 cc y₂)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) y₂ (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) y₂ (Pi.single j 1)) := by
    rintro _ _ rfl; rfl
  constructor
  · have hRL_x : cornerReflLCLM ![0, u.1, 0, u.2, 0] = ![0, -u.1, 0, u.2, 0] := by
      ext k; fin_cases k <;> simp [cornerReflLCLM]
    have h1 := hrefl_mem cornerReflLCLM
      (fun w => by
        simp only [Pi.norm_def]; congr 1
        refine Finset.sup_congr rfl fun k _ => ?_
        fin_cases k <;> simp [cornerReflLCLM])
      ((vL.1 : ℝ) * Real.pi) ((vL.2 : ℝ) * Real.pi)
      (fun w hw => by
        simp only [axisCornerF5, ← S.flow_comm]
        congr 1
        have h := cc.map_equivariant Real.pi 0 ![w 1, w 2, w 3, w 4] hw
        simpa [cornerReflLCLM, Real.cos_pi, Real.sin_pi] using h)
      axisCornerSgnL
      (fun k => by ext l; fin_cases k <;> fin_cases l <;> simp [cornerReflLCLM, axisCornerSgnL])
      (fun k => by fin_cases k <;> simp [axisCornerSgnL])
    exact (htr_x _ _ hRL_x).symm.trans h1
  · have hRR_x : cornerReflRCLM ![0, u.1, 0, u.2, 0] = ![0, u.1, 0, -u.2, 0] := by
      ext k; fin_cases k <;> simp [cornerReflRCLM]
    have h1 := hrefl_mem cornerReflRCLM
      (fun w => by
        simp only [Pi.norm_def]; congr 1
        refine Finset.sup_congr rfl fun k _ => ?_
        fin_cases k <;> simp [cornerReflRCLM])
      ((vR.1 : ℝ) * Real.pi) ((vR.2 : ℝ) * Real.pi)
      (fun w hw => by
        simp only [axisCornerF5, ← S.flow_comm]
        congr 1
        have h := cc.map_equivariant 0 Real.pi ![w 1, w 2, w 3, w 4] hw
        simpa [cornerReflRCLM, Real.cos_pi, Real.sin_pi] using h)
      axisCornerSgnR
      (fun k => by ext l; fin_cases k <;> fin_cases l <;> simp [cornerReflRCLM, axisCornerSgnR])
      (fun k => by fin_cases k <;> simp [axisCornerSgnR])
    exact (htr_x _ _ hRR_x).symm.trans h1

/-- Slice derivatives of `axisCornerF5 cc` along `x = ![0, p, 0, q₀, 0]`. -/
private lemma axisCornerF5_slice_derivs {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M}
    {vL vR : ℤ × ℤ} (cc : AxisCornerBochnerChart S p₀ vL vR)
    {p q₀ : ℝ} (hp : |p| < cc.δ) (hq : |q₀| < cc.δ) :
    let x : Coord5 := ![0, p, 0, q₀, 0]
    let σ := axisCornerSigma cc
    axisCornerF5 cc x = σ (p, q₀) ∧
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x (Pi.single 0 1) = S.T (σ (p, q₀)) ∧
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x (Pi.single 1 1) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (p, q₀) (planeBasis 0) ∧
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x (Pi.single 3 1) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (p, q₀) (planeBasis 1) ∧
    (vL.1 : ℝ) • S.Φ₁ (σ (p, q₀)) + (vL.2 : ℝ) • S.Φ₂ (σ (p, q₀)) =
      p • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x (Pi.single 2 1) ∧
    (vR.1 : ℝ) • S.Φ₁ (σ (p, q₀)) + (vR.2 : ℝ) • S.Φ₂ (σ (p, q₀)) =
      q₀ • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x (Pi.single 4 1) := by
  intro x σ
  have hδ := cc.δ_pos
  have hx_dom : x ∈ axisCornerDom cc := norm_coord4_slice_lt hδ hp hq
  have hFx : axisCornerF5 cc x = σ (p, q₀) := by simp [axisCornerF5, x, σ, axisCornerSigma, S.station_zero]
  have hF_d : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x :=
    ((axisCornerF5_smooth cc).contMDiffAt ((isOpen_axisCornerDom cc).mem_nhds hx_dom)).mdifferentiableAt (by simp)
  have hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ (Ioo (-cc.δ) cc.δ ×ˢ Ioo (-cc.δ) cc.δ) := by
    have hemb : ContDiff ℝ ∞ (fun u : Plane => (![u.1, 0, u.2, 0] : Coord4)) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact contDiff_fst
      · exact contDiff_const
      · exact contDiff_snd
      · exact contDiff_const
    exact cc.map_smooth.comp hemb.contMDiff.contMDiffOn
      (fun u hu => norm_coord4_slice_lt hδ (abs_lt.mpr hu.1) (abs_lt.mpr hu.2))
  have hσ_d : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (p, q₀) :=
    (hσ_sm.contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨abs_lt.mp hp, abs_lt.mp hq⟩)).mdifferentiableAt (by simp)
  have hcurve : ∀ (γ : ℝ → Coord5) (w : Coord5), γ 0 = x → HasDerivAt γ w 0 →
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (axisCornerF5 cc ∘ γ) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x w := by
    intro γ w hγ0 hγd
    have hF_d' : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) (γ 0) := by rwa [hγ0]
    have hc := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) hF_d' hγd.differentiableAt.mdifferentiableAt) (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (axisCornerF5 cc ∘ γ) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) (γ 0)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ)) at hc
    have hγ_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) = w := by
      rw [mfderiv_eq_fderiv]; change fderiv ℝ γ 0 (1 : ℝ) = w
      simpa using DFunLike.congr_fun hγd.hasFDerivAt.fderiv (1 : ℝ)
    rw [hγ_mf] at hc
    have htr : ∀ (y : Coord5) (_ : y = x),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) y w =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x w := by rintro _ rfl; rfl
    exact hc.trans (htr (γ 0) hγ0)
  have htr_f : ∀ (f₁ f₂ : ℝ → S.M) (_ : f₁ = f₂),
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f₁ 0 (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f₂ 0 (1 : ℝ) := by
    rintro _ _ rfl; rfl
  have he0 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x (Pi.single 0 1) = S.T (σ (p, q₀)) := by
    rw [S.T_gen (σ (p, q₀))]
    let γ : ℝ → Coord5 := fun s => ![s, p, 0, q₀, 0]
    have hγ0 : γ 0 = x := by simp [γ, x]
    have hγd : HasDerivAt γ (Pi.single 0 1) 0 := hasDerivAt_coord5 fun i => by
      fin_cases i
      · simpa [γ] using hasDerivAt_id' (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) p
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) q₀
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have hcomp_eq : axisCornerF5 cc ∘ γ = fun s => S.stationFlow s (σ (p, q₀)) :=
      funext fun s => by simp [axisCornerF5, γ, σ, axisCornerSigma]
    exact (hcurve γ (Pi.single 0 1) hγ0 hγd).symm.trans (htr_f _ _ hcomp_eq)
  have he1 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x (Pi.single 1 1) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (p, q₀) (planeBasis 0) := by
    let γ : ℝ → Coord5 := fun t => ![0, p + t, 0, q₀, 0]
    let β : ℝ → Plane := fun t => (p + t, q₀)
    have hγ0 : γ 0 = x := by simp [γ, x]
    have hγd : HasDerivAt γ (Pi.single 1 1) 0 := hasDerivAt_coord5 fun i => by
      fin_cases i
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using (hasDerivAt_id' (0 : ℝ)).const_add p
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) q₀
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have hβd : HasDerivAt β (planeBasis 0) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_add p).prodMk (hasDerivAt_const (0 : ℝ) q₀)
    have hcomp_eq : axisCornerF5 cc ∘ γ = σ ∘ β :=
      funext fun t => by simp [axisCornerF5, γ, β, σ, axisCornerSigma, S.station_zero]
    have hβ0 : β 0 = (p, q₀) := by simp [β]
    have hσ_d' : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (β 0) := by rwa [hβ0]
    have hc := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) hσ_d' hβd.differentiableAt.mdifferentiableAt) (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (σ ∘ β) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (β 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) β 0 (1 : ℝ)) at hc
    have hβ_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) β 0 (1 : ℝ) = planeBasis 0 := by
      rw [mfderiv_eq_fderiv]; change fderiv ℝ β 0 (1 : ℝ) = planeBasis 0
      simpa using DFunLike.congr_fun hβd.hasFDerivAt.fderiv (1 : ℝ)
    rw [hβ_mf] at hc
    have htr : ∀ (u : Plane) (_ : u = (p, q₀)),
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis 0) =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (p, q₀) (planeBasis 0) := by rintro _ rfl; rfl
    exact (hcurve γ (Pi.single 1 1) hγ0 hγd).symm.trans ((htr_f _ _ hcomp_eq).trans (hc.trans (htr (β 0) hβ0)))
  have he3 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x (Pi.single 3 1) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (p, q₀) (planeBasis 1) := by
    let γ : ℝ → Coord5 := fun t => ![0, p, 0, q₀ + t, 0]
    let β : ℝ → Plane := fun t => (p, q₀ + t)
    have hγ0 : γ 0 = x := by simp [γ, x]
    have hγd : HasDerivAt γ (Pi.single 3 1) 0 := hasDerivAt_coord5 fun i => by
      fin_cases i
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) p
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using (hasDerivAt_id' (0 : ℝ)).const_add q₀
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have hβd : HasDerivAt β (planeBasis 1) 0 :=
      (hasDerivAt_const (0 : ℝ) p).prodMk ((hasDerivAt_id' (0 : ℝ)).const_add q₀)
    have hcomp_eq : axisCornerF5 cc ∘ γ = σ ∘ β :=
      funext fun t => by simp [axisCornerF5, γ, β, σ, axisCornerSigma, S.station_zero]
    have hβ0 : β 0 = (p, q₀) := by simp [β]
    have hσ_d' : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (β 0) := by rwa [hβ0]
    have hc := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) hσ_d' hβd.differentiableAt.mdifferentiableAt) (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (σ ∘ β) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (β 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) β 0 (1 : ℝ)) at hc
    have hβ_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) β 0 (1 : ℝ) = planeBasis 1 := by
      rw [mfderiv_eq_fderiv]; change fderiv ℝ β 0 (1 : ℝ) = planeBasis 1
      simpa using DFunLike.congr_fun hβd.hasFDerivAt.fderiv (1 : ℝ)
    rw [hβ_mf] at hc
    have htr : ∀ (u : Plane) (_ : u = (p, q₀)),
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis 1) =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (p, q₀) (planeBasis 1) := by rintro _ rfl; rfl
    exact (hcurve γ (Pi.single 3 1) hγ0 hγd).symm.trans ((htr_f _ _ hcomp_eq).trans (hc.trans (htr (β 0) hβ0)))
  have he2 : (vL.1 : ℝ) • S.Φ₁ (σ (p, q₀)) + (vL.2 : ℝ) • S.Φ₂ (σ (p, q₀)) =
      p • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x (Pi.single 2 1) := by
    rw [← mfderiv_axialFlow_lin S (vL.1 : ℝ) (vL.2 : ℝ) (σ (p, q₀))]
    let γ : ℝ → Coord5 := fun θ => ![0, Real.cos θ * p, Real.sin θ * p, q₀, 0]
    have hγ0 : γ 0 = x := by simp [γ, x]
    have hγd : HasDerivAt γ (p • Pi.single 2 1) 0 := hasDerivAt_coord5 fun i => by
      fin_cases i
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using (Real.hasDerivAt_cos (0 : ℝ)).mul_const p
      · simpa [γ] using (Real.hasDerivAt_sin (0 : ℝ)).mul_const p
      · simpa [γ] using hasDerivAt_const (0 : ℝ) q₀
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have hcomp_eq : (fun θ => S.axialFlow ((vL.1 : ℝ) * θ) ((vL.2 : ℝ) * θ) (σ (p, q₀))) =
        axisCornerF5 cc ∘ γ := funext fun θ => by
      simpa [Function.comp_def, axisCornerF5, γ, σ, axisCornerSigma, S.station_zero] using
        cc.map_equivariant θ 0 ![p, 0, q₀, 0] (norm_coord4_slice_lt hδ hp hq)
    exact (htr_f _ _ hcomp_eq).trans ((hcurve γ (p • Pi.single 2 1) hγ0 hγd).trans (map_smul _ p _))
  have he4 : (vR.1 : ℝ) • S.Φ₁ (σ (p, q₀)) + (vR.2 : ℝ) • S.Φ₂ (σ (p, q₀)) =
      q₀ • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) x (Pi.single 4 1) := by
    rw [← mfderiv_axialFlow_lin S (vR.1 : ℝ) (vR.2 : ℝ) (σ (p, q₀))]
    let γ : ℝ → Coord5 := fun θ => ![0, p, 0, Real.cos θ * q₀, Real.sin θ * q₀]
    have hγ0 : γ 0 = x := by simp [γ, x]
    have hγd : HasDerivAt γ (q₀ • Pi.single 4 1) 0 := hasDerivAt_coord5 fun i => by
      fin_cases i
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) p
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using (Real.hasDerivAt_cos (0 : ℝ)).mul_const q₀
      · simpa [γ] using (Real.hasDerivAt_sin (0 : ℝ)).mul_const q₀
    have hcomp_eq : (fun θ => S.axialFlow ((vR.1 : ℝ) * θ) ((vR.2 : ℝ) * θ) (σ (p, q₀))) =
        axisCornerF5 cc ∘ γ := funext fun θ => by
      simpa [Function.comp_def, axisCornerF5, γ, σ, axisCornerSigma, S.station_zero] using
        cc.map_equivariant 0 θ ![p, 0, q₀, 0] (norm_coord4_slice_lt hδ hp hq)
    exact (htr_f _ _ hcomp_eq).trans ((hcurve γ (q₀ • Pi.single 4 1) hγ0 hγd).trans (map_smul _ q₀ _))
  exact ⟨hFx, he0, he1, he3, he2, he4⟩

/-- Smooth diagonal-at-zero metric `q_c`, smooth factored Gram `H_c`, and positive factor `Y₀`
on a symmetric square `(-a, a)²` around an axis-axis corner `p₀`. -/
private theorem axisCorner_metric_setup {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {p₀ : S.M} {vL vR : ℤ × ℤ} (cc : AxisCornerBochnerChart S p₀ vL vR) :
    ∃ (a : ℝ) (Y₀ : Plane → ℝ),
      0 < a ∧ a ≤ cc.δ / 2 ∧
      (∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun u => axisCornerQc cc u i j) (Ioo (-a) a ×ˢ Ioo (-a) a)) ∧
      (∀ u ∈ Ioo (-a) a ×ˢ Ioo (-a) a, WeylMap.IsPosDef2 (axisCornerQc cc u)) ∧
      (∀ u ∈ Ioo (-a) a ×ˢ Ioo (-a) a,
        axisCornerQc cc (-u.1, u.2) 0 0 = axisCornerQc cc u 0 0 ∧
        axisCornerQc cc (-u.1, u.2) 1 1 = axisCornerQc cc u 1 1 ∧
        axisCornerQc cc (-u.1, u.2) 0 1 = -axisCornerQc cc u 0 1) ∧
      (∀ u ∈ Ioo (-a) a ×ˢ Ioo (-a) a,
        axisCornerQc cc (u.1, -u.2) 0 0 = axisCornerQc cc u 0 0 ∧
        axisCornerQc cc (u.1, -u.2) 1 1 = axisCornerQc cc u 1 1 ∧
        axisCornerQc cc (u.1, -u.2) 0 1 = -axisCornerQc cc u 0 1) ∧
      (∀ u ∈ Ioo 0 a ×ˢ Ioo 0 a, axisCornerQc cc u =
        (Matrix.of fun r s =>
          S.g.form (axisCornerSigma cc u)
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (axisCornerSigma cc) u (planeBasis r))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (axisCornerSigma cc) u (planeBasis s))) -
        (Matrix.of fun i r =>
          S.g.form (axisCornerSigma cc u) (killingVec S i (axisCornerSigma cc u))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (axisCornerSigma cc) u (planeBasis r)))ᵀ *
          (S.killingGram (axisCornerSigma cc u))⁻¹ *
          (Matrix.of fun i r =>
            S.g.form (axisCornerSigma cc u) (killingVec S i (axisCornerSigma cc u))
              (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (axisCornerSigma cc) u (planeBasis r)))) ∧
      ContDiffOn ℝ ∞ Y₀ (Ioo (-a) a ×ˢ Ioo (-a) a) ∧
      0 < Y₀ (0, 0) ∧
      (∀ u ∈ Ioo (-a) a ×ˢ Ioo (-a) a, Y₀ (-u.1, u.2) = Y₀ u ∧ Y₀ (u.1, -u.2) = Y₀ u) ∧
      (∀ u ∈ Ioo 0 a ×ˢ Ioo 0 a,
        u.1 * u.2 * Y₀ u = yB S c1 (c1.proj (axisCornerSigma cc u))) := by
  have hδ := cc.δ_pos
  let Q₀ : Set Plane := Ioo (-cc.δ) cc.δ ×ˢ Ioo (-cc.δ) cc.δ
  have hQ₀_open : IsOpen Q₀ := isOpen_Ioo.prod isOpen_Ioo
  have h0Q₀ : (0, 0) ∈ Q₀ := ⟨⟨by linarith, hδ⟩, ⟨by linarith, hδ⟩⟩
  let emb : Plane → Coord5 := fun u => ![0, u.1, 0, u.2, 0]
  have hemb_sm : ContDiff ℝ ∞ emb := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const
    · exact contDiff_fst
    · exact contDiff_const
    · exact contDiff_snd
    · exact contDiff_const
  have hemb_maps : MapsTo emb Q₀ (axisCornerDom cc) := fun u hu =>
    norm_coord4_slice_lt hδ (abs_lt.mpr hu.1) (abs_lt.mpr hu.2)
  have hg5_sm : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun u => axisCornerG5 cc u i j) Q₀ := fun i j =>
    (metric_pullback_smooth_of_local_diffeo S (isOpen_axisCornerDom cc) (axisCornerF5_smooth cc)
      (fun _ hx => axisCornerF5_diffeo cc hx) i j).comp hemb_sm.contDiffOn hemb_maps
  have hg5_symm : ∀ (u : Plane) (i j : Fin 5), axisCornerG5 cc u i j = axisCornerG5 cc u j i :=
    fun _ _ _ => S.g.symmetric _ _ _
  -- At `x = 0`, spatial frame agrees with `cc.map` at `0` (hence orthonormal), and `0`-th row/col is orthogonal
  have hF0_eq : axisCornerF5 cc 0 = p₀ := by
    have h04 : (![(0 : ℝ), 0, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> rfl
    simp only [axisCornerF5, Pi.zero_apply, S.station_zero]
    rw [h04, cc.map_zero]
  have hF0_spatial : ∀ k : Fin 4,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) 0 (Pi.single k.succ 1) =
      mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) cc.map 0 (Pi.single k 1) := by
    intro k
    let ι : Coord4 →L[ℝ] Coord5 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w => ![0, w 0, w 1, w 2, w 3]
          map_add' := fun a b => by ext i; fin_cases i <;> simp
          map_smul' := fun c a => by ext i; fin_cases i <;> simp }
    have hcomp : axisCornerF5 cc ∘ ι = cc.map := funext fun w => by
      have hι0 : (ι w) 0 = 0 := rfl
      have hιw : (![(ι w) 1, (ι w) 2, (ι w) 3, (ι w) 4] : Coord4) = w := by
        ext i; fin_cases i <;> rfl
      change S.stationFlow ((ι w) 0) (cc.map ![(ι w) 1, (ι w) 2, (ι w) 3, (ι w) 4]) = cc.map w
      rw [hι0, hιw, S.station_zero]
    have h0dom : (0 : Coord5) ∈ axisCornerDom cc := by
      change ‖(![(0 : ℝ), 0, 0, 0] : Coord4)‖ < cc.δ
      simpa using norm_coord4_slice_lt hδ (by simpa using hδ) (by simpa using hδ)
    have hι0 : ι 0 = 0 := map_zero ι
    have hF_d : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) (ι 0) := by
      rw [hι0]
      exact ((axisCornerF5_smooth cc).contMDiffAt ((isOpen_axisCornerDom cc).mem_nhds h0dom)).mdifferentiableAt (by simp)
    have hc := DFunLike.congr_fun (mfderiv_comp (0 : Coord4) hF_d
      (((ι.contDiff (n := ∞)).contMDiff (0 : Coord4)).mdifferentiableAt (by simp))) (Pi.single k 1)
    have hιmf : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) ι 0 = ι := by
      rw [mfderiv_eq_fderiv]; exact ι.hasFDerivAt.fderiv
    rw [hιmf, hcomp] at hc
    change mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) cc.map 0 (Pi.single k 1) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) (ι 0) (ι (Pi.single k 1)) at hc
    have hιe : ι (Pi.single k 1) = Pi.single k.succ (1 : ℝ) := by
      ext j; fin_cases k <;> fin_cases j <;> simp [ι]
    rw [hιe] at hc
    have htr : ∀ (y : Coord5) (_ : y = 0),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) y (Pi.single k.succ 1) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) 0 (Pi.single k.succ 1) := by rintro _ rfl; rfl
    exact (hc.trans (htr (ι 0) hι0)).symm
  have h0_eq : (![0, (0 : ℝ), 0, 0, 0] : Coord5) = 0 := by ext i; fin_cases i <;> rfl
  have htr_g0 : ∀ (i j : Fin 5) (y : Coord5) (_ : y = 0),
      S.g.form (axisCornerF5 cc y)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) y (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) y (Pi.single j 1)) =
      S.g.form (axisCornerF5 cc 0)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) 0 (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) 0 (Pi.single j 1)) := by
    rintro _ _ _ rfl; rfl
  have hg5_0_eq : ∀ i j : Fin 5, axisCornerG5 cc (0, 0) i j =
      S.g.form (axisCornerF5 cc 0)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) 0 (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) 0 (Pi.single j 1)) :=
    fun i j => htr_g0 i j ![0, 0, 0, 0, 0] h0_eq
  have hg5_0_spatial : ∀ k l : Fin 4, axisCornerG5 cc (0, 0) k.succ l.succ = if k = l then 1 else 0 := by
    intro k l
    rw [hg5_0_eq k.succ l.succ, hF0_spatial k, hF0_spatial l]
    have htr : ∀ (p : S.M) (_ : p = p₀) (v₁ v₂ : Coord5),
        S.g.form p v₁ v₂ = S.g.form p₀ v₁ v₂ := by rintro _ rfl _ _; rfl
    rw [htr (axisCornerF5 cc 0) hF0_eq]
    exact cc.orthonormal_at_zero k l
  have hg5_0_0j : ∀ j : Fin 5, j ≠ 0 → axisCornerG5 cc (0, 0) 0 j = 0 := by
    intro j hj
    have hp := axisCornerG5_refl_parity cc (u := (0, 0)) (by simpa using hδ) (by simpa using hδ) 0 j
    rw [neg_zero] at hp
    fin_cases j
    · exact absurd rfl hj
    · have h1 : axisCornerG5 cc (0, 0) 0 1 = -axisCornerG5 cc (0, 0) 0 1 := by
        simpa [axisCornerSgnL] using hp.1
      change axisCornerG5 cc (0, 0) 0 1 = 0; linarith
    · have h1 : axisCornerG5 cc (0, 0) 0 2 = -axisCornerG5 cc (0, 0) 0 2 := by
        simpa [axisCornerSgnL] using hp.1
      change axisCornerG5 cc (0, 0) 0 2 = 0; linarith
    · have h1 : axisCornerG5 cc (0, 0) 0 3 = -axisCornerG5 cc (0, 0) 0 3 := by
        simpa [axisCornerSgnR] using hp.2
      change axisCornerG5 cc (0, 0) 0 3 = 0; linarith
    · have h1 : axisCornerG5 cc (0, 0) 0 4 = -axisCornerG5 cc (0, 0) 0 4 := by
        simpa [axisCornerSgnR] using hp.2
      change axisCornerG5 cc (0, 0) 0 4 = 0; linarith
  have hg5_00_neg : axisCornerG5 cc (0, 0) 0 0 < 0 := by
    have h0dom : (0 : Coord5) ∈ axisCornerDom cc := by
      change ‖(![(0 : ℝ), 0, 0, 0] : Coord4)‖ < cc.δ
      simpa using norm_coord4_slice_lt hδ (by simpa using hδ) (by simpa using hδ)
    have hneg := neg_of_orth_spacelike_frame S (axisCornerF5 cc 0) (axisCornerF5_diffeo cc h0dom)
      (fun i j hij => by
        refine (hg5_0_eq i j).symm.trans ?_
        revert hij
        refine Fin.cases ?_ (fun i' => ?_) i
        · intro hij; exact hg5_0_0j j hij.symm
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro hij; rw [hg5_symm]; exact hg5_0_0j i'.succ hij
          · intro hij
            have hne : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
            rw [hg5_0_spatial i' j']; simp [hne])
      (fun j hj => by
        refine lt_of_lt_of_eq ?_ (hg5_0_eq j j)
        revert hj
        refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j
        rw [hg5_0_spatial j' j']; simp)
    rw [hg5_0_eq 0 0]; exact hneg
  -- Smoothness and positivity of `axisCornerQc` and negativity of `det (axisCornerHc)` at `(0, 0)`
  have hHc_sm : ∀ a b : Fin 3, ContDiffOn ℝ ∞ (fun u => axisCornerHc cc u a b) Q₀ := fun a b =>
    hg5_sm (![0, 2, 4] a) (![0, 2, 4] b)
  have hdetHc_sm : ContDiffOn ℝ ∞ (fun u => (axisCornerHc cc u).det) Q₀ := by
    have hfn : (fun u => (axisCornerHc cc u).det) = fun u =>
        axisCornerHc cc u 0 0 * (axisCornerHc cc u 1 1 * axisCornerHc cc u 2 2 -
          axisCornerHc cc u 1 2 * axisCornerHc cc u 2 1) -
        axisCornerHc cc u 0 1 * (axisCornerHc cc u 1 0 * axisCornerHc cc u 2 2 -
          axisCornerHc cc u 1 2 * axisCornerHc cc u 2 0) +
        axisCornerHc cc u 0 2 * (axisCornerHc cc u 1 0 * axisCornerHc cc u 2 1 -
          axisCornerHc cc u 1 1 * axisCornerHc cc u 2 0) := by
      funext u; simp [Matrix.det_fin_three]; ring
    rw [hfn]
    exact (((hHc_sm 0 0).mul (((hHc_sm 1 1).mul (hHc_sm 2 2)).sub ((hHc_sm 1 2).mul (hHc_sm 2 1)))).sub
      ((hHc_sm 0 1).mul (((hHc_sm 1 0).mul (hHc_sm 2 2)).sub ((hHc_sm 1 2).mul (hHc_sm 2 0))))).add
      ((hHc_sm 0 2).mul (((hHc_sm 1 0).mul (hHc_sm 2 1)).sub ((hHc_sm 1 1).mul (hHc_sm 2 0))))
  have hdetHc_0 : (axisCornerHc cc (0, 0)).det = axisCornerG5 cc (0, 0) 0 0 := by
    have h02 : axisCornerG5 cc (0, 0) 0 2 = 0 := hg5_0_0j 2 (by decide)
    have h04 : axisCornerG5 cc (0, 0) 0 4 = 0 := hg5_0_0j 4 (by decide)
    have h20 : axisCornerG5 cc (0, 0) 2 0 = 0 := by rw [hg5_symm, h02]
    have h40 : axisCornerG5 cc (0, 0) 4 0 = 0 := by rw [hg5_symm, h04]
    have h22 : axisCornerG5 cc (0, 0) 2 2 = 1 := by simpa using hg5_0_spatial 1 1
    have h44 : axisCornerG5 cc (0, 0) 4 4 = 1 := by simpa using hg5_0_spatial 3 3
    have h24 : axisCornerG5 cc (0, 0) 2 4 = 0 := by simpa using hg5_0_spatial 1 3
    have h42 : axisCornerG5 cc (0, 0) 4 2 = 0 := by simpa using hg5_0_spatial 3 1
    simp [axisCornerHc, Matrix.det_fin_three, h02, h04, h20, h40, h22, h44, h24, h42]
  have hQc_sm : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun u => axisCornerQc cc u i j) Q₀ := fun i j => by
    fin_cases i <;> fin_cases j <;> simp only [axisCornerQc, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    · exact hg5_sm 1 1
    · exact hg5_sm 1 3
    · exact hg5_sm 3 1
    · exact hg5_sm 3 3
  have hQc_0_00 : axisCornerQc cc (0, 0) 0 0 = 1 := by simpa [axisCornerQc] using hg5_0_spatial 0 0
  have hQc_0_11 : axisCornerQc cc (0, 0) 1 1 = 1 := by simpa [axisCornerQc] using hg5_0_spatial 2 2
  have hQc_0_01 : axisCornerQc cc (0, 0) 0 1 = 0 := by simpa [axisCornerQc] using hg5_0_spatial 0 2
  have hQc_0_10 : axisCornerQc cc (0, 0) 1 0 = 0 := by simpa [axisCornerQc] using hg5_0_spatial 2 0
  have hdetQc_sm : ContDiffOn ℝ ∞ (fun u => (axisCornerQc cc u).det) Q₀ := by
    have hfn : (fun u => (axisCornerQc cc u).det) = fun u =>
        axisCornerQc cc u 0 0 * axisCornerQc cc u 1 1 - axisCornerQc cc u 0 1 * axisCornerQc cc u 1 0 := by
      funext u; simp [Matrix.det_fin_two]
    rw [hfn]
    exact ((hQc_sm 0 0).mul (hQc_sm 1 1)).sub ((hQc_sm 0 1).mul (hQc_sm 1 0))
  have hdetQc_0 : (axisCornerQc cc (0, 0)).det = 1 := by
    simp [Matrix.det_fin_two, hQc_0_00, hQc_0_11, hQc_0_01, hQc_0_10]
  -- Shrink to `(-a, a)²` where `det H_c < 0`, `q_c 0 0 > 0`, `det q_c > 0`, and `a ≤ cc.δ / 2`
  have hev_nhd : ∀ᶠ u in 𝓝 ((0 : ℝ), (0 : ℝ)),
      u ∈ Q₀ ∧ (axisCornerHc cc u).det < 0 ∧ 0 < axisCornerQc cc u 0 0 ∧ 0 < (axisCornerQc cc u).det := by
    filter_upwards [hQ₀_open.mem_nhds h0Q₀,
      (hdetHc_sm.contDiffAt (hQ₀_open.mem_nhds h0Q₀)).continuousAt.eventually
        (Iio_mem_nhds (show (axisCornerHc cc (0, 0)).det < 0 by rw [hdetHc_0]; exact hg5_00_neg)),
      ((hQc_sm 0 0).contDiffAt (hQ₀_open.mem_nhds h0Q₀)).continuousAt.eventually
        (Ioi_mem_nhds (show (0 : ℝ) < axisCornerQc cc (0, 0) 0 0 by rw [hQc_0_00]; norm_num)),
      (hdetQc_sm.contDiffAt (hQ₀_open.mem_nhds h0Q₀)).continuousAt.eventually
        (Ioi_mem_nhds (show (0 : ℝ) < (axisCornerQc cc (0, 0)).det by rw [hdetQc_0]; norm_num))] with u h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hev_nhd
  let a : ℝ := min (r₀ / 2) (cc.δ / 2)
  have ha_pos : 0 < a := lt_min (half_pos hr₀_pos) (half_pos hδ)
  have ha_le : a ≤ cc.δ / 2 := min_le_right _ _
  let Q : Set Plane := Ioo (-a) a ×ˢ Ioo (-a) a
  have hQ_sub_ball : Q ⊆ ball (0, 0) r₀ := fun u hu => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have ha_lt : a < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
    exact ⟨by simp only [Real.dist_eq, sub_zero]; rw [abs_lt]; constructor <;> linarith [hu.1.1, hu.1.2],
      by simp only [Real.dist_eq, sub_zero]; rw [abs_lt]; constructor <;> linarith [hu.2.1, hu.2.2]⟩
  have hQ_sub_Q₀ : Q ⊆ Q₀ := fun u hu => (hr₀ (hQ_sub_ball hu)).1
  have hdetHc_neg : ∀ u ∈ Q, (axisCornerHc cc u).det < 0 := fun u hu => (hr₀ (hQ_sub_ball hu)).2.1
  let Y₀ : Plane → ℝ := fun u => 2 * Real.sqrt (-(axisCornerHc cc u).det)
  have hY₀_sm : ContDiffOn ℝ ∞ Y₀ Q :=
    contDiffOn_const.mul ((hdetHc_sm.mono hQ_sub_Q₀).neg.sqrt fun u hu => (neg_pos.mpr (hdetHc_neg u hu)).ne')
  have h0Q : (0, 0) ∈ Q := ⟨⟨by linarith, ha_pos⟩, ⟨by linarith, ha_pos⟩⟩
  have hY₀_0_pos : 0 < Y₀ (0, 0) :=
    mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr (hdetHc_neg (0, 0) h0Q)))
  have hY₀_even : ∀ u ∈ Q, Y₀ (-u.1, u.2) = Y₀ u ∧ Y₀ (u.1, -u.2) = Y₀ u := by
    intro u hu
    have hu₀ := hQ_sub_Q₀ hu
    have hpar := axisCornerG5_refl_parity cc (abs_lt.mpr hu₀.1) (abs_lt.mpr hu₀.2)
    have hdetL : (axisCornerHc cc (-u.1, u.2)).det = (axisCornerHc cc u).det := by
      let DL : Mat := Matrix.diagonal ![1, -1, 1]
      have heq : axisCornerHc cc (-u.1, u.2) = DL * axisCornerHc cc u * DL := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [axisCornerHc, DL, Matrix.diagonal_mul, Matrix.mul_diagonal, (hpar _ _).1, axisCornerSgnL]
      rw [heq, Matrix.det_mul, Matrix.det_mul]
      have hDL : DL.det = -1 := by simp [DL, Matrix.det_diagonal, Fin.prod_univ_three]
      rw [hDL]; ring
    have hdetR : (axisCornerHc cc (u.1, -u.2)).det = (axisCornerHc cc u).det := by
      let DR : Mat := Matrix.diagonal ![1, 1, -1]
      have heq : axisCornerHc cc (u.1, -u.2) = DR * axisCornerHc cc u * DR := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [axisCornerHc, DR, Matrix.diagonal_mul, Matrix.mul_diagonal, (hpar _ _).2, axisCornerSgnR]
      rw [heq, Matrix.det_mul, Matrix.det_mul]
      have hDR : DR.det = -1 := by simp [DR, Matrix.det_diagonal, Fin.prod_univ_three]
      rw [hDR]; ring
    exact ⟨by simp [Y₀, hdetL], by simp [Y₀, hdetR]⟩
  -- On `(0, a) × (0, a)`, verify Schur metric identity and `yM` factorization
  have hpos_props : ∀ u ∈ Ioo 0 a ×ˢ Ioo 0 a,
      (axisCornerQc cc u =
        (Matrix.of fun r s =>
          S.g.form (axisCornerSigma cc u)
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (axisCornerSigma cc) u (planeBasis r))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (axisCornerSigma cc) u (planeBasis s))) -
        (Matrix.of fun i r =>
          S.g.form (axisCornerSigma cc u) (killingVec S i (axisCornerSigma cc u))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (axisCornerSigma cc) u (planeBasis r)))ᵀ *
          (S.killingGram (axisCornerSigma cc u))⁻¹ *
          (Matrix.of fun i r =>
            S.g.form (axisCornerSigma cc u) (killingVec S i (axisCornerSigma cc u))
              (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (axisCornerSigma cc) u (planeBasis r)))) ∧
      u.1 * u.2 * Y₀ u = yB S c1 (c1.proj (axisCornerSigma cc u)) := by
    rintro ⟨p, q₀⟩ hu
    have huQ : (p, q₀) ∈ Q := ⟨⟨by linarith [hu.1.1, ha_pos], hu.1.2⟩, ⟨by linarith [hu.2.1, ha_pos], hu.2.2⟩⟩
    have hu₀ := hQ_sub_Q₀ huQ
    have hp : |p| < cc.δ := abs_lt.mpr hu₀.1
    have hq : |q₀| < cc.δ := abs_lt.mpr hu₀.2
    obtain ⟨hFx, he0, he1, he3, he2, he4⟩ := axisCornerF5_slice_derivs cc hp hq
    have htr_g : ∀ (pt : S.M) (_ : pt = axisCornerSigma cc (p, q₀)) (v₁ v₂ : Coord5),
        S.g.form (axisCornerSigma cc (p, q₀)) v₁ v₂ = S.g.form pt v₁ v₂ := by rintro _ rfl _ _; rfl
    have hg5_at : ∀ i j : Fin 5,
        S.g.form (axisCornerF5 cc ![0, p, 0, q₀, 0])
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) ![0, p, 0, q₀, 0] (Pi.single i 1))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) ![0, p, 0, q₀, 0] (Pi.single j 1)) =
        axisCornerG5 cc (p, q₀) i j := fun _ _ => rfl
    have hM_K : ∀ k : Fin 3,
        ∑ i : Fin 3, axisCornerM vL vR i k • killingVec S i (axisCornerSigma cc (p, q₀)) =
          ![1, p, q₀] k • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) ![0, p, 0, q₀, 0]
            (Pi.single (![0, 2, 4] k) 1) := by
      intro k; fin_cases k
      · rw [Fin.sum_univ_three]; simpa [axisCornerM, killingVec] using he0.symm
      · rw [Fin.sum_univ_three]; simpa [axisCornerM, killingVec] using he2
      · rw [Fin.sum_univ_three]; simpa [axisCornerM, killingVec] using he4
    have hcirc := cc.map_circular p q₀ hu.1.1.le hu.2.1.le (norm_coord4_slice_lt hδ hp hq)
    -- Mixed matrix vanishes identically because `Mᵀ * g_mix = 0` and `M` is invertible
    let g_mix : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i r =>
      S.g.form (axisCornerSigma cc (p, q₀)) (killingVec S i (axisCornerSigma cc (p, q₀)))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (axisCornerSigma cc) (p, q₀) (planeBasis r))
    have hMgmix : (axisCornerM vL vR)ᵀ * g_mix = 0 := by
      ext k r
      have hLHS : ((axisCornerM vL vR)ᵀ * g_mix) k r =
          S.g.form (axisCornerSigma cc (p, q₀))
            (∑ i : Fin 3, axisCornerM vL vR i k • killingVec S i (axisCornerSigma cc (p, q₀)))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (axisCornerSigma cc) (p, q₀) (planeBasis r)) := by
        simp only [g_mix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, map_sum,
          FunLike.coe_sum, Finset.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
      rw [hLHS, hM_K k, htr_g (axisCornerF5 cc ![0, p, 0, q₀, 0]) hFx,
        map_smul, _root_.smul_apply, smul_eq_mul]
      fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [← he1]
        have h0 : S.g.form (axisCornerF5 cc ![0, p, 0, q₀, 0])
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) ![0, p, 0, q₀, 0] (Pi.single (![0, 2, 4] k) 1))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) ![0, p, 0, q₀, 0] (Pi.single 1 1)) = 0 :=
          hcirc (![0, 2, 4] k) (by fin_cases k <;> decide) 1 (by decide)
        rw [h0, mul_zero]; rfl
      · rw [← he3]
        have h0 : S.g.form (axisCornerF5 cc ![0, p, 0, q₀, 0])
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) ![0, p, 0, q₀, 0] (Pi.single (![0, 2, 4] k) 1))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) ![0, p, 0, q₀, 0] (Pi.single 3 1)) = 0 :=
          hcirc (![0, 2, 4] k) (by fin_cases k <;> decide) 3 (by decide)
        rw [h0, mul_zero]; rfl
    have hgmix_zero : g_mix = 0 := by
      have hMT_ne : ((axisCornerM vL vR)ᵀ).det ≠ 0 := by
        rw [Matrix.det_transpose]; exact axisCornerM_det_ne cc
      calc g_mix = ((axisCornerM vL vR)ᵀ)⁻¹ * ((axisCornerM vL vR)ᵀ * g_mix) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMT_ne), Matrix.one_mul]
        _ = 0 := by rw [hMgmix, Matrix.mul_zero]
    have hq_eq : axisCornerQc cc (p, q₀) =
        (Matrix.of fun r s =>
          S.g.form (axisCornerSigma cc (p, q₀))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (axisCornerSigma cc) (p, q₀) (planeBasis r))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (axisCornerSigma cc) (p, q₀) (planeBasis s))) -
        g_mixᵀ * (S.killingGram (axisCornerSigma cc (p, q₀)))⁻¹ * g_mix := by
      rw [hgmix_zero, Matrix.mul_zero, sub_zero]
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, axisCornerQc] <;>
        rw [htr_g (axisCornerF5 cc ![0, p, 0, q₀, 0]) hFx]
      · rw [← he1, hg5_at]; rfl
      · rw [← he1, ← he3, hg5_at]; rfl
      · rw [← he3, ← he1, hg5_at]; rfl
      · rw [← he3, hg5_at]; rfl
    -- Gram matrix factorization `Mᵀ * G * M = diag(1, p, q₀) * H_c * diag(1, p, q₀)`
    have hG_fac : (axisCornerM vL vR)ᵀ * S.killingGram (axisCornerSigma cc (p, q₀)) * axisCornerM vL vR =
        Matrix.diagonal ![1, p, q₀] * axisCornerHc cc (p, q₀) * Matrix.diagonal ![1, p, q₀] := by
      ext k l
      have hLHS : ((axisCornerM vL vR)ᵀ * S.killingGram (axisCornerSigma cc (p, q₀)) * axisCornerM vL vR) k l =
          S.g.form (axisCornerSigma cc (p, q₀))
            (∑ i : Fin 3, axisCornerM vL vR i k • killingVec S i (axisCornerSigma cc (p, q₀)))
            (∑ j : Fin 3, axisCornerM vL vR j l • killingVec S j (axisCornerSigma cc (p, q₀))) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, killingGram_apply, map_sum,
          FunLike.coe_sum, Finset.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hLHS, hM_K k, hM_K l, htr_g (axisCornerF5 cc ![0, p, 0, q₀, 0]) hFx]
      simp only [map_smul, _root_.smul_apply, smul_eq_mul, hg5_at,
        axisCornerHc, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
      ring
    have hdetG : (S.killingGram (axisCornerSigma cc (p, q₀))).det =
        (p * q₀) ^ 2 * (axisCornerHc cc (p, q₀)).det := by
      have h := congrArg Matrix.det hG_fac
      simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_mul] at h
      have hsq : (axisCornerM vL vR).det * (S.killingGram (axisCornerSigma cc (p, q₀))).det *
          (axisCornerM vL vR).det =
          (axisCornerM vL vR).det ^ 2 * (S.killingGram (axisCornerSigma cc (p, q₀))).det := by ring
      rw [hsq, axisCornerM_det_sq cc, one_mul] at h
      linarith [h]
    have hreg : axisCornerSigma cc (p, q₀) ∈ regularExterior S :=
      (cc.map_regular_iff ![p, 0, q₀, 0] (norm_coord4_slice_lt hδ hp hq)).mpr
        ⟨Or.inl hu.1.1.ne', Or.inl hu.2.1.ne'⟩
    have hy : p * q₀ * Y₀ (p, q₀) = yB S c1 (c1.proj (axisCornerSigma cc (p, q₀))) := by
      rw [← yM_eq_yB S c1 hreg, yM, hdetG]
      have hneg_eq : -((p * q₀) ^ 2 * (axisCornerHc cc (p, q₀)).det) =
          (p * q₀) ^ 2 * (-(axisCornerHc cc (p, q₀)).det) := by ring
      rw [hneg_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hu.1.1 hu.2.1).le]
      simp only [Y₀]; ring
    exact ⟨hq_eq, hy⟩
  refine ⟨a, Y₀, ha_pos, ha_le,
    fun i j => (hQc_sm i j).mono hQ_sub_Q₀,
    fun u hu => ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [axisCornerQc, hg5_symm],
      (hr₀ (hQ_sub_ball hu)).2.2.1, (hr₀ (hQ_sub_ball hu)).2.2.2⟩,
    fun u hu => by
      have hu₀ := hQ_sub_Q₀ hu
      have hpar := axisCornerG5_refl_parity cc (abs_lt.mpr hu₀.1) (abs_lt.mpr hu₀.2)
      exact ⟨by simpa [axisCornerQc, axisCornerSgnL] using (hpar 1 1).1,
        by simpa [axisCornerQc, axisCornerSgnL] using (hpar 3 3).1,
        by simpa [axisCornerQc, axisCornerSgnL] using (hpar 1 3).1⟩,
    fun u hu => by
      have hu₀ := hQ_sub_Q₀ hu
      have hpar := axisCornerG5_refl_parity cc (abs_lt.mpr hu₀.1) (abs_lt.mpr hu₀.2)
      exact ⟨by simpa [axisCornerQc, axisCornerSgnR] using (hpar 1 1).2,
        by simpa [axisCornerQc, axisCornerSgnR] using (hpar 3 3).2,
        by simpa [axisCornerQc, axisCornerSgnR] using (hpar 1 3).2⟩,
    fun u hu => (hpos_props u hu).1,
    hY₀_sm, hY₀_0_pos, hY₀_even, fun u hu => (hpos_props u hu).2⟩

/-- **Full local Weyl boundary extension at an axis-axis corner `p₀ ∈ axisCorners S`**:
establishes 5D continuity and `regularExterior`-limit existence for `orbitMapRaw raw` on an open
neighborhood `U_M ∋ p₀`, `gramRaw raw (0, x₀) = S.killingGram p₀`, half-disk coverage from every
open neighborhood of `p₀`, and open-axis points on both sides `(x₀ - η, x₀)` and `(x₀, x₀ + η)`
realizing the adjacent unimodular stabilizers `{vL, vR}`. -/
theorem axisCorner_weyl_extension {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {p₀ : S.M} {vL vR : ℤ × ℤ}
    (cc : AxisCornerBochnerChart S p₀ vL vR) :
    ∃ (x₀ : ℝ) (U_M : Set S.M),
      IsOpen U_M ∧ p₀ ∈ U_M ∧ U_M ⊆ S.exterior ∧
      (∀ p ∈ U_M, p ∈ closure (regularExterior S)) ∧
      (∀ p ∈ U_M, Tendsto (fun q => (weylMapB raw.nhc (c1.proj q)).1)
        (nhdsWithin p (regularExterior S)) (𝓝 (orbitMapRaw raw p))) ∧
      ContinuousOn (orbitMapRaw raw) U_M ∧
      orbitMapRaw raw p₀ = (0, x₀) ∧
      gramRaw raw (0, x₀) = S.killingGram p₀ ∧
      (∀ V_M : Set S.M, IsOpen V_M → p₀ ∈ V_M →
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ w : Plane, 0 < w.1 → dist w (0, x₀) < ρ →
          w ∈ (fun q => (weylMapB raw.nhc (c1.proj q)).1) '' (V_M ∩ regularExterior S)) ∧
      (∀ η : ℝ, 0 < η →
        ∃ pL pR : S.M, pL ∈ U_M ∧ pR ∈ U_M ∧
          (orbitMapRaw raw pL).1 = 0 ∧ (orbitMapRaw raw pL).2 ∈ Ioo (x₀ - η) x₀ ∧
          (orbitMapRaw raw pR).1 = 0 ∧ (orbitMapRaw raw pR).2 ∈ Ioo x₀ (x₀ + η) ∧
          pL ∉ regularExterior S ∧ pR ∉ regularExterior S ∧
          ¬(S.Φ₁ pL = 0 ∧ S.Φ₂ pL = 0) ∧ ¬(S.Φ₁ pR = 0 ∧ S.Φ₂ pR = 0) ∧
          ((((vL.1 : ℝ) • S.Φ₁ pL + (vL.2 : ℝ) • S.Φ₂ pL = 0) ∧
            ((vR.1 : ℝ) • S.Φ₁ pR + (vR.2 : ℝ) • S.Φ₂ pR = 0)) ∨
           (((vR.1 : ℝ) • S.Φ₁ pL + (vR.2 : ℝ) • S.Φ₂ pL = 0) ∧
            ((vL.1 : ℝ) • S.Φ₁ pR + (vL.2 : ℝ) • S.Φ₂ pR = 0)))) := by
  have hδ := cc.δ_pos
  obtain ⟨a, Y₀, ha_pos, ha_le, hq_sm, hq_pos, hq_r, hq_s, hq_schur,
    hY₀_sm, hY₀_0_pos, hY₀_even, hy_eq⟩ := axisCorner_metric_setup (c1 := c1) cc
  let Q : Set Plane := Ioo (-a) a ×ˢ Ioo (-a) a
  have hQ_open : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have h0Q : (0, 0) ∈ Q := ⟨⟨by linarith, ha_pos⟩, ⟨by linarith, ha_pos⟩⟩
  let y_ext : Plane → ℝ := fun u => u.1 * u.2 * Y₀ u
  have hy_sm : ContDiffOn ℝ ∞ y_ext Q := (contDiffOn_fst.mul contDiffOn_snd).mul hY₀_sm
  have hy_r : ∀ u ∈ Q, y_ext (-u.1, u.2) = -y_ext u := fun u hu => by
    simp only [y_ext, (hY₀_even u hu).1]; ring
  have hy_s : ∀ u ∈ Q, y_ext (u.1, -u.2) = -y_ext u := fun u hu => by
    simp only [y_ext, (hY₀_even u hu).2]; ring
  have hσ_sm_Q : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ (axisCornerSigma cc) Q := by
    have hemb : ContDiff ℝ ∞ (fun u : Plane => (![u.1, 0, u.2, 0] : Coord4)) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact contDiff_fst
      · exact contDiff_const
      · exact contDiff_snd
      · exact contDiff_const
    exact cc.map_smooth.comp hemb.contMDiff.contMDiffOn
      (fun u hu => norm_coord4_slice_lt hδ
        (by have := abs_lt.mpr hu.1; linarith [abs_nonneg u.1])
        (by have := abs_lt.mpr hu.2; linarith [abs_nonneg u.2]))
  have hσ_reg_pos : ∀ u ∈ Ioo 0 a ×ˢ Ioo 0 a, axisCornerSigma cc u ∈ regularExterior S := fun u hu =>
    (cc.map_regular_iff ![u.1, 0, u.2, 0]
      (norm_coord4_slice_lt hδ (by rw [abs_of_pos hu.1.1]; linarith [hu.1.2])
        (by rw [abs_of_pos hu.2.1]; linarith [hu.2.2]))).mpr ⟨Or.inl hu.1.1.ne', Or.inl hu.2.1.ne'⟩
  obtain ⟨τ, x_ext, hτ, hx_sm, hx_even, hx_eq, hx_hodge, hdx_r, hdx_s⟩ :=
    quadrant_hodgeStar_extend raw ha_pos ha_pos
      (hσ_sm_Q.mono fun u hu => ⟨⟨by linarith [hu.1.1, ha_pos], hu.1.2⟩, ⟨by linarith [hu.2.1, ha_pos], hu.2.2⟩⟩)
      hσ_reg_pos hq_sm hq_pos hq_r hq_s hq_schur hy_sm hy_r hy_s hy_eq
  let x₀ : ℝ := x_ext (0, 0)
  -- 5D local chart `c5` around `p₀` from `axisCornerF5_diffeo` at `0`
  have h0dom : (0 : Coord5) ∈ axisCornerDom cc := by
    change ‖(![(0 : ℝ), 0, 0, 0] : Coord4)‖ < cc.δ
    simpa using norm_coord4_slice_lt hδ (by simpa using hδ) (by simpa using hδ)
  have hF0_eq : axisCornerF5 cc 0 = p₀ := by
    have h04 : (![(0 : ℝ), 0, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> rfl
    simp only [axisCornerF5, Pi.zero_apply, S.station_zero]
    rw [h04, cc.map_zero]
  obtain ⟨c5, _, _, h0_c5t, hc5_t_sub, hc5_symm⟩ :=
    exists_chart_of_local_diffeo (isOpen_axisCornerDom cc) (axisCornerF5_smooth cc) h0dom
      (axisCornerF5_diffeo cc h0dom)
  obtain ⟨ε₅, hε₅_pos, hε₅_ball⟩ := Metric.isOpen_iff.mp c5.open_target 0 h0_c5t
  let ε₆ : ℝ := min ε₅ (a / 2)
  have hε₆_pos : 0 < ε₆ := lt_min hε₅_pos (half_pos ha_pos)
  let B5 : Set Coord5 := ball (0 : Coord5) ε₆
  have hB5_open : IsOpen B5 := isOpen_ball
  have hB5_sub_t : B5 ⊆ c5.target := fun x hx =>
    hε₅_ball (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _))
  let U_M : Set S.M := c5.symm '' B5
  have hUM_open : IsOpen U_M := by
    have h1 : U_M = c5.source ∩ c5 ⁻¹' B5 := by
      ext p; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨c5.map_target (hB5_sub_t hx), by simpa [c5.right_inv (hB5_sub_t hx)] using hx⟩
      · rintro ⟨hp, hcp⟩
        exact ⟨c5 p, hcp, c5.left_inv hp⟩
    rw [h1]; exact c5.continuousOn_toFun.isOpen_inter_preimage c5.open_source hB5_open
  have hp₀_UM : p₀ ∈ U_M := ⟨0, Metric.mem_ball_self hε₆_pos, (hc5_symm 0 h0_c5t).trans hF0_eq⟩
  have hUM_sub_src : U_M ⊆ c5.source := by rintro _ ⟨x, hx, rfl⟩; exact c5.map_target (hB5_sub_t hx)
  have hB5_rad : ∀ x ∈ B5,
      Real.sqrt (x 1 ^ 2 + x 2 ^ 2) < a ∧ Real.sqrt (x 3 ^ 2 + x 4 ^ 2) < a := by
    intro x hx
    have hnorm : ‖x‖ < ε₆ := by simpa [B5, Metric.mem_ball] using hx
    have hlt : ∀ i : Fin 5, |x i| < a / 2 := fun i =>
      lt_of_le_of_lt (norm_le_pi_norm x i) (lt_of_lt_of_le hnorm (min_le_right _ _))
    have hpair : ∀ u v : ℝ, |u| < a / 2 → |v| < a / 2 → Real.sqrt (u ^ 2 + v ^ 2) < a := by
      intro u v hu hv
      have hsq : u ^ 2 + v ^ 2 < a ^ 2 := by
        rw [← sq_abs u, ← sq_abs v]
        nlinarith [abs_nonneg u, abs_nonneg v, ha_pos]
      calc Real.sqrt (u ^ 2 + v ^ 2) < Real.sqrt (a ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
        _ = a := Real.sqrt_sq ha_pos.le
    exact ⟨hpair (x 1) (x 2) (hlt 1) (hlt 2), hpair (x 3) (x 4) (hlt 3) (hlt 4)⟩
  have hUM_ext : U_M ⊆ S.exterior := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hc5_symm x (hB5_sub_t hx)]
    exact stationFlow_mem_exterior S (x 0) (cc.map_mem_exterior _ (hc5_t_sub (hB5_sub_t hx)))
  -- Local continuous map `φ_loc` on `U_M` matching `weylMapB ∘ c1.proj` on `U_M ∩ regularExterior S`
  let φ_loc : S.M → Plane := fun p =>
    let x := c5 p
    let r₁ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
    let r₂ := Real.sqrt (x 3 ^ 2 + x 4 ^ 2)
    (y_ext (r₁, r₂), x_ext (r₁, r₂))
  have hφ_cont : ContinuousOn φ_loc U_M := by
    have hc5_cont : ContinuousOn c5 U_M := c5.continuousOn_toFun.mono hUM_sub_src
    have hr_cont : ContinuousOn (fun p : S.M =>
        (Real.sqrt (c5 p 1 ^ 2 + c5 p 2 ^ 2), Real.sqrt (c5 p 3 ^ 2 + c5 p 4 ^ 2))) U_M := by
      refine ContinuousOn.prodMk ?_ ?_
      · exact Real.continuous_sqrt.comp_continuousOn
          ((((continuous_apply 1).comp_continuousOn hc5_cont).pow 2).add
            (((continuous_apply 2).comp_continuousOn hc5_cont).pow 2))
      · exact Real.continuous_sqrt.comp_continuousOn
          ((((continuous_apply 3).comp_continuousOn hc5_cont).pow 2).add
            (((continuous_apply 4).comp_continuousOn hc5_cont).pow 2))
    have hr_maps : MapsTo (fun p : S.M =>
        (Real.sqrt (c5 p 1 ^ 2 + c5 p 2 ^ 2), Real.sqrt (c5 p 3 ^ 2 + c5 p 4 ^ 2))) U_M Q := by
      rintro _ ⟨x, hx, rfl⟩
      have hcx : c5 (c5.symm x) = x := c5.right_inv (hB5_sub_t hx)
      have hrad := hB5_rad x hx
      refine ⟨⟨?_, by simpa [hcx] using hrad.1⟩, ⟨?_, by simpa [hcx] using hrad.2⟩⟩ <;>
        linarith [Real.sqrt_nonneg (c5 (c5.symm x) 1 ^ 2 + c5 (c5.symm x) 2 ^ 2),
          Real.sqrt_nonneg (c5 (c5.symm x) 3 ^ 2 + c5 (c5.symm x) 4 ^ 2), ha_pos]
    exact (hy_sm.continuousOn.comp hr_cont hr_maps).prodMk (hx_sm.continuousOn.comp hr_cont hr_maps)
  have hφ_eq_reg : ∀ p ∈ U_M ∩ regularExterior S,
      (weylMapB raw.nhc (c1.proj p)).1 = φ_loc p := by
    rintro p ⟨⟨x, hxB5, rfl⟩, hreg⟩
    have hx_t : x ∈ c5.target := hB5_sub_t hxB5
    have hcx : c5 (c5.symm x) = x := c5.right_inv hx_t
    have hp_eq : c5.symm x = axisCornerF5 cc x := hc5_symm x hx_t
    have hdom := hc5_t_sub hx_t
    have hmap_reg : cc.map ![x 1, x 2, x 3, x 4] ∈ regularExterior S := by
      have h := regularExterior_station S (-x 0) hreg
      rw [hp_eq, axisCornerF5, ← S.station_add, neg_add_cancel, S.station_zero] at h
      exact h
    have hne_pair : (x 1 ≠ 0 ∨ x 2 ≠ 0) ∧ (x 3 ≠ 0 ∨ x 4 ≠ 0) :=
      (cc.map_regular_iff ![x 1, x 2, x 3, x 4] hdom).mp hmap_reg
    set r₁ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
    set r₂ := Real.sqrt (x 3 ^ 2 + x 4 ^ 2)
    have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (by
      rcases hne_pair.1 with h1 | h2
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (x 2)]
      · linarith [sq_pos_of_ne_zero h2, sq_nonneg (x 1)])
    have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr (by
      rcases hne_pair.2 with h3 | h4
      · linarith [sq_pos_of_ne_zero h3, sq_nonneg (x 4)]
      · linarith [sq_pos_of_ne_zero h4, sq_nonneg (x 3)])
    obtain ⟨θL, hcL, hsL⟩ := exists_polar_rot (x 1) (x 2) hr₁_pos
    obtain ⟨θR, hcR, hsR⟩ := exists_polar_rot (x 3) (x 4) hr₂_pos
    have hrot : S.axialFlow ((vL.1 : ℝ) * θL + (vR.1 : ℝ) * θR) ((vL.2 : ℝ) * θL + (vR.2 : ℝ) * θR)
        (cc.map ![x 1, x 2, x 3, x 4]) = axisCornerSigma cc (r₁, r₂) := by
      have h := cc.map_equivariant θL θR ![x 1, x 2, x 3, x 4] hdom
      simpa [axisCornerSigma, hcL, hsL, hcR, hsR] using h
    have hproj : c1.proj (c5.symm x) = c1.proj (axisCornerSigma cc (r₁, r₂)) := by
      rw [hp_eq, axisCornerF5, c1.proj_station (x 0) _ hmap_reg,
        ← c1.proj_axial ((vL.1 : ℝ) * θL + (vR.1 : ℝ) * θR) ((vL.2 : ℝ) * θL + (vR.2 : ℝ) * θR) _ hmap_reg,
        hrot]
    have hrad := hB5_rad x hxB5
    have hr_pos : (r₁, r₂) ∈ Ioo 0 a ×ˢ Ioo 0 a := ⟨⟨hr₁_pos, hrad.1⟩, ⟨hr₂_pos, hrad.2⟩⟩
    rw [hproj]
    simp only [φ_loc, hcx]
    exact Prod.ext (hy_eq (r₁, r₂) hr_pos).symm (hx_eq (r₁, r₂) hr_pos).symm
  -- Density of `regularExterior S` in `U_M`
  have hUM_dense : ∀ p ∈ U_M, p ∈ closure (regularExterior S) := by
    rintro p ⟨x, hxB5, rfl⟩
    rw [_root_.mem_closure_iff]
    intro W hW hpW
    have hx_pre : x ∈ c5.symm ⁻¹' W ∩ B5 := ⟨hpW, hxB5⟩
    have hopen_pre : IsOpen (c5.target ∩ c5.symm ⁻¹' W ∩ B5) :=
      (c5.continuousOn_invFun.isOpen_inter_preimage c5.open_target hW).inter hB5_open
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.isOpen_iff.mp hopen_pre x ⟨⟨hB5_sub_t hxB5, hpW⟩, hxB5⟩
    let s₁ : ℝ := if x 1 = 0 then ρ / 4 else 0
    let s₃ : ℝ := if x 3 = 0 then ρ / 4 else 0
    let x' : Coord5 := ![x 0, x 1 + s₁, x 2, x 3 + s₃, x 4]
    have hx'_ball : x' ∈ ball x ρ := by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ_pos]
      have hρ4 : 0 < ρ / 4 := by linarith
      intro i; fin_cases i
      · simp [x', hρ_pos]
      · change ‖x 1 + s₁ - x 1‖ < ρ
        rw [add_sub_cancel_left, Real.norm_eq_abs]
        by_cases h1 : x 1 = 0
        · simp only [s₁, h1, ↓reduceIte, abs_of_pos hρ4]; linarith
        · simp only [s₁, h1, ↓reduceIte, abs_zero]; exact hρ_pos
      · simp [x', hρ_pos]
      · change ‖x 3 + s₃ - x 3‖ < ρ
        rw [add_sub_cancel_left, Real.norm_eq_abs]
        by_cases h3 : x 3 = 0
        · simp only [s₃, h3, ↓reduceIte, abs_of_pos hρ4]; linarith
        · simp only [s₃, h3, ↓reduceIte, abs_zero]; exact hρ_pos
      · simp [x', hρ_pos]
    have hx'_mem := hρ hx'_ball
    have hx'1_ne : x' 1 ≠ 0 := by
      change x 1 + s₁ ≠ 0
      by_cases h : x 1 = 0
      · simp only [s₁, h, ↓reduceIte, zero_add]; linarith
      · simp only [s₁, h, ↓reduceIte, add_zero]; exact h
    have hx'3_ne : x' 3 ≠ 0 := by
      change x 3 + s₃ ≠ 0
      by_cases h : x 3 = 0
      · simp only [s₃, h, ↓reduceIte, zero_add]; linarith
      · simp only [s₃, h, ↓reduceIte, add_zero]; exact h
    have hx'_reg : c5.symm x' ∈ regularExterior S := by
      rw [hc5_symm x' hx'_mem.1.1, axisCornerF5]
      refine regularExterior_station S (x' 0) ?_
      exact (cc.map_regular_iff ![x' 1, x' 2, x' 3, x' 4] (hc5_t_sub hx'_mem.1.1)).mpr
        ⟨Or.inl hx'1_ne, Or.inl hx'3_ne⟩
    exact ⟨c5.symm x', hx'_mem.1.2, hx'_reg⟩
  have hUM_tendsto : ∀ p ∈ U_M, Tendsto (fun q => (weylMapB raw.nhc (c1.proj q)).1)
      (nhdsWithin p (regularExterior S)) (𝓝 (φ_loc p)) := fun p hp => by
    have hcont : ContinuousAt φ_loc p := hφ_cont.continuousAt (hUM_open.mem_nhds hp)
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hUM_open.mem_nhds hp), self_mem_nhdsWithin] with q hqU hqreg
    exact (hφ_eq_reg q ⟨hqU, hqreg⟩).symm
  have horb_eq_φ : EqOn (orbitMapRaw raw) φ_loc U_M := fun p hp => by
    have : (nhdsWithin p (regularExterior S)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hUM_dense p hp)
    exact (hUM_tendsto p hp).limUnder_eq
  have horb_p0 : orbitMapRaw raw p₀ = (0, x₀) := by
    rw [horb_eq_φ hp₀_UM]
    have hc5_p0 : c5 p₀ = 0 := by
      have h1 : p₀ = c5.symm 0 := ((hc5_symm 0 h0_c5t).trans hF0_eq).symm
      rw [h1, c5.right_inv h0_c5t]
    simp [φ_loc, hc5_p0, y_ext, x₀]
  -- Half-disk coverage from every open `V_M ∋ p₀` via `quadrant_halfDisk_surj`
  have hcov : ∀ V_M : Set S.M, IsOpen V_M → p₀ ∈ V_M →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ w : Plane, 0 < w.1 → dist w (0, x₀) < ρ →
        w ∈ (fun q => (weylMapB raw.nhc (c1.proj q)).1) '' (V_M ∩ regularExterior S) := by
    intro V_M hVM hp₀_VM
    have hσ_cont0 : ContinuousAt (axisCornerSigma cc) (0, 0) :=
      (hσ_sm_Q.contMDiffAt (hQ_open.mem_nhds h0Q)).continuousAt
    have hσ0_VM : axisCornerSigma cc (0, 0) ∈ V_M := by
      have h04 : (![(0 : ℝ), 0, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> rfl
      simpa [axisCornerSigma, h04, cc.map_zero] using hp₀_VM
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp
      (hσ_cont0.preimage_mem_nhds (hVM.mem_nhds hσ0_VM))
    let ε' : ℝ := min (ε / 2) a
    have hε'_pos : 0 < ε' := lt_min (half_pos hε_pos) ha_pos
    have hε'_le : ε' ≤ min a a := by rw [min_self]; exact min_le_right (ε / 2) a
    obtain ⟨ρ, hρ_pos, hρ⟩ := quadrant_halfDisk_surj ha_pos ha_pos hτ hq_sm hq_pos hq_r hq_s
      hY₀_sm hY₀_0_pos hx_sm hx_even hx_hodge hε'_pos hε'_le
    refine ⟨ρ, hρ_pos, fun w hw_pos hw_dist => ?_⟩
    obtain ⟨u, hu, huy, hux⟩ := hρ w hw_pos hw_dist
    have hu_pos : u ∈ Ioo 0 a ×ˢ Ioo 0 a :=
      ⟨⟨hu.1.1, lt_of_lt_of_le hu.1.2 (min_le_right _ _)⟩,
       ⟨hu.2.1, lt_of_lt_of_le hu.2.2 (min_le_right _ _)⟩⟩
    have hu_ball : u ∈ ball ((0 : ℝ), (0 : ℝ)) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      have hle : ε' ≤ ε / 2 := min_le_left _ _
      exact ⟨by simp only [Real.dist_eq, sub_zero, abs_of_pos hu.1.1]; linarith [hu.1.2],
        by simp only [Real.dist_eq, sub_zero, abs_of_pos hu.2.1]; linarith [hu.2.2]⟩
    refine ⟨axisCornerSigma cc u, ⟨hε hu_ball, hσ_reg_pos u hu_pos⟩, ?_⟩
    exact Prod.ext ((hy_eq u hu_pos).symm.trans huy) ((hx_eq u hu_pos).symm.trans hux)
  -- `gramRaw raw (0, x₀) = S.killingGram p₀` via `hcov` + continuity of `S.killingGram`
  have hgram_p0 : gramRaw raw (0, x₀) = S.killingGram p₀ := by
    refine gramRaw_eq_of_tendsto raw ?_
    rw [_root_.tendsto_nhds]
    intro W hW hGW
    have hG_cont : ContinuousAt S.killingGram p₀ :=
      (continuous_pi fun i => continuous_pi fun j => (killingGram_smooth S i j).continuous).continuousAt
    obtain ⟨V_M, hVM_sub, hVM_open, hp₀_VM⟩ :=
      _root_.mem_nhds_iff.mp (hG_cont.preimage_mem_nhds (hW.mem_nhds hGW))
    obtain ⟨ρ, hρ_pos, hρ⟩ := hcov V_M hVM_open hp₀_VM
    refine Filter.eventually_of_mem
      (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0, x₀) hρ_pos)) self_mem_nhdsWithin) ?_
    rintro w ⟨hw_ball, hw_pos⟩
    obtain ⟨q, ⟨hq_VM, hq_reg⟩, hq_wb⟩ := hρ w hw_pos (Metric.mem_ball.mp hw_ball)
    have hinv : raw.weylInv w = c1.proj q := by
      rw [← hq_wb]; exact raw.weylInv_left (c1.proj q)
    dsimp only
    rw [hinv, c1.gramOnB_eq q hq_reg]
    exact hVM_sub hq_VM
  -- Adjacent-rod directional germs for every `η > 0`
  have hgerms : ∀ η : ℝ, 0 < η →
      ∃ pL pR : S.M, pL ∈ U_M ∧ pR ∈ U_M ∧
        (orbitMapRaw raw pL).1 = 0 ∧ (orbitMapRaw raw pL).2 ∈ Ioo (x₀ - η) x₀ ∧
        (orbitMapRaw raw pR).1 = 0 ∧ (orbitMapRaw raw pR).2 ∈ Ioo x₀ (x₀ + η) ∧
        pL ∉ regularExterior S ∧ pR ∉ regularExterior S ∧
        ¬(S.Φ₁ pL = 0 ∧ S.Φ₂ pL = 0) ∧ ¬(S.Φ₁ pR = 0 ∧ S.Φ₂ pR = 0) ∧
        ((((vL.1 : ℝ) • S.Φ₁ pL + (vL.2 : ℝ) • S.Φ₂ pL = 0) ∧
          ((vR.1 : ℝ) • S.Φ₁ pR + (vR.2 : ℝ) • S.Φ₂ pR = 0)) ∨
         (((vR.1 : ℝ) • S.Φ₁ pL + (vR.2 : ℝ) • S.Φ₂ pL = 0) ∧
          ((vL.1 : ℝ) • S.Φ₁ pR + (vL.2 : ℝ) • S.Φ₂ pR = 0))) := by
    intro η hη
    have hY₀_pos_at : ∀ᶠ u in 𝓝 ((0 : ℝ), (0 : ℝ)), 0 < Y₀ u :=
      (hY₀_sm.contDiffAt (hQ_open.mem_nhds h0Q)).continuousAt.eventually (Ioi_mem_nhds hY₀_0_pos)
    have hx_near : ∀ᶠ u in 𝓝 ((0 : ℝ), (0 : ℝ)), |x_ext u - x₀| < η :=
      (hx_sm.contDiffAt (hQ_open.mem_nhds h0Q)).continuousAt.eventually
        (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hη) fun y hy => by
          simpa [Real.dist_eq] using Metric.mem_ball.mp hy)
    obtain ⟨t₁, ht₁_pos, ht₁⟩ := Metric.eventually_nhds_iff.mp (hY₀_pos_at.and hx_near)
    let t : ℝ := min (min (t₁ / 2) (ε₆ / 2)) (a / 2)
    have ht_pos : 0 < t := lt_min (lt_min (half_pos ht₁_pos) (half_pos hε₆_pos)) (half_pos ha_pos)
    have ht_lt_t1 : t < t₁ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self ht₁_pos)
    have ht_lt_ε6 : t < ε₆ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hε₆_pos)
    have ht_lt_a : t < a := lt_of_le_of_lt (min_le_right _ _) (half_lt_self ha_pos)
    have hball_r : ∀ r ∈ Icc 0 t, (r, (0 : ℝ)) ∈ ball ((0 : ℝ), (0 : ℝ)) t₁ := fun r hr => by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simp only [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [hr.2], by simpa using ht₁_pos⟩
    have hball_s : ∀ s ∈ Icc 0 t, ((0 : ℝ), s) ∈ ball ((0 : ℝ), (0 : ℝ)) t₁ := fun s hs => by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using ht₁_pos, by simp only [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2]⟩
    -- Compute `∂_1 y_ext (r, 0) = r * Y₀ (r, 0)` and `∂_0 y_ext (0, s) = s * Y₀ (0, s)`
    have hdy1_r : ∀ r ∈ Ioo 0 t, WeylMap.partialP 1 y_ext (r, 0) = r * Y₀ (r, 0) := fun r hr => by
      have hrQ : (r, (0 : ℝ)) ∈ Q := ⟨⟨by linarith [hr.1, ha_pos], lt_trans hr.2 ht_lt_a⟩, ⟨by linarith, ha_pos⟩⟩
      have hline : HasDerivAt (fun s : ℝ => (r, s)) (dir 1) 0 :=
        (hasDerivAt_const (0 : ℝ) r).prodMk (hasDerivAt_id' (0 : ℝ))
      have h1 := ((hy_sm.contDiffAt (hQ_open.mem_nhds hrQ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
      change HasDerivAt (fun s : ℝ => y_ext (r, s)) (WeylMap.partialP 1 y_ext (r, 0)) 0 at h1
      have hYd : DifferentiableAt ℝ (fun s : ℝ => Y₀ (r, s)) 0 :=
        ((hY₀_sm.contDiffAt (hQ_open.mem_nhds hrQ)).comp (0 : ℝ)
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have h2 : HasDerivAt (fun s : ℝ => r * s * Y₀ (r, s)) (r * Y₀ (r, 0)) 0 := by
        have hm := ((hasDerivAt_id' (0 : ℝ)).const_mul r).fun_mul hYd.hasDerivAt
        convert hm using 1; · simp
      exact h1.unique h2
    have hdy0_s : ∀ s ∈ Ioo 0 t, WeylMap.partialP 0 y_ext (0, s) = s * Y₀ (0, s) := fun s hs => by
      have hsQ : ((0 : ℝ), s) ∈ Q := ⟨⟨by linarith, ha_pos⟩, ⟨by linarith [hs.1, ha_pos], lt_trans hs.2 ht_lt_a⟩⟩
      have hline : HasDerivAt (fun r : ℝ => (r, s)) (dir 0) 0 :=
        (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s)
      have h1 := ((hy_sm.contDiffAt (hQ_open.mem_nhds hsQ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
      change HasDerivAt (fun r : ℝ => y_ext (r, s)) (WeylMap.partialP 0 y_ext (0, s)) 0 at h1
      have hYd : DifferentiableAt ℝ (fun r : ℝ => Y₀ (r, s)) 0 :=
        ((hY₀_sm.contDiffAt (hQ_open.mem_nhds hsQ)).comp (0 : ℝ)
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
      have h2 : HasDerivAt (fun r : ℝ => r * s * Y₀ (r, s)) (s * Y₀ (0, s)) 0 := by
        have hm := ((hasDerivAt_id' (0 : ℝ)).mul_const s).fun_mul hYd.hasDerivAt
        convert hm using 1; · simp
      exact h1.unique h2
    -- Apply MVT along `(r, 0)` and `(0, s)` on `[0, t]`
    have hcont_r : ContinuousOn (fun r => x_ext (r, 0)) (Icc 0 t) :=
      hx_sm.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun r hr => ⟨⟨by linarith [hr.1, ha_pos], lt_of_le_of_lt hr.2 ht_lt_a⟩, ⟨by linarith, ha_pos⟩⟩)
    have hcont_s : ContinuousOn (fun s => x_ext (0, s)) (Icc 0 t) :=
      hx_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s hs => ⟨⟨by linarith, ha_pos⟩, ⟨by linarith [hs.1, ha_pos], lt_of_le_of_lt hs.2 ht_lt_a⟩⟩)
    have hdiff_r : ∀ r ∈ Ioo 0 t,
        HasDerivAt (fun u => x_ext (u, 0)) (WeylMap.partialP 0 x_ext (r, 0)) r := fun r hr => by
      have hrQ : (r, (0 : ℝ)) ∈ Q := ⟨⟨by linarith [hr.1, ha_pos], lt_trans hr.2 ht_lt_a⟩, ⟨by linarith, ha_pos⟩⟩
      exact ((hx_sm.contDiffAt (hQ_open.mem_nhds hrQ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id' r).prodMk (hasDerivAt_const r (0 : ℝ)))
    have hdiff_s : ∀ s ∈ Ioo 0 t,
        HasDerivAt (fun u => x_ext (0, u)) (WeylMap.partialP 1 x_ext (0, s)) s := fun s hs => by
      have hsQ : ((0 : ℝ), s) ∈ Q := ⟨⟨by linarith, ha_pos⟩, ⟨by linarith [hs.1, ha_pos], lt_trans hs.2 ht_lt_a⟩⟩
      exact ((hx_sm.contDiffAt (hQ_open.mem_nhds hsQ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id' s))
    obtain ⟨cr, hcr, hcr_eq⟩ := exists_hasDerivAt_eq_slope (fun u => x_ext (u, 0))
      (fun u => WeylMap.partialP 0 x_ext (u, 0)) ht_pos hcont_r hdiff_r
    obtain ⟨cs, hcs, hcs_eq⟩ := exists_hasDerivAt_eq_slope (fun u => x_ext (0, u))
      (fun u => WeylMap.partialP 1 x_ext (0, u)) ht_pos hcont_s hdiff_s
    have hcrQ : (cr, (0 : ℝ)) ∈ Q := ⟨⟨by linarith [hcr.1, ha_pos], lt_trans hcr.2 ht_lt_a⟩, ⟨by linarith, ha_pos⟩⟩
    have hcsQ : ((0 : ℝ), cs) ∈ Q := ⟨⟨by linarith, ha_pos⟩, ⟨by linarith [hcs.1, ha_pos], lt_trans hcs.2 ht_lt_a⟩⟩
    have hcr_pos : 0 < Real.sqrt (axisCornerQc cc (cr, 0) 0 0 / axisCornerQc cc (cr, 0) 1 1) * (cr * Y₀ (cr, 0)) :=
      mul_pos (Real.sqrt_pos.mpr (div_pos (hq_pos _ hcrQ).pos00 (hq_pos _ hcrQ).pos11))
        (mul_pos hcr.1 (ht₁ (hball_r cr ⟨hcr.1.le, hcr.2.le⟩)).1)
    have hcs_pos : 0 < Real.sqrt (axisCornerQc cc (0, cs) 1 1 / axisCornerQc cc (0, cs) 0 0) * (cs * Y₀ (0, cs)) :=
      mul_pos (Real.sqrt_pos.mpr (div_pos (hq_pos _ hcsQ).pos11 (hq_pos _ hcsQ).pos00))
        (mul_pos hcs.1 (ht₁ (hball_s cs ⟨hcs.1.le, hcs.2.le⟩)).1)
    have hcr_val : (x_ext (t, 0) - x₀) / t =
        -τ * (Real.sqrt (axisCornerQc cc (cr, 0) 0 0 / axisCornerQc cc (cr, 0) 1 1) * (cr * Y₀ (cr, 0))) := by
      rw [show (x_ext (t, 0) - x₀) / t = (x_ext (t, 0) - x_ext (0, 0)) / (t - 0) by simp [x₀],
        ← hcr_eq, hdx_r cr hcrQ.1, hdy1_r cr hcr]; ring
    have hcs_val : (x_ext (0, t) - x₀) / t =
        τ * (Real.sqrt (axisCornerQc cc (0, cs) 1 1 / axisCornerQc cc (0, cs) 0 0) * (cs * Y₀ (0, cs))) := by
      rw [show (x_ext (0, t) - x₀) / t = (x_ext (0, t) - x_ext (0, 0)) / (t - 0) by simp [x₀],
        ← hcs_eq, hdx_s cs hcsQ.2, hdy0_s cs hcs]; ring
    -- Build the two open-axis points `p_A = σ(t, 0)` (stabilizer `vR`) and `p_B = σ(0, t)` (stabilizer `vL`)
    let xA : Coord5 := ![0, t, 0, 0, 0]
    let xB : Coord5 := ![0, 0, 0, t, 0]
    have hxA_B5 : xA ∈ B5 := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε₆_pos]
      intro i; fin_cases i <;> simp [xA, hε₆_pos, abs_of_pos ht_pos, ht_lt_ε6]
    have hxB_B5 : xB ∈ B5 := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε₆_pos]
      intro i; fin_cases i <;> simp [xB, hε₆_pos, abs_of_pos ht_pos, ht_lt_ε6]
    let pA : S.M := c5.symm xA
    let pB : S.M := c5.symm xB
    have hpA_UM : pA ∈ U_M := ⟨xA, hxA_B5, rfl⟩
    have hpB_UM : pB ∈ U_M := ⟨xB, hxB_B5, rfl⟩
    have hpA_eq : pA = axisCornerSigma cc (t, 0) := by
      rw [show pA = axisCornerF5 cc xA from hc5_symm xA (hB5_sub_t hxA_B5)]
      simp [axisCornerF5, xA, axisCornerSigma, S.station_zero]
    have hpB_eq : pB = axisCornerSigma cc (0, t) := by
      rw [show pB = axisCornerF5 cc xB from hc5_symm xB (hB5_sub_t hxB_B5)]
      simp [axisCornerF5, xB, axisCornerSigma, S.station_zero]
    have horbA : orbitMapRaw raw pA = (0, x_ext (t, 0)) := by
      rw [horb_eq_φ hpA_UM]
      have hcx : c5 pA = xA := c5.right_inv (hB5_sub_t hxA_B5)
      simp [φ_loc, hcx, xA, Real.sqrt_sq ht_pos.le, y_ext]
    have horbB : orbitMapRaw raw pB = (0, x_ext (0, t)) := by
      rw [horb_eq_φ hpB_UM]
      have hcx : c5 pB = xB := c5.right_inv (hB5_sub_t hxB_B5)
      simp [φ_loc, hcx, xB, Real.sqrt_sq ht_pos.le, y_ext]
    have ht_lt_δ : |t| < cc.δ := by rw [abs_of_pos ht_pos]; linarith [ht_lt_a, ha_le]
    have h0_lt_δ : |(0 : ℝ)| < cc.δ := by rw [abs_zero]; exact hδ
    have hpA_notreg : pA ∉ regularExterior S := by
      rw [hpA_eq, axisCornerSigma, cc.map_regular_iff ![t, 0, 0, 0] (norm_coord4_slice_lt hδ ht_lt_δ h0_lt_δ)]
      simp
    have hpB_notreg : pB ∉ regularExterior S := by
      rw [hpB_eq, axisCornerSigma, cc.map_regular_iff ![0, 0, t, 0] (norm_coord4_slice_lt hδ h0_lt_δ ht_lt_δ)]
      simp
    have hpA_stab : (vR.1 : ℝ) • S.Φ₁ pA + (vR.2 : ℝ) • S.Φ₂ pA = 0 := by
      rw [hpA_eq]; simpa using (axisCornerF5_slice_derivs cc ht_lt_δ h0_lt_δ).2.2.2.2.2
    have hpB_stab : (vL.1 : ℝ) • S.Φ₁ pB + (vL.2 : ℝ) • S.Φ₂ pB = 0 := by
      rw [hpB_eq]; simpa using (axisCornerF5_slice_derivs cc h0_lt_δ ht_lt_δ).2.2.2.2.1
    have hpA_notc : ¬(S.Φ₁ pA = 0 ∧ S.Φ₂ pA = 0) := by
      rintro ⟨h1, h2⟩
      have he2 := (axisCornerF5_slice_derivs cc ht_lt_δ h0_lt_δ).2.2.2.2.1
      rw [← hpA_eq, h1, h2, smul_zero, smul_zero, add_zero] at he2
      have hne : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) xA (Pi.single 2 1) ≠ 0 := by
        intro h0
        have hsing := (axisCornerF5_diffeo cc (hc5_t_sub (hB5_sub_t hxA_B5))).1 (h0.trans (map_zero _).symm)
        have h2 := congrFun hsing 2
        simp only [Pi.single_eq_same] at h2
        change (1 : ℝ) = 0 at h2
        norm_num at h2
      exact hne ((smul_eq_zero.mp he2.symm).resolve_left ht_pos.ne')
    have hpB_notc : ¬(S.Φ₁ pB = 0 ∧ S.Φ₂ pB = 0) := by
      rintro ⟨h1, h2⟩
      have he4 := (axisCornerF5_slice_derivs cc h0_lt_δ ht_lt_δ).2.2.2.2.2
      rw [← hpB_eq, h1, h2, smul_zero, smul_zero, add_zero] at he4
      have hne : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axisCornerF5 cc) xB (Pi.single 4 1) ≠ 0 := by
        intro h0
        have hsing := (axisCornerF5_diffeo cc (hc5_t_sub (hB5_sub_t hxB_B5))).1 (h0.trans (map_zero _).symm)
        have h4 := congrFun hsing 4
        simp only [Pi.single_eq_same] at h4
        change (1 : ℝ) = 0 at h4
        norm_num at h4
      exact hne ((smul_eq_zero.mp he4.symm).resolve_left ht_pos.ne')
    have hxA_near : |x_ext (t, 0) - x₀| < η := (ht₁ (hball_r t ⟨ht_pos.le, le_rfl⟩)).2
    have hxB_near : |x_ext (0, t) - x₀| < η := (ht₁ (hball_s t ⟨ht_pos.le, le_rfl⟩)).2
    rcases hτ with rfl | rfl
    · have hA_lt : x_ext (t, 0) < x₀ := by
        have hneg : (x_ext (t, 0) - x₀) / t < 0 := by rw [hcr_val]; linarith [hcr_pos]
        have hnum := ((div_neg_iff.mp hneg).resolve_left (fun h => by linarith [h.2, ht_pos])).1
        linarith
      have hB_gt : x₀ < x_ext (0, t) := by
        have hpos : 0 < (x_ext (0, t) - x₀) / t := by rw [hcs_val]; linarith [hcs_pos]
        have hnum := ((div_pos_iff.mp hpos).resolve_right (fun h => by linarith [h.2, ht_pos])).1
        linarith
      refine ⟨pA, pB, hpA_UM, hpB_UM, by rw [horbA],
        ⟨by rw [horbA]; dsimp only; linarith [(abs_lt.mp hxA_near).1], by rw [horbA]; exact hA_lt⟩,
        by rw [horbB],
        ⟨by rw [horbB]; exact hB_gt, by rw [horbB]; dsimp only; linarith [(abs_lt.mp hxB_near).2]⟩,
        hpA_notreg, hpB_notreg, hpA_notc, hpB_notc, Or.inr ⟨hpA_stab, hpB_stab⟩⟩
    · have hA_gt : x₀ < x_ext (t, 0) := by
        have hpos : 0 < (x_ext (t, 0) - x₀) / t := by rw [hcr_val]; linarith [hcr_pos]
        have hnum := ((div_pos_iff.mp hpos).resolve_right (fun h => by linarith [h.2, ht_pos])).1
        linarith
      have hB_lt : x_ext (0, t) < x₀ := by
        have hneg : (x_ext (0, t) - x₀) / t < 0 := by rw [hcs_val]; linarith [hcs_pos]
        have hnum := ((div_neg_iff.mp hneg).resolve_left (fun h => by linarith [h.2, ht_pos])).1
        linarith
      refine ⟨pB, pA, hpB_UM, hpA_UM, by rw [horbB],
        ⟨by rw [horbB]; dsimp only; linarith [(abs_lt.mp hxB_near).1], by rw [horbB]; exact hB_lt⟩,
        by rw [horbA],
        ⟨by rw [horbA]; exact hA_gt, by rw [horbA]; dsimp only; linarith [(abs_lt.mp hxA_near).2]⟩,
        hpB_notreg, hpA_notreg, hpB_notc, hpA_notc, Or.inl ⟨hpB_stab, hpA_stab⟩⟩
  exact ⟨x₀, U_M, hUM_open, hp₀_UM, hUM_ext, hUM_dense,
    fun p hp => by rw [horb_eq_φ hp]; exact hUM_tendsto p hp,
    hφ_cont.congr horb_eq_φ, horb_p0, hgram_p0, hcov, hgerms⟩

/-! ## 2. Global Exterior Properties of `orbitMapRaw` and `gramRaw` -/

/-- Unified local exterior data at EVERY point `p ∈ S.exterior` (regular, open-axis, or
axis-axis corner), transported from `S.slice ∩ S.exterior` by `S.stationFlow`. -/
private theorem orbitMapRaw_local_data {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {p : S.M} (hp : p ∈ S.exterior) :
    ∃ U_M : Set S.M,
      IsOpen U_M ∧ p ∈ U_M ∧ U_M ⊆ S.exterior ∧
      (∀ q ∈ U_M, q ∈ closure (regularExterior S)) ∧
      (∀ q ∈ U_M, Tendsto (fun r => (weylMapB raw.nhc (c1.proj r)).1)
        (nhdsWithin q (regularExterior S)) (𝓝 (orbitMapRaw raw q))) ∧
      ContinuousOn (orbitMapRaw raw) U_M ∧
      gramRaw raw (orbitMapRaw raw p) = S.killingGram p ∧
      (∀ V_M : Set S.M, IsOpen V_M → p ∈ V_M →
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ w : Plane, 0 < w.1 → dist w (orbitMapRaw raw p) < ρ →
          w ∈ (fun r => (weylMapB raw.nhc (c1.proj r)).1) '' (V_M ∩ regularExterior S)) := by
  -- Transport lemma along the global smooth diffeomorphism `S.stationFlow s`
  have htransport : ∀ {p₁ : S.M} (s : ℝ),
      (∃ U₁ : Set S.M,
        IsOpen U₁ ∧ S.stationFlow s p₁ ∈ U₁ ∧ U₁ ⊆ S.exterior ∧
        (∀ q ∈ U₁, q ∈ closure (regularExterior S)) ∧
        (∀ q ∈ U₁, Tendsto (fun r => (weylMapB raw.nhc (c1.proj r)).1)
          (nhdsWithin q (regularExterior S)) (𝓝 (orbitMapRaw raw q))) ∧
        ContinuousOn (orbitMapRaw raw) U₁ ∧
        gramRaw raw (orbitMapRaw raw (S.stationFlow s p₁)) = S.killingGram (S.stationFlow s p₁) ∧
        (∀ V₁ : Set S.M, IsOpen V₁ → S.stationFlow s p₁ ∈ V₁ →
          ∃ ρ : ℝ, 0 < ρ ∧ ∀ w : Plane, 0 < w.1 → dist w (orbitMapRaw raw (S.stationFlow s p₁)) < ρ →
            w ∈ (fun r => (weylMapB raw.nhc (c1.proj r)).1) '' (V₁ ∩ regularExterior S))) →
      ∃ U_M : Set S.M,
        IsOpen U_M ∧ p₁ ∈ U_M ∧ U_M ⊆ S.exterior ∧
        (∀ q ∈ U_M, q ∈ closure (regularExterior S)) ∧
        (∀ q ∈ U_M, Tendsto (fun r => (weylMapB raw.nhc (c1.proj r)).1)
          (nhdsWithin q (regularExterior S)) (𝓝 (orbitMapRaw raw q))) ∧
        ContinuousOn (orbitMapRaw raw) U_M ∧
        gramRaw raw (orbitMapRaw raw p₁) = S.killingGram p₁ ∧
        (∀ V_M : Set S.M, IsOpen V_M → p₁ ∈ V_M →
          ∃ ρ : ℝ, 0 < ρ ∧ ∀ w : Plane, 0 < w.1 → dist w (orbitMapRaw raw p₁) < ρ →
            w ∈ (fun r => (weylMapB raw.nhc (c1.proj r)).1) '' (V_M ∩ regularExterior S)) := by
    intro p₁ s ⟨U₁, hU₁_open, hp_U₁, hU₁_ext, hU₁_dense, hU₁_tend, hU₁_cont, hgram₁, hcov₁⟩
    let Φ : S.M ≃ₜ S.M :=
      { toFun := S.stationFlow s
        invFun := S.stationFlow (-s)
        left_inv := fun q => by rw [← S.station_add, neg_add_cancel, S.station_zero]
        right_inv := fun q => by rw [← S.station_add, add_neg_cancel, S.station_zero]
        continuous_toFun := (S.station_smooth.comp (contMDiff_const.prodMk contMDiff_id)).continuous
        continuous_invFun := (S.station_smooth.comp (contMDiff_const.prodMk contMDiff_id)).continuous }
    have hΦ_reg : Φ ⁻¹' regularExterior S = regularExterior S := by
      ext q; constructor
      · intro hq
        have h := regularExterior_station S (-s) hq
        rwa [show Φ q = S.stationFlow s q from rfl, ← S.station_add, neg_add_cancel, S.station_zero] at h
      · exact regularExterior_station S s
    have hΦ_nhds : ∀ q : S.M,
        Filter.map Φ (nhdsWithin q (regularExterior S)) = nhdsWithin (Φ q) (regularExterior S) := fun q => by
      apply le_antisymm
      · exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Φ
          (Φ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr => regularExterior_station S s hr)
      · have hrev : Filter.map Φ.symm (nhdsWithin (Φ q) (regularExterior S)) ≤
            nhdsWithin q (regularExterior S) := by
          have ht : Tendsto (⇑Φ.symm) (nhdsWithin (Φ q) (regularExterior S))
              (nhdsWithin (Φ.symm (Φ q)) (regularExterior S)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (⇑Φ.symm)
              (Φ.symm.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr => regularExterior_station S (-s) hr)
          rwa [Φ.symm_apply_apply] at ht
        have hmap := Filter.map_mono (m := ⇑Φ) hrev
        rwa [Filter.map_map, Φ.self_comp_symm, Filter.map_id] at hmap
    have hΦ_tend : ∀ q ∈ Φ ⁻¹' U₁,
        Tendsto (fun r => (weylMapB raw.nhc (c1.proj r)).1)
          (nhdsWithin q (regularExterior S)) (𝓝 (orbitMapRaw raw (Φ q))) := fun q hq => by
      have ht := (hU₁_tend (Φ q) hq).comp (le_of_eq (hΦ_nhds q))
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      change (weylMapB raw.nhc (c1.proj (S.stationFlow s r))).1 = (weylMapB raw.nhc (c1.proj r)).1
      rw [c1.proj_station s r hr]
    have hΦ_dense : ∀ q ∈ Φ ⁻¹' U₁, q ∈ closure (regularExterior S) := fun q hq => by
      have h1 : Φ q ∈ closure (regularExterior S) := hU₁_dense (Φ q) hq
      rw [← hΦ_reg, ← Φ.preimage_closure]; exact h1
    have hΦ_orb : ∀ q ∈ Φ ⁻¹' U₁, orbitMapRaw raw q = orbitMapRaw raw (Φ q) := fun q hq => by
      have : (nhdsWithin q (regularExterior S)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hΦ_dense q hq)
      exact (hΦ_tend q hq).limUnder_eq
    refine ⟨Φ ⁻¹' U₁, hU₁_open.preimage Φ.continuous, hp_U₁,
      fun q hq => by
        have h := stationFlow_mem_exterior S (-s) (hU₁_ext hq)
        rwa [show Φ q = S.stationFlow s q from rfl, ← S.station_add, neg_add_cancel, S.station_zero] at h,
      hΦ_dense,
      fun q hq => by rw [hΦ_orb q hq]; exact hΦ_tend q hq,
      (hU₁_cont.comp Φ.continuous.continuousOn (fun _ h => h)).congr (fun q hq => hΦ_orb q hq),
      by rw [hΦ_orb p₁ hp_U₁, show Φ p₁ = S.stationFlow s p₁ from rfl, hgram₁, killingGram_station],
      fun V_M hVM hp₁_VM => ?_⟩
    let V₁ : Set S.M := Φ.symm ⁻¹' V_M
    have hV₁_open : IsOpen V₁ := hVM.preimage Φ.symm.continuous
    have hp_V₁ : S.stationFlow s p₁ ∈ V₁ := by
      change S.stationFlow (-s) (S.stationFlow s p₁) ∈ V_M
      rwa [← S.station_add, neg_add_cancel, S.station_zero]
    obtain ⟨ρ, hρ_pos, hρ⟩ := hcov₁ V₁ hV₁_open hp_V₁
    refine ⟨ρ, hρ_pos, fun w hw_pos hw_dist => ?_⟩
    rw [hΦ_orb p₁ hp_U₁] at hw_dist
    obtain ⟨r, ⟨hr_V₁, hr_reg⟩, hr_eq⟩ := hρ w hw_pos hw_dist
    refine ⟨Φ.symm r, ⟨hr_V₁, regularExterior_station S (-s) hr_reg⟩, ?_⟩
    change (weylMapB raw.nhc (c1.proj (S.stationFlow (-s) r))).1 = w
    rw [c1.proj_station (-s) r hr_reg]; exact hr_eq
  -- Case split on regular vs slice-projected corner vs slice-projected open axis
  by_cases hreg : p ∈ regularExterior S
  · -- Regular point: `regularExterior S` is open and `weylMapB ∘ c1.proj` is continuous & open
    have hreg_open : IsOpen (regularExterior S) := isOpen_regularExterior S
    have hwb_cont : ContinuousOn (fun q => (weylMapB raw.nhc (c1.proj q)).1) (regularExterior S) :=
      (continuous_subtype_val.comp (weylMapB_continuous raw.nhc)).comp_continuousOn c1.proj_smooth.continuousOn
    have htend : ∀ q ∈ regularExterior S,
        Tendsto (fun r => (weylMapB raw.nhc (c1.proj r)).1)
          (nhdsWithin q (regularExterior S)) (𝓝 (weylMapB raw.nhc (c1.proj q)).1) := fun q hq =>
      (hwb_cont.continuousAt (hreg_open.mem_nhds hq)).tendsto.mono_left nhdsWithin_le_nhds
    have horb_reg : ∀ q ∈ regularExterior S, orbitMapRaw raw q = (weylMapB raw.nhc (c1.proj q)).1 := fun q hq => by
      have : (nhdsWithin q (regularExterior S)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hq)
      exact (htend q hq).limUnder_eq
    have hgram_reg : gramRaw raw (orbitMapRaw raw p) = S.killingGram p := by
      rw [horb_reg p hreg, gramRaw_pos raw (weylMapB raw.nhc (c1.proj p)).2,
        raw.weylInv_left (c1.proj p), c1.gramOnB_eq p hreg]
    have hcov_reg : ∀ V_M : Set S.M, IsOpen V_M → p ∈ V_M →
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ w : Plane, 0 < w.1 → dist w (orbitMapRaw raw p) < ρ →
          w ∈ (fun r => (weylMapB raw.nhc (c1.proj r)).1) '' (V_M ∩ regularExterior S) := by
      intro V_M hVM hp_VM
      -- Use a `LocalCircularChart` at `c1.proj p`: `sec` maps a neighborhood of `chart (c1.proj p)` into `S.stationFlow/axialFlow`-orbit of `V_M`
      obtain ⟨lc, hp_src⟩ := c1.atlas (c1.proj p)
      let z₀ : Plane := lc.chart (c1.proj p)
      have hz₀_tgt : z₀ ∈ lc.chart.target := lc.chart.map_source hp_src
      have hsec_eq : c1.proj (lc.sec z₀) = c1.proj p := by
        rw [lc.proj_sec z₀ hz₀_tgt, lc.chart.left_inv hp_src]
      obtain ⟨s, θ₁, θ₂, hst⟩ := (c1.proj_fiber_eq (lc.sec z₀) (lc.sec_mem z₀ hz₀_tgt) p hreg).mp hsec_eq
      let σ' : Plane → S.M := fun z => S.stationFlow s (S.axialFlow θ₁ θ₂ (lc.sec z))
      have hσ'_cont : ContinuousAt σ' z₀ := by
        have h1 : ContinuousAt (fun q : S.M => S.stationFlow s (S.axialFlow θ₁ θ₂ q)) (lc.sec z₀) :=
          ((S.station_smooth.comp (contMDiff_const.prodMk contMDiff_id)).continuous.comp
            (S.axial_smooth.comp ((contMDiff_const (c := (θ₁, θ₂))).prodMk contMDiff_id)).continuous).continuousAt
        exact h1.comp (lc.sec_smooth.continuousOn.continuousAt (lc.chart.open_target.mem_nhds hz₀_tgt))
      have hσ'_z0 : σ' z₀ = p := hst
      let Wz : Set Plane := lc.chart.target ∩ σ' ⁻¹' V_M
      have hWz_nhd : Wz ∈ 𝓝 z₀ :=
        inter_mem (lc.chart.open_target.mem_nhds hz₀_tgt)
          (hσ'_cont.preimage_mem_nhds (by rw [hσ'_z0]; exact hVM.mem_nhds hp_VM))
      obtain ⟨Uz, hUz_sub, hUz_open, hz₀_Uz⟩ := _root_.mem_nhds_iff.mp hWz_nhd
      have hUz_tgt : Uz ⊆ lc.chart.target := fun z hz => (hUz_sub hz).1
      -- `raw.homeo` is a homeomorphism `c1.B_reg ≃ₜ HalfPlane`, so `lc.chart.symm '' Uz` is open in `B_reg`, hence its image in `HalfPlane` is open!
      let UB : Set c1.B_reg := lc.chart.source ∩ lc.chart ⁻¹' Uz
      have hUB_open : IsOpen UB := lc.chart.continuousOn_toFun.isOpen_inter_preimage lc.chart.open_source hUz_open
      have hp_UB : c1.proj p ∈ UB := ⟨hp_src, hz₀_Uz⟩
      have himg_open : IsOpen (raw.homeo '' UB) := raw.homeo.isOpenMap UB hUB_open
      have himg_open_plane : IsOpen ((Subtype.val : {p : Plane | 0 < p.1} → Plane) '' (raw.homeo '' UB)) :=
        (isOpen_lt continuous_const continuous_fst).isOpenMap_subtype_val _ himg_open
      have hpt_mem : orbitMapRaw raw p ∈ (Subtype.val : {p : Plane | 0 < p.1} → Plane) '' (raw.homeo '' UB) :=
        ⟨raw.homeo (c1.proj p), ⟨c1.proj p, hp_UB, rfl⟩, by rw [raw.homeo_apply, horb_reg p hreg]⟩
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.isOpen_iff.mp himg_open_plane _ hpt_mem
      refine ⟨ρ, hρ_pos, fun w _ hw_dist => ?_⟩
      obtain ⟨hw_hp, ⟨b, hb_UB, hb_eq⟩, hval_eq⟩ := hρ hw_dist
      let z : Plane := lc.chart b
      have hz_Uz : z ∈ Uz := hb_UB.2
      have hσ'z_reg : σ' z ∈ regularExterior S :=
        regularExterior_station S s (regularExterior_axial S θ₁ θ₂ (lc.sec_mem z (hUz_tgt hz_Uz)))
      have hproj_z : c1.proj (σ' z) = b := by
        rw [c1.proj_station s _ (regularExterior_axial S θ₁ θ₂ (lc.sec_mem z (hUz_tgt hz_Uz))),
          c1.proj_axial θ₁ θ₂ _ (lc.sec_mem z (hUz_tgt hz_Uz)), lc.proj_sec z (hUz_tgt hz_Uz),
          lc.chart.left_inv hb_UB.1]
      refine ⟨σ' z, ⟨(hUz_sub hz_Uz).2, hσ'z_reg⟩, ?_⟩
      dsimp only
      rw [hproj_z, ← raw.homeo_apply, hb_eq, hval_eq]
    exact ⟨regularExterior S, hreg_open, hreg, fun _ h => h.1,
      fun q hq => subset_closure hq, fun q hq => by rw [horb_reg q hq]; exact htend q hq,
      hwb_cont.congr horb_reg, hgram_reg, hcov_reg⟩
  · -- Non-regular exterior point: project onto `S.slice` via `S.stationFlow s`
    obtain ⟨s, hs_sl, _⟩ := S.slice_meets_orbits p hp
    refine htransport s ?_
    let p_sl := S.stationFlow s p
    have hpsl_ext : p_sl ∈ S.exterior := stationFlow_mem_exterior S s hp
    have hpsl_notreg : p_sl ∉ regularExterior S := fun hr => by
      apply hreg
      have h := regularExterior_station S (-s) hr
      rwa [show p_sl = S.stationFlow s p from rfl, ← S.station_add, neg_add_cancel, S.station_zero] at h
    by_cases hcor : p_sl ∈ axisCorners S
    · rcases c1.corners_cover p_sl hcor with ⟨i, hi⟩ | ⟨j, hj⟩
      · have cc := hi ▸ c1.cornerLeftChart i
        obtain ⟨x₀, U₁, hU₁_open, hp_U₁, hU₁_ext, hU₁_dense, hU₁_tend, hU₁_cont, horb₀, hgram₀, hcov₀, _⟩ :=
          axisCorner_weyl_extension raw cc
        exact ⟨U₁, hU₁_open, hp_U₁, hU₁_ext, hU₁_dense, hU₁_tend, hU₁_cont,
          by rwa [horb₀], fun V₁ hV₁ hpV₁ => by rw [horb₀]; exact hcov₀ V₁ hV₁ hpV₁⟩
      · have cc := hj ▸ c1.cornerRightChart j
        obtain ⟨x₀, U₁, hU₁_open, hp_U₁, hU₁_ext, hU₁_dense, hU₁_tend, hU₁_cont, horb₀, hgram₀, hcov₀, _⟩ :=
          axisCorner_weyl_extension raw cc
        exact ⟨U₁, hU₁_open, hp_U₁, hU₁_ext, hU₁_dense, hU₁_tend, hU₁_cont,
          by rwa [horb₀], fun V₁ hV₁ hpV₁ => by rw [horb₀]; exact hcov₀ V₁ hV₁ hpV₁⟩
    · obtain ⟨v, ⟨oc⟩⟩ := c1.openAxisCharts p_sl ⟨hs_sl, hpsl_ext⟩ hpsl_notreg hcor
      obtain ⟨x₀, _, _, U₁, _, _, hU₁_open, hp_U₁, hU₁_ext, hU₁_dense, hU₁_tend, hU₁_cont,
        horb₀, hgram₀, _, hcov₀⟩ := openAxis_weyl_extension raw oc hs_sl hpsl_ext
      refine ⟨U₁, hU₁_open, hp_U₁, hU₁_ext, hU₁_dense, hU₁_tend, hU₁_cont, by rwa [horb₀],
        fun V₁ hV₁ hpV₁ => ?_⟩
      obtain ⟨a'', b'', ha'', hb'', hsub⟩ := hcov₀ V₁ hV₁ hpV₁
      refine ⟨min a'' b'', lt_min ha'' hb'', fun w hw_pos hw_dist => ?_⟩
      rw [horb₀, Prod.dist_eq, max_lt_iff] at hw_dist
      refine hsub ⟨⟨hw_pos, ?_⟩, ?_⟩
      · have h1 := lt_of_lt_of_le hw_dist.1 (min_le_left _ _)
        rw [Real.dist_eq, sub_zero, abs_of_pos hw_pos] at h1; exact h1
      · have h2 := lt_of_lt_of_le hw_dist.2 (min_le_right _ _)
        rw [Real.dist_eq, abs_lt] at h2; exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

theorem yM_continuous (S : SmoothVacuumBlackHoleExterior) : Continuous (yM S) := by
  unfold yM
  have hdet_cont : Continuous (fun p => (S.killingGram p).det) := by
    simp_rw [Matrix.det_apply]
    exact continuous_finsetSum _ fun σ _ =>
      (continuous_finsetProd _ fun i _ => (killingGram_smooth S (σ i) i).continuous).const_smul _
  exact continuous_const.mul (Real.continuous_sqrt.comp hdet_cont.neg)

theorem orbitMapRaw_eq_on_regular {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {p : S.M} (hp : p ∈ regularExterior S) :
    orbitMapRaw raw p = (weylMapB raw.nhc (c1.proj p)).1 := by
  have hreg_open : IsOpen (regularExterior S) := isOpen_regularExterior S
  have hwb_cont : ContinuousOn (fun q => (weylMapB raw.nhc (c1.proj q)).1) (regularExterior S) :=
    (continuous_subtype_val.comp (weylMapB_continuous raw.nhc)).comp_continuousOn c1.proj_smooth.continuousOn
  have ht : Tendsto (fun q => (weylMapB raw.nhc (c1.proj q)).1)
      (nhdsWithin p (regularExterior S)) (𝓝 (weylMapB raw.nhc (c1.proj p)).1) :=
    (hwb_cont.continuousAt (hreg_open.mem_nhds hp)).tendsto.mono_left nhdsWithin_le_nhds
  have : (nhdsWithin p (regularExterior S)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hp)
  exact ht.limUnder_eq

theorem regularExterior_dense_in_exterior {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {p : S.M} (hp : p ∈ S.exterior) :
    p ∈ closure (regularExterior S) := by
  obtain ⟨U_M, _, hpU, _, hdense, _, _, _, _⟩ := orbitMapRaw_local_data raw hp
  exact hdense p hpU

theorem orbitMapRaw_tendsto_of_exterior {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {p : S.M} (hp : p ∈ S.exterior) :
    Tendsto (fun q => (weylMapB raw.nhc (c1.proj q)).1)
      (nhdsWithin p (regularExterior S)) (𝓝 (orbitMapRaw raw p)) := by
  obtain ⟨U_M, _, hpU, _, _, htend, _, _, _⟩ := orbitMapRaw_local_data raw hp
  exact htend p hpU

theorem orbitMapRaw_continuousOn {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) :
    ContinuousOn (orbitMapRaw raw) S.exterior := fun p hp => by
  obtain ⟨U_M, hU_open, hpU, _, _, _, hU_cont, _, _⟩ := orbitMapRaw_local_data raw hp
  exact (hU_cont.continuousAt (hU_open.mem_nhds hpU)).continuousWithinAt

theorem orbitMapRaw_smooth_regular {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) :
    ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ (orbitMapRaw raw) (regularExterior S) := by
  have hid : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Plane) ∞ (id : Plane → Plane) :=
    contMDiff_iff.mpr ⟨continuous_id, fun _ _ => contDiffOn_id⟩
  have hweyl_sm : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (fun b : c1.B_reg => (weylMapB raw.nhc b).1) :=
    hid.comp ((yB_smooth S c1).prodMk raw.nhc.xB_smooth)
  exact (hweyl_sm.comp_contMDiffOn c1.proj_smooth).congr fun p hp => orbitMapRaw_eq_on_regular raw hp

theorem orbitMapRaw_station {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) (s : ℝ) {p : S.M} (hp : p ∈ S.exterior) :
    orbitMapRaw raw (S.stationFlow s p) = orbitMapRaw raw p := by
  have hst_cont : Continuous (S.stationFlow s) :=
    (S.station_smooth.comp (contMDiff_const.prodMk contMDiff_id)).continuous
  have h1 : Tendsto (fun q => orbitMapRaw raw (S.stationFlow s q))
      (nhdsWithin p (regularExterior S)) (𝓝 (orbitMapRaw raw (S.stationFlow s p))) := by
    have hcont_at : ContinuousAt (orbitMapRaw raw) (S.stationFlow s p) :=
      (orbitMapRaw_continuousOn raw).continuousAt ((isOpen_exterior S).mem_nhds (stationFlow_mem_exterior S s hp))
    exact (hcont_at.comp hst_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun q => orbitMapRaw raw (S.stationFlow s q))
      (nhdsWithin p (regularExterior S)) (𝓝 (orbitMapRaw raw p)) := by
    refine (orbitMapRaw_tendsto_of_exterior raw hp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [orbitMapRaw_eq_on_regular raw (regularExterior_station S s hq), c1.proj_station s q hq]
  have : (nhdsWithin p (regularExterior S)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (regularExterior_dense_in_exterior raw hp)
  exact tendsto_nhds_unique h1 h2

theorem orbitMapRaw_axial {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) (θ₁ θ₂ : ℝ) {p : S.M} (hp : p ∈ S.exterior) :
    orbitMapRaw raw (S.axialFlow θ₁ θ₂ p) = orbitMapRaw raw p := by
  have hax_cont : Continuous (S.axialFlow θ₁ θ₂) :=
    (S.axial_smooth.comp ((contMDiff_const (c := (θ₁, θ₂))).prodMk contMDiff_id)).continuous
  have h1 : Tendsto (fun q => orbitMapRaw raw (S.axialFlow θ₁ θ₂ q))
      (nhdsWithin p (regularExterior S)) (𝓝 (orbitMapRaw raw (S.axialFlow θ₁ θ₂ p))) := by
    have hcont_at : ContinuousAt (orbitMapRaw raw) (S.axialFlow θ₁ θ₂ p) :=
      (orbitMapRaw_continuousOn raw).continuousAt ((isOpen_exterior S).mem_nhds (axialFlow_mem_exterior S θ₁ θ₂ hp))
    exact (hcont_at.comp hax_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun q => orbitMapRaw raw (S.axialFlow θ₁ θ₂ q))
      (nhdsWithin p (regularExterior S)) (𝓝 (orbitMapRaw raw p)) := by
    refine (orbitMapRaw_tendsto_of_exterior raw hp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [orbitMapRaw_eq_on_regular raw (regularExterior_axial S θ₁ θ₂ hq), c1.proj_axial θ₁ θ₂ q hq]
  have : (nhdsWithin p (regularExterior S)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (regularExterior_dense_in_exterior raw hp)
  exact tendsto_nhds_unique h1 h2

theorem orbitMapRaw_fst_eq_yM {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {p : S.M} (hp : p ∈ S.exterior) :
    (orbitMapRaw raw p).1 = yM S p := by
  have h1 : Tendsto (fun q => (weylMapB raw.nhc (c1.proj q)).1.1)
      (nhdsWithin p (regularExterior S)) (𝓝 (orbitMapRaw raw p).1) :=
    continuous_fst.continuousAt.tendsto.comp (orbitMapRaw_tendsto_of_exterior raw hp)
  have h2 : Tendsto (fun q => (weylMapB raw.nhc (c1.proj q)).1.1)
      (nhdsWithin p (regularExterior S)) (𝓝 (yM S p)) := by
    refine ((yM_continuous S).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact yM_eq_yB S c1 hq
  have : (nhdsWithin p (regularExterior S)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (regularExterior_dense_in_exterior raw hp)
  exact tendsto_nhds_unique h1 h2

theorem orbitMapRaw_nonneg {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {p : S.M} (hp : p ∈ S.exterior) :
    0 ≤ (orbitMapRaw raw p).1 := by
  rw [orbitMapRaw_fst_eq_yM raw hp]; exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem orbitMapRaw_pos_iff {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {p : S.M} (hp : p ∈ S.exterior) :
    0 < (orbitMapRaw raw p).1 ↔ p ∈ regularExterior S := by
  rw [orbitMapRaw_fst_eq_yM raw hp, yM_pos_iff_regular S hp]

theorem orbitMapRaw_surj_open {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {q : Plane} (hq : 0 < q.1) :
    ∃ p ∈ S.exterior, orbitMapRaw raw p = q := by
  obtain ⟨p, hp_reg, hp_proj⟩ := c1.proj_surj (raw.weylInv q)
  refine ⟨p, hp_reg.1, ?_⟩
  rw [orbitMapRaw_eq_on_regular raw hp_reg, hp_proj, raw.weylInv_right q hq]

theorem orbitMapRaw_open_image_pos {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {p : S.M} (hp : p ∈ S.exterior)
    {V_M : Set S.M} (hVM : IsOpen V_M) (hpV : p ∈ V_M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ w : Plane, 0 < w.1 → dist w (orbitMapRaw raw p) < ρ →
      w ∈ (fun q => (weylMapB raw.nhc (c1.proj q)).1) '' (V_M ∩ regularExterior S) := by
  obtain ⟨_, _, _, _, _, _, _, _, hcov⟩ := orbitMapRaw_local_data raw hp
  exact hcov V_M hVM hpV

theorem orbitMapRaw_fiber_eq {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {p₁ p₂ : S.M} (hp₁ : p₁ ∈ S.exterior) (hp₂ : p₂ ∈ S.exterior) :
    orbitMapRaw raw p₁ = orbitMapRaw raw p₂ ↔
    ∃ s θ₁ θ₂ : ℝ, S.stationFlow s (S.axialFlow θ₁ θ₂ p₁) = p₂ := by
  constructor
  · intro heq
    by_contra hneq
    obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hp₁_U₁, hp₂_U₂, _, _, hdisj, hU₁_inv, _⟩ :=
      exists_disjoint_invariant_nhds S hp₁ hp₂ hneq
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := orbitMapRaw_open_image_pos raw hp₁ hU₁_open hp₁_U₁
    obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := orbitMapRaw_open_image_pos raw hp₂ hU₂_open hp₂_U₂
    let q₀ := orbitMapRaw raw p₁
    let δ : ℝ := min ρ₁ ρ₂ / 2
    have hδ_pos : 0 < δ := half_pos (lt_min hρ₁_pos hρ₂_pos)
    let w : Plane := (q₀.1 + δ, q₀.2)
    have hw_pos : 0 < w.1 := add_pos_of_nonneg_of_pos (orbitMapRaw_nonneg raw hp₁) hδ_pos
    have hw_dist : dist w q₀ < min ρ₁ ρ₂ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simp only [w, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
                exact half_lt_self (lt_min hρ₁_pos hρ₂_pos),
        by simp [w, lt_min hρ₁_pos hρ₂_pos]⟩
    obtain ⟨r₁, ⟨hr₁_U₁, hr₁_reg⟩, hr₁_eq⟩ := hρ₁ w hw_pos (lt_of_lt_of_le hw_dist (min_le_left _ _))
    obtain ⟨r₂, ⟨hr₂_U₂, hr₂_reg⟩, hr₂_eq⟩ := hρ₂ w hw_pos (by
      rw [← heq]; exact lt_of_lt_of_le hw_dist (min_le_right _ _))
    have hproj : c1.proj r₁ = c1.proj r₂ := by
      have h1 := raw.weylInv_left (c1.proj r₁)
      have h2 := raw.weylInv_left (c1.proj r₂)
      dsimp only at hr₁_eq hr₂_eq
      rw [hr₁_eq] at h1; rw [hr₂_eq] at h2; exact h1.symm.trans h2
    obtain ⟨s, θ₁, θ₂, hst⟩ := (c1.proj_fiber_eq r₁ hr₁_reg r₂ hr₂_reg).mp hproj
    exact Set.disjoint_left.mp hdisj (hst ▸ hU₁_inv s θ₁ θ₂ r₁ hr₁_U₁) hr₂_U₂
  · rintro ⟨s, θ₁, θ₂, rfl⟩
    rw [orbitMapRaw_station raw s (axialFlow_mem_exterior S θ₁ θ₂ hp₁), orbitMapRaw_axial raw θ₁ θ₂ hp₁]

theorem gramRaw_eq_killingGram_exterior {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {p : S.M} (hp : p ∈ S.exterior) :
    gramRaw raw (orbitMapRaw raw p) = S.killingGram p := by
  obtain ⟨_, _, _, _, _, _, _, hgram, _⟩ := orbitMapRaw_local_data raw hp
  exact hgram

/-- Global properness at infinity of `orbitMapRaw raw` along `S.endChart` (including the far axes). -/
theorem orbitMapRaw_proper_end {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) (R_W : ℝ) :
    ∃ R_e : ℝ, S.R_end ≤ R_e ∧
      ∀ x : Coord5, R_e < spatialRadius x → R_W < rad 0 (orbitMapRaw raw (S.endChart x)) := by
  obtain ⟨R_far, hRfar_ge, hfar⟩ := weylMapB_far_rad_ge raw.nhc
  let R_e : ℝ := max R_far (Real.sqrt (4 * max R_W 0 + 4)) + 1
  have hRe_ge_far : R_far ≤ R_e := by dsimp only [R_e]; linarith [le_max_left R_far (Real.sqrt (4 * max R_W 0 + 4))]
  have hRe_ge_end : S.R_end ≤ R_e := le_trans (le_max_right _ _) (le_trans hRfar_ge hRe_ge_far)
  refine ⟨R_e, hRe_ge_end, fun x hx => ?_⟩
  have hx_end : x ∈ endDomain S.R_end := lt_of_le_of_lt hRe_ge_end hx
  have hp_end : S.endChart x ∈ S.endRegion := ⟨x, hx_end, rfl⟩
  have hp_ext : S.endChart x ∈ S.exterior := endRegion_subset_exterior S hp_end
  have hsr_cont : ContinuousAt (fun q => spatialRadius (S.endChartInv q)) (S.endChart x) := by
    have h1 : Continuous spatialRadius := Real.continuous_sqrt.comp
      ((((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
        ((continuous_apply 3).pow 2) |>.add ((continuous_apply 4).pow 2))
    exact h1.continuousAt.comp (S.endChartInv_smooth.continuousOn.continuousAt (S.endChart_open.mem_nhds hp_end))
  have hsr_val : spatialRadius (S.endChartInv (S.endChart x)) = spatialRadius x := by
    rw [S.endChart_left_inv x hx_end]
  have hrad_cont : Continuous (rad 0) :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add ((continuous_snd.sub continuous_const).pow 2))
  have hlim : Tendsto (fun q => rad 0 (weylMapB raw.nhc (c1.proj q)).1)
      (nhdsWithin (S.endChart x) (regularExterior S)) (𝓝 (rad 0 (orbitMapRaw raw (S.endChart x)))) :=
    hrad_cont.continuousAt.tendsto.comp (orbitMapRaw_tendsto_of_exterior raw hp_ext)
  have hev_ge : ∀ᶠ q in nhdsWithin (S.endChart x) (regularExterior S),
      R_e ^ 2 / 2 ≤ rad 0 (weylMapB raw.nhc (c1.proj q)).1 := by
    have hgt_x : R_e < spatialRadius (S.endChartInv (S.endChart x)) := by rwa [hsr_val]
    filter_upwards [nhdsWithin_le_nhds (S.endChart_open.mem_nhds hp_end),
      nhdsWithin_le_nhds (hsr_cont.eventually (Ioi_mem_nhds hgt_x)),
      self_mem_nhdsWithin] with q hq_end hq_Re hq_reg
    have hq_far : R_far < spatialRadius (S.endChartInv q) := lt_of_le_of_lt hRe_ge_far hq_Re
    have hq_eq : S.endChart (S.endChartInv q) = q := S.endChart_right_inv q hq_end
    have hge := hfar (S.endChartInv q) hq_far (hq_eq.symm ▸ hq_reg)
    rw [hq_eq] at hge
    have hsq : R_e ^ 2 ≤ spatialRadius (S.endChartInv q) ^ 2 := by
      have hRe_pos : 0 < R_e := lt_of_lt_of_le S.R_end_pos hRe_ge_end
      nlinarith [hq_Re, hRe_pos]
    linarith [hge, hsq]
  have : (nhdsWithin (S.endChart x) (regularExterior S)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (regularExterior_dense_in_exterior raw hp_ext)
  have hrad_ge : R_e ^ 2 / 2 ≤ rad 0 (orbitMapRaw raw (S.endChart x)) :=
    ge_of_tendsto hlim hev_ge
  have hRe_sq : 4 * max R_W 0 + 4 < R_e ^ 2 := by
    have h1 : Real.sqrt (4 * max R_W 0 + 4) < R_e := by
      dsimp only [R_e]; linarith [le_max_right R_far (Real.sqrt (4 * max R_W 0 + 4))]
    have hpos : 0 < Real.sqrt (4 * max R_W 0 + 4) := Real.sqrt_pos.mpr (by linarith [le_max_right R_W 0])
    have h2 := mul_lt_mul h1 h1.le hpos (lt_trans hpos h1).le
    rwa [← sq, ← sq, Real.sq_sqrt (by linarith [le_max_right R_W 0])] at h2
  linarith [hrad_ge, hRe_sq, le_max_left R_W 0, le_max_right R_W 0]

/-- Asymptotic far-axis identification: `orbitMapRaw raw` sends arbitrarily far slice points with
stabilizer `(0, 1)` (`Φ₂ = 0, Φ₁ ≠ 0`) to `x < -M` and arbitrarily far slice points with stabilizer
`(1, 0)` (`Φ₁ = 0, Φ₂ ≠ 0`) to `x > M`. -/
theorem orbitMapRaw_far_axes {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) (M : ℝ) :
    (∃ p ∈ S.slice ∩ S.exterior, p ∉ regularExterior S ∧ p ∉ axisCorners S ∧
      (orbitMapRaw raw p).2 < -M ∧ S.Φ₂ p = 0 ∧ S.Φ₁ p ≠ 0) ∧
    (∃ p ∈ S.slice ∩ S.exterior, p ∉ regularExterior S ∧ p ∉ axisCorners S ∧
      M < (orbitMapRaw raw p).2 ∧ S.Φ₁ p = 0 ∧ S.Φ₂ p ≠ 0) := by
  obtain ⟨R₁, hR₁_ge, _, _, C₂, hC₂_nn, hjac⟩ := raw.nhc.H.jacobian_and_coord_asymptotic
  let α := c1.endCirc.α_circ
  let γ := min α (1 / 2)
  have hγ_pos : 0 < γ := lt_min c1.endCirc.α_circ_pos (by norm_num)
  let K : ℝ := max C₂ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let L : ℝ := max (max (max R₁ S.R_end) ((4 * K) ^ (1 / γ))) (Real.sqrt (4 * max M 0 + 4)) + 2
  have hL_gt_R1 : R₁ < L := by
    have h1 : R₁ ≤ max R₁ S.R_end := le_max_left _ _
    have h2 : max R₁ S.R_end ≤ max (max R₁ S.R_end) ((4 * K) ^ (1 / γ)) := le_max_left _ _
    have h3 : max (max R₁ S.R_end) ((4 * K) ^ (1 / γ)) ≤
        max (max (max R₁ S.R_end) ((4 * K) ^ (1 / γ))) (Real.sqrt (4 * max M 0 + 4)) := le_max_left _ _
    dsimp only [L]; linarith
  have hL_gt_end : S.R_end < L := by
    have h1 : S.R_end ≤ max R₁ S.R_end := le_max_right _ _
    have h2 : max R₁ S.R_end ≤ max (max R₁ S.R_end) ((4 * K) ^ (1 / γ)) := le_max_left _ _
    have h3 : max (max R₁ S.R_end) ((4 * K) ^ (1 / γ)) ≤
        max (max (max R₁ S.R_end) ((4 * K) ^ (1 / γ))) (Real.sqrt (4 * max M 0 + 4)) := le_max_left _ _
    dsimp only [L]; linarith
  have hL_gt_circ : c1.endCirc.R_circ < L :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans raw.nhc.R_asymp_ge hR₁_ge)) hL_gt_R1
  have hL_ge1 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans raw.nhc.R_asymp_ge hR₁_ge)) hL_gt_R1.le
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hL_err : C₂ * L ^ (2 - γ) ≤ L ^ 2 / 4 := by
    have hpow : (4 * K) ^ (1 / γ) < L := by
      have h1 : (4 * K) ^ (1 / γ) ≤ max (max R₁ S.R_end) ((4 * K) ^ (1 / γ)) := le_max_right _ _
      have h2 : max (max R₁ S.R_end) ((4 * K) ^ (1 / γ)) ≤
          max (max (max R₁ S.R_end) ((4 * K) ^ (1 / γ))) (Real.sqrt (4 * max M 0 + 4)) := le_max_left _ _
      dsimp only [L]; linarith
    have h1 : 4 * K ≤ L ^ γ := by
      have hp := Real.rpow_le_rpow (by positivity) hpow.le hγ_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at hp
    have h2 : K * L ^ (-γ) ≤ 1 / 4 := by
      rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
      linarith
    have hpow2 : L ^ (2 - γ) = L ^ 2 * L ^ (-γ) := by
      rw [show (2 - γ : ℝ) = (2 : ℝ) + (-γ) by ring, Real.rpow_add hL_pos, Real.rpow_two]
    calc C₂ * L ^ (2 - γ) ≤ K * (L ^ 2 * L ^ (-γ)) := by
            rw [hpow2]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = L ^ 2 * (K * L ^ (-γ)) := by ring
      _ ≤ L ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left h2 (sq_nonneg L)
      _ = L ^ 2 / 4 := by ring
  have hL_sq : 4 * max M 0 + 4 < L ^ 2 := by
    have h1 : Real.sqrt (4 * max M 0 + 4) < L := by
      have hle : Real.sqrt (4 * max M 0 + 4) ≤
          max (max (max R₁ S.R_end) ((4 * K) ^ (1 / γ))) (Real.sqrt (4 * max M 0 + 4)) := le_max_right _ _
      dsimp only [L]; linarith
    have hpos : 0 < Real.sqrt (4 * max M 0 + 4) := Real.sqrt_pos.mpr (by linarith [le_max_right M 0])
    have h2 := mul_lt_mul h1 h1.le hpos (lt_trans hpos h1).le
    rwa [← sq, ← sq, Real.sq_sqrt (by linarith [le_max_right M 0])] at h2
  -- Left far axis point `xL = ![0, L, 0, 0, 0]` (`p = L, q₀ = 0`, stabilizer `(0, 1)`)
  -- Right far axis point `xR = ![0, 0, 0, L, 0]` (`p = 0, q₀ = L`, stabilizer `(1, 0)`)
  have hfar_pt : ∀ (p q₀ : ℝ), (p = L ∧ q₀ = 0) ∨ (p = 0 ∧ q₀ = L) →
      let x : Coord5 := ![0, p, 0, q₀, 0]
      S.endChart x ∈ S.slice ∩ S.exterior ∧
      |(orbitMapRaw raw (S.endChart x)).2 - (q₀ ^ 2 - p ^ 2)| ≤ C₂ * L ^ (2 - γ) := by
    intro p q₀ hcase x
    have hsr : spatialRadius x = L := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [spatialRadius, x, Real.sqrt_sq hL_pos.le]
    have hx_end : x ∈ endDomain S.R_end := by change S.R_end < spatialRadius x; rw [hsr]; exact hL_gt_end
    have hx_circ : x ∈ endDomain c1.endCirc.R_circ := by change c1.endCirc.R_circ < spatialRadius x; rw [hsr]; exact hL_gt_circ
    have hmem_sl : S.endChart x ∈ S.slice := by
      have h1 : S.endChart x ∈ S.slice ∩ endRegionOf S.endChart S.R_end := by
        rw [S.slice_end_compat]; exact ⟨x, ⟨hx_end, rfl⟩, rfl⟩
      exact h1.1
    have hmem_ext : S.endChart x ∈ S.exterior := endRegion_subset_exterior S ⟨x, hx_end, rfl⟩
    obtain ⟨s, θ₁, θ₂, hsame⟩ := c1.endCirc.endMap_same_orbit x hx_circ
    have horb_same : orbitMapRaw raw (S.endChart x) = orbitMapRaw raw (c1.endCirc.endMap x) := by
      rw [hsame, orbitMapRaw_station raw s (axialFlow_mem_exterior S θ₁ θ₂ hmem_ext),
        orbitMapRaw_axial raw θ₁ θ₂ hmem_ext]
    have hcont_endCirc : ContinuousAt (fun pq : Plane => orbitMapRaw raw (endCircSlice S c1 pq)) (p, q₀) := by
      have hemb_cont : Continuous (fun pq : Plane => Asymptotics.embed4 (Asymptotics.sliceVec pq.1 pq.2)) := by
        refine continuous_pi fun i => ?_
        fin_cases i <;> (simp [Asymptotics.embed4, Asymptotics.sliceVec]; try fun_prop)
      have harg0 : Asymptotics.embed4 (Asymptotics.sliceVec p q₀) = x := by
        ext i; fin_cases i <;> simp [Asymptotics.embed4, Asymptotics.sliceVec, x]
      have hdom_open : IsOpen (endDomain c1.endCirc.R_circ) := by
        have hsr_c : Continuous spatialRadius := Real.continuous_sqrt.comp
          ((((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
            ((continuous_apply 3).pow 2) |>.add ((continuous_apply 4).pow 2))
        exact isOpen_lt continuous_const hsr_c
      have h1 : ContinuousAt (endCircSlice S c1) (p, q₀) :=
        (c1.endCirc.endMap_smooth.continuousOn.continuousAt
          (hdom_open.mem_nhds (by rwa [harg0]))).comp hemb_cont.continuousAt
      have h2 : ContinuousAt (orbitMapRaw raw) (endCircSlice S c1 (p, q₀)) :=
        (orbitMapRaw_continuousOn raw).continuousAt
          ((isOpen_exterior S).mem_nhds (c1.endCirc.endMap_mem_exterior _ (by rwa [harg0])))
      exact h2.comp h1
    have hval0 : endCircSlice S c1 (p, q₀) = c1.endCirc.endMap x := by
      unfold endCircSlice; congr 1
    -- Approach `(p, q₀)` from the positive quadrant `(p + ε, q₀ + ε)` as `ε → 0⁺`
    have htend_ε : Tendsto (fun ε : ℝ => (orbitMapRaw raw (endCircSlice S c1 (p + ε, q₀ + ε))).2)
        (𝓝[>] (0 : ℝ)) (𝓝 (orbitMapRaw raw (c1.endCirc.endMap x)).2) := by
      have hlin : Tendsto (fun ε : ℝ => (p + ε, q₀ + ε)) (𝓝[>] (0 : ℝ)) (𝓝 (p, q₀)) := by
        have h0 := tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
        simpa using (tendsto_const_nhds.add h0).prodMk_nhds (tendsto_const_nhds.add h0)
      rw [← hval0]
      exact (continuous_snd.continuousAt.tendsto.comp hcont_endCirc.tendsto).comp hlin
    have htend_rhs : Tendsto (fun ε : ℝ => C₂ * (Asymptotics.rad2 (p + ε) (q₀ + ε)) ^ (2 - γ))
        (𝓝[>] (0 : ℝ)) (𝓝 (C₂ * L ^ (2 - γ))) := by
      have hrad_c : ContinuousAt (fun ε : ℝ => Asymptotics.rad2 (p + ε) (q₀ + ε)) 0 := by
        unfold Asymptotics.rad2; fun_prop
      have hrad0 : Asymptotics.rad2 (p + 0) (q₀ + 0) = L := by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [Asymptotics.rad2, Real.sqrt_sq hL_pos.le]
      have hpow_c : ContinuousAt (fun ε : ℝ => (Asymptotics.rad2 (p + ε) (q₀ + ε)) ^ (2 - γ)) 0 :=
        (Real.continuousAt_rpow_const _ _ (Or.inl (by rw [hrad0]; exact hL_pos.ne'))).comp hrad_c
      have h1 : Tendsto (fun ε : ℝ => C₂ * (Asymptotics.rad2 (p + ε) (q₀ + ε)) ^ (2 - γ))
          (𝓝[>] (0 : ℝ)) (𝓝 (C₂ * (Asymptotics.rad2 (p + 0) (q₀ + 0)) ^ (2 - γ))) :=
        (tendsto_const_nhds.mul hpow_c.tendsto).mono_left nhdsWithin_le_nhds
      rwa [hrad0] at h1
    have htend_diff : Tendsto (fun ε : ℝ =>
        |(orbitMapRaw raw (endCircSlice S c1 (p + ε, q₀ + ε))).2 - ((q₀ + ε) ^ 2 - (p + ε) ^ 2)|)
        (𝓝[>] (0 : ℝ)) (𝓝 |(orbitMapRaw raw (c1.endCirc.endMap x)).2 - (q₀ ^ 2 - p ^ 2)|) := by
      have hsub_t : Tendsto (fun ε : ℝ => (q₀ + ε) ^ 2 - (p + ε) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (q₀ ^ 2 - p ^ 2)) := by
        have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using ((tendsto_const_nhds.add h0).pow 2).sub ((tendsto_const_nhds.add h0).pow 2)
      exact (htend_ε.sub hsub_t).abs
    have hev_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |(orbitMapRaw raw (endCircSlice S c1 (p + ε, q₀ + ε))).2 - ((q₀ + ε) ^ 2 - (p + ε) ^ 2)| ≤
        C₂ * (Asymptotics.rad2 (p + ε) (q₀ + ε)) ^ (2 - γ) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hp_pos : 0 < p + ε := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      have hq_pos : 0 < q₀ + ε := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      have hrad_ge : L < Asymptotics.rad2 (p + ε) (q₀ + ε) := by
        unfold Asymptotics.rad2
        have hsq : L ^ 2 < (p + ε) ^ 2 + (q₀ + ε) ^ 2 := by
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith [hε, hL_pos]
        calc L = Real.sqrt (L ^ 2) := (Real.sqrt_sq hL_pos.le).symm
          _ < Real.sqrt ((p + ε) ^ 2 + (q₀ + ε) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      have hreg := endCircSlice_mem_regularExterior S c1 hp_pos hq_pos (lt_trans hL_gt_circ hrad_ge)
      rw [orbitMapRaw_eq_on_regular raw hreg]
      change |raw.nhc.xB (c1.proj (endCircSlice S c1 (p + ε, q₀ + ε))) - ((q₀ + ε) ^ 2 - (p + ε) ^ 2)| ≤ _
      rw [show raw.nhc.xB (c1.proj (endCircSlice S c1 (p + ε, q₀ + ε))) = raw.nhc.H.x (p + ε) (q₀ + ε) by
        rw [raw.nhc.H_x]]
      exact (hjac (p + ε) (q₀ + ε) hp_pos hq_pos (lt_trans hL_gt_R1 hrad_ge)).2.2.2.2.2.2.1
    rw [horb_same]
    exact ⟨⟨hmem_sl, hmem_ext⟩, le_of_tendsto_of_tendsto htend_diff htend_rhs hev_le⟩
  -- Left and right axial vector computations via `equivariant_endMap_killingVec`
  constructor
  · let xL : Coord5 := ![0, L, 0, 0, 0]
    have hL_pt := hfar_pt L 0 (Or.inl ⟨rfl, rfl⟩)
    have hxL_end : xL ∈ endDomain S.R_end := by
      change S.R_end < spatialRadius xL; simpa [spatialRadius, xL, Real.sqrt_sq hL_pos.le] using hL_gt_end
    obtain ⟨_, hΦ₁, hΦ₂⟩ := equivariant_endMap_killingVec S S.endChart_smooth S.endChart_station S.endChart_axial hxL_end
    have hΦ₂0 : S.Φ₂ (S.endChart xL) = 0 := by
      rw [hΦ₂]
      have h0 : (![0, 0, 0, -xL 4, xL 3] : Coord5) = 0 := by ext i; fin_cases i <;> simp [xL]
      rw [h0, map_zero]
    have hΦ₁ne : S.Φ₁ (S.endChart xL) ≠ 0 := by
      rw [hΦ₁]; intro h0
      have hinv := congrArg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChartInv (S.endChart xL)) h0
      rw [map_zero] at hinv
      have hdom_open : IsOpen (endDomain S.R_end) := by
        have hsr_c : Continuous spatialRadius := Real.continuous_sqrt.comp
          ((((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
            ((continuous_apply 3).pow 2) |>.add ((continuous_apply 4).pow 2))
        exact isOpen_lt continuous_const hsr_c
      have hev : S.endChartInv ∘ S.endChart =ᶠ[𝓝 xL] id :=
        Filter.eventually_of_mem (hdom_open.mem_nhds hxL_end) fun y hy => S.endChart_left_inv y hy
      have hc := DFunLike.congr_fun (mfderiv_comp xL
        ((S.endChartInv_smooth.contMDiffAt (S.endChart_open.mem_nhds ⟨xL, hxL_end, rfl⟩)).mdifferentiableAt (by simp))
        ((S.endChart_smooth.contMDiffAt (hdom_open.mem_nhds hxL_end)).mdifferentiableAt (by simp)))
        (![0, -xL 2, xL 1, 0, 0] : Coord5)
      rw [mfderiv_eq_fderiv, hev.fderiv_eq, fderiv_id] at hc
      change (![0, -xL 2, xL 1, 0, 0] : Coord5) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChartInv (S.endChart xL)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart xL ![0, -xL 2, xL 1, 0, 0]) at hc
      rw [hinv] at hc
      have h2 : L = 0 := congrFun hc 2
      linarith
    refine ⟨S.endChart xL, hL_pt.1, ?_, fun hc => hΦ₁ne hc.2.1, ?_, hΦ₂0, hΦ₁ne⟩
    · intro hreg
      have := hreg.2 ![0, 1] (by simp [hΦ₂0])
      have := congrFun this 1; simp at this
    · have hb : (orbitMapRaw raw (S.endChart xL)).2 - (0 ^ 2 - L ^ 2) ≤ C₂ * L ^ (2 - γ) :=
        (abs_le.mp hL_pt.2).2
      linarith [hb, hL_err, hL_sq, le_max_left M 0, le_max_right M 0]
  · let xR : Coord5 := ![0, 0, 0, L, 0]
    have hR_pt := hfar_pt 0 L (Or.inr ⟨rfl, rfl⟩)
    have hxR_end : xR ∈ endDomain S.R_end := by
      change S.R_end < spatialRadius xR; simpa [spatialRadius, xR, Real.sqrt_sq hL_pos.le] using hL_gt_end
    obtain ⟨_, hΦ₁, hΦ₂⟩ := equivariant_endMap_killingVec S S.endChart_smooth S.endChart_station S.endChart_axial hxR_end
    have hΦ₁0 : S.Φ₁ (S.endChart xR) = 0 := by
      rw [hΦ₁]
      have h0 : (![0, -xR 2, xR 1, 0, 0] : Coord5) = 0 := by ext i; fin_cases i <;> simp [xR]
      rw [h0, map_zero]
    have hΦ₂ne : S.Φ₂ (S.endChart xR) ≠ 0 := by
      rw [hΦ₂]; intro h0
      have hinv := congrArg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChartInv (S.endChart xR)) h0
      rw [map_zero] at hinv
      have hdom_open : IsOpen (endDomain S.R_end) := by
        have hsr_c : Continuous spatialRadius := Real.continuous_sqrt.comp
          ((((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
            ((continuous_apply 3).pow 2) |>.add ((continuous_apply 4).pow 2))
        exact isOpen_lt continuous_const hsr_c
      have hev : S.endChartInv ∘ S.endChart =ᶠ[𝓝 xR] id :=
        Filter.eventually_of_mem (hdom_open.mem_nhds hxR_end) fun y hy => S.endChart_left_inv y hy
      have hc := DFunLike.congr_fun (mfderiv_comp xR
        ((S.endChartInv_smooth.contMDiffAt (S.endChart_open.mem_nhds ⟨xR, hxR_end, rfl⟩)).mdifferentiableAt (by simp))
        ((S.endChart_smooth.contMDiffAt (hdom_open.mem_nhds hxR_end)).mdifferentiableAt (by simp)))
        (![0, 0, 0, -xR 4, xR 3] : Coord5)
      rw [mfderiv_eq_fderiv, hev.fderiv_eq, fderiv_id] at hc
      change (![0, 0, 0, -xR 4, xR 3] : Coord5) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChartInv (S.endChart xR)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart xR ![0, 0, 0, -xR 4, xR 3]) at hc
      rw [hinv] at hc
      have h4 : L = 0 := congrFun hc 4
      linarith
    refine ⟨S.endChart xR, hR_pt.1, ?_, fun hc => hΦ₂ne hc.2.2, ?_, hΦ₁0, hΦ₂ne⟩
    · intro hreg
      have := hreg.2 ![1, 0] (by simp [hΦ₁0])
      have := congrFun this 0; simp at this
    · have hb : -(C₂ * L ^ (2 - γ)) ≤ (orbitMapRaw raw (S.endChart xR)).2 - (L ^ 2 - 0 ^ 2) :=
        (abs_le.mp hR_pt.2).1
      linarith [hb, hL_err, hL_sq, le_max_left M 0, le_max_right M 0]

/-- At any non-corner axis point (`¬(Φ₁ = 0 ∧ Φ₂ = 0)`), any two primitive integer stabilizers
agree up to sign: `v₁ = v₂ ∨ v₁ = (-v₂.1, -v₂.2)`. -/
theorem openAxis_stabilizer_unique {S : SmoothVacuumBlackHoleExterior} {p : S.M}
    (hnotc : ¬(S.Φ₁ p = 0 ∧ S.Φ₂ p = 0))
    {v₁ v₂ : ℤ × ℤ} (h₁ : PrimitiveLatticeVec v₁) (h₂ : PrimitiveLatticeVec v₂)
    (hs₁ : (v₁.1 : ℝ) • S.Φ₁ p + (v₁.2 : ℝ) • S.Φ₂ p = 0)
    (hs₂ : (v₂.1 : ℝ) • S.Φ₁ p + (v₂.2 : ℝ) • S.Φ₂ p = 0) :
    v₁ = v₂ ∨ v₁ = (-v₂.1, -v₂.2) := by
  have hdet_real : ((v₁.1 * v₂.2 - v₁.2 * v₂.1 : ℤ) : ℝ) = 0 := by
    have hkill1 : ((v₁.1 * v₂.2 - v₁.2 * v₂.1 : ℤ) : ℝ) • S.Φ₁ p = 0 := by
      have h := congrArg ((v₂.2 : ℝ) • ·) hs₁
      have h' := congrArg ((v₁.2 : ℝ) • ·) hs₂
      simp only [smul_add, smul_smul, smul_zero] at h h'
      have hsub := congrArg₂ (· - ·) h h'
      simp only [sub_zero] at hsub
      have halg : ((v₁.1 * v₂.2 - v₁.2 * v₂.1 : ℤ) : ℝ) • S.Φ₁ p =
          ((v₂.2 : ℝ) * (v₁.1 : ℝ)) • S.Φ₁ p + ((v₂.2 : ℝ) * (v₁.2 : ℝ)) • S.Φ₂ p -
          (((v₁.2 : ℝ) * (v₂.1 : ℝ)) • S.Φ₁ p + ((v₁.2 : ℝ) * (v₂.2 : ℝ)) • S.Φ₂ p) := by
        push_cast; module
      rw [halg, hsub]
    have hkill2 : ((v₁.1 * v₂.2 - v₁.2 * v₂.1 : ℤ) : ℝ) • S.Φ₂ p = 0 := by
      have h := congrArg ((v₁.1 : ℝ) • ·) hs₂
      have h' := congrArg ((v₂.1 : ℝ) • ·) hs₁
      simp only [smul_add, smul_smul, smul_zero] at h h'
      have hsub := congrArg₂ (· - ·) h h'
      simp only [sub_zero] at hsub
      have halg : ((v₁.1 * v₂.2 - v₁.2 * v₂.1 : ℤ) : ℝ) • S.Φ₂ p =
          ((v₁.1 : ℝ) * (v₂.1 : ℝ)) • S.Φ₁ p + ((v₁.1 : ℝ) * (v₂.2 : ℝ)) • S.Φ₂ p -
          (((v₂.1 : ℝ) * (v₁.1 : ℝ)) • S.Φ₁ p + ((v₂.1 : ℝ) * (v₁.2 : ℝ)) • S.Φ₂ p) := by
        push_cast; module
      rw [halg, hsub]
    by_cases h1 : S.Φ₁ p = 0
    · have h2 : S.Φ₂ p ≠ 0 := fun h2 => hnotc ⟨h1, h2⟩
      exact (smul_eq_zero.mp hkill2).resolve_right h2
    · exact (smul_eq_zero.mp hkill1).resolve_right h1
  have hdet_int : v₁.1 * v₂.2 = v₁.2 * v₂.1 := sub_eq_zero.mp (Int.cast_eq_zero.mp hdet_real)
  have hcop1 : IsCoprime v₁.1 v₁.2 := Int.isCoprime_iff_gcd_eq_one.mpr h₁
  have hcop2 : IsCoprime v₂.1 v₂.2 := Int.isCoprime_iff_gcd_eq_one.mpr h₂
  have hdvd1 : v₁.1 ∣ v₂.1 := hcop1.dvd_of_dvd_mul_right ⟨v₂.2, by linarith⟩
  have hdvd2 : v₂.1 ∣ v₁.1 := hcop2.dvd_of_dvd_mul_right ⟨v₁.2, by linarith⟩
  have h1_pm : v₁.1 = v₂.1 ∨ v₁.1 = -v₂.1 := Int.associated_iff.mp (associated_of_dvd_dvd hdvd1 hdvd2)
  have hdvd3 : v₁.2 ∣ v₂.2 := hcop1.symm.dvd_of_dvd_mul_right ⟨v₂.1, by linarith⟩
  have hdvd4 : v₂.2 ∣ v₁.2 := hcop2.symm.dvd_of_dvd_mul_right ⟨v₁.1, by linarith⟩
  have h2_pm : v₁.2 = v₂.2 ∨ v₁.2 = -v₂.2 := Int.associated_iff.mp (associated_of_dvd_dvd hdvd3 hdvd4)
  rcases h1_pm with h1eq | h1neg
  · rcases h2_pm with h2eq | h2neg
    · exact Or.inl (Prod.ext h1eq h2eq)
    · by_cases ha : v₂.1 = 0
      · exact Or.inr (Prod.ext (by rw [h1eq, ha, neg_zero]) h2neg)
      · by_cases hb : v₂.2 = 0
        · exact Or.inl (Prod.ext h1eq (by rw [h2neg, hb, neg_zero]))
        · rw [h1eq, h2neg] at hdet_int
          have : 2 * (v₂.1 * v₂.2) = 0 := by linarith
          exact absurd (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))) (by simp [ha, hb])
  · rcases h2_pm with h2eq | h2neg
    · by_cases ha : v₂.1 = 0
      · exact Or.inl (Prod.ext (by rw [h1neg, ha, neg_zero]) h2eq)
      · by_cases hb : v₂.2 = 0
        · exact Or.inr (Prod.ext h1neg (by rw [h2eq, hb, neg_zero]))
        · rw [h1neg, h2eq] at hdet_int
          have : 2 * (v₂.1 * v₂.2) = 0 := by linarith
          exact absurd (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))) (by simp [ha, hb])
    · exact Or.inr (Prod.ext h1neg h2neg)

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap
