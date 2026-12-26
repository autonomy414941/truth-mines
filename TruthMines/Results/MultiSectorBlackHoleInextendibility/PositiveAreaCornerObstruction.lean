module

public import TruthMines.Results.MultiSectorBlackHoleInextendibility.Statement
public import TruthMines.Results.MultiSectorBlackHoleInextendibility.SubBallisticContracting
public import TruthMines.Results.MultiSectorBlackHoleInextendibility.PositiveAreaCorner
import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.SphericalCollarChart
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Symmetry-Free `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`) Obstruction at Positive-Area Double-Null Corners

Completes Part 2 of `Claim.multisector_black_hole_w1s_inextendibility`
(`volume_positiveAreaCornerExitSet4_eq_zero`), building on the maximal-atlas corner charts and
coordinate Gram matrix proved in `PositiveAreaCorner.lean`:
1. Smoothness, determinant formula, and partial-derivative bridges for `G_corner`, `Ω_corner`,
   `γ_corner`, and `bv_corner` on `(cornerCollarChart4 P i).target`.
2. Exact `[L, L] = 0` Koszul frame cancellation for `W_L = (0, 1, b_v^0, b_v^1)` eliminating all
   `∂_v b_v` derivatives, paired with `W_u = (1, 0, 0, 0)` and AM–GM screen-slip control.
3. 1D vertical-ray Grönwall bound via `h_corner ∈ L¹(v₁, 0)` change of variables (`dv = v'(t) dt`)
   and `O(ε²)` versus `Ω(ε)` open-tube intrinsic four-volume comparison.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.Results.MultiSectorBlackHoleInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

section CornerSmoothAndAlgebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
  {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
  [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
  [MeasurableSpace S2] [BorelSpace S2]

lemma γ_corner_symm (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts)
    (z : Vec4) (A B : Fin 2) :
    γ_corner P i z A B = γ_corner P i z B A :=
  P.hγ_symm (z 0) (z 1) ((P.e_chart i).symm (angProj4 z)) _ _

lemma G_corner_eq_metricInChart4
    (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts)
    {z : Vec4} (hz : z ∈ (cornerCollarChart4 P i).target) (α β : Fin 4) :
    G_corner P i z α β =
      metricInChart4 g.toPseudoRiemannianMetric (cornerCollarChart4 P i) z α β := by
  rw [chartGram_cornerCollarChart4 P i hz,
    chartGram_eq_field_gram4 g (cornerCollarChart4_mem_maximalAtlas P i) hz]
  rfl

lemma contDiffAt_G_corner
    (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts)
    (α β : Fin 4) {z : Vec4} (hz : z ∈ (cornerCollarChart4 P i).target) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w => G_corner P i w α β) z := by
  let c := cornerCollarChart4 P i
  have hc := cornerCollarChart4_mem_maximalAtlas P i
  have hev : (fun w => G_corner P i w α β) =ᶠ[𝓝 z]
      fun w => metricInChart4 g.toPseudoRiemannianMetric c w α β := by
    filter_upwards [c.open_target.mem_nhds hz] with w hw
    exact G_corner_eq_metricInChart4 P i hw α β
  exact (metricInChart4_contDiffAt g.toPseudoRiemannianMetric c hc α β hz).congr_of_eventuallyEq hev

lemma contDiffOn_G_corner_c1
    (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts) (α β : Fin 4) :
    ContDiffOn ℝ 1 (fun w => G_corner P i w α β) (cornerCollarChart4 P i).target :=
  fun _ hz => ((contDiffAt_G_corner P i α β hz).of_le
    (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt

lemma contDiffAt_Ω_corner
    (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts)
    {z : Vec4} (hz : z ∈ (cornerCollarChart4 P i).target) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Ω_corner P i) z := by
  have hev : Ω_corner P i =ᶠ[𝓝 z] fun w => -(1 / 2 : ℝ) * G_corner P i w 0 1 := by
    filter_upwards [(cornerCollarChart4 P i).open_target.mem_nhds hz] with w _
    dsimp [G_corner]; rw [sphericalDoubleNullMat4_zero_one]; ring
  exact (contDiffAt_const.mul (contDiffAt_G_corner P i 0 1 hz)).congr_of_eventuallyEq hev

lemma contDiffAt_γ_corner
    (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts)
    (A B : Fin 2) {z : Vec4} (hz : z ∈ (cornerCollarChart4 P i).target) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w => γ_corner P i w A B) z := by
  have hev : (fun w => γ_corner P i w A B) =ᶠ[𝓝 z]
      fun w => G_corner P i w (angIdx4 A) (angIdx4 B) := by
    filter_upwards [(cornerCollarChart4 P i).open_target.mem_nhds hz] with w _
    dsimp [G_corner]; rw [sphericalDoubleNullMat4_ang]
  exact (contDiffAt_G_corner P i (angIdx4 A) (angIdx4 B) hz).congr_of_eventuallyEq hev

lemma γ_corner_det_pos
    (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts)
    {z : Vec4} (hz : z ∈ (cornerCollarChart4 P i).target) :
    0 < γ_corner P i z 0 0 * γ_corner P i z 1 1 - (γ_corner P i z 0 1) ^ 2 := by
  rcases hz with ⟨hz0, hz1, hzy⟩
  let y := angProj4 z
  let ϑ := (P.e_chart i).symm y
  let dsymm := mfderiv I₂ I₂ (P.e_chart i).symm y
  let L_e : Vec2 →L[ℝ] Vec2 := mfderiv I₂ I₂ (P.e_chart i) ϑ
  have ha : ∀ v : TangentSpace I₂ y, L_e (dsymm v) = v :=
    fun v => congrArg (fun L => L v) ((corner_e_chart_mdifferentiable P i).comp_symm_deriv hzy)
  let w0 := dsymm (EuclideanSpace.single 0 (1 : ℝ))
  let w1 := dsymm (EuclideanSpace.single 1 (1 : ℝ))
  have hw0_ne : w0 ≠ 0 := by
    intro h0
    have hpush : L_e w0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
      ha (EuclideanSpace.single 0 (1 : ℝ))
    have hz_zero : L_e w0 = 0 := by
      have hw0' : (w0 : Vec2) = 0 := h0
      rw [hw0', map_zero]
    rw [hz_zero] at hpush
    have h1 : (0 : ℝ) = 1 := by simpa using congrArg (fun v : Vec2 => v 0) hpush
    norm_num at h1
  have h00_pos : 0 < γ_corner P i z 0 0 := P.hγ_pos (z 0) hz0 (z 1) hz1 ϑ w0 hw0_ne
  let w := (γ_corner P i z 0 1) • w0 - (γ_corner P i z 0 0) • w1
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hpush : L_e w =
        (γ_corner P i z 0 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
        (γ_corner P i z 0 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      change L_e ((γ_corner P i z 0 1) • w0 - (γ_corner P i z 0 0) • w1) = _
      rw [map_sub, map_smul, map_smul,
        ha (EuclideanSpace.single 0 (1 : ℝ)), ha (EuclideanSpace.single 1 (1 : ℝ))]
    have hw0' : L_e w = 0 := by
      have : (w : Vec2) = 0 := hw0
      rw [this, map_zero]
    rw [hw0'] at hpush
    have hcoord1 := congrArg (fun v : Vec2 => v 1) hpush
    simp at hcoord1
    linarith
  have hw_pos : 0 < P.γ_screen (z 0) (z 1) ϑ w w := P.hγ_pos (z 0) hz0 (z 1) hz1 ϑ w hw_ne
  have h00_eq : P.γ_screen (z 0) (z 1) ϑ w0 w0 = γ_corner P i z 0 0 := rfl
  have h01_eq : P.γ_screen (z 0) (z 1) ϑ w0 w1 = γ_corner P i z 0 1 := rfl
  have h11_eq : P.γ_screen (z 0) (z 1) ϑ w1 w1 = γ_corner P i z 1 1 := rfl
  have hsym10 : P.γ_screen (z 0) (z 1) ϑ w1 w0 = γ_corner P i z 0 1 := by
    rw [P.hγ_symm]; rfl
  have hexpand : P.γ_screen (z 0) (z 1) ϑ w w =
      γ_corner P i z 0 0 * (γ_corner P i z 0 0 * γ_corner P i z 1 1 - (γ_corner P i z 0 1) ^ 2) := by
    dsimp [w]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      h00_eq, h01_eq, h11_eq, hsym10]
    ring
  rw [hexpand] at hw_pos
  exact pos_of_mul_pos_right hw_pos h00_pos.le

lemma contDiffAt_bv_corner_coord
    (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts)
    (A : Fin 2) {z : Vec4} (hz : z ∈ (cornerCollarChart4 P i).target) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w => bv_corner P i w A) z := by
  let c := cornerCollarChart4 P i
  let g12 : Vec4 → ℝ := fun w => G_corner P i w 1 2
  let g13 : Vec4 → ℝ := fun w => G_corner P i w 1 3
  let detγ : Vec4 → ℝ := fun w =>
    γ_corner P i w 0 0 * γ_corner P i w 1 1 - (γ_corner P i w 0 1) ^ 2
  have hdet_pos : 0 < detγ z := γ_corner_det_pos P i hz
  have hg12_cd : ContDiffAt ℝ (⊤ : ℕ∞) g12 z := contDiffAt_G_corner P i 1 2 hz
  have hg13_cd : ContDiffAt ℝ (⊤ : ℕ∞) g13 z := contDiffAt_G_corner P i 1 3 hz
  have hdet_cd : ContDiffAt ℝ (⊤ : ℕ∞) detγ z :=
    ((contDiffAt_γ_corner P i 0 0 hz).mul (contDiffAt_γ_corner P i 1 1 hz)).sub
      ((contDiffAt_γ_corner P i 0 1 hz).pow 2)
  fin_cases A
  · have hev : (fun w => bv_corner P i w 0) =ᶠ[𝓝 z]
        fun w => (-(γ_corner P i w 1 1 * g12 w - γ_corner P i w 0 1 * g13 w)) / detγ w := by
      filter_upwards [c.open_target.mem_nhds hz] with w hw
      have hw_det : detγ w ≠ 0 := (γ_corner_det_pos P i hw).ne'
      have hm12 : g12 w =
          -(γ_corner P i w 0 0 * bv_corner P i w 0 + γ_corner P i w 1 0 * bv_corner P i w 1) := by
        have h2 := sphericalDoubleNullMat4_one_ang (Ω_corner P i w) (γ_corner P i w) (bv_corner P i w) 0
        dsimp [angIdx4] at h2
        dsimp [g12, G_corner]; rw [h2]; simp [Fin.sum_univ_two]
      have hm13 : g13 w =
          -(γ_corner P i w 0 1 * bv_corner P i w 0 + γ_corner P i w 1 1 * bv_corner P i w 1) := by
        have h3 := sphericalDoubleNullMat4_one_ang (Ω_corner P i w) (γ_corner P i w) (bv_corner P i w) 1
        dsimp [angIdx4] at h3
        dsimp [g13, G_corner]; rw [h3]; simp [Fin.sum_univ_two]
      rw [hm12, hm13, γ_corner_symm P i w 1 0, eq_div_iff hw_det]
      dsimp [detγ]; ring
    exact (((((contDiffAt_γ_corner P i 1 1 hz).mul hg12_cd).sub
      ((contDiffAt_γ_corner P i 0 1 hz).mul hg13_cd)).neg).div
        hdet_cd hdet_pos.ne').congr_of_eventuallyEq hev
  · have hev : (fun w => bv_corner P i w 1) =ᶠ[𝓝 z]
        fun w => (-(γ_corner P i w 0 0 * g13 w - γ_corner P i w 0 1 * g12 w)) / detγ w := by
      filter_upwards [c.open_target.mem_nhds hz] with w hw
      have hw_det : detγ w ≠ 0 := (γ_corner_det_pos P i hw).ne'
      have hm12 : g12 w =
          -(γ_corner P i w 0 0 * bv_corner P i w 0 + γ_corner P i w 1 0 * bv_corner P i w 1) := by
        have h2 := sphericalDoubleNullMat4_one_ang (Ω_corner P i w) (γ_corner P i w) (bv_corner P i w) 0
        dsimp [angIdx4] at h2
        dsimp [g12, G_corner]; rw [h2]; simp [Fin.sum_univ_two]
      have hm13 : g13 w =
          -(γ_corner P i w 0 1 * bv_corner P i w 0 + γ_corner P i w 1 1 * bv_corner P i w 1) := by
        have h3 := sphericalDoubleNullMat4_one_ang (Ω_corner P i w) (γ_corner P i w) (bv_corner P i w) 1
        dsimp [angIdx4] at h3
        dsimp [g13, G_corner]; rw [h3]; simp [Fin.sum_univ_two]
      rw [hm12, hm13, γ_corner_symm P i w 1 0, eq_div_iff hw_det]
      dsimp [detγ]; ring
    exact (((((contDiffAt_γ_corner P i 0 0 hz).mul hg13_cd).sub
      ((contDiffAt_γ_corner P i 0 1 hz).mul hg12_cd)).neg).div
        hdet_cd hdet_pos.ne').congr_of_eventuallyEq hev

/-- Determinant of `sphericalDoubleNullMat4 Ω γ b` when `γ 1 0 = γ 0 1`. -/
lemma sphericalDoubleNullMat4_det_eq
    (Ω : ℝ) (γ : Fin 2 → Fin 2 → ℝ) (b : Vec2) (hsym : γ 1 0 = γ 0 1) :
    (sphericalDoubleNullMat4 Ω γ b).det =
      -4 * Ω ^ 2 * (γ 0 0 * γ 1 1 - (γ 0 1) ^ 2) := by
  let M := sphericalDoubleNullMat4 Ω γ b
  change M.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hM00 : M 0 0 = 0 := sphericalDoubleNullMat4_zero_zero Ω γ b
  have hM01 : M 0 1 = -2 * Ω := sphericalDoubleNullMat4_zero_one Ω γ b
  have hM02 : M 0 2 = 0 := sphericalDoubleNullMat4_zero_two Ω γ b
  have hM03 : M 0 3 = 0 := sphericalDoubleNullMat4_zero_three Ω γ b
  rw [show ((0 : Fin 4) : ℕ) = 0 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl,
    hM00, hM01, hM02, hM03]
  simp only [zero_mul, mul_zero, zero_add, add_zero, Matrix.det_fin_three, Matrix.submatrix_apply]
  have hr0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
  have hr1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
  have hr2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have hc0 : (1 : Fin 4).succAbove (0 : Fin 3) = (0 : Fin 4) := rfl
  have hc1 : (1 : Fin 4).succAbove (1 : Fin 3) = (2 : Fin 4) := rfl
  have hc2 : (1 : Fin 4).succAbove (2 : Fin 3) = (3 : Fin 4) := rfl
  rw [hr0, hr1, hr2, hc0, hc1, hc2]
  have hM10 : M 1 0 = -2 * Ω := sphericalDoubleNullMat4_one_zero Ω γ b
  have hM20 : M 2 0 = 0 := sphericalDoubleNullMat4_two_zero Ω γ b
  have hM30 : M 3 0 = 0 := sphericalDoubleNullMat4_three_zero Ω γ b
  have hM22 : M 2 2 = γ 0 0 := sphericalDoubleNullMat4_ang Ω γ b 0 0
  have hM23 : M 2 3 = γ 0 1 := sphericalDoubleNullMat4_ang Ω γ b 0 1
  have hM32 : M 3 2 = γ 1 0 := sphericalDoubleNullMat4_ang Ω γ b 1 0
  have hM33 : M 3 3 = γ 1 1 := sphericalDoubleNullMat4_ang Ω γ b 1 1
  rw [hM10, hM20, hM30, hM22, hM23, hM32, hM33, hsym]
  ring

end CornerSmoothAndAlgebra

section CornerKoszulAlgebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
  {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
  [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
  [MeasurableSpace S2] [BorelSpace S2]

def W_u_corner : Vec4 → Fin 4 → ℝ :=
  fun _ => ![1, 0, 0, 0]

def W_L_corner (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts) :
    Vec4 → Fin 4 → ℝ :=
  fun z => ![0, 1, bv_corner P i z 0, bv_corner P i z 1]

lemma contDiffOn_W_u_corner_c1
    (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts) (γ : Fin 4) :
    ContDiffOn ℝ 1 (fun z => W_u_corner z γ) (cornerCollarChart4 P i).target := by
  fin_cases γ <;> exact contDiffOn_const

lemma contDiffOn_W_L_corner_c1
    (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts) (γ : Fin 4) :
    ContDiffOn ℝ 1 (fun z => W_L_corner P i z γ) (cornerCollarChart4 P i).target := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  fin_cases γ
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact fun _ hz => ((contDiffAt_bv_corner_coord P i 0 hz).of_le hle1).contDiffWithinAt
  · exact fun _ hz => ((contDiffAt_bv_corner_coord P i 1 hz).of_le hle1).contDiffWithinAt

lemma corner_quad_eq
    (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts)
    (v : Fin 4 → ℝ) (z : Vec4) :
    (∑ α : Fin 4, ∑ β : Fin 4, v α * v β * G_corner P i z α β) =
      -4 * Ω_corner P i z * v 0 * v 1 +
        ∑ A : Fin 2, ∑ B : Fin 2,
          γ_corner P i z A B *
            (v (angIdx4 A) - bv_corner P i z A * v 1) *
            (v (angIdx4 B) - bv_corner P i z B * v 1) := by
  have hsym : γ_corner P i z 1 0 = γ_corner P i z 0 1 := γ_corner_symm P i z 1 0
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, G_corner,
    sphericalDoubleNullMat4_zero_zero, sphericalDoubleNullMat4_zero_one,
    sphericalDoubleNullMat4_one_zero, sphericalDoubleNullMat4_zero_two,
    sphericalDoubleNullMat4_zero_three, sphericalDoubleNullMat4_two_zero,
    sphericalDoubleNullMat4_three_zero, sphericalDoubleNullMat4_one_one]
  simp only [show (2 : Fin 4) = angIdx4 0 from rfl,
    show (3 : Fin 4) = angIdx4 1 from rfl,
    sphericalDoubleNullMat4_ang, sphericalDoubleNullMat4_one_ang,
    sphericalDoubleNullMat4_ang_one, Fin.sum_univ_two, hsym]
  ring

lemma corner_quad_pderiv4
    (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts)
    (v : Fin 4 → ℝ) (γ : Fin 4) {z : Vec4}
    (hz : z ∈ (cornerCollarChart4 P i).target) :
    (∑ α : Fin 4, ∑ β : Fin 4,
      v α * v β * pderiv4 γ (fun z' => G_corner P i z' α β) z) =
      -4 * pderiv4 γ (Ω_corner P i) z * v 0 * v 1 +
        (∑ A : Fin 2, ∑ B : Fin 2,
          pderiv4 γ (fun z' => γ_corner P i z' A B) z *
            (v (angIdx4 A) - bv_corner P i z A * v 1) *
            (v (angIdx4 B) - bv_corner P i z B * v 1)) -
        2 * v 1 *
          (∑ A : Fin 2, ∑ B : Fin 2,
            γ_corner P i z A B *
              pderiv4 γ (fun z' => bv_corner P i z' A) z *
              (v (angIdx4 B) - bv_corner P i z B * v 1)) := by
  let Q : Vec4 → ℝ := fun z' => ∑ α : Fin 4, ∑ β : Fin 4, v α * v β * G_corner P i z' α β
  have hG_d : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z' => G_corner P i z' α β) z :=
    fun α β => (contDiffAt_G_corner P i α β hz).differentiableAt (by simp)
  have hΩ_d : DifferentiableAt ℝ (Ω_corner P i) z :=
    (contDiffAt_Ω_corner P i hz).differentiableAt (by simp)
  have hγ_d : ∀ A B : Fin 2, DifferentiableAt ℝ (fun z' => γ_corner P i z' A B) z :=
    fun A B => (contDiffAt_γ_corner P i A B hz).differentiableAt (by simp)
  have hb_d : ∀ A : Fin 2, DifferentiableAt ℝ (fun z' => bv_corner P i z' A) z :=
    fun A => (contDiffAt_bv_corner_coord P i A hz).differentiableAt (by simp)
  have hlhs : (∑ α : Fin 4, ∑ β : Fin 4,
      v α * v β * pderiv4 γ (fun z' => G_corner P i z' α β) z) = pderiv4 γ Q z := by
    have hfd : HasFDerivAt Q
        (∑ α : Fin 4, ∑ β : Fin 4, (v α * v β) • fderiv ℝ (fun z' => G_corner P i z' α β) z) z :=
      HasFDerivAt.fun_sum fun α _ => HasFDerivAt.fun_sum fun β _ =>
        (hG_d α β).hasFDerivAt.const_mul (v α * v β)
    unfold pderiv4
    rw [hfd.fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [hlhs]
  let s : Fin 2 → Vec4 → ℝ := fun A z' => v (angIdx4 A) - bv_corner P i z' A * v 1
  have hQ_eq : Q = fun z' =>
      -4 * Ω_corner P i z' * v 0 * v 1 +
        ((γ_corner P i z' 0 0 * s 0 z' * s 0 z' + γ_corner P i z' 0 1 * s 0 z' * s 1 z') +
         (γ_corner P i z' 1 0 * s 1 z' * s 0 z' + γ_corner P i z' 1 1 * s 1 z' * s 1 z')) := by
    ext z'
    dsimp [Q, s]
    rw [corner_quad_eq P i v z']
    simp [Fin.sum_univ_two]
  rw [hQ_eq]
  have hs_fd : ∀ A : Fin 2,
      HasFDerivAt (s A) (-(v 1 • fderiv ℝ (fun z' => bv_corner P i z' A) z)) z := by
    intro A
    have h1 := ((hb_d A).hasFDerivAt.mul_const (v 1))
    have h2 := (hasFDerivAt_const (v (angIdx4 A)) z).sub h1
    convert h2 using 1
    ext u
    simp
  have hterm0 : HasFDerivAt (fun z' => -4 * Ω_corner P i z' * v 0 * v 1)
      ((-4 * v 0 * v 1) • fderiv ℝ (Ω_corner P i) z) z := by
    have h1 := ((hΩ_d.hasFDerivAt.const_mul (-4)).mul_const (v 0)).mul_const (v 1)
    convert h1 using 1
    ext u; simp; ring
  have hterm_AB : ∀ A B : Fin 2,
      HasFDerivAt (fun z' => γ_corner P i z' A B * s A z' * s B z')
        ((s A z * s B z) • fderiv ℝ (fun z' => γ_corner P i z' A B) z +
          (γ_corner P i z A B * s B z) • (-(v 1 • fderiv ℝ (fun z' => bv_corner P i z' A) z)) +
          (γ_corner P i z A B * s A z) • (-(v 1 • fderiv ℝ (fun z' => bv_corner P i z' B) z))) z := by
    intro A B
    have h1 := (hγ_d A B).hasFDerivAt.mul (hs_fd A)
    have h2 : HasFDerivAt (fun z' => γ_corner P i z' A B * s A z' * s B z') _ z :=
      h1.mul (hs_fd B)
    convert h2 using 1
    ext u
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, Pi.mul_apply]
    ring
  have hQ_fd := hterm0.fun_add
    (((hterm_AB 0 0).fun_add (hterm_AB 0 1)).fun_add ((hterm_AB 1 0).fun_add (hterm_AB 1 1)))
  unfold pderiv4
  rw [hQ_fd.fderiv]
  have hsym : γ_corner P i z 1 0 = γ_corner P i z 0 1 := γ_corner_symm P i z 1 0
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul,
    Fin.sum_univ_two, s, hsym]
  ring

/-- Algebraic properties of `W_u_corner = (1, 0, 0, 0)` and `W_L_corner = (0, 1, b_0, b_1)`:
both are null (`G(W, W) = 0`), give momenta `-2 Ω v'` and `-2 Ω u'`, and their Koszul source
terms contain zero `∂_v b_v` derivatives. -/
lemma corner_koszul_identities
    (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts)
    (v : Fin 4 → ℝ) {z : Vec4} (hz : z ∈ (cornerCollarChart4 P i).target) :
    let G := G_corner P i z
    let Ω := Ω_corner P i z
    let γ := γ_corner P i z
    let b := bv_corner P i z
    let s : Fin 2 → ℝ := fun A => v (angIdx4 A) - b A * v 1
    let dL : (Vec4 → ℝ) → ℝ := fun f =>
      pderiv4 1 f z + b 0 * pderiv4 2 f z + b 1 * pderiv4 3 f z
    (∑ α : Fin 4, ∑ γ' : Fin 4, G α γ' * W_u_corner z α * W_u_corner z γ' = 0) ∧
    (∑ α : Fin 4, ∑ γ' : Fin 4, G α γ' * W_L_corner P i z α * W_L_corner P i z γ' = 0) ∧
    (∑ α : Fin 4, ∑ γ' : Fin 4, v α * G α γ' * W_u_corner z γ' = -2 * Ω * v 1) ∧
    (∑ α : Fin 4, ∑ γ' : Fin 4, v α * G α γ' * W_L_corner P i z γ' = -2 * Ω * v 0) ∧
    (2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ' : Fin 4,
          v α * G α γ' * v β * pderiv4 β (fun z' => W_u_corner z' γ') z) +
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ' : Fin 4,
        v α * v β * W_u_corner z γ' * pderiv4 γ' (fun z' => G_corner P i z' α β) z) =
      -4 * pderiv4 0 (Ω_corner P i) z * v 0 * v 1 +
        (∑ A : Fin 2, ∑ B : Fin 2,
          pderiv4 0 (fun z' => γ_corner P i z' A B) z * s A * s B) -
        2 * v 1 *
          (∑ A : Fin 2, ∑ B : Fin 2,
            γ A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B)) ∧
    (2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ' : Fin 4,
          v α * G α γ' * v β * pderiv4 β (fun z' => W_L_corner P i z' γ') z) +
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ' : Fin 4,
        v α * v β * W_L_corner P i z γ' * pderiv4 γ' (fun z' => G_corner P i z' α β) z) =
      -4 * dL (Ω_corner P i) * v 0 * v 1 +
        (∑ A : Fin 2, ∑ B : Fin 2,
          dL (fun z' => γ_corner P i z' A B) * s A * s B) +
        2 * v 0 *
          (∑ A : Fin 2, ∑ B : Fin 2,
            γ A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B) +
        2 *
          (∑ A : Fin 2, ∑ B : Fin 2, ∑ C : Fin 2,
            γ A B * s B * s C * pderiv4 (angIdx4 C) (fun z' => bv_corner P i z' A) z)) := by
  intro G Ω γ b s dL
  have hsym : γ 1 0 = γ 0 1 := γ_corner_symm P i z 1 0
  have hWu_pderiv : ∀ β γ' : Fin 4, pderiv4 β (fun z' => W_u_corner z' γ') z = 0 := by
    intro β γ'; unfold pderiv4 W_u_corner; fin_cases γ' <;> simp
  have hWL_pderiv0 : ∀ β : Fin 4, pderiv4 β (fun z' => W_L_corner P i z' 0) z = 0 := by
    intro β; unfold pderiv4 W_L_corner; simp
  have hWL_pderiv1 : ∀ β : Fin 4, pderiv4 β (fun z' => W_L_corner P i z' 1) z = 0 := by
    intro β; unfold pderiv4 W_L_corner; simp
  have hWL_pderiv2 : ∀ β : Fin 4,
      pderiv4 β (fun z' => W_L_corner P i z' 2) z =
        pderiv4 β (fun z' => bv_corner P i z' 0) z := fun _ => rfl
  have hWL_pderiv3 : ∀ β : Fin 4,
      pderiv4 β (fun z' => W_L_corner P i z' 3) z =
        pderiv4 β (fun z' => bv_corner P i z' 1) z := fun _ => rfl
  have hWL0 : W_L_corner P i z 0 = 0 := rfl
  have hWL1 : W_L_corner P i z 1 = 1 := rfl
  have hWL2 : W_L_corner P i z 2 = b 0 := rfl
  have hWL3 : W_L_corner P i z 3 = b 1 := rfl
  have hq0 := corner_quad_pderiv4 P i v 0 hz
  have hq1 := corner_quad_pderiv4 P i v 1 hz
  have hq2 := corner_quad_pderiv4 P i v 2 hz
  have hq3 := corner_quad_pderiv4 P i v 3 hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four, W_u_corner, G, G_corner, sphericalDoubleNullMat4_zero_zero]
  · simp only [Fin.sum_univ_four, hWL0, hWL1, hWL2, hWL3, G, G_corner,
      sphericalDoubleNullMat4_zero_zero, sphericalDoubleNullMat4_zero_one,
      sphericalDoubleNullMat4_one_zero, sphericalDoubleNullMat4_zero_two,
      sphericalDoubleNullMat4_zero_three, sphericalDoubleNullMat4_two_zero,
      sphericalDoubleNullMat4_three_zero, sphericalDoubleNullMat4_one_one]
    simp only [show (2 : Fin 4) = angIdx4 0 from rfl,
      show (3 : Fin 4) = angIdx4 1 from rfl,
      sphericalDoubleNullMat4_ang, sphericalDoubleNullMat4_one_ang,
      sphericalDoubleNullMat4_ang_one, Fin.sum_univ_two]
    dsimp [γ, b] at hsym ⊢
    rw [hsym]; ring
  · simp [Fin.sum_univ_four, W_u_corner, G, G_corner, Ω,
      sphericalDoubleNullMat4_zero_zero, sphericalDoubleNullMat4_one_zero,
      sphericalDoubleNullMat4_two_zero, sphericalDoubleNullMat4_three_zero]
    ring
  · simp only [Fin.sum_univ_four, hWL0, hWL1, hWL2, hWL3, G, G_corner,
      sphericalDoubleNullMat4_zero_zero, sphericalDoubleNullMat4_zero_one,
      sphericalDoubleNullMat4_one_zero, sphericalDoubleNullMat4_zero_two,
      sphericalDoubleNullMat4_zero_three, sphericalDoubleNullMat4_two_zero,
      sphericalDoubleNullMat4_three_zero, sphericalDoubleNullMat4_one_one]
    simp only [show (2 : Fin 4) = angIdx4 0 from rfl,
      show (3 : Fin 4) = angIdx4 1 from rfl,
      sphericalDoubleNullMat4_ang, sphericalDoubleNullMat4_one_ang,
      sphericalDoubleNullMat4_ang_one, Fin.sum_univ_two]
    dsimp [Ω, γ, b] at hsym ⊢
    rw [hsym]; ring
  · have h1 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ' : Fin 4,
        v α * G α γ' * v β * pderiv4 β (fun z' => W_u_corner z' γ') z) = 0 := by
      simp [hWu_pderiv]
    have h2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ' : Fin 4,
        v α * v β * W_u_corner z γ' * pderiv4 γ' (fun z' => G_corner P i z' α β) z) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          v α * v β * pderiv4 0 (fun z' => G_corner P i z' α β) z := by
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      simp [Fin.sum_univ_four, W_u_corner]
    rw [h1, h2, hq0]
    dsimp [s, γ, b]
    ring
  · have h2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ' : Fin 4,
        v α * v β * W_L_corner P i z γ' * pderiv4 γ' (fun z' => G_corner P i z' α β) z) =
        (∑ α : Fin 4, ∑ β : Fin 4,
          v α * v β * pderiv4 1 (fun z' => G_corner P i z' α β) z) +
        b 0 * (∑ α : Fin 4, ∑ β : Fin 4,
          v α * v β * pderiv4 2 (fun z' => G_corner P i z' α β) z) +
        b 1 * (∑ α : Fin 4, ∑ β : Fin 4,
          v α * v β * pderiv4 3 (fun z' => G_corner P i z' α β) z) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [Fin.sum_univ_four, hWL0, hWL1, hWL2, hWL3]
      ring
    rw [h2, hq1, hq2, hq3]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two,
      hWL_pderiv0, hWL_pderiv1, hWL_pderiv2, hWL_pderiv3,
      G, G_corner,
      sphericalDoubleNullMat4_zero_two, sphericalDoubleNullMat4_zero_three]
    simp only [show (2 : Fin 4) = angIdx4 0 from rfl,
      show (3 : Fin 4) = angIdx4 1 from rfl,
      sphericalDoubleNullMat4_ang, sphericalDoubleNullMat4_one_ang,
      Fin.sum_univ_two]
    dsimp [dL, s, Ω, γ, b] at hsym ⊢
    rw [hsym]
    ring

end CornerKoszulAlgebra

/-! ### 3. Shared 1D MVT / FTC / 4-Box / Open-Tube Slice Helpers -/

section SharedTubeAndGronwallHelpers

lemma le_of_hasDerivAt_nonpos4 {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfd : ∀ s ∈ Set.Icc a b, HasDerivAt f (f' s) s)
    (hnonpos : ∀ s ∈ Set.Ioo a b, f' s ≤ 0) :
    f b ≤ f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn f (Set.Icc a b) :=
      fun s hs => (hfd s hs).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
      (fun s hs => hfd s ⟨hs.1.le, hs.2.le⟩)
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hle := hnonpos c hc
    rw [hslope, div_nonpos_iff] at hle
    rcases hle with ⟨_, hbad⟩ | ⟨hsub, _⟩ <;> linarith

lemma sub_le_mul_of_hasDerivAt_le4 {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hfd : ∀ s ∈ Set.Icc a b, HasDerivAt f (f' s) s)
    (hle : ∀ s ∈ Set.Ioo a b, f' s ≤ M) :
    f b - f a ≤ M * (b - a) := by
  have haux := le_of_hasDerivAt_nonpos4 (f := fun s => f s - M * s)
    (f' := fun s => f' s - M) hab
    (fun s hs => (hfd s hs).sub ((hasDerivAt_id s).const_mul M |>.congr_deriv (by ring)))
    (fun s hs => sub_nonpos.mpr (hle s hs))
  linarith

lemma pos_of_hasDerivAt_ne_zero_tendsto_gt4
    {f f' : ℝ → ℝ} {t₁ t_f L : ℝ} (hlt : t₁ < t_f)
    (hfd : ∀ s ∈ Set.Ico t₁ t_f, HasDerivAt f (f' s) s)
    (hf'_cont : ContinuousOn f' (Set.Ico t₁ t_f))
    (hne : ∀ s ∈ Set.Ico t₁ t_f, f' s ≠ 0)
    (hinit : f t₁ < L)
    (htend : Tendsto f (nhdsWithin t_f (Set.Iio t_f)) (nhds L)) :
    (∀ s ∈ Set.Ico t₁ t_f, 0 < f' s) ∧
    (∀ s ∈ Set.Ico t₁ t_f, f s < L) := by
  have h_neBot : Filter.NeBot (nhdsWithin t_f (Set.Ioo t₁ t_f)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]
    exact ⟨hlt.le, le_rfl⟩
  have htend_Ioo : Tendsto f (nhdsWithin t_f (Set.Ioo t₁ t_f)) (nhds L) :=
    htend.mono_left (nhdsWithin_mono t_f Set.Ioo_subset_Iio_self)
  have hpos : ∀ s ∈ Set.Ico t₁ t_f, 0 < f' s := by
    intro s₀ hs₀
    by_contra hnot_pos
    have hle₀ : f' s₀ ≤ 0 := not_lt.mp hnot_pos
    have hneg₀ : f' s₀ < 0 := lt_of_le_of_ne hle₀ (hne s₀ hs₀)
    have hall_neg : ∀ s ∈ Set.Ico t₁ t_f, f' s ≤ 0 := by
      intro s₁ hs₁
      by_contra hnot_le₁
      have hpos₁ : 0 < f' s₁ := not_le.mp hnot_le₁
      have huIcc_sub : Set.uIcc s₀ s₁ ⊆ Set.Ico t₁ t_f := by
        intro r hr
        rw [Set.mem_uIcc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨le_trans hs₀.1 h1, lt_of_le_of_lt h2 hs₁.2⟩
        · exact ⟨le_trans hs₁.1 h1, lt_of_le_of_lt h2 hs₀.2⟩
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (f' s₀) (f' s₁) :=
        Set.mem_uIcc.mpr (Or.inl ⟨hneg₀.le, hpos₁.le⟩)
      obtain ⟨c, hc_mem, hfc⟩ := intermediate_value_uIcc (hf'_cont.mono huIcc_sub) h0_mem
      exact hne c (huIcc_sub hc_mem) hfc
    have hle_init : ∀ᶠ s in nhdsWithin t_f (Set.Ioo t₁ t_f), f s ≤ f t₁ := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact le_of_hasDerivAt_nonpos4 hs.1.le
        (fun r hr => hfd r ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩)
        (fun r hr => hall_neg r ⟨hr.1.le, lt_trans hr.2 hs.2⟩)
    have hL_le : L ≤ f t₁ := le_of_tendsto htend_Ioo hle_init
    linarith
  refine ⟨hpos, ?_⟩
  intro s hs
  let s_mid := (s + t_f) / 2
  have hs_lt_mid : s < s_mid := by dsimp [s_mid]; linarith [hs.2]
  have hmid_lt : s_mid < t_f := by dsimp [s_mid]; linarith [hs.2]
  have hcont_seg : ContinuousOn f (Set.Icc s s_mid) :=
    fun r hr => (hfd r ⟨le_trans hs.1 hr.1, lt_of_le_of_lt hr.2 hmid_lt⟩).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hs_lt_mid hcont_seg
    (fun r hr => hfd r ⟨le_trans hs.1 hr.1.le, lt_trans hr.2 hmid_lt⟩)
  have hfc_pos : 0 < f' c := hpos c ⟨le_trans hs.1 hc.1.le, lt_trans hc.2 hmid_lt⟩
  have hstep_pos : f s < f s_mid := by
    have hpos_len : 0 < s_mid - s := sub_pos.mpr hs_lt_mid
    have hmul : 0 < f' c * (s_mid - s) := mul_pos hfc_pos hpos_len
    have heq : f s_mid - f s = f' c * (s_mid - s) := by
      rw [hslope, div_mul_cancel₀ _ hpos_len.ne']
    linarith
  have h_neBot_mid : Filter.NeBot (nhdsWithin t_f (Set.Ioo s_mid t_f)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hmid_lt.ne]
    exact ⟨hmid_lt.le, le_rfl⟩
  have htend_mid : Tendsto f (nhdsWithin t_f (Set.Ioo s_mid t_f)) (nhds L) :=
    htend.mono_left (nhdsWithin_mono t_f Set.Ioo_subset_Iio_self)
  have hge_mid : ∀ᶠ r in nhdsWithin t_f (Set.Ioo s_mid t_f), f s_mid ≤ f r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hneg_le := le_of_hasDerivAt_nonpos4 (f := fun q => -f q) (f' := fun q => -f' q) hr.1.le
      (fun q hq => (hfd q ⟨le_trans hs.1 (le_trans hs_lt_mid.le hq.1),
        lt_of_le_of_lt hq.2 hr.2⟩).neg)
      (fun q hq => neg_nonpos.mpr (hpos q ⟨le_trans hs.1 (le_trans hs_lt_mid.le hq.1.le),
        lt_trans hq.2 hr.2⟩).le)
    linarith
  have hmid_le_L : f s_mid ≤ L := ge_of_tendsto htend_mid hge_mid
  exact lt_of_lt_of_le hstep_pos hmid_le_L

lemma tendsto_sub_le_mul_of_hasDerivAt_le4
    {f f' : ℝ → ℝ} {t₁ t_f L M : ℝ}
    (hfd : ∀ s ∈ Set.Ico t₁ t_f, HasDerivAt f (f' s) s)
    (hle : ∀ s ∈ Set.Ico t₁ t_f, f' s ≤ M)
    (htend : Tendsto f (nhdsWithin t_f (Set.Iio t_f)) (nhds L))
    {s : ℝ} (hs : s ∈ Set.Ico t₁ t_f) :
    L - f s ≤ M * (t_f - s) := by
  have h_neBot : Filter.NeBot (nhdsWithin t_f (Set.Ioo s t_f)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hs.2.ne]
    exact ⟨hs.2.le, le_rfl⟩
  have htend_s : Tendsto (fun r => f r - f s - M * (r - s))
      (nhdsWithin t_f (Set.Ioo s t_f)) (nhds (L - f s - M * (t_f - s))) := by
    have hcont_lin : Continuous (fun r : ℝ => f s + M * (r - s)) := by fun_prop
    have ht2 : Tendsto (fun r => f s + M * (r - s))
        (nhdsWithin t_f (Set.Ioo s t_f)) (nhds (f s + M * (t_f - s))) :=
      hcont_lin.continuousAt.tendsto.mono_left inf_le_left
    simpa [sub_sub] using (htend.mono_left (nhdsWithin_mono t_f Set.Ioo_subset_Iio_self)).sub ht2
  have hle_ev : ∀ᶠ r in nhdsWithin t_f (Set.Ioo s t_f), f r - f s - M * (r - s) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h1 := sub_le_mul_of_hasDerivAt_le4 hr.1.le
      (fun q hq => hfd q ⟨le_trans hs.1 hq.1, lt_of_le_of_lt hq.2 hr.2⟩)
      (fun q hq => hle q ⟨le_trans hs.1 hq.1.le, lt_trans hq.2 hr.2⟩)
    linarith
  have hlim_le := le_of_tendsto htend_s hle_ev
  linarith

lemma hasDerivAt_intervalIntegral_of_continuousOn_open4
    {V : Set ℝ} {h : ℝ → ℝ} {a b : ℝ}
    (hV : IsOpen V) (hcont : ContinuousOn h V)
    (huIcc : Set.uIcc a b ⊆ V) (hb : b ∈ V) :
    HasDerivAt (fun u => ∫ ξ in a..u, h ξ) (h b) b :=
  intervalIntegral.integral_hasDerivAt_right
    (hcont.mono huIcc).intervalIntegrable
    (hcont.stronglyMeasurableAtFilter hV b hb)
    (hcont.continuousAt (hV.mem_nhds hb))

lemma intervalIntegral_le_setIntegral_of_nonneg4
    {S : Set ℝ} {h : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hS : MeasurableSet S) (hsub : Set.Ioc a b ⊆ S)
    (hint : IntegrableOn h S volume) (hnn : ∀ ξ ∈ S, 0 ≤ h ξ) :
    (∫ ξ in a..b, h ξ) ≤ ∫ ξ in S, h ξ := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_set hint
    ((ae_restrict_iff' hS).mpr (Eventually.of_forall hnn))
    (Eventually.of_forall hsub)

lemma volume_vec4_box_eq4 (a b : Fin 4 → ℝ) :
    volume {z : Vec4 | ∀ μ : Fin 4, z μ ∈ Set.Ioo (a μ) (b μ)} =
      ∏ μ : Fin 4, ENNReal.ofReal (b μ - a μ) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm
  have hmp : MeasurePreserving e (volume : Measure Vec4) (volume : Measure (Fin 4 → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  have hpre : {z : Vec4 | ∀ μ : Fin 4, z μ ∈ Set.Ioo (a μ) (b μ)} =
      e ⁻¹' (Set.univ.pi fun μ : Fin 4 => Set.Ioo (a μ) (b μ)) := by
    ext z; simp [e]
  rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 4 => (volume : Measure ℝ))
    (Set.univ.pi fun μ : Fin 4 => Set.Ioo (a μ) (b μ)) = _
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun μ _ => Real.volume_Ioo

lemma openTube_verticalSlice_volume_lower_bound4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {U_tube : Set Vec4} (hU_open : IsOpen U_tube)
    (hU_ug : U_tube ⊆ underGraphOpen4 B)
    {c_gdet : ℝ}
    (hdet_lb : ∀ w ∈ underGraphBox4 B,
      c_gdet ≤ |(Matrix.of (cMetricInChart4 g_ext B.c w)).det|)
    {E : Set Vec3} {ε : ℝ}
    (hslice : ∀ x ∈ E, ∀ t ∈ Set.Ioo (B.f x - ε) (B.f x),
      joinTimeSpatial4 t x ∈ U_tube) :
    ENNReal.ofReal (Real.sqrt c_gdet) * (ENNReal.ofReal ε * volume E) ≤
      ∫⁻ w in U_tube,
        ENNReal.ofReal (Real.sqrt |(Matrix.of (cMetricInChart4 g_ext B.c w)).det|) ∂volume := by
  have hU_meas : MeasurableSet U_tube := hU_open.measurableSet
  -- Step 1: lower bound determinant density on `U_tube`
  have h1 : ENNReal.ofReal (Real.sqrt c_gdet) * volume U_tube ≤
      ∫⁻ w in U_tube,
        ENNReal.ofReal (Real.sqrt |(Matrix.of (cMetricInChart4 g_ext B.c w)).det|) ∂volume := by
    rw [← setLIntegral_const U_tube (ENNReal.ofReal (Real.sqrt c_gdet))]
    refine setLIntegral_mono' hU_meas fun w hw => ?_
    exact ENNReal.ofReal_le_ofReal
      (Real.sqrt_le_sqrt (hdet_lb w (underGraphOpen4_subset_box B (hU_ug hw))))
  -- Step 2: Tonelli lower bound on `volume U_tube` via `vec4EquivTimeSpatial4.symm`
  have hmp := measurePreserving_vec4EquivTimeSpatial4.symm
  let ind_U : ℝ × Vec3 → ℝ≥0∞ := fun p =>
    U_tube.indicator (fun _ => (1 : ℝ≥0∞)) (vec4EquivTimeSpatial4.symm p)
  have hind_meas : Measurable ind_U :=
    (measurable_const.indicator hU_meas).comp vec4EquivTimeSpatial4.symm.measurable
  have hvol_eq : volume U_tube =
      ∫⁻ x : Vec3, (∫⁻ t : ℝ, ind_U (t, x) ∂volume) ∂volume := by
    have hpre : volume U_tube = ∫⁻ w : Vec4, U_tube.indicator (fun _ => (1 : ℝ≥0∞)) w ∂volume :=
      (lintegral_indicator_one hU_meas).symm
    rw [hpre, ← hmp.lintegral_comp (measurable_const.indicator hU_meas)]
    exact lintegral_prod_symm ind_U hind_meas.aemeasurable
  let φ : Vec3 → ℝ≥0∞ := fun x => ∫⁻ t : ℝ, ind_U (t, x) ∂volume
  have hφ_meas : Measurable φ := hind_meas.lintegral_prod_left'
  have hφ_lb : ∀ x ∈ E, ENNReal.ofReal ε ≤ φ x := by
    intro x hx
    have hsub : (Set.Ioo (B.f x - ε) (B.f x)).indicator (fun _ => (1 : ℝ≥0∞)) ≤
        fun t : ℝ => ind_U (t, x) := by
      intro t
      by_cases ht : t ∈ Set.Ioo (B.f x - ε) (B.f x)
      · simp only [Set.indicator_of_mem ht, ind_U, vec4EquivTimeSpatial4_symm_apply]
        rw [Set.indicator_of_mem (hslice x hx t ht)]
      · simp [Set.indicator_of_notMem ht]
    calc ENNReal.ofReal ε
        = ENNReal.ofReal (B.f x - (B.f x - ε)) := by ring_nf
      _ = volume (Set.Ioo (B.f x - ε) (B.f x)) := Real.volume_Ioo.symm
      _ = ∫⁻ t : ℝ, (Set.Ioo (B.f x - ε) (B.f x)).indicator (fun _ => (1 : ℝ≥0∞)) t ∂volume :=
          (lintegral_indicator_one measurableSet_Ioo).symm
      _ ≤ ∫⁻ t : ℝ, ind_U (t, x) ∂volume := lintegral_mono hsub
  let A : Set Vec3 := {x : Vec3 | ENNReal.ofReal ε ≤ φ x}
  have hA_meas : MeasurableSet A := hφ_meas measurableSet_Ici
  have hEA : E ⊆ A := fun x hx => hφ_lb x hx
  have h2 : ENNReal.ofReal ε * volume E ≤ volume U_tube := by
    calc ENNReal.ofReal ε * volume E
        ≤ ENNReal.ofReal ε * volume A := mul_le_mul_right (measure_mono hEA) _
      _ = ∫⁻ _ in A, ENNReal.ofReal ε ∂volume := (setLIntegral_const A _).symm
      _ ≤ ∫⁻ x in A, φ x ∂volume := setLIntegral_mono' hA_meas fun x hx => hx
      _ ≤ ∫⁻ x : Vec3, φ x ∂volume := setLIntegral_le_lintegral A φ
      _ = volume U_tube := hvol_eq.symm
  exact (mul_le_mul_right h2 (ENNReal.ofReal (Real.sqrt c_gdet))).trans h1

lemma hasDerivAt_joinTimeSpatial4 (x : Vec3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => joinTimeSpatial4 s x) (basisVec4 0) t := by
  have heq : (fun s : ℝ => joinTimeSpatial4 s x) =
      fun s : ℝ => joinTimeSpatial4 0 x + s • basisVec4 0 := by
    ext s μ
    fin_cases μ <;> simp [joinTimeSpatial4, basisVec4_apply] <;> rfl
  rw [heq]
  simpa using ((hasDerivAt_id t).smul_const (basisVec4 0)).const_add (joinTimeSpatial4 0 x)

lemma hasDerivAt_comp_joinTimeSpatial4 {F : Vec4 → ℝ} (x : Vec3) (t : ℝ)
    (hF : DifferentiableAt ℝ F (joinTimeSpatial4 t x)) :
    HasDerivAt (fun s : ℝ => F (joinTimeSpatial4 s x))
      (pderiv4 0 F (joinTimeSpatial4 t x)) t :=
  hF.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_joinTimeSpatial4 x t)

lemma continuousOn_extMetricDerivSum4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι) :
    ContinuousOn (extMetricDerivSum4 g_ext B.c) (underGraphOpen4 B) := by
  obtain ⟨hsmooth, _⟩ := underGraph_metric_smooth_and_coercive hc0 B
  have hopen := isOpen_underGraphOpen4 B
  intro w hw
  have hterm_cont : ∀ σ μ ν : Fin 4,
      ContinuousAt (fun q => |pderiv4 σ (fun z => cMetricInChart4 g_ext B.c z μ ν) q|) w := by
    intro σ μ ν
    have hcd := (hsmooth μ ν).contDiffAt (hopen.mem_nhds hw)
    exact (contDiffAt_pderiv4_top4 hcd).continuousAt.abs
  have hsum : ContinuousAt
      (fun q => ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        |pderiv4 σ (fun z => cMetricInChart4 g_ext B.c z μ ν) q|) w :=
    tendsto_finsetSum Finset.univ fun σ _ =>
      tendsto_finsetSum Finset.univ fun μ _ =>
        tendsto_finsetSum Finset.univ fun ν _ => hterm_cont σ μ ν
  exact hsum.continuousWithinAt

end SharedTubeAndGronwallHelpers

/-! ### 4. Coordinate Partial-Derivative Bridges and Pointwise Corner Grönwall Bound -/

section CornerRateAndExitNull

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
  {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
  [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
  [MeasurableSpace S2] [BorelSpace S2]

lemma pderiv4_zero_eq_deriv_mkCollar
    {F : Vec4 → ℝ} {z : Vec4} (hF : DifferentiableAt ℝ F z) :
    pderiv4 0 F z = deriv (fun s : ℝ => F (mkCollarVec4 s (z 1) (angProj4 z))) (z 0) := by
  let g0 : ℝ → Vec4 := fun s => z + (s - z 0) • basisVec4 0
  have hg0_eq : (fun s : ℝ => F (mkCollarVec4 s (z 1) (angProj4 z))) = (F ∘ g0) := by
    ext s; congr 1; ext μ; fin_cases μ <;> simp [g0, mkCollarVec4, mkVec4, basisVec4_apply]
  have hg0_at : g0 (z 0) = z := by simp [g0]
  have hg0_hd : HasDerivAt g0 (basisVec4 0) (z 0) := by
    simpa [g0] using (((hasDerivAt_id (z 0)).sub_const (z 0)).smul_const (basisVec4 0)).const_add z
  have hf_g0 : HasFDerivAt F (fderiv ℝ F z) (g0 (z 0)) := by
    rw [hg0_at]; exact hF.hasFDerivAt
  rw [hg0_eq]
  exact (hf_g0.comp_hasDerivAt (z 0) hg0_hd).deriv.symm

lemma pderiv4_one_eq_deriv_mkCollar
    {F : Vec4 → ℝ} {z : Vec4} (hF : DifferentiableAt ℝ F z) :
    pderiv4 1 F z = deriv (fun s : ℝ => F (mkCollarVec4 (z 0) s (angProj4 z))) (z 1) := by
  let g1 : ℝ → Vec4 := fun s => z + (s - z 1) • basisVec4 1
  have hg1_eq : (fun s : ℝ => F (mkCollarVec4 (z 0) s (angProj4 z))) = (F ∘ g1) := by
    ext s; congr 1; ext μ; fin_cases μ <;> simp [g1, mkCollarVec4, mkVec4, basisVec4_apply]
  have hg1_at : g1 (z 1) = z := by simp [g1]
  have hg1_hd : HasDerivAt g1 (basisVec4 1) (z 1) := by
    simpa [g1] using (((hasDerivAt_id (z 1)).sub_const (z 1)).smul_const (basisVec4 1)).const_add z
  have hf_g1 : HasFDerivAt F (fderiv ℝ F z) (g1 (z 1)) := by
    rw [hg1_at]; exact hF.hasFDerivAt
  rw [hg1_eq]
  exact (hf_g1.comp_hasDerivAt (z 1) hg1_hd).deriv.symm

lemma norm_single_vec2_eq_one (C : Fin 2) :
    ‖(EuclideanSpace.single C (1 : ℝ) : Vec2)‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  fin_cases C <;> simp

lemma abs_pderiv4_ang_le_norm_fderiv_mkCollar
    {F : Vec4 → ℝ} {z : Vec4} (hF : DifferentiableAt ℝ F z) (C : Fin 2) :
    |pderiv4 (angIdx4 C) F z| ≤
      ‖fderiv ℝ (fun y' : Vec2 => F (mkCollarVec4 (z 0) (z 1) y')) (angProj4 z)‖ := by
  let y := angProj4 z
  let eC : Vec2 := EuclideanSpace.single C (1 : ℝ)
  let gC : ℝ → Vec2 := fun s => y + s • eC
  let hC : ℝ → Vec4 := fun s => z + s • basisVec4 (angIdx4 C)
  let F_ang : Vec2 → ℝ := fun y' => F (mkCollarVec4 (z 0) (z 1) y')
  have h_eq : (F_ang ∘ gC) = (F ∘ hC) := by
    ext s; dsimp [F_ang]; congr 1
    ext μ; fin_cases C <;> fin_cases μ <;>
      simp [gC, hC, y, eC, angIdx4, mkCollarVec4, mkVec4, basisVec4_apply]
  have hm_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y' : Vec2 => mkCollarVec4 (z 0) (z 1) y') := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun y' : Vec2 => y' 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y' : Vec2 => y' 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).contDiff
    have hm_eq : (fun y' : Vec2 => mkCollarVec4 (z 0) (z 1) y') = fun y' =>
        (z 0) • basisVec4 0 + (z 1) • basisVec4 1 +
          (y' 0) • basisVec4 2 + (y' 1) • basisVec4 3 := by
      ext y' μ; fin_cases μ <;> simp [mkCollarVec4, mkVec4, basisVec4_apply]
    rw [hm_eq]
    exact ((contDiff_const.add contDiff_const).add (h0.smul contDiff_const)).add
      (h1.smul contDiff_const)
  have hFang_d : DifferentiableAt ℝ F_ang y := by
    have hmy : mkCollarVec4 (z 0) (z 1) y = z := mkCollarVec4_eta z
    exact DifferentiableAt.comp (g := F) y (by rw [hmy]; exact hF) (hm_cd.differentiable (by simp) y)
  have hgC_hd : HasDerivAt gC eC 0 := by
    simpa [gC] using ((hasDerivAt_id (0 : ℝ)).smul_const eC).const_add y
  have hhC_hd : HasDerivAt hC (basisVec4 (angIdx4 C)) 0 := by
    simpa [hC] using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 (angIdx4 C))).const_add z
  have hgC0 : gC 0 = y := by simp [gC]
  have hhC0 : hC 0 = z := by simp [hC]
  have hFang_g0 : HasFDerivAt F_ang (fderiv ℝ F_ang y) (gC 0) := by
    rw [hgC0]; exact hFang_d.hasFDerivAt
  have hF_h0 : HasFDerivAt F (fderiv ℝ F z) (hC 0) := by
    rw [hhC0]; exact hF.hasFDerivAt
  have hd1 : HasDerivAt (F_ang ∘ gC) (fderiv ℝ F_ang y eC) 0 :=
    hFang_g0.comp_hasDerivAt 0 hgC_hd
  have hd2 : HasDerivAt (F ∘ hC) (pderiv4 (angIdx4 C) F z) 0 :=
    hF_h0.comp_hasDerivAt 0 hhC_hd
  rw [h_eq] at hd1
  have heq_val : pderiv4 (angIdx4 C) F z = fderiv ℝ F_ang y eC := hd2.unique hd1
  rw [heq_val, ← Real.norm_eq_abs]
  calc ‖fderiv ℝ F_ang y eC‖
      ≤ ‖fderiv ℝ F_ang y‖ * ‖eC‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ F_ang y‖ := by rw [norm_single_vec2_eq_one C, mul_one]

lemma abs_pderiv4_bv_corner_bounds
    (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts)
    {z : Vec4} (hz : z ∈ (cornerCollarChart4 P i).target) (A C : Fin 2) :
    let bv_c : ℝ → ℝ → Vec2 → Vec2 := fun u' v' y' =>
      mfderiv I₂ I₂ (P.e_chart i) ((P.e_chart i).symm y')
        (P.b_v u' v' ((P.e_chart i).symm y'))
    |pderiv4 0 (fun z' => bv_corner P i z' A) z| ≤
      ‖deriv (fun s => bv_c s (z 1) (angProj4 z)) (z 0)‖ ∧
    |pderiv4 (angIdx4 C) (fun z' => bv_corner P i z' A) z| ≤
      ‖fderiv ℝ (fun y' => bv_c (z 0) (z 1) y') (angProj4 z)‖ := by
  intro bv_c
  let u := z 0
  let v := z 1
  let y := angProj4 z
  have hmk_eta : mkCollarVec4 u v y = z := mkCollarVec4_eta z
  have hb_d : ∀ B : Fin 2, DifferentiableAt ℝ (fun z' => bv_corner P i z' B) z :=
    fun B => (contDiffAt_bv_corner_coord P i B hz).differentiableAt (by simp)
  have hbv_mk : ∀ u' v' : ℝ, ∀ y' : Vec2,
      bv_corner P i (mkCollarVec4 u' v' y') = bv_c u' v' y' := by
    intro u' v' y'
    let F_vec : Vec2 → Vec2 := fun w =>
      mfderiv I₂ I₂ (P.e_chart i) ((P.e_chart i).symm w)
        (P.b_v u' v' ((P.e_chart i).symm w))
    exact congrArg F_vec (angProj4_mkCollarVec4 u' v' y')
  have hbvc_eq : ∀ u' v' : ℝ, ∀ y' : Vec2,
      bv_c u' v' y' =
        (bv_corner P i (mkCollarVec4 u' v' y') 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (bv_corner P i (mkCollarVec4 u' v' y') 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    intro u' v' y'
    rw [hbv_mk]
    ext B; fin_cases B <;> simp
  -- 1. `∂_u b_A`
  have hg0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => mkCollarVec4 s v y) := by
    have heq : (fun s : ℝ => mkCollarVec4 s v y) = fun s => z + (s - u) • basisVec4 0 := by
      ext s μ; fin_cases μ <;> simp [u, v, y, mkCollarVec4, mkVec4, basisVec4_apply]
    rw [heq]
    exact contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hbu_d : DifferentiableAt ℝ (fun s => bv_c s v y) u := by
    have h0 : DifferentiableAt ℝ (fun s => bv_corner P i (mkCollarVec4 s v y) 0) u :=
      DifferentiableAt.comp (g := fun z' => bv_corner P i z' 0) u
        (by rw [hmk_eta]; exact hb_d 0) (hg0_cd.differentiable (by simp) u)
    have h1 : DifferentiableAt ℝ (fun s => bv_corner P i (mkCollarVec4 s v y) 1) u :=
      DifferentiableAt.comp (g := fun z' => bv_corner P i z' 1) u
        (by rw [hmk_eta]; exact hb_d 1) (hg0_cd.differentiable (by simp) u)
    have heq : (fun s => bv_c s v y) = fun s =>
        (bv_corner P i (mkCollarVec4 s v y) 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (bv_corner P i (mkCollarVec4 s v y) 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext s B; rw [hbvc_eq]
    rw [heq]
    exact (h0.smul_const _).add (h1.smul_const _)
  have hproj_u : deriv (fun s => bv_corner P i (mkCollarVec4 s v y) A) u =
      (deriv (fun s => bv_c s v y) u) A := by
    let pA : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) A
    have hcomp := (pA.hasFDerivAt.comp_hasDerivAt u hbu_d.hasDerivAt).deriv
    have hfun : (fun s => bv_corner P i (mkCollarVec4 s v y) A) =
        (pA ∘ fun s => bv_c s v y) := by
      ext s; dsimp [pA]; rw [hbv_mk]
    rw [hfun, hcomp]; rfl
  -- 2. `∂_y b_A`
  have hm_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y' : Vec2 => mkCollarVec4 u v y') := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun y' : Vec2 => y' 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y' : Vec2 => y' 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).contDiff
    have hm_eq : (fun y' : Vec2 => mkCollarVec4 u v y') = fun y' =>
        u • basisVec4 0 + v • basisVec4 1 +
          (y' 0) • basisVec4 2 + (y' 1) • basisVec4 3 := by
      ext y' μ; fin_cases μ <;> simp [mkCollarVec4, mkVec4, basisVec4_apply]
    rw [hm_eq]
    exact ((contDiff_const.add contDiff_const).add (h0.smul contDiff_const)).add
      (h1.smul contDiff_const)
  have hby_d : DifferentiableAt ℝ (fun y' => bv_c u v y') y := by
    have h0 : DifferentiableAt ℝ (fun y' => bv_corner P i (mkCollarVec4 u v y') 0) y :=
      DifferentiableAt.comp (g := fun z' => bv_corner P i z' 0) y
        (by rw [hmk_eta]; exact hb_d 0) (hm_cd.differentiable (by simp) y)
    have h1 : DifferentiableAt ℝ (fun y' => bv_corner P i (mkCollarVec4 u v y') 1) y :=
      DifferentiableAt.comp (g := fun z' => bv_corner P i z' 1) y
        (by rw [hmk_eta]; exact hb_d 1) (hm_cd.differentiable (by simp) y)
    have heq : (fun y' => bv_c u v y') = fun y' =>
        (bv_corner P i (mkCollarVec4 u v y') 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (bv_corner P i (mkCollarVec4 u v y') 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext y' B; rw [hbvc_eq]
    rw [heq]
    exact (h0.smul_const _).add (h1.smul_const _)
  have hproj_y : ‖fderiv ℝ (fun y' => bv_corner P i (mkCollarVec4 u v y') A) y‖ ≤
      ‖fderiv ℝ (fun y' => bv_c u v y') y‖ := by
    let pA : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) A
    have hcomp := (pA.hasFDerivAt.comp y hby_d.hasFDerivAt).fderiv
    have hfun : (fun y' => bv_corner P i (mkCollarVec4 u v y') A) =
        (pA ∘ fun y' => bv_c u v y') := by
      ext y'; dsimp [pA]; rw [hbv_mk]
    rw [hfun, hcomp]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w2 => ?_
    calc ‖(pA.comp (fderiv ℝ (fun y' => bv_c u v y') y)) w2‖
        = ‖((fderiv ℝ (fun y' => bv_c u v y') y) w2).ofLp A‖ := rfl
      _ ≤ ‖(fderiv ℝ (fun y' => bv_c u v y') y) w2‖ := PiLp.norm_apply_le _ A
      _ ≤ ‖fderiv ℝ (fun y' => bv_c u v y') y‖ * ‖w2‖ := ContinuousLinearMap.le_opNorm _ _
  refine ⟨?_, ?_⟩
  · rw [pderiv4_zero_eq_deriv_mkCollar (hb_d A), hproj_u, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ A
  · exact (abs_pderiv4_ang_le_norm_fderiv_mkCollar (hb_d A) C).trans hproj_y

/-- Explicit positive Grönwall rate constant for `PositiveAreaDoubleNullCorner4`. -/
def cornerRateConst4 (c_0 c_γ C_H c_g00 c_obs : ℝ) : ℝ :=
  let K_obs := 2 * Real.sqrt (c_obs⁻¹ * (0 + 2 * c_g00⁻¹ * 1))
  let C_u := (2 / c_0) + (8 * C_H / (c_0 * c_γ)) +
    (2 * C_H ^ 2 * Real.sqrt (8 * C_H / c_γ) / c_0) +
    (32 * C_H ^ 3 / (c_0 * c_γ)) + 1
  let C_v := (2 * C_H ^ 2 * Real.sqrt (8 * C_H / c_γ) / c_0) +
    (2 * (1 + 2 * C_H ^ 2) / c_0) +
    (8 * C_H * (1 + 2 * C_H ^ 2) / (c_0 * c_γ)) + 1
  C_u + C_v + 3 * K_obs + 1

/-- Pointwise vertical-ray momentum sum inequality at any point `w` in the overlap between
`underGraphOpen4 B` and `cornerCollarChart4 P i` lying in the two-sided `L¹`-singular regularity
region `(u₁, u_f) × (v₁, 0) × K_ang`. -/
lemma corner_momentum_sum_pderiv4_le
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts)
    {c_0 c_γ C_H c_g00 c_obs : ℝ} {h_u h_corner : ℝ → ℝ}
    (hc_0 : 0 < c_0) (hc_0_le : c_0 ≤ C_H)
    (hc_γ : 0 < c_γ) (_hc_γ_le : c_γ ≤ C_H)
    (hc_g00 : 0 < c_g00) (hc_obs : 0 < c_obs)
    {w : Vec4} (hw : w ∈ chartOverlapUnderGraphOpen4 hc0 B (cornerCollarChart4 P i))
    (hcoerc : c_g00 ≤ -cMetricInChart4 g_ext B.c w 0 0 ∧
      ∀ u : Fin 4 → ℝ,
        c_obs * (∑ a : Fin 4, (u a) ^ 2) ≤
          (∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext B.c w a b * u a * u b) +
            2 * (-cMetricInChart4 g_ext B.c w 0 0)⁻¹ *
              (∑ b : Fin 4, cMetricInChart4 g_ext B.c w 0 b * u b) ^ 2)
    (hhu_one : 1 ≤ h_u ((chartOverlapPhi4 hc0 B (cornerCollarChart4 P i) w) 0))
    (hh_one : 1 ≤ h_corner ((chartOverlapPhi4 hc0 B (cornerCollarChart4 P i) w) 1))
    (hreg_pt :
      let z := chartOverlapPhi4 hc0 B (cornerCollarChart4 P i) w
      let u := z 0
      let v := z 1
      let y := angProj4 z
      let ϑ := (P.e_chart i).symm y
      let dsymm := mfderiv I₂ I₂ (P.e_chart i).symm y
      let bv_c : ℝ → ℝ → Vec2 → Vec2 := fun u' v' y' =>
        mfderiv I₂ I₂ (P.e_chart i) ((P.e_chart i).symm y')
          (P.b_v u' v' ((P.e_chart i).symm y'))
      let Ω_c : ℝ → ℝ → Vec2 → ℝ := fun u' v' y' => P.Ω_sq u' v' ((P.e_chart i).symm y')
      let γ_c : Fin 2 → Fin 2 → ℝ → ℝ → Vec2 → ℝ := fun (A B : Fin 2) u' v' y' =>
        let dsymm' := mfderiv I₂ I₂ (P.e_chart i).symm y'
        P.γ_screen u' v' ((P.e_chart i).symm y')
          (dsymm' (EuclideanSpace.single A (1 : ℝ)))
          (dsymm' (EuclideanSpace.single B (1 : ℝ)))
      c_0 ≤ P.Ω_sq u v ϑ ∧ P.Ω_sq u v ϑ ≤ C_H ∧
      (∀ w2 : Vec2,
        c_γ * ‖w2‖ ^ 2 ≤ P.γ_screen u v ϑ (dsymm w2) (dsymm w2) ∧
        P.γ_screen u v ϑ (dsymm w2) (dsymm w2) ≤ C_H * ‖w2‖ ^ 2) ∧
      ‖bv_c u v y‖ ≤ C_H ∧
      ‖deriv (fun s => bv_c s v y) u‖ ≤ C_H ∧
      ‖fderiv ℝ (fun y' => bv_c u v y') y‖ ≤ C_H ∧
      |deriv (fun s => Ω_c s v y) u| ≤ h_u u ∧
      ‖fderiv ℝ (fun y' => Ω_c u v y') y‖ ≤ C_H ∧
      (∀ A B : Fin 2,
        |deriv (fun s => γ_c A B s v y) u| ≤ h_u u ∧
        ‖fderiv ℝ (fun y' => γ_c A B u v y') y‖ ≤ C_H) ∧
      |deriv (fun s => Ω_c u s y) v| ≤ h_corner v ∧
      (∀ A B : Fin 2, |deriv (fun s => γ_c A B u s y) v| ≤ h_corner v)) :
    let c := cornerCollarChart4 P i
    let Φ := chartOverlapPhi4 hc0 B c
    let z := Φ w
    let u' := pderiv4 0 (fun r => Φ r 0) w
    let v' := pderiv4 0 (fun r => Φ r 1) w
    let P_u : Vec4 → ℝ := fun q =>
      ∑ α : Fin 4, ∑ γ' : Fin 4,
        pderiv4 0 (fun r => Φ r α) q * G_corner P i (Φ q) α γ' * W_u_corner (Φ q) γ'
    let P_L : Vec4 → ℝ := fun q =>
      ∑ α : Fin 4, ∑ γ' : Fin 4,
        pderiv4 0 (fun r => Φ r α) q * G_corner P i (Φ q) α γ' * W_L_corner P i (Φ q) γ'
    let S_fn : Vec4 → ℝ := fun q => -P_u q - P_L q + 1
    0 < u' * v' ∧
    DifferentiableAt ℝ S_fn w ∧
    (0 < u' → 0 < v' →
      1 ≤ S_fn w ∧
      u' ≤ S_fn w / (2 * c_0) ∧
      v' ≤ S_fn w / (2 * c_0) ∧
      pderiv4 0 S_fn w ≤
        cornerRateConst4 c_0 c_γ C_H c_g00 c_obs *
          (h_u (z 0) * u' + h_corner (z 1) * v' + extMetricDerivSum4 g_ext B.c w) * S_fn w) := by
  intro c Φ z u' v' P_u P_L S_fn
  have hc_atl := cornerCollarChart4_mem_maximalAtlas P i
  obtain ⟨hU_open, _, hV_sub, _, _, _, _, hpull⟩ := chartOverlapPhi4_properties hc0 B hc_atl
  have hz_t : z ∈ c.target := hV_sub ⟨w, hw, rfl⟩
  have hC_H_pos : 0 < C_H := lt_of_lt_of_le hc_0 hc_0_le
  rcases hreg_pt with ⟨hΩ_lb, hΩ_ub, hγ_coerc, hbv_norm, hbv_u, hbv_y,
    hΩ_u, hΩ_y, hγ_uy, hΩ_v, hγ_v⟩
  let vel : Fin 4 → ℝ := fun α => pderiv4 0 (fun r => Φ r α) w
  let s : Fin 2 → ℝ := fun A => vel (angIdx4 A) - bv_corner P i z A * vel 1
  -- 1. Velocity quadratic identity and `0 < u' * v'` + screen slip bound
  have hpull00 : cMetricInChart4 g_ext B.c w 0 0 =
      -4 * Ω_corner P i z * u' * v' +
        ∑ A : Fin 2, ∑ B : Fin 2, γ_corner P i z A B * s A * s B := by
    rw [hpull w hw 0 0]
    have hcongr : (∑ α : Fin 4, ∑ β : Fin 4,
        vel α * chartGram g.toPseudoRiemannianMetric c z α β * vel β) =
        ∑ α : Fin 4, ∑ β : Fin 4, vel α * vel β * G_corner P i z α β := by
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [← chartGram_cornerCollarChart4 P i hz_t]; ring
    change (∑ α : Fin 4, ∑ β : Fin 4,
      vel α * chartGram g.toPseudoRiemannianMetric c z α β * vel β) = _
    rw [hcongr, corner_quad_eq P i vel z]
  let s_vec : Vec2 :=
    (s 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (s 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hs_norm_sq : ‖s_vec‖ ^ 2 = s 0 ^ 2 + s 1 ^ 2 := by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [s_vec, Fin.sum_univ_two]
  have hs_quad_eq :
      P.γ_screen (z 0) (z 1) ((P.e_chart i).symm (angProj4 z))
        (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) s_vec)
        (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) s_vec) =
      ∑ A : Fin 2, ∑ B : Fin 2, γ_corner P i z A B * s A * s B := by
    dsimp [s_vec, γ_corner]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  have hs_quad_lb : c_γ * (s 0 ^ 2 + s 1 ^ 2) ≤
      ∑ A : Fin 2, ∑ B : Fin 2, γ_corner P i z A B * s A * s B := by
    rw [← hs_norm_sq, ← hs_quad_eq]
    exact (hγ_coerc s_vec).1
  have hs_sq_nonneg : 0 ≤ s 0 ^ 2 + s 1 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h4Ωuv_lb : c_g00 + c_γ * (s 0 ^ 2 + s 1 ^ 2) ≤ 4 * Ω_corner P i z * u' * v' := by
    have hg00 := hcoerc.1
    linarith only [hg00, hpull00, hs_quad_lb]
  have hΩ_pos : 0 < Ω_corner P i z := lt_of_lt_of_le hc_0 hΩ_lb
  have huv_pos : 0 < u' * v' := by
    have hpos4 : 0 < 4 * Ω_corner P i z * (u' * v') := by
      have hnn : 0 ≤ c_γ * (s 0 ^ 2 + s 1 ^ 2) := mul_nonneg hc_γ.le hs_sq_nonneg
      have heq : 4 * Ω_corner P i z * u' * v' = 4 * Ω_corner P i z * (u' * v') := by ring
      linarith only [hc_g00, hnn, h4Ωuv_lb, heq]
    exact pos_of_mul_pos_right hpos4 (by positivity)
  -- 2. Apply `koszul_vertical_ray_momentum_bound4` to `W_u_corner` and `W_L_corner`
  have hkos_u := koszul_vertical_ray_momentum_bound4 hc0 B hc_atl
    (fun z' hz' => chartGram_cornerCollarChart4 P i hz')
    (contDiffOn_G_corner_c1 P i) (contDiffOn_W_u_corner_c1 P i) hw
  have hkos_L := koszul_vertical_ray_momentum_bound4 hc0 B hc_atl
    (fun z' hz' => chartGram_cornerCollarChart4 P i hz')
    (contDiffOn_G_corner_c1 P i) (contDiffOn_W_L_corner_c1 P i) hw
  rcases hkos_u with ⟨hpair_u, hquad_u, hPu_d, hbd_u⟩
  rcases hkos_L with ⟨hpair_L, hquad_L, hPL_d, hbd_L⟩
  have hS_d : DifferentiableAt ℝ S_fn w := ((hPu_d.neg).sub hPL_d).add_const 1
  refine ⟨huv_pos, hS_d, ?_⟩
  intro hu'_pos hv'_pos
  -- 3. Evaluate `P_u w`, `P_L w`, `S_fn w`, and `L¹` vector bounds
  have hΩ_lb' : c_0 ≤ Ω_corner P i z := hΩ_lb
  have hΩ_ub' : Ω_corner P i z ≤ C_H := hΩ_ub
  have hhu_one' : 1 ≤ h_u (z 0) := hhu_one
  have hh_one' : 1 ≤ h_corner (z 1) := hh_one
  have hhu_pos : 0 < h_u (z 0) := lt_of_lt_of_le zero_lt_one hhu_one'
  have hhv_pos : 0 < h_corner (z 1) := lt_of_lt_of_le zero_lt_one hh_one'
  obtain ⟨hnull_u, hnull_L, hmom_u, hmom_L, hsrc_u, hsrc_L⟩ :=
    corner_koszul_identities P i vel hz_t
  have hPu_val : P_u w = -2 * Ω_corner P i z * v' := hmom_u
  have hPL_val : P_L w = -2 * Ω_corner P i z * u' := hmom_L
  have hS_val : S_fn w = 2 * Ω_corner P i z * (u' + v') + 1 := by
    dsimp [S_fn]; rw [hPu_val, hPL_val]; ring
  have h2Ωu_pos : 0 < 2 * Ω_corner P i z * u' := by positivity
  have h2Ωv_pos : 0 < 2 * Ω_corner P i z * v' := by positivity
  have hS_val_exp : S_fn w = 2 * Ω_corner P i z * u' + 2 * Ω_corner P i z * v' + 1 := by
    rw [hS_val]; ring
  have hS_ge_one : 1 ≤ S_fn w := by
    linarith only [hS_val_exp, h2Ωu_pos, h2Ωv_pos]
  have huv_sum_le_S : u' + v' ≤ S_fn w / (2 * c_0) := by
    rw [le_div_iff₀ (by positivity), hS_val]
    have hm := mul_le_mul_of_nonneg_left hΩ_lb' (by positivity : 0 ≤ 2 * (u' + v'))
    have hexp1 : c_0 * (2 * (u' + v')) = (u' + v') * (2 * c_0) := by ring
    have hexp2 : Ω_corner P i z * (2 * (u' + v')) = 2 * Ω_corner P i z * (u' + v') := by ring
    linarith only [hm, hexp1, hexp2]
  have hu'_le_S : u' ≤ S_fn w / (2 * c_0) := by linarith only [hv'_pos, huv_sum_le_S]
  have hv'_le_S : v' ≤ S_fn w / (2 * c_0) := by linarith only [hu'_pos, huv_sum_le_S]
  let K_obs := 2 * Real.sqrt (c_obs⁻¹ * (0 + 2 * c_g00⁻¹ * 1))
  have hK_obs_nn : 0 ≤ K_obs := by positivity
  have hl1_u : (∑ ν : Fin 4,
      |∑ γ' : Fin 4, pderiv4 γ' (fun z' => chartOverlapPhiInv4 hc0 B c z' ν) z *
        W_u_corner z γ'|) ≤ K_obs * S_fn w := by
    have hob := observer_l1_norm_le_of_spacelike_or_null4 B hc_g00 hc_obs le_rfl hcoerc _
      (by rw [hquad_u, hnull_u])
    have habs_Pu : 1 + |P_u w| ≤ S_fn w := by
      have hneg : P_u w < 0 := by
        have heq : -2 * Ω_corner P i z * v' = -(2 * Ω_corner P i z * v') := by ring
        linarith only [hPu_val, heq, h2Ωv_pos]
      rw [abs_of_neg hneg]
      have heq : -(-2 * Ω_corner P i z * v') = 2 * Ω_corner P i z * v' := by ring
      rw [hPu_val, heq]
      linarith only [hS_val_exp, h2Ωu_pos]
    rw [hpair_u] at hob
    exact hob.trans (mul_le_mul_of_nonneg_left habs_Pu hK_obs_nn)
  have hl1_L : (∑ ν : Fin 4,
      |∑ γ' : Fin 4, pderiv4 γ' (fun z' => chartOverlapPhiInv4 hc0 B c z' ν) z *
        W_L_corner P i z γ'|) ≤ K_obs * S_fn w := by
    have hob := observer_l1_norm_le_of_spacelike_or_null4 B hc_g00 hc_obs le_rfl hcoerc _
      (by rw [hquad_L, hnull_L])
    have habs_PL : 1 + |P_L w| ≤ S_fn w := by
      have hneg : P_L w < 0 := by
        have heq : -2 * Ω_corner P i z * u' = -(2 * Ω_corner P i z * u') := by ring
        linarith only [hPL_val, heq, h2Ωu_pos]
      rw [abs_of_neg hneg]
      have heq : -(-2 * Ω_corner P i z * u') = 2 * Ω_corner P i z * u' := by ring
      rw [hPL_val, heq]
      linarith only [hS_val_exp, h2Ωv_pos]
    rw [hpair_L] at hob
    exact hob.trans (mul_le_mul_of_nonneg_left habs_PL hK_obs_nn)
  -- 4. Screen slip bounds `s 0 ^ 2 + s 1 ^ 2` and `|s 0| + |s 1|`
  have hs_sq_ub : s 0 ^ 2 + s 1 ^ 2 ≤ (4 * C_H / c_γ) * (u' * v') := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hc_γ]
    have h1 : c_γ * (s 0 ^ 2 + s 1 ^ 2) ≤ 4 * Ω_corner P i z * (u' * v') := by
      have heq : 4 * Ω_corner P i z * u' * v' = 4 * Ω_corner P i z * (u' * v') := by ring
      linarith only [h4Ωuv_lb, hc_g00, heq]
    have h2 : 4 * Ω_corner P i z * (u' * v') ≤ 4 * C_H * (u' * v') :=
      mul_le_mul_of_nonneg_right (by linarith only [hΩ_ub']) huv_pos.le
    exact h1.trans h2
  have hs_cs2 : (|s 0| + |s 1|) ^ 2 ≤ 2 * (s 0 ^ 2 + s 1 ^ 2) := by
    have h0 := sq_nonneg (|s 0| - |s 1|)
    have h1 : |s 0| ^ 2 = s 0 ^ 2 := sq_abs (s 0)
    have h2 : |s 1| ^ 2 = s 1 ^ 2 := sq_abs (s 1)
    have hexp : 2 * (s 0 ^ 2 + s 1 ^ 2) - (|s 0| + |s 1|) ^ 2 =
        (|s 0| - |s 1|) ^ 2 + 2 * (s 0 ^ 2 - |s 0| ^ 2) + 2 * (s 1 ^ 2 - |s 1| ^ 2) := by ring
    linarith only [h0, h1, h2, hexp]
  have hs_l1_ub : |s 0| + |s 1| ≤ Real.sqrt (8 * C_H / c_γ) * (S_fn w / (2 * c_0)) := by
    have h4uv_le : 4 * (u' * v') ≤ (u' + v') ^ 2 := by
      have h0 := sq_nonneg (u' - v')
      have hexp : (u' + v') ^ 2 - 4 * (u' * v') = (u' - v') ^ 2 := by ring
      linarith only [h0, hexp]
    have hprod_le : 2 * (s 0 ^ 2 + s 1 ^ 2) ≤ (8 * C_H / c_γ) * (S_fn w / (2 * c_0)) ^ 2 := by
      have h1 : 2 * (s 0 ^ 2 + s 1 ^ 2) ≤ (2 * C_H / c_γ) * (4 * (u' * v')) := by
        calc 2 * (s 0 ^ 2 + s 1 ^ 2)
            ≤ 2 * ((4 * C_H / c_γ) * (u' * v')) :=
              mul_le_mul_of_nonneg_left hs_sq_ub (by norm_num : (0 : ℝ) ≤ 2)
          _ = (2 * C_H / c_γ) * (4 * (u' * v')) := by ring
      have h2 : (2 * C_H / c_γ) * (4 * (u' * v')) ≤ (2 * C_H / c_γ) * (u' + v') ^ 2 :=
        mul_le_mul_of_nonneg_left h4uv_le (by positivity)
      have h3 : (u' + v') ^ 2 ≤ (S_fn w / (2 * c_0)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) huv_sum_le_S 2
      have h4 : (2 * C_H / c_γ) * (u' + v') ^ 2 ≤ (2 * C_H / c_γ) * (S_fn w / (2 * c_0)) ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : (2 * C_H / c_γ) * (S_fn w / (2 * c_0)) ^ 2 ≤
          (8 * C_H / c_γ) * (S_fn w / (2 * c_0)) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith only [hC_H_pos]) hc_γ.le) (sq_nonneg _)
      exact ((h1.trans h2).trans h4).trans h5
    have hlhs_nn : 0 ≤ |s 0| + |s 1| := by positivity
    have hrhs_nn : 0 ≤ Real.sqrt (8 * C_H / c_γ) * (S_fn w / (2 * c_0)) := by positivity
    rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
    apply Real.sqrt_le_sqrt
    have hsq_rt : (Real.sqrt (8 * C_H / c_γ) * (S_fn w / (2 * c_0))) ^ 2 =
        (8 * C_H / c_γ) * (S_fn w / (2 * c_0)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hsq_rt]
    exact hs_cs2.trans hprod_le
  -- 5. Bound `|γ_corner P i z A B| ≤ C_H`, `|b A| ≤ C_H`, and all partial derivatives at `z`
  have hγ_abs : ∀ A B : Fin 2, |γ_corner P i z A B| ≤ C_H := by
    have h00_ub : γ_corner P i z 0 0 ≤ C_H := by
      have h := (hγ_coerc (EuclideanSpace.single 0 (1 : ℝ))).2
      rw [norm_single_vec2_eq_one 0, one_pow, mul_one] at h; exact h
    have h00_lb : 0 ≤ γ_corner P i z 0 0 := by
      have h := (hγ_coerc (EuclideanSpace.single 0 (1 : ℝ))).1
      rw [norm_single_vec2_eq_one 0, one_pow, mul_one] at h
      exact le_trans hc_γ.le h
    have h11_ub : γ_corner P i z 1 1 ≤ C_H := by
      have h := (hγ_coerc (EuclideanSpace.single 1 (1 : ℝ))).2
      rw [norm_single_vec2_eq_one 1, one_pow, mul_one] at h; exact h
    have h11_lb : 0 ≤ γ_corner P i z 1 1 := by
      have h := (hγ_coerc (EuclideanSpace.single 1 (1 : ℝ))).1
      rw [norm_single_vec2_eq_one 1, one_pow, mul_one] at h
      exact le_trans hc_γ.le h
    have hsym : γ_corner P i z 1 0 = γ_corner P i z 0 1 := γ_corner_symm P i z 1 0
    have h01_abs : |γ_corner P i z 0 1| ≤ C_H := by
      let wp : Vec2 := EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
      let wm : Vec2 := EuclideanSpace.single 0 (1 : ℝ) - EuclideanSpace.single 1 (1 : ℝ)
      have hp := le_trans (by positivity : (0 : ℝ) ≤ c_γ * ‖wp‖ ^ 2) (hγ_coerc wp).1
      have hm := le_trans (by positivity : (0 : ℝ) ≤ c_γ * ‖wm‖ ^ 2) (hγ_coerc wm).1
      have hp_eq : P.γ_screen (z 0) (z 1) ((P.e_chart i).symm (angProj4 z))
          (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) wp)
          (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) wp) =
          γ_corner P i z 0 0 + 2 * γ_corner P i z 0 1 + γ_corner P i z 1 1 := by
        dsimp [wp]
        simp only [map_add, add_apply]
        have h00 : P.γ_screen (z 0) (z 1) ((P.e_chart i).symm (angProj4 z))
            (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single 0 1))
            (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single 0 1)) =
            γ_corner P i z 0 0 := rfl
        have h01 : P.γ_screen (z 0) (z 1) ((P.e_chart i).symm (angProj4 z))
            (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single 0 1))
            (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single 1 1)) =
            γ_corner P i z 0 1 := rfl
        have h10 : P.γ_screen (z 0) (z 1) ((P.e_chart i).symm (angProj4 z))
            (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single 1 1))
            (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single 0 1)) =
            γ_corner P i z 1 0 := rfl
        have h11 : P.γ_screen (z 0) (z 1) ((P.e_chart i).symm (angProj4 z))
            (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single 1 1))
            (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single 1 1)) =
            γ_corner P i z 1 1 := rfl
        rw [h00, h01, h10, h11, hsym]; ring
      have hm_eq : P.γ_screen (z 0) (z 1) ((P.e_chart i).symm (angProj4 z))
          (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) wm)
          (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) wm) =
          γ_corner P i z 0 0 - 2 * γ_corner P i z 0 1 + γ_corner P i z 1 1 := by
        dsimp [wm]
        simp only [map_sub, sub_apply]
        have h00 : P.γ_screen (z 0) (z 1) ((P.e_chart i).symm (angProj4 z))
            (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single 0 1))
            (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single 0 1)) =
            γ_corner P i z 0 0 := rfl
        have h01 : P.γ_screen (z 0) (z 1) ((P.e_chart i).symm (angProj4 z))
            (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single 0 1))
            (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single 1 1)) =
            γ_corner P i z 0 1 := rfl
        have h10 : P.γ_screen (z 0) (z 1) ((P.e_chart i).symm (angProj4 z))
            (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single 1 1))
            (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single 0 1)) =
            γ_corner P i z 1 0 := rfl
        have h11 : P.γ_screen (z 0) (z 1) ((P.e_chart i).symm (angProj4 z))
            (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single 1 1))
            (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single 1 1)) =
            γ_corner P i z 1 1 := rfl
        rw [h00, h01, h10, h11, hsym]; ring
      rw [hp_eq] at hp; rw [hm_eq] at hm
      rw [abs_le]
      exact ⟨by linarith only [hp, h00_ub, h11_ub], by linarith only [hm, h00_ub, h11_ub]⟩
    intro A B
    fin_cases A <;> fin_cases B <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [abs_of_nonneg h00_lb]; exact h00_ub
    · exact h01_abs
    · rw [hsym]; exact h01_abs
    · rw [abs_of_nonneg h11_lb]; exact h11_ub
  have hb_abs : ∀ A : Fin 2, |bv_corner P i z A| ≤ C_H := by
    intro A
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (bv_corner P i z) A).trans hbv_norm
  have hΩ_d : DifferentiableAt ℝ (Ω_corner P i) z :=
    (contDiffAt_Ω_corner P i hz_t).differentiableAt (by simp)
  have hγ_d : ∀ A B : Fin 2, DifferentiableAt ℝ (fun z' => γ_corner P i z' A B) z :=
    fun A B => (contDiffAt_γ_corner P i A B hz_t).differentiableAt (by simp)
  have hΩ_mk : ∀ u'' v'' : ℝ, ∀ y'' : Vec2,
      Ω_corner P i (mkCollarVec4 u'' v'' y'') =
        P.Ω_sq u'' v'' ((P.e_chart i).symm y'') := fun u'' v'' y'' =>
    congrArg (fun w2 => P.Ω_sq u'' v'' ((P.e_chart i).symm w2))
      (angProj4_mkCollarVec4 u'' v'' y'')
  have hγ_mk : ∀ (A B : Fin 2) (u'' v'' : ℝ) (y'' : Vec2),
      γ_corner P i (mkCollarVec4 u'' v'' y'') A B =
        P.γ_screen u'' v'' ((P.e_chart i).symm y'')
          (mfderiv I₂ I₂ (P.e_chart i).symm y'' (EuclideanSpace.single A (1 : ℝ)))
          (mfderiv I₂ I₂ (P.e_chart i).symm y'' (EuclideanSpace.single B (1 : ℝ))) :=
    fun A B u'' v'' y'' =>
      congrArg (fun w2 =>
        P.γ_screen u'' v'' ((P.e_chart i).symm w2)
          (mfderiv I₂ I₂ (P.e_chart i).symm w2 (EuclideanSpace.single A (1 : ℝ)))
          (mfderiv I₂ I₂ (P.e_chart i).symm w2 (EuclideanSpace.single B (1 : ℝ))))
        (angProj4_mkCollarVec4 u'' v'' y'')
  have hpd0_Ω : |pderiv4 0 (Ω_corner P i) z| ≤ h_u (z 0) := by
    rw [pderiv4_zero_eq_deriv_mkCollar hΩ_d]
    have heq : (fun s => Ω_corner P i (mkCollarVec4 s (z 1) (angProj4 z))) =
        fun s => P.Ω_sq s (z 1) ((P.e_chart i).symm (angProj4 z)) := by
      ext s; exact hΩ_mk s (z 1) (angProj4 z)
    rw [heq]; exact hΩ_u
  have hpd1_Ω : |pderiv4 1 (Ω_corner P i) z| ≤ h_corner (z 1) := by
    rw [pderiv4_one_eq_deriv_mkCollar hΩ_d]
    have heq : (fun s => Ω_corner P i (mkCollarVec4 (z 0) s (angProj4 z))) =
        fun s => P.Ω_sq (z 0) s ((P.e_chart i).symm (angProj4 z)) := by
      ext s; exact hΩ_mk (z 0) s (angProj4 z)
    rw [heq]; exact hΩ_v
  have hpdC_Ω : ∀ C : Fin 2, |pderiv4 (angIdx4 C) (Ω_corner P i) z| ≤ C_H := by
    intro C
    have h1 := abs_pderiv4_ang_le_norm_fderiv_mkCollar hΩ_d C
    have heq : (fun y' : Vec2 => Ω_corner P i (mkCollarVec4 (z 0) (z 1) y')) =
        fun y' => P.Ω_sq (z 0) (z 1) ((P.e_chart i).symm y') := by
      ext y'; exact hΩ_mk (z 0) (z 1) y'
    rw [heq] at h1; exact h1.trans hΩ_y
  have hpd0_γ : ∀ A B : Fin 2, |pderiv4 0 (fun z' => γ_corner P i z' A B) z| ≤ h_u (z 0) := by
    intro A B
    rw [pderiv4_zero_eq_deriv_mkCollar (hγ_d A B)]
    have heq : (fun s => γ_corner P i (mkCollarVec4 s (z 1) (angProj4 z)) A B) =
        fun s => P.γ_screen s (z 1) ((P.e_chart i).symm (angProj4 z))
          (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single A (1 : ℝ)))
          (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single B (1 : ℝ))) := by
      ext s; exact hγ_mk A B s (z 1) (angProj4 z)
    rw [heq]; exact (hγ_uy A B).1
  have hpd1_γ : ∀ A B : Fin 2,
      |pderiv4 1 (fun z' => γ_corner P i z' A B) z| ≤ h_corner (z 1) := by
    intro A B
    rw [pderiv4_one_eq_deriv_mkCollar (hγ_d A B)]
    have heq : (fun s => γ_corner P i (mkCollarVec4 (z 0) s (angProj4 z)) A B) =
        fun s => P.γ_screen (z 0) s ((P.e_chart i).symm (angProj4 z))
          (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single A (1 : ℝ)))
          (mfderiv I₂ I₂ (P.e_chart i).symm (angProj4 z) (EuclideanSpace.single B (1 : ℝ))) := by
      ext s; exact hγ_mk A B (z 0) s (angProj4 z)
    rw [heq]; exact hγ_v A B
  have hpdC_γ : ∀ A B C : Fin 2,
      |pderiv4 (angIdx4 C) (fun z' => γ_corner P i z' A B) z| ≤ C_H := by
    intro A B C
    have h1 := abs_pderiv4_ang_le_norm_fderiv_mkCollar (hγ_d A B) C
    have heq : (fun y' : Vec2 => γ_corner P i (mkCollarVec4 (z 0) (z 1) y') A B) =
        fun y' => P.γ_screen (z 0) (z 1) ((P.e_chart i).symm y')
          (mfderiv I₂ I₂ (P.e_chart i).symm y' (EuclideanSpace.single A (1 : ℝ)))
          (mfderiv I₂ I₂ (P.e_chart i).symm y' (EuclideanSpace.single B (1 : ℝ))) := by
      ext y'; exact hγ_mk A B (z 0) (z 1) y'
    rw [heq] at h1; exact h1.trans (hγ_uy A B).2
  have hpd0_b : ∀ A : Fin 2, |pderiv4 0 (fun z' => bv_corner P i z' A) z| ≤ C_H :=
    fun A => (abs_pderiv4_bv_corner_bounds P i hz_t A 0).1.trans hbv_u
  have hpdC_b : ∀ A C : Fin 2,
      |pderiv4 (angIdx4 C) (fun z' => bv_corner P i z' A) z| ≤ C_H :=
    fun A C => (abs_pderiv4_bv_corner_bounds P i hz_t A C).2.trans hbv_y
  -- 6. Bound `dL Ω`, `dL γ`, `Source_u`, and `Source_L`
  let dL : (Vec4 → ℝ) → ℝ := fun f =>
    pderiv4 1 f z + bv_corner P i z 0 * pderiv4 2 f z + bv_corner P i z 1 * pderiv4 3 f z
  have h2CH2_le : 2 * C_H ^ 2 ≤ 2 * C_H ^ 2 * h_corner (z 1) := by
    simpa using mul_le_mul_of_nonneg_left hh_one' (by positivity : 0 ≤ 2 * C_H ^ 2)
  have hdL_Ω : |dL (Ω_corner P i)| ≤ (1 + 2 * C_H ^ 2) * h_corner (z 1) := by
    have htri : |dL (Ω_corner P i)| ≤
        |pderiv4 1 (Ω_corner P i) z| +
          |bv_corner P i z 0| * |pderiv4 (angIdx4 0) (Ω_corner P i) z| +
          |bv_corner P i z 1| * |pderiv4 (angIdx4 1) (Ω_corner P i) z| := by
      dsimp [dL, angIdx4]
      have h1 := abs_add_le
        (pderiv4 1 (Ω_corner P i) z + bv_corner P i z 0 * pderiv4 2 (Ω_corner P i) z)
        (bv_corner P i z 1 * pderiv4 3 (Ω_corner P i) z)
      have h2 := abs_add_le (pderiv4 1 (Ω_corner P i) z)
        (bv_corner P i z 0 * pderiv4 2 (Ω_corner P i) z)
      rw [abs_mul] at h1
      rw [abs_mul] at h2
      linarith only [h1, h2]
    have hm0 : |bv_corner P i z 0| * |pderiv4 (angIdx4 0) (Ω_corner P i) z| ≤ C_H ^ 2 := by
      have hm := mul_le_mul (hb_abs 0) (hpdC_Ω 0) (abs_nonneg _) hC_H_pos.le
      have heq : C_H * C_H = C_H ^ 2 := by ring
      linarith only [hm, heq]
    have hm1 : |bv_corner P i z 1| * |pderiv4 (angIdx4 1) (Ω_corner P i) z| ≤ C_H ^ 2 := by
      have hm := mul_le_mul (hb_abs 1) (hpdC_Ω 1) (abs_nonneg _) hC_H_pos.le
      have heq : C_H * C_H = C_H ^ 2 := by ring
      linarith only [hm, heq]
    have hexp : (1 + 2 * C_H ^ 2) * h_corner (z 1) =
        h_corner (z 1) + 2 * C_H ^ 2 * h_corner (z 1) := by ring
    linarith only [htri, hpd1_Ω, hm0, hm1, h2CH2_le, hexp]
  have hdL_γ : ∀ A B : Fin 2,
      |dL (fun z' => γ_corner P i z' A B)| ≤ (1 + 2 * C_H ^ 2) * h_corner (z 1) := by
    intro A B
    have htri : |dL (fun z' => γ_corner P i z' A B)| ≤
        |pderiv4 1 (fun z' => γ_corner P i z' A B) z| +
          |bv_corner P i z 0| * |pderiv4 (angIdx4 0) (fun z' => γ_corner P i z' A B) z| +
          |bv_corner P i z 1| * |pderiv4 (angIdx4 1) (fun z' => γ_corner P i z' A B) z| := by
      dsimp [dL, angIdx4]
      have h1 := abs_add_le
        (pderiv4 1 (fun z' => γ_corner P i z' A B) z +
          bv_corner P i z 0 * pderiv4 2 (fun z' => γ_corner P i z' A B) z)
        (bv_corner P i z 1 * pderiv4 3 (fun z' => γ_corner P i z' A B) z)
      have h2 := abs_add_le (pderiv4 1 (fun z' => γ_corner P i z' A B) z)
        (bv_corner P i z 0 * pderiv4 2 (fun z' => γ_corner P i z' A B) z)
      rw [abs_mul] at h1
      rw [abs_mul] at h2
      linarith only [h1, h2]
    have hm0 : |bv_corner P i z 0| *
        |pderiv4 (angIdx4 0) (fun z' => γ_corner P i z' A B) z| ≤ C_H ^ 2 := by
      have hm := mul_le_mul (hb_abs 0) (hpdC_γ A B 0) (abs_nonneg _) hC_H_pos.le
      have heq : C_H * C_H = C_H ^ 2 := by ring
      linarith only [hm, heq]
    have hm1 : |bv_corner P i z 1| *
        |pderiv4 (angIdx4 1) (fun z' => γ_corner P i z' A B) z| ≤ C_H ^ 2 := by
      have hm := mul_le_mul (hb_abs 1) (hpdC_γ A B 1) (abs_nonneg _) hC_H_pos.le
      have heq : C_H * C_H = C_H ^ 2 := by ring
      linarith only [hm, heq]
    have h1 := hpd1_γ A B
    have hexp : (1 + 2 * C_H ^ 2) * h_corner (z 1) =
        h_corner (z 1) + 2 * C_H ^ 2 * h_corner (z 1) := by ring
    linarith only [htri, h1, hm0, hm1, h2CH2_le, hexp]
  have hs_ab_le : ∀ A B : Fin 2, |s A| * |s B| ≤ s 0 ^ 2 + s 1 ^ 2 := by
    have h01 : |s 0| * |s 1| ≤ s 0 ^ 2 + s 1 ^ 2 := by
      have h0 := sq_nonneg (|s 0| - |s 1|)
      have h1 : |s 0| ^ 2 = s 0 ^ 2 := sq_abs (s 0)
      have h2 : |s 1| ^ 2 = s 1 ^ 2 := sq_abs (s 1)
      have hnn : 0 ≤ |s 0| * |s 1| := by positivity
      have hexp : (|s 0| - |s 1|) ^ 2 = |s 0| ^ 2 - 2 * (|s 0| * |s 1|) + |s 1| ^ 2 := by ring
      linarith only [h0, h1, h2, hnn, hexp]
    intro A B
    fin_cases A <;> fin_cases B <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have h1 : |s 0| * |s 0| = s 0 ^ 2 := by rw [← abs_mul, abs_mul_self, ← sq]
      have h2 := sq_nonneg (s 1)
      linarith only [h1, h2]
    · exact h01
    · rw [mul_comm]; exact h01
    · have h1 : |s 1| * |s 1| = s 1 ^ 2 := by rw [← abs_mul, abs_mul_self, ← sq]
      have h2 := sq_nonneg (s 0)
      linarith only [h1, h2]
  have hu_le_hu : u' ≤ h_u (z 0) * u' := by
    simpa using mul_le_mul_of_nonneg_right hhu_one' hu'_pos.le
  have hv_le_hv : v' ≤ h_corner (z 1) * v' := by
    simpa using mul_le_mul_of_nonneg_right hh_one' hv'_pos.le
  have h12_nn : 0 ≤ (1 + 2 * C_H ^ 2) * h_corner (z 1) :=
    mul_nonneg (by positivity) hhv_pos.le
  -- Bound `|Source_u|`
  let Src_u := -4 * pderiv4 0 (Ω_corner P i) z * u' * v' +
    (∑ A : Fin 2, ∑ B : Fin 2,
      pderiv4 0 (fun z' => γ_corner P i z' A B) z * s A * s B) -
    2 * v' *
      (∑ A : Fin 2, ∑ B : Fin 2,
        γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B)
  have hSrc_u_ub : |Src_u| ≤
      ((2 / c_0) + (8 * C_H / (c_0 * c_γ))) * ((h_u (z 0) * u') * S_fn w) +
      (2 * C_H ^ 2 * Real.sqrt (8 * C_H / c_γ) / c_0) * ((h_corner (z 1) * v') * S_fn w) := by
    have ht1 : |-4 * pderiv4 0 (Ω_corner P i) z * u' * v'| ≤
        (2 / c_0) * ((h_u (z 0) * u') * S_fn w) := by
      rw [abs_mul, abs_mul, abs_mul, show |(-4 : ℝ)| = 4 by norm_num,
        abs_of_pos hu'_pos, abs_of_pos hv'_pos]
      have h1 : 4 * |pderiv4 0 (Ω_corner P i) z| * u' * v' ≤
          4 * h_u (z 0) * u' * (S_fn w / (2 * c_0)) := by
        have hm1 : 4 * (|pderiv4 0 (Ω_corner P i) z| * u') ≤ 4 * (h_u (z 0) * u') :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpd0_Ω hu'_pos.le) (by norm_num : (0 : ℝ) ≤ 4)
        have hm2 := mul_le_mul hm1 hv'_le_S hv'_pos.le (by positivity)
        have he1 : 4 * (|pderiv4 0 (Ω_corner P i) z| * u') * v' =
            4 * |pderiv4 0 (Ω_corner P i) z| * u' * v' := by ring
        have he2 : 4 * (h_u (z 0) * u') * (S_fn w / (2 * c_0)) =
            4 * h_u (z 0) * u' * (S_fn w / (2 * c_0)) := by ring
        linarith only [hm2, he1, he2]
      calc 4 * |pderiv4 0 (Ω_corner P i) z| * u' * v'
          ≤ 4 * h_u (z 0) * u' * (S_fn w / (2 * c_0)) := h1
        _ = (2 / c_0) * ((h_u (z 0) * u') * S_fn w) := by field_simp; ring
    have ht2 : |∑ A : Fin 2, ∑ B : Fin 2,
        pderiv4 0 (fun z' => γ_corner P i z' A B) z * s A * s B| ≤
        (8 * C_H / (c_0 * c_γ)) * ((h_u (z 0) * u') * S_fn w) := by
      have hsum : |∑ A : Fin 2, ∑ B : Fin 2,
          pderiv4 0 (fun z' => γ_corner P i z' A B) z * s A * s B| ≤
          4 * h_u (z 0) * (s 0 ^ 2 + s 1 ^ 2) := by
        calc |∑ A : Fin 2, ∑ B : Fin 2,
              pderiv4 0 (fun z' => γ_corner P i z' A B) z * s A * s B|
            ≤ ∑ A : Fin 2, ∑ B : Fin 2,
                |pderiv4 0 (fun z' => γ_corner P i z' A B) z * s A * s B| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun A _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ A : Fin 2, ∑ B : Fin 2, h_u (z 0) * (s 0 ^ 2 + s 1 ^ 2) := by
              refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
              rw [abs_mul, abs_mul, mul_assoc]
              exact mul_le_mul (hpd0_γ A B) (hs_ab_le A B) (by positivity) hhu_pos.le
          _ = 4 * h_u (z 0) * (s 0 ^ 2 + s 1 ^ 2) := by
              simp only [Fin.sum_univ_two]; ring
      have h2 : 4 * h_u (z 0) * (s 0 ^ 2 + s 1 ^ 2) ≤
          4 * h_u (z 0) * ((4 * C_H / c_γ) * (u' * (S_fn w / (2 * c_0)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hs_sq_ub.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hv'_le_S hu'_pos.le) (by positivity))
      calc |∑ A : Fin 2, ∑ B : Fin 2,
            pderiv4 0 (fun z' => γ_corner P i z' A B) z * s A * s B|
          ≤ 4 * h_u (z 0) * ((4 * C_H / c_γ) * (u' * (S_fn w / (2 * c_0)))) := hsum.trans h2
        _ = (8 * C_H / (c_0 * c_γ)) * ((h_u (z 0) * u') * S_fn w) := by field_simp; ring
    have ht3 : |2 * v' * (∑ A : Fin 2, ∑ B : Fin 2,
        γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B)| ≤
        (2 * C_H ^ 2 * Real.sqrt (8 * C_H / c_γ) / c_0) * ((h_corner (z 1) * v') * S_fn w) := by
      have hsum : |∑ A : Fin 2, ∑ B : Fin 2,
          γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B| ≤
          2 * C_H ^ 2 * (|s 0| + |s 1|) := by
        calc |∑ A : Fin 2, ∑ B : Fin 2,
              γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B|
            ≤ ∑ A : Fin 2, ∑ B : Fin 2,
                |γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun A _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ A : Fin 2, ∑ B : Fin 2, C_H ^ 2 * |s B| := by
              refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
              rw [abs_mul, abs_mul]
              have hm := mul_le_mul (hγ_abs A B) (hpd0_b A) (abs_nonneg _) hC_H_pos.le
              have heq : C_H * C_H = C_H ^ 2 := by ring
              have hm' : |γ_corner P i z A B| * |pderiv4 0 (fun z' => bv_corner P i z' A) z| ≤
                  C_H ^ 2 := by linarith only [hm, heq]
              exact mul_le_mul_of_nonneg_right hm' (abs_nonneg _)
          _ = 2 * C_H ^ 2 * (|s 0| + |s 1|) := by
              simp only [Fin.sum_univ_two]; ring
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hv'_pos]
      have h2 : 2 * v' * |∑ A : Fin 2, ∑ B : Fin 2,
          γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B| ≤
          2 * (h_corner (z 1) * v') *
            (2 * C_H ^ 2 * (Real.sqrt (8 * C_H / c_γ) * (S_fn w / (2 * c_0)))) := by
        have hstep := hsum.trans (mul_le_mul_of_nonneg_left hs_l1_ub (by positivity))
        exact mul_le_mul (by linarith only [hv_le_hv]) hstep (abs_nonneg _) (by positivity)
      calc 2 * v' * |∑ A : Fin 2, ∑ B : Fin 2,
            γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B|
          ≤ 2 * (h_corner (z 1) * v') *
              (2 * C_H ^ 2 * (Real.sqrt (8 * C_H / c_γ) * (S_fn w / (2 * c_0)))) := h2
        _ = (2 * C_H ^ 2 * Real.sqrt (8 * C_H / c_γ) / c_0) * ((h_corner (z 1) * v') * S_fn w) := by
            field_simp
    have htri : |Src_u| ≤ |-4 * pderiv4 0 (Ω_corner P i) z * u' * v'| +
        |∑ A : Fin 2, ∑ B : Fin 2,
          pderiv4 0 (fun z' => γ_corner P i z' A B) z * s A * s B| +
        |2 * v' * (∑ A : Fin 2, ∑ B : Fin 2,
          γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B)| := by
      dsimp [Src_u]
      have h1 := abs_sub_le
        (-4 * pderiv4 0 (Ω_corner P i) z * u' * v' +
          ∑ A : Fin 2, ∑ B : Fin 2,
            pderiv4 0 (fun z' => γ_corner P i z' A B) z * s A * s B)
        0
        (2 * v' * ∑ A : Fin 2, ∑ B : Fin 2,
          γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B)
      rw [sub_zero, zero_sub, abs_neg] at h1
      have h2 := abs_add_le (-4 * pderiv4 0 (Ω_corner P i) z * u' * v')
        (∑ A : Fin 2, ∑ B : Fin 2,
          pderiv4 0 (fun z' => γ_corner P i z' A B) z * s A * s B)
      linarith only [h1, h2]
    have hadd_eq : ((2 / c_0) + (8 * C_H / (c_0 * c_γ))) * ((h_u (z 0) * u') * S_fn w) =
        (2 / c_0) * ((h_u (z 0) * u') * S_fn w) +
          (8 * C_H / (c_0 * c_γ)) * ((h_u (z 0) * u') * S_fn w) := by ring
    linarith only [htri, ht1, ht2, ht3, hadd_eq]
  -- Bound `|Source_L|`
  let Src_L := -4 * dL (Ω_corner P i) * u' * v' +
    (∑ A : Fin 2, ∑ B : Fin 2, dL (fun z' => γ_corner P i z' A B) * s A * s B) +
    2 * u' *
      (∑ A : Fin 2, ∑ B : Fin 2,
        γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B) +
    2 *
      (∑ A : Fin 2, ∑ B : Fin 2, ∑ C : Fin 2,
        γ_corner P i z A B * s B * s C * pderiv4 (angIdx4 C) (fun z' => bv_corner P i z' A) z)
  have hSrc_L_ub : |Src_L| ≤
      ((2 * C_H ^ 2 * Real.sqrt (8 * C_H / c_γ) / c_0) +
        (32 * C_H ^ 3 / (c_0 * c_γ))) * ((h_u (z 0) * u') * S_fn w) +
      ((2 * (1 + 2 * C_H ^ 2) / c_0) +
        (8 * C_H * (1 + 2 * C_H ^ 2) / (c_0 * c_γ))) * ((h_corner (z 1) * v') * S_fn w) := by
    have ht1 : |-4 * dL (Ω_corner P i) * u' * v'| ≤
        (2 * (1 + 2 * C_H ^ 2) / c_0) * ((h_corner (z 1) * v') * S_fn w) := by
      rw [abs_mul, abs_mul, abs_mul, show |(-4 : ℝ)| = 4 by norm_num,
        abs_of_pos hu'_pos, abs_of_pos hv'_pos]
      have h1 : 4 * |dL (Ω_corner P i)| * u' * v' ≤
          4 * ((1 + 2 * C_H ^ 2) * h_corner (z 1)) * (S_fn w / (2 * c_0)) * v' := by
        have hm1 : 4 * (|dL (Ω_corner P i)| * u') ≤
            4 * (((1 + 2 * C_H ^ 2) * h_corner (z 1)) * (S_fn w / (2 * c_0))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hdL_Ω hu'_le_S hu'_pos.le h12_nn)
            (by norm_num : (0 : ℝ) ≤ 4)
        have hm2 := mul_le_mul_of_nonneg_right hm1 hv'_pos.le
        have he1 : 4 * (|dL (Ω_corner P i)| * u') * v' =
            4 * |dL (Ω_corner P i)| * u' * v' := by ring
        have he2 : 4 * (((1 + 2 * C_H ^ 2) * h_corner (z 1)) * (S_fn w / (2 * c_0))) * v' =
            4 * ((1 + 2 * C_H ^ 2) * h_corner (z 1)) * (S_fn w / (2 * c_0)) * v' := by ring
        linarith only [hm2, he1, he2]
      calc 4 * |dL (Ω_corner P i)| * u' * v'
          ≤ 4 * ((1 + 2 * C_H ^ 2) * h_corner (z 1)) * (S_fn w / (2 * c_0)) * v' := h1
        _ = (2 * (1 + 2 * C_H ^ 2) / c_0) * ((h_corner (z 1) * v') * S_fn w) := by
            field_simp; ring
    have ht2 : |∑ A : Fin 2, ∑ B : Fin 2,
        dL (fun z' => γ_corner P i z' A B) * s A * s B| ≤
        (8 * C_H * (1 + 2 * C_H ^ 2) / (c_0 * c_γ)) * ((h_corner (z 1) * v') * S_fn w) := by
      have hsum : |∑ A : Fin 2, ∑ B : Fin 2,
          dL (fun z' => γ_corner P i z' A B) * s A * s B| ≤
          4 * ((1 + 2 * C_H ^ 2) * h_corner (z 1)) * (s 0 ^ 2 + s 1 ^ 2) := by
        calc |∑ A : Fin 2, ∑ B : Fin 2,
              dL (fun z' => γ_corner P i z' A B) * s A * s B|
            ≤ ∑ A : Fin 2, ∑ B : Fin 2,
                |dL (fun z' => γ_corner P i z' A B) * s A * s B| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun A _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ A : Fin 2, ∑ B : Fin 2,
                ((1 + 2 * C_H ^ 2) * h_corner (z 1)) * (s 0 ^ 2 + s 1 ^ 2) := by
              refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
              rw [abs_mul, abs_mul, mul_assoc]
              exact mul_le_mul (hdL_γ A B) (hs_ab_le A B) (by positivity) h12_nn
          _ = 4 * ((1 + 2 * C_H ^ 2) * h_corner (z 1)) * (s 0 ^ 2 + s 1 ^ 2) := by
              simp only [Fin.sum_univ_two]; ring
      have h2 : s 0 ^ 2 + s 1 ^ 2 ≤ (4 * C_H / c_γ) * ((S_fn w / (2 * c_0)) * v') :=
        hs_sq_ub.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hu'_le_S hv'_pos.le) (by positivity))
      have h3 := hsum.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      calc |∑ A : Fin 2, ∑ B : Fin 2,
            dL (fun z' => γ_corner P i z' A B) * s A * s B|
          ≤ 4 * ((1 + 2 * C_H ^ 2) * h_corner (z 1)) *
              ((4 * C_H / c_γ) * ((S_fn w / (2 * c_0)) * v')) := h3
        _ = (8 * C_H * (1 + 2 * C_H ^ 2) / (c_0 * c_γ)) * ((h_corner (z 1) * v') * S_fn w) := by
            field_simp; ring
    have ht3 : |2 * u' * (∑ A : Fin 2, ∑ B : Fin 2,
        γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B)| ≤
        (2 * C_H ^ 2 * Real.sqrt (8 * C_H / c_γ) / c_0) * ((h_u (z 0) * u') * S_fn w) := by
      have hsum : |∑ A : Fin 2, ∑ B : Fin 2,
          γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B| ≤
          2 * C_H ^ 2 * (|s 0| + |s 1|) := by
        calc |∑ A : Fin 2, ∑ B : Fin 2,
              γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B|
            ≤ ∑ A : Fin 2, ∑ B : Fin 2,
                |γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun A _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ A : Fin 2, ∑ B : Fin 2, C_H ^ 2 * |s B| := by
              refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
              rw [abs_mul, abs_mul]
              have hm := mul_le_mul (hγ_abs A B) (hpd0_b A) (abs_nonneg _) hC_H_pos.le
              have heq : C_H * C_H = C_H ^ 2 := by ring
              have hm' : |γ_corner P i z A B| * |pderiv4 0 (fun z' => bv_corner P i z' A) z| ≤
                  C_H ^ 2 := by linarith only [hm, heq]
              exact mul_le_mul_of_nonneg_right hm' (abs_nonneg _)
          _ = 2 * C_H ^ 2 * (|s 0| + |s 1|) := by
              simp only [Fin.sum_univ_two]; ring
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hu'_pos]
      have h2 : 2 * u' * |∑ A : Fin 2, ∑ B : Fin 2,
          γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B| ≤
          2 * (h_u (z 0) * u') *
            (2 * C_H ^ 2 * (Real.sqrt (8 * C_H / c_γ) * (S_fn w / (2 * c_0)))) := by
        have hstep := hsum.trans (mul_le_mul_of_nonneg_left hs_l1_ub (by positivity))
        exact mul_le_mul (by linarith only [hu_le_hu]) hstep (abs_nonneg _) (by positivity)
      calc 2 * u' * |∑ A : Fin 2, ∑ B : Fin 2,
            γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B|
          ≤ 2 * (h_u (z 0) * u') *
              (2 * C_H ^ 2 * (Real.sqrt (8 * C_H / c_γ) * (S_fn w / (2 * c_0)))) := h2
        _ = (2 * C_H ^ 2 * Real.sqrt (8 * C_H / c_γ) / c_0) * ((h_u (z 0) * u') * S_fn w) := by
            field_simp
    have ht4 : |2 * (∑ A : Fin 2, ∑ B : Fin 2, ∑ C : Fin 2,
        γ_corner P i z A B * s B * s C *
          pderiv4 (angIdx4 C) (fun z' => bv_corner P i z' A) z)| ≤
        (32 * C_H ^ 3 / (c_0 * c_γ)) * ((h_u (z 0) * u') * S_fn w) := by
      have hsum : |∑ A : Fin 2, ∑ B : Fin 2, ∑ C : Fin 2,
          γ_corner P i z A B * s B * s C *
            pderiv4 (angIdx4 C) (fun z' => bv_corner P i z' A) z| ≤
          8 * C_H ^ 2 * (s 0 ^ 2 + s 1 ^ 2) := by
        calc |∑ A : Fin 2, ∑ B : Fin 2, ∑ C : Fin 2,
              γ_corner P i z A B * s B * s C *
                pderiv4 (angIdx4 C) (fun z' => bv_corner P i z' A) z|
            ≤ ∑ A : Fin 2, ∑ B : Fin 2, ∑ C : Fin 2,
                |γ_corner P i z A B * s B * s C *
                  pderiv4 (angIdx4 C) (fun z' => bv_corner P i z' A) z| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun A _ => (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun B _ => Finset.abs_sum_le_sum_abs _ _))
          _ ≤ ∑ A : Fin 2, ∑ B : Fin 2, ∑ C : Fin 2, C_H ^ 2 * (s 0 ^ 2 + s 1 ^ 2) := by
              refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ =>
                Finset.sum_le_sum fun C _ => ?_
              rw [abs_mul, abs_mul, abs_mul]
              have hm1 := mul_le_mul (hγ_abs A B) (hpdC_b A C) (abs_nonneg _) hC_H_pos.le
              have heq1 : C_H * C_H = C_H ^ 2 := by ring
              have hm1' : |γ_corner P i z A B| *
                  |pderiv4 (angIdx4 C) (fun z' => bv_corner P i z' A) z| ≤ C_H ^ 2 := by
                linarith only [hm1, heq1]
              have hm2 := mul_le_mul hm1' (hs_ab_le B C) (by positivity) (by positivity)
              have heq2 : |γ_corner P i z A B| * |s B| * |s C| *
                  |pderiv4 (angIdx4 C) (fun z' => bv_corner P i z' A) z| =
                  (|γ_corner P i z A B| *
                    |pderiv4 (angIdx4 C) (fun z' => bv_corner P i z' A) z|) *
                    (|s B| * |s C|) := by ring
              linarith only [hm2, heq2]
          _ = 8 * C_H ^ 2 * (s 0 ^ 2 + s 1 ^ 2) := by
              simp only [Fin.sum_univ_two]; ring
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have h2 : s 0 ^ 2 + s 1 ^ 2 ≤ (4 * C_H / c_γ) * ((h_u (z 0) * u') * (S_fn w / (2 * c_0))) :=
        hs_sq_ub.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul hu_le_hu hv'_le_S hv'_pos.le (by positivity)) (by positivity))
      have h3 : 2 * |∑ A : Fin 2, ∑ B : Fin 2, ∑ C : Fin 2,
          γ_corner P i z A B * s B * s C *
            pderiv4 (angIdx4 C) (fun z' => bv_corner P i z' A) z| ≤
          2 * (8 * C_H ^ 2 * ((4 * C_H / c_γ) * ((h_u (z 0) * u') * (S_fn w / (2 * c_0))))) :=
        mul_le_mul_of_nonneg_left
          (hsum.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (by norm_num)
      calc 2 * |∑ A : Fin 2, ∑ B : Fin 2, ∑ C : Fin 2,
            γ_corner P i z A B * s B * s C *
              pderiv4 (angIdx4 C) (fun z' => bv_corner P i z' A) z|
          ≤ 2 * (8 * C_H ^ 2 * ((4 * C_H / c_γ) * ((h_u (z 0) * u') * (S_fn w / (2 * c_0))))) := h3
        _ = (32 * C_H ^ 3 / (c_0 * c_γ)) * ((h_u (z 0) * u') * S_fn w) := by field_simp; ring
    have htri : |Src_L| ≤ |-4 * dL (Ω_corner P i) * u' * v'| +
        |∑ A : Fin 2, ∑ B : Fin 2, dL (fun z' => γ_corner P i z' A B) * s A * s B| +
        |2 * u' * (∑ A : Fin 2, ∑ B : Fin 2,
          γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B)| +
        |2 * (∑ A : Fin 2, ∑ B : Fin 2, ∑ C : Fin 2,
          γ_corner P i z A B * s B * s C *
            pderiv4 (angIdx4 C) (fun z' => bv_corner P i z' A) z)| := by
      dsimp [Src_L]
      have h1 := abs_add_le
        (-4 * dL (Ω_corner P i) * u' * v' +
          (∑ A : Fin 2, ∑ B : Fin 2, dL (fun z' => γ_corner P i z' A B) * s A * s B) +
          2 * u' * (∑ A : Fin 2, ∑ B : Fin 2,
            γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B))
        (2 * (∑ A : Fin 2, ∑ B : Fin 2, ∑ C : Fin 2,
          γ_corner P i z A B * s B * s C *
            pderiv4 (angIdx4 C) (fun z' => bv_corner P i z' A) z))
      have h2 := abs_add_le
        (-4 * dL (Ω_corner P i) * u' * v' +
          (∑ A : Fin 2, ∑ B : Fin 2, dL (fun z' => γ_corner P i z' A B) * s A * s B))
        (2 * u' * (∑ A : Fin 2, ∑ B : Fin 2,
          γ_corner P i z A B * pderiv4 0 (fun z' => bv_corner P i z' A) z * s B))
      have h3 := abs_add_le (-4 * dL (Ω_corner P i) * u' * v')
        (∑ A : Fin 2, ∑ B : Fin 2, dL (fun z' => γ_corner P i z' A B) * s A * s B)
      linarith only [h1, h2, h3]
    have hadd_eq1 : ((2 * C_H ^ 2 * Real.sqrt (8 * C_H / c_γ) / c_0) +
        (32 * C_H ^ 3 / (c_0 * c_γ))) * ((h_u (z 0) * u') * S_fn w) =
        (2 * C_H ^ 2 * Real.sqrt (8 * C_H / c_γ) / c_0) * ((h_u (z 0) * u') * S_fn w) +
          (32 * C_H ^ 3 / (c_0 * c_γ)) * ((h_u (z 0) * u') * S_fn w) := by ring
    have hadd_eq2 : ((2 * (1 + 2 * C_H ^ 2) / c_0) +
        (8 * C_H * (1 + 2 * C_H ^ 2) / (c_0 * c_γ))) * ((h_corner (z 1) * v') * S_fn w) =
        (2 * (1 + 2 * C_H ^ 2) / c_0) * ((h_corner (z 1) * v') * S_fn w) +
          (8 * C_H * (1 + 2 * C_H ^ 2) / (c_0 * c_γ)) * ((h_corner (z 1) * v') * S_fn w) := by ring
    linarith only [htri, ht1, ht2, ht3, ht4, hadd_eq1, hadd_eq2]
  -- 7. Combine `hbd_u`, `hbd_L`, `hSrc_u_ub`, `hSrc_L_ub` to get `pderiv4 0 S_fn w`
  have hpderiv_S : pderiv4 0 S_fn w = -pderiv4 0 P_u w - pderiv4 0 P_L w := by
    have hfd : HasFDerivAt S_fn (-fderiv ℝ P_u w - fderiv ℝ P_L w) w :=
      ((hPu_d.hasFDerivAt.neg).sub hPL_d.hasFDerivAt).add_const (1 : ℝ)
    unfold pderiv4
    rw [hfd.fderiv]
    simp
  have hSig_nn : 0 ≤ extMetricDerivSum4 g_ext B.c w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [hsrc_u] at hbd_u
  rw [hsrc_L] at hbd_L
  have h2Pu : -2 * pderiv4 0 P_u w ≤
      |Src_u| + 3 * (K_obs * S_fn w) * extMetricDerivSum4 g_ext B.c w := by
    have h1 : -(3 * ∑ ν, |∑ γ',
        pderiv4 γ' (fun z' => chartOverlapPhiInv4 hc0 B c z' ν) z * W_u_corner z γ'|) *
        extMetricDerivSum4 g_ext B.c w ≤ 2 * pderiv4 0 P_u w - Src_u := by
      have ha := (abs_le.mp hbd_u).1
      have heq : -((3 * ∑ ν, |∑ γ',
          pderiv4 γ' (fun z' => chartOverlapPhiInv4 hc0 B c z' ν) z * W_u_corner z γ'|) *
          extMetricDerivSum4 g_ext B.c w) =
          -(3 * ∑ ν, |∑ γ',
            pderiv4 γ' (fun z' => chartOverlapPhiInv4 hc0 B c z' ν) z * W_u_corner z γ'|) *
            extMetricDerivSum4 g_ext B.c w := by ring
      linarith only [ha, heq]
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl1_u (by norm_num : (0 : ℝ) ≤ 3)) hSig_nn
    have h3 : -Src_u ≤ |Src_u| := neg_le_abs Src_u
    linarith only [h1, h2, h3]
  have h2PL : -2 * pderiv4 0 P_L w ≤
      |Src_L| + 3 * (K_obs * S_fn w) * extMetricDerivSum4 g_ext B.c w := by
    have h1 : -(3 * ∑ ν, |∑ γ',
        pderiv4 γ' (fun z' => chartOverlapPhiInv4 hc0 B c z' ν) z * W_L_corner P i z γ'|) *
        extMetricDerivSum4 g_ext B.c w ≤ 2 * pderiv4 0 P_L w - Src_L := by
      have ha := (abs_le.mp hbd_L).1
      have heq : -((3 * ∑ ν, |∑ γ',
          pderiv4 γ' (fun z' => chartOverlapPhiInv4 hc0 B c z' ν) z * W_L_corner P i z γ'|) *
          extMetricDerivSum4 g_ext B.c w) =
          -(3 * ∑ ν, |∑ γ',
            pderiv4 γ' (fun z' => chartOverlapPhiInv4 hc0 B c z' ν) z * W_L_corner P i z γ'|) *
            extMetricDerivSum4 g_ext B.c w := by ring
      linarith only [ha, heq]
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl1_L (by norm_num : (0 : ℝ) ≤ 3)) hSig_nn
    have h3 : -Src_L ≤ |Src_L| := neg_le_abs Src_L
    linarith only [h1, h2, h3]
  refine ⟨hS_ge_one, hu'_le_S, hv'_le_S, ?_⟩
  let C_u := (2 / c_0) + (8 * C_H / (c_0 * c_γ)) +
    (2 * C_H ^ 2 * Real.sqrt (8 * C_H / c_γ) / c_0) +
    (32 * C_H ^ 3 / (c_0 * c_γ)) + 1
  let C_v := (2 * C_H ^ 2 * Real.sqrt (8 * C_H / c_γ) / c_0) +
    (2 * (1 + 2 * C_H ^ 2) / c_0) +
    (8 * C_H * (1 + 2 * C_H ^ 2) / (c_0 * c_γ)) + 1
  have hCu_pos : 0 < C_u := by positivity
  have hCv_pos : 0 < C_v := by positivity
  have hS_nn : 0 ≤ S_fn w := le_trans zero_le_one hS_ge_one
  have huS_nn : 0 ≤ (h_u (z 0) * u') * S_fn w :=
    mul_nonneg (mul_nonneg hhu_pos.le hu'_pos.le) hS_nn
  have hvS_nn : 0 ≤ (h_corner (z 1) * v') * S_fn w :=
    mul_nonneg (mul_nonneg hhv_pos.le hv'_pos.le) hS_nn
  have hSigS_nn : 0 ≤ extMetricDerivSum4 g_ext B.c w * S_fn w :=
    mul_nonneg hSig_nn hS_nn
  have h2S : 2 * pderiv4 0 S_fn w ≤
      C_u * ((h_u (z 0) * u') * S_fn w) + C_v * ((h_corner (z 1) * v') * S_fn w) +
        (6 * K_obs) * (extMetricDerivSum4 g_ext B.c w * S_fn w) := by
    have heq_Cu : C_u * ((h_u (z 0) * u') * S_fn w) =
        ((2 / c_0) + (8 * C_H / (c_0 * c_γ))) * ((h_u (z 0) * u') * S_fn w) +
          ((2 * C_H ^ 2 * Real.sqrt (8 * C_H / c_γ) / c_0) +
            (32 * C_H ^ 3 / (c_0 * c_γ))) * ((h_u (z 0) * u') * S_fn w) +
          (h_u (z 0) * u') * S_fn w := by
      dsimp [C_u]; ring
    have heq_Cv : C_v * ((h_corner (z 1) * v') * S_fn w) =
        (2 * C_H ^ 2 * Real.sqrt (8 * C_H / c_γ) / c_0) * ((h_corner (z 1) * v') * S_fn w) +
          ((2 * (1 + 2 * C_H ^ 2) / c_0) +
            (8 * C_H * (1 + 2 * C_H ^ 2) / (c_0 * c_γ))) * ((h_corner (z 1) * v') * S_fn w) +
          (h_corner (z 1) * v') * S_fn w := by
      dsimp [C_v]; ring
    have heq_K : (6 * K_obs) * (extMetricDerivSum4 g_ext B.c w * S_fn w) =
        3 * (K_obs * S_fn w) * extMetricDerivSum4 g_ext B.c w +
          3 * (K_obs * S_fn w) * extMetricDerivSum4 g_ext B.c w := by ring
    linarith only [hpderiv_S, h2Pu, h2PL, hSrc_u_ub, hSrc_L_ub, huS_nn, hvS_nn,
      heq_Cu, heq_Cv, heq_K]
  have hCrate_def : cornerRateConst4 c_0 c_γ C_H c_g00 c_obs = C_u + C_v + 3 * K_obs + 1 := rfl
  have hCu_le : C_u * ((h_u (z 0) * u') * S_fn w) ≤
      (2 * cornerRateConst4 c_0 c_γ C_H c_g00 c_obs) * ((h_u (z 0) * u') * S_fn w) :=
    mul_le_mul_of_nonneg_right
      (by rw [hCrate_def]; linarith only [hCu_pos, hCv_pos, hK_obs_nn]) huS_nn
  have hCv_le : C_v * ((h_corner (z 1) * v') * S_fn w) ≤
      (2 * cornerRateConst4 c_0 c_γ C_H c_g00 c_obs) * ((h_corner (z 1) * v') * S_fn w) :=
    mul_le_mul_of_nonneg_right
      (by rw [hCrate_def]; linarith only [hCu_pos, hCv_pos, hK_obs_nn]) hvS_nn
  have hCK_le : (6 * K_obs) * (extMetricDerivSum4 g_ext B.c w * S_fn w) ≤
      (2 * cornerRateConst4 c_0 c_γ C_H c_g00 c_obs) * (extMetricDerivSum4 g_ext B.c w * S_fn w) :=
    mul_le_mul_of_nonneg_right
      (by rw [hCrate_def]; linarith only [hCu_pos, hCv_pos, hK_obs_nn]) hSigS_nn
  have h_sum_eq :
      (2 * cornerRateConst4 c_0 c_γ C_H c_g00 c_obs) * ((h_u (z 0) * u') * S_fn w) +
        (2 * cornerRateConst4 c_0 c_γ C_H c_g00 c_obs) * ((h_corner (z 1) * v') * S_fn w) +
        (2 * cornerRateConst4 c_0 c_γ C_H c_g00 c_obs) * (extMetricDerivSum4 g_ext B.c w * S_fn w) =
      2 * (cornerRateConst4 c_0 c_γ C_H c_g00 c_obs *
        (h_u (z 0) * u' + h_corner (z 1) * v' + extMetricDerivSum4 g_ext B.c w) * S_fn w) := by
    ring
  linarith only [h2S, hCu_le, hCv_le, hCK_le, h_sum_eq]

end CornerRateAndExitNull

/-! ### 5. 1D Vertical-Ray Grönwall Integration, `O(ε²)` vs `Ω(ε)` Tube Volume, and Null Exit Set -/

section CornerExitMeasureZero

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
  {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
  [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
  [MeasurableSpace S2] [BorelSpace S2]

lemma cornerRateConst4_pos {c_0 c_γ C_H c_g00 c_obs : ℝ}
    (hc_0 : 0 < c_0) (hc_γ : 0 < c_γ) (hC_H : 0 < C_H)
    (_hc_g00 : 0 < c_g00) (_hc_obs : 0 < c_obs) :
    0 < cornerRateConst4 c_0 c_γ C_H c_g00 c_obs := by
  unfold cornerRateConst4
  positivity

def cornerMomentumSum4
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (P : PositiveAreaDoubleNullCorner4 g T S2) (i : Fin P.k_charts)
    (q : Vec4) : ℝ :=
  let Φ := chartOverlapPhi4 hc0 B (cornerCollarChart4 P i)
  let P_u : ℝ :=
    ∑ α : Fin 4, ∑ γ' : Fin 4,
      pderiv4 0 (fun r => Φ r α) q * G_corner P i (Φ q) α γ' * W_u_corner (Φ q) γ'
  let P_L : ℝ :=
    ∑ α : Fin 4, ∑ γ' : Fin 4,
      pderiv4 0 (fun r => Φ r α) q * G_corner P i (Φ q) α γ' * W_L_corner P i (Φ q) γ'
  (-P_u - P_L + 1)

def ratVec2 (q0 q1 : ℚ) : Vec2 :=
  (q0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
  (q1 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

lemma ratVec2_apply_zero (q0 q1 : ℚ) : (ratVec2 q0 q1) 0 = (q0 : ℝ) := by
  simp [ratVec2]

lemma ratVec2_apply_one (q0 q1 : ℚ) : (ratVec2 q0 q1) 1 = (q1 : ℝ) := by
  simp [ratVec2]

def cornerPiece4
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (P : PositiveAreaDoubleNullCorner4 g T S2)
    (i : Fin P.k_charts) (t₁ : ℝ) (y₀ : Vec2) (r_a : ℝ) (k : ℕ) : Set Vec3 :=
  let c := cornerCollarChart4 P i
  let Φ := chartOverlapPhi4 hc0 B c
  let S_fn := cornerMomentumSum4 hc0 B P i
  let u₁ := (P.u_min + P.u_f) / 2
  let v₁ := -(P.δ₀ / 2)
  let M_k : ℝ := (k : ℝ) + 1
  {x ∈ Metric.ball (0 : Vec3) B.r |
    M_k⁻¹ ≤ B.f x - t₁ ∧
    IntegrableOn (fun τ : ℝ => extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 τ x))
      (Set.Ioo (-B.ε₀) (B.f x)) volume ∧
    (∫ τ in Set.Ioo (-B.ε₀) (B.f x),
      extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 τ x)) ≤ M_k ∧
    S_fn (joinTimeSpatial4 t₁ x) ≤ M_k ∧
    (∀ s ∈ Set.Ico t₁ (B.f x),
      joinTimeSpatial4 s x ∈ chartOverlapUnderGraphOpen4 hc0 B c ∧
      (Φ (joinTimeSpatial4 s x)) 0 ∈ Set.Ioo u₁ P.u_f ∧
      (Φ (joinTimeSpatial4 s x)) 1 ∈ Set.Ioo v₁ 0 ∧
      angProj4 (Φ (joinTimeSpatial4 s x)) ∈ Metric.ball y₀ r_a) ∧
    Tendsto (fun s => (Φ (joinTimeSpatial4 s x)) 0)
      (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds P.u_f) ∧
    Tendsto (fun s => (Φ (joinTimeSpatial4 s x)) 1)
      (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds 0)}

lemma volume_cornerPiece_eq_zero4
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (P : PositiveAreaDoubleNullCorner4 g T S2)
    (i : Fin P.k_charts) {t₁ : ℝ} (ht₁_lo : -B.ε₀ < t₁)
    (y₀ : Vec2) {r_a : ℝ} (hr_a : 0 < r_a)
    (hK_sub : Metric.closedBall y₀ (2 * r_a) ⊆ (P.e_chart i).target)
    (k : ℕ) :
    volume (cornerPiece4 hc0 B P i t₁ y₀ r_a k) = 0 := by
  let c := cornerCollarChart4 P i
  let hc_atl := cornerCollarChart4_mem_maximalAtlas P i
  let Φ := chartOverlapPhi4 hc0 B c
  let S_fn := cornerMomentumSum4 hc0 B P i
  let u₁ : ℝ := (P.u_min + P.u_f) / 2
  let v₁ : ℝ := -(P.δ₀ / 2)
  let M_k : ℝ := (k : ℝ) + 1
  let K_ang : Set Vec2 := Metric.closedBall y₀ (2 * r_a)
  let E := cornerPiece4 hc0 B P i t₁ y₀ r_a k
  have hM_k_ge1 : 1 ≤ M_k := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    dsimp [M_k]; linarith only [hk0]
  have hM_k_pos : 0 < M_k := lt_of_lt_of_le zero_lt_one hM_k_ge1
  have hu₁_lo : P.u_min < u₁ := by have h := P.hu_lt; dsimp [u₁]; linarith only [h]
  have hu₁_hi : u₁ < P.u_f := by have h := P.hu_lt; dsimp [u₁]; linarith only [h]
  have hv₁_lo : -P.δ₀ < v₁ := by have h := P.hδ₀_pos; dsimp [v₁]; linarith only [h]
  have hv₁_hi : v₁ < 0 := by have h := P.hδ₀_pos; dsimp [v₁]; linarith only [h]
  have hK_comp : IsCompact K_ang := isCompact_closedBall y₀ (2 * r_a)
  have hK_ne : K_ang.Nonempty := ⟨y₀, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨hU_open, _, _, _, _, hΦ_smooth, _, _⟩ := chartOverlapPhi4_properties hc0 B hc_atl
  obtain ⟨_, c_g00, _, c_gdet, c_obs, hc_g00, _, hc_gdet, hc_obs, hbox_coerc⟩ :=
    underGraph_metric_smooth_and_coercive hc0 B
  obtain ⟨c_0, c_γ, C_H, h_u, h_corner,
      hc_0, hc_0_le, hc_γ, hc_γ_le,
      hhu_cont, hhu_int, hhu_one,
      hhv_cont, hhv_int, hhv_one, hreg⟩ :=
    P.hcorner_regularity i v₁ u₁ K_ang hv₁_lo hv₁_hi hu₁_lo hu₁_hi hK_comp hK_ne hK_sub
  have hC_H_pos : 0 < C_H := lt_of_lt_of_le hc_0 hc_0_le
  let C_rate : ℝ := cornerRateConst4 c_0 c_γ C_H c_g00 c_obs
  have hCrate_pos : 0 < C_rate := cornerRateConst4_pos hc_0 hc_γ hC_H_pos hc_g00 hc_obs
  let I_u : ℝ := ∫ ξ in Set.Ioo u₁ P.u_f, h_u ξ
  let I_v : ℝ := ∫ ξ in Set.Ioo v₁ 0, h_corner ξ
  have hIu_nn : 0 ≤ I_u := setIntegral_nonneg measurableSet_Ioo
    fun ξ hξ => le_trans zero_le_one (hhu_one ξ hξ)
  have hIv_nn : 0 ≤ I_v := setIntegral_nonneg measurableSet_Ioo
    fun ξ hξ => le_trans zero_le_one (hhv_one ξ hξ)
  let S_max : ℝ := M_k * Real.exp (C_rate * (I_u + I_v + M_k))
  let K_vel : ℝ := S_max / (2 * c_0) + 1
  have hK_vel_pos : 0 < K_vel := by positivity
  -- 1. Uniform velocity & corner distance bound along every ray `x ∈ E`
  have hray_bound : ∀ x ∈ E, ∀ s ∈ Set.Ico t₁ (B.f x),
      P.u_f - (Φ (joinTimeSpatial4 s x)) 0 ≤ K_vel * (B.f x - s) ∧
      0 - (Φ (joinTimeSpatial4 s x)) 1 ≤ K_vel * (B.f x - s) := by
    intro x hx
    rcases hx with ⟨hx_ball, hgap, hint_x, hint_le, hS_init, hray_mem, hu_tend, hv_tend⟩
    have ht₁_lt_fx : t₁ < B.f x := by
      have hpos_inv : 0 < M_k⁻¹ := inv_pos.mpr hM_k_pos
      linarith only [hgap, hpos_inv]
    let u_ray : ℝ → ℝ := fun s => (Φ (joinTimeSpatial4 s x)) 0
    let v_ray : ℝ → ℝ := fun s => (Φ (joinTimeSpatial4 s x)) 1
    let u'_ray : ℝ → ℝ := fun s => pderiv4 0 (fun r => Φ r 0) (joinTimeSpatial4 s x)
    let v'_ray : ℝ → ℝ := fun s => pderiv4 0 (fun r => Φ r 1) (joinTimeSpatial4 s x)
    let S_ray : ℝ → ℝ := fun s => S_fn (joinTimeSpatial4 s x)
    let S'_ray : ℝ → ℝ := fun s => pderiv4 0 S_fn (joinTimeSpatial4 s x)
    have hjoin_cont : Continuous (fun s : ℝ => joinTimeSpatial4 s x) :=
      (hasDerivAt_joinTimeSpatial4 x 0).continuousAt |> fun _ => by
        have heq : (fun s : ℝ => joinTimeSpatial4 s x) =
            fun s : ℝ => joinTimeSpatial4 0 x + s • basisVec4 0 := by
          ext s μ; fin_cases μ <;> simp [joinTimeSpatial4, basisVec4_apply] <;> rfl
        rw [heq]; fun_prop
    have hΦ_coord_cd : ∀ (α : Fin 4) {w : Vec4},
        w ∈ chartOverlapUnderGraphOpen4 hc0 B c →
        ContDiffAt ℝ (⊤ : ℕ∞) (fun r => Φ r α) w := by
      intro α w hw
      exact (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffAt.comp w
        (hΦ_smooth.contDiffAt (hU_open.mem_nhds hw))
    have hu_hd : ∀ s ∈ Set.Ico t₁ (B.f x), HasDerivAt u_ray (u'_ray s) s := fun s hs =>
      hasDerivAt_comp_joinTimeSpatial4 x s
        ((hΦ_coord_cd 0 (hray_mem s hs).1).differentiableAt (by simp))
    have hv_hd : ∀ s ∈ Set.Ico t₁ (B.f x), HasDerivAt v_ray (v'_ray s) s := fun s hs =>
      hasDerivAt_comp_joinTimeSpatial4 x s
        ((hΦ_coord_cd 1 (hray_mem s hs).1).differentiableAt (by simp))
    have hu'_cont : ContinuousOn u'_ray (Set.Ico t₁ (B.f x)) := by
      intro s hs
      have hcd := contDiffAt_pderiv4_top4 (μ := 0) (hΦ_coord_cd 0 (hray_mem s hs).1)
      exact (ContinuousAt.comp (g := pderiv4 0 (fun r => Φ r 0))
        (f := fun s' : ℝ => joinTimeSpatial4 s' x)
        hcd.continuousAt hjoin_cont.continuousAt).continuousWithinAt
    -- Pointwise momentum inequality at every `s ∈ [t₁, B.f x)`
    have hpt : ∀ s ∈ Set.Ico t₁ (B.f x),
        0 < u'_ray s * v'_ray s ∧
        DifferentiableAt ℝ S_fn (joinTimeSpatial4 s x) ∧
        (0 < u'_ray s → 0 < v'_ray s →
          1 ≤ S_ray s ∧
          u'_ray s ≤ S_ray s / (2 * c_0) ∧
          v'_ray s ≤ S_ray s / (2 * c_0) ∧
          S'_ray s ≤
            C_rate * (h_u (u_ray s) * u'_ray s + h_corner (v_ray s) * v'_ray s +
              extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 s x)) * S_ray s) := by
      intro s hs
      obtain ⟨hw_ov, hu_mem, hv_mem, hang_ball⟩ := hray_mem s hs
      have hang_K : angProj4 (Φ (joinTimeSpatial4 s x)) ∈ K_ang :=
        Metric.closedBall_subset_closedBall (by linarith only [hr_a])
          (Metric.ball_subset_closedBall hang_ball)
      have hw_box : joinTimeSpatial4 s x ∈ underGraphBox4 B :=
        underGraphOpen4_subset_box B hw_ov.1
      have hbc := hbox_coerc (joinTimeSpatial4 s x) hw_box
      exact corner_momentum_sum_pderiv4_le hc0 B P i hc_0 hc_0_le hc_γ hc_γ_le hc_g00 hc_obs
        hw_ov ⟨hbc.1, hbc.2.2.2⟩ (hhu_one _ hu_mem) (hhv_one _ hv_mem)
        (hreg _ hu_mem _ hv_mem _ hang_K)
    have hu'_ne : ∀ s ∈ Set.Ico t₁ (B.f x), u'_ray s ≠ 0 :=
      fun s hs h0 => by have h := (hpt s hs).1; rw [h0, zero_mul] at h; exact lt_irrefl 0 h
    have hu_pos_all : ∀ s ∈ Set.Ico t₁ (B.f x), 0 < u'_ray s :=
      (pos_of_hasDerivAt_ne_zero_tendsto_gt4 ht₁_lt_fx hu_hd hu'_cont hu'_ne
        ((hray_mem t₁ ⟨le_rfl, ht₁_lt_fx⟩).2.1.2) hu_tend).1
    have hv_pos_all : ∀ s ∈ Set.Ico t₁ (B.f x), 0 < v'_ray s := fun s hs =>
      pos_of_mul_pos_right (hpt s hs).1 (hu_pos_all s hs).le
    -- Grönwall function `Ψ` on `[t₁, B.f x)`
    let g_sig : ℝ → ℝ := fun τ => extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 τ x)
    have hgsig_cont : ContinuousOn g_sig (Set.Ioo (-B.ε₀) (B.f x)) := by
      intro τ hτ
      have hw_ug : joinTimeSpatial4 τ x ∈ underGraphOpen4 B := by
        have hs_eq : spatialProj4 (joinTimeSpatial4 τ x) = x := by ext j; fin_cases j <;> rfl
        have h0_eq : (joinTimeSpatial4 τ x) 0 = τ := rfl
        exact ⟨hs_eq.symm ▸ hx_ball, h0_eq.symm ▸ hτ.1, by rw [h0_eq, hs_eq]; exact hτ.2⟩
      have hc_at := (continuousOn_extMetricDerivSum4 hc0 B).continuousAt
        ((isOpen_underGraphOpen4 B).mem_nhds hw_ug)
      exact (ContinuousAt.comp (g := extMetricDerivSum4 g_ext B.c)
        (f := fun τ' : ℝ => joinTimeSpatial4 τ' x)
        hc_at hjoin_cont.continuousAt).continuousWithinAt
    let Ψ : ℝ → ℝ := fun s =>
      Real.log (S_ray s) -
        C_rate * ((∫ ξ in (u_ray t₁)..(u_ray s), h_u ξ) +
          (∫ ξ in (v_ray t₁)..(v_ray s), h_corner ξ) +
          (∫ τ in t₁..s, g_sig τ))
    let Ψ' : ℝ → ℝ := fun s =>
      S'_ray s / S_ray s -
        C_rate * (h_u (u_ray s) * u'_ray s + h_corner (v_ray s) * v'_ray s + g_sig s)
    have hΨ_hd : ∀ s ∈ Set.Ico t₁ (B.f x), HasDerivAt Ψ (Ψ' s) s := by
      intro s hs
      obtain ⟨_, hSd, hmain⟩ := hpt s hs
      obtain ⟨hS_ge1, _, _, _⟩ := hmain (hu_pos_all s hs) (hv_pos_all s hs)
      have hS_hd : HasDerivAt S_ray (S'_ray s) s := hasDerivAt_comp_joinTimeSpatial4 x s hSd
      have hlog_hd : HasDerivAt (fun r => Real.log (S_ray r)) (S'_ray s / S_ray s) s :=
        hS_hd.log (lt_of_lt_of_le zero_lt_one hS_ge1).ne'
      have hu_t1 : u_ray t₁ ∈ Set.Ioo u₁ P.u_f := (hray_mem t₁ ⟨le_rfl, ht₁_lt_fx⟩).2.1
      have hu_s : u_ray s ∈ Set.Ioo u₁ P.u_f := (hray_mem s hs).2.1
      have hu_uIcc : Set.uIcc (u_ray t₁) (u_ray s) ⊆ Set.Ioo u₁ P.u_f := by
        intro r hr; rw [Set.mem_uIcc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_lt_of_le hu_t1.1 h1, lt_of_le_of_lt h2 hu_s.2⟩
        · exact ⟨lt_of_lt_of_le hu_s.1 h1, lt_of_le_of_lt h2 hu_t1.2⟩
      have hIu_hd : HasDerivAt (fun r => ∫ ξ in (u_ray t₁)..(u_ray r), h_u ξ)
          (h_u (u_ray s) * u'_ray s) s :=
        (hasDerivAt_intervalIntegral_of_continuousOn_open4 isOpen_Ioo hhu_cont
          hu_uIcc hu_s).comp s (hu_hd s hs)
      have hv_t1 : v_ray t₁ ∈ Set.Ioo v₁ 0 := (hray_mem t₁ ⟨le_rfl, ht₁_lt_fx⟩).2.2.1
      have hv_s : v_ray s ∈ Set.Ioo v₁ 0 := (hray_mem s hs).2.2.1
      have hv_uIcc : Set.uIcc (v_ray t₁) (v_ray s) ⊆ Set.Ioo v₁ 0 := by
        intro r hr; rw [Set.mem_uIcc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_lt_of_le hv_t1.1 h1, lt_of_le_of_lt h2 hv_s.2⟩
        · exact ⟨lt_of_lt_of_le hv_s.1 h1, lt_of_le_of_lt h2 hv_t1.2⟩
      have hIv_hd : HasDerivAt (fun r => ∫ ξ in (v_ray t₁)..(v_ray r), h_corner ξ)
          (h_corner (v_ray s) * v'_ray s) s :=
        (hasDerivAt_intervalIntegral_of_continuousOn_open4 isOpen_Ioo hhv_cont
          hv_uIcc hv_s).comp s (hv_hd s hs)
      have ht_s : s ∈ Set.Ioo (-B.ε₀) (B.f x) := ⟨lt_of_lt_of_le ht₁_lo hs.1, hs.2⟩
      have ht_uIcc : Set.uIcc t₁ s ⊆ Set.Ioo (-B.ε₀) (B.f x) := by
        intro r hr; rw [Set.mem_uIcc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_lt_of_le ht₁_lo h1, lt_of_le_of_lt h2 hs.2⟩
        · exact ⟨lt_of_lt_of_le ht_s.1 h1, lt_of_le_of_lt h2 ht₁_lt_fx⟩
      have hIsig_hd : HasDerivAt (fun r => ∫ τ in t₁..r, g_sig τ) (g_sig s) s :=
        hasDerivAt_intervalIntegral_of_continuousOn_open4 isOpen_Ioo hgsig_cont ht_uIcc ht_s
      exact hlog_hd.sub (((hIu_hd.add hIv_hd).add hIsig_hd).const_mul C_rate)
    have hΨ'_np : ∀ s ∈ Set.Ico t₁ (B.f x), Ψ' s ≤ 0 := by
      intro s hs
      obtain ⟨hS_ge1, _, _, hS'_le⟩ := (hpt s hs).2.2 (hu_pos_all s hs) (hv_pos_all s hs)
      have hS_pos : 0 < S_ray s := lt_of_lt_of_le zero_lt_one hS_ge1
      have hdiv : S'_ray s / S_ray s ≤
          C_rate * (h_u (u_ray s) * u'_ray s + h_corner (v_ray s) * v'_ray s + g_sig s) := by
        rw [div_le_iff₀ hS_pos]; exact hS'_le
      dsimp [Ψ']; linarith only [hdiv]
    have hS_le_Smax : ∀ s ∈ Set.Ico t₁ (B.f x), S_ray s ≤ S_max := by
      intro s hs
      have hΨ_le : Ψ s ≤ Ψ t₁ := le_of_hasDerivAt_nonpos4 hs.1
        (fun r hr => hΨ_hd r ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩)
        (fun r hr => hΨ'_np r ⟨hr.1.le, lt_trans hr.2 hs.2⟩)
      have hΨ_t1 : Ψ t₁ = Real.log (S_ray t₁) := by
        dsimp [Ψ]
        rw [intervalIntegral.integral_same, intervalIntegral.integral_same,
          intervalIntegral.integral_same]
        ring
      rw [hΨ_t1] at hΨ_le
      have hu_mono : u_ray t₁ ≤ u_ray s := by
        have hn := le_of_hasDerivAt_nonpos4 (f := fun r => -u_ray r) (f' := fun r => -u'_ray r)
          hs.1
          (fun r hr => (hu_hd r ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩).neg)
          (fun r hr => neg_nonpos.mpr (hu_pos_all r ⟨hr.1.le, lt_trans hr.2 hs.2⟩).le)
        linarith only [hn]
      have hv_mono : v_ray t₁ ≤ v_ray s := by
        have hn := le_of_hasDerivAt_nonpos4 (f := fun r => -v_ray r) (f' := fun r => -v'_ray r)
          hs.1
          (fun r hr => (hv_hd r ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩).neg)
          (fun r hr => neg_nonpos.mpr (hv_pos_all r ⟨hr.1.le, lt_trans hr.2 hs.2⟩).le)
        linarith only [hn]
      have hu_t1_mem := (hray_mem t₁ ⟨le_rfl, ht₁_lt_fx⟩).2.1
      have hu_s_mem := (hray_mem s hs).2.1
      have h1_int : (∫ ξ in (u_ray t₁)..(u_ray s), h_u ξ) ≤ I_u :=
        intervalIntegral_le_setIntegral_of_nonneg4 hu_mono measurableSet_Ioo
          (fun ξ hξ => ⟨lt_trans hu_t1_mem.1 hξ.1, lt_of_le_of_lt hξ.2 hu_s_mem.2⟩)
          hhu_int (fun ξ hξ => le_trans zero_le_one (hhu_one ξ hξ))
      have hv_t1_mem := (hray_mem t₁ ⟨le_rfl, ht₁_lt_fx⟩).2.2.1
      have hv_s_mem := (hray_mem s hs).2.2.1
      have h2_int : (∫ ξ in (v_ray t₁)..(v_ray s), h_corner ξ) ≤ I_v :=
        intervalIntegral_le_setIntegral_of_nonneg4 hv_mono measurableSet_Ioo
          (fun ξ hξ => ⟨lt_trans hv_t1_mem.1 hξ.1, lt_of_le_of_lt hξ.2 hv_s_mem.2⟩)
          hhv_int (fun ξ hξ => le_trans zero_le_one (hhv_one ξ hξ))
      have h3_int : (∫ τ in t₁..s, g_sig τ) ≤ M_k :=
        (intervalIntegral_le_setIntegral_of_nonneg4 hs.1 measurableSet_Ioo
          (fun τ hτ => ⟨lt_trans ht₁_lo hτ.1, lt_of_le_of_lt hτ.2 hs.2⟩)
          hint_x (fun τ _ => extMetricDerivSum4_nonneg g_ext B.c _)).trans hint_le
      have hSt1_pos : 0 < S_ray t₁ :=
        lt_of_lt_of_le zero_lt_one
          ((hpt t₁ ⟨le_rfl, ht₁_lt_fx⟩).2.2
            (hu_pos_all t₁ ⟨le_rfl, ht₁_lt_fx⟩)
            (hv_pos_all t₁ ⟨le_rfl, ht₁_lt_fx⟩)).1
      have hlog_St1 : Real.log (S_ray t₁) ≤ Real.log M_k :=
        Real.log_le_log hSt1_pos hS_init
      have hSs_pos : 0 < S_ray s :=
        lt_of_lt_of_le zero_lt_one ((hpt s hs).2.2 (hu_pos_all s hs) (hv_pos_all s hs)).1
      have hlog_Ss : Real.log (S_ray s) ≤ Real.log M_k + C_rate * (I_u + I_v + M_k) := by
        have hsum_le : C_rate * ((∫ ξ in (u_ray t₁)..(u_ray s), h_u ξ) +
            (∫ ξ in (v_ray t₁)..(v_ray s), h_corner ξ) + (∫ τ in t₁..s, g_sig τ)) ≤
            C_rate * (I_u + I_v + M_k) :=
          mul_le_mul_of_nonneg_left (by linarith only [h1_int, h2_int, h3_int]) hCrate_pos.le
        dsimp [Ψ] at hΨ_le
        linarith only [hΨ_le, hlog_St1, hsum_le]
      have hexp := Real.exp_le_exp.mpr hlog_Ss
      rw [Real.exp_log hSs_pos, Real.exp_add, Real.exp_log hM_k_pos] at hexp
      exact hexp
    have hu'_le_K : ∀ s ∈ Set.Ico t₁ (B.f x), u'_ray s ≤ K_vel := by
      intro s hs
      have h1 := ((hpt s hs).2.2 (hu_pos_all s hs) (hv_pos_all s hs)).2.1
      have h2 : S_ray s / (2 * c_0) ≤ S_max / (2 * c_0) :=
        div_le_div_of_nonneg_right (hS_le_Smax s hs) (by positivity)
      dsimp [K_vel]; linarith only [h1, h2]
    have hv'_le_K : ∀ s ∈ Set.Ico t₁ (B.f x), v'_ray s ≤ K_vel := by
      intro s hs
      have h1 := ((hpt s hs).2.2 (hu_pos_all s hs) (hv_pos_all s hs)).2.2.1
      have h2 : S_ray s / (2 * c_0) ≤ S_max / (2 * c_0) :=
        div_le_div_of_nonneg_right (hS_le_Smax s hs) (by positivity)
      dsimp [K_vel]; linarith only [h1, h2]
    intro s hs
    exact ⟨tendsto_sub_le_mul_of_hasDerivAt_le4 hu_hd hu'_le_K hu_tend hs,
      tendsto_sub_le_mul_of_hasDerivAt_le4 hv_hd hv'_le_K hv_tend hs⟩
  -- 2. Volume density upper bound `≤ 2 * C_H ^ 2` and `O(ε²)` vs `Ω(ε)` open-tube contradiction
  have hdens_ub : ∀ z : Vec4,
      z 0 ∈ Set.Ioo u₁ P.u_f → z 1 ∈ Set.Ioo v₁ 0 → angProj4 z ∈ K_ang →
      chartVolumeDensity g.toPseudoRiemannianMetric c z ≤ 2 * C_H ^ 2 := by
    intro z hz0 hz1 hzy
    have hz_t : z ∈ c.target :=
      ⟨⟨lt_trans hu₁_lo hz0.1, hz0.2⟩, ⟨lt_trans hv₁_lo hz1.1, hz1.2⟩, hK_sub hzy⟩
    obtain ⟨hΩ_lb, hΩ_ub, hγ_c, _⟩ := hreg (z 0) hz0 (z 1) hz1 (angProj4 z) hzy
    have h00_ub : γ_corner P i z 0 0 ≤ C_H := by
      have h := (hγ_c (EuclideanSpace.single 0 (1 : ℝ))).2
      rw [norm_single_vec2_eq_one 0, one_pow, mul_one] at h; exact h
    have h11_ub : γ_corner P i z 1 1 ≤ C_H := by
      have h := (hγ_c (EuclideanSpace.single 1 (1 : ℝ))).2
      rw [norm_single_vec2_eq_one 1, one_pow, mul_one] at h; exact h
    have h11_lb : 0 ≤ γ_corner P i z 1 1 := by
      have h := (hγ_c (EuclideanSpace.single 1 (1 : ℝ))).1
      rw [norm_single_vec2_eq_one 1, one_pow, mul_one] at h
      exact le_trans hc_γ.le h
    have hdetγ_pos : 0 < γ_corner P i z 0 0 * γ_corner P i z 1 1 - (γ_corner P i z 0 1) ^ 2 :=
      γ_corner_det_pos P i hz_t
    have hdetγ_ub :
        γ_corner P i z 0 0 * γ_corner P i z 1 1 - (γ_corner P i z 0 1) ^ 2 ≤ C_H ^ 2 := by
      have hm := mul_le_mul h00_ub h11_ub h11_lb hC_H_pos.le
      have hsq := sq_nonneg (γ_corner P i z 0 1)
      have heq : C_H * C_H = C_H ^ 2 := by ring
      linarith only [hm, hsq, heq]
    have hΩ_pos : 0 < Ω_corner P i z := lt_of_lt_of_le hc_0 hΩ_lb
    have hΩ_sq_ub : (Ω_corner P i z) ^ 2 ≤ C_H ^ 2 :=
      pow_le_pow_left₀ hΩ_pos.le hΩ_ub 2
    unfold chartVolumeDensity
    rw [← chartGram_cornerCollarChart4 P i hz_t]
    have hdet_eq : (G_corner P i z).det =
        -4 * (Ω_corner P i z) ^ 2 *
          (γ_corner P i z 0 0 * γ_corner P i z 1 1 - (γ_corner P i z 0 1) ^ 2) :=
      sphericalDoubleNullMat4_det_eq _ _ _ (γ_corner_symm P i z 1 0)
    rw [hdet_eq]
    have habs_eq : |-4 * (Ω_corner P i z) ^ 2 *
        (γ_corner P i z 0 0 * γ_corner P i z 1 1 - (γ_corner P i z 0 1) ^ 2)| =
        4 * (Ω_corner P i z) ^ 2 *
          (γ_corner P i z 0 0 * γ_corner P i z 1 1 - (γ_corner P i z 0 1) ^ 2) := by
      have hneg : -4 * (Ω_corner P i z) ^ 2 *
          (γ_corner P i z 0 0 * γ_corner P i z 1 1 - (γ_corner P i z 0 1) ^ 2) ≤ 0 := by
        have hp : 0 ≤ 4 * (Ω_corner P i z) ^ 2 *
            (γ_corner P i z 0 0 * γ_corner P i z 1 1 - (γ_corner P i z 0 1) ^ 2) :=
          mul_nonneg (by positivity) hdetγ_pos.le
        linarith only [hp]
      rw [abs_of_nonpos hneg]; ring
    rw [habs_eq]
    have hrhs_nn : 0 ≤ 2 * C_H ^ 2 := by positivity
    rw [← Real.sqrt_sq hrhs_nn]
    apply Real.sqrt_le_sqrt
    have hm := mul_le_mul hΩ_sq_ub hdetγ_ub hdetγ_pos.le (by positivity)
    have heq : (2 * C_H ^ 2) ^ 2 = 4 * (C_H ^ 2 * C_H ^ 2) := by ring
    have heq2 : 4 * (Ω_corner P i z) ^ 2 *
        (γ_corner P i z 0 0 * γ_corner P i z 1 1 - (γ_corner P i z 0 1) ^ 2) =
        4 * ((Ω_corner P i z) ^ 2 *
          (γ_corner P i z 0 0 * γ_corner P i z 1 1 - (γ_corner P i z 0 1) ^ 2)) := by ring
    linarith only [hm, heq, heq2]
  -- Compare `Ω(ε)` lower bound and `O(ε²)` upper bound for every `0 < ε < ε_max`
  let ε_max : ℝ := min M_k⁻¹ (min ((P.u_f - u₁) / (2 * K_vel)) ((-v₁) / (2 * K_vel)))
  have hε_max_pos : 0 < ε_max := by
    have h1 : 0 < M_k⁻¹ := inv_pos.mpr hM_k_pos
    have h2 : 0 < (P.u_f - u₁) / (2 * K_vel) := div_pos (sub_pos.mpr hu₁_hi) (by positivity)
    have h3 : 0 < (-v₁) / (2 * K_vel) := div_pos (neg_pos.mpr hv₁_hi) (by positivity)
    exact lt_min h1 (lt_min h2 h3)
  have hE_fin : volume E < ⊤ :=
    lt_of_le_of_lt
      (measure_mono (fun x hx => Metric.ball_subset_closedBall hx.1))
      (isCompact_closedBall (0 : Vec3) B.r).measure_lt_top
  have hvol_eps : ∀ ε : ℝ, 0 < ε → ε < ε_max →
      Real.sqrt c_gdet * (volume E).toReal ≤ (8 * C_H ^ 2 * K_vel ^ 2 * r_a ^ 2) * ε := by
    intro ε hε_pos hε_lt
    have hε_gap : ε < M_k⁻¹ := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hε_u : K_vel * ε < P.u_f - u₁ := by
      have h := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
      rw [lt_div_iff₀ (by positivity)] at h
      have hpu : 0 < P.u_f - u₁ := sub_pos.mpr hu₁_hi
      have heq : ε * (2 * K_vel) = 2 * (K_vel * ε) := by ring
      have hke_pos : 0 < K_vel * ε := mul_pos hK_vel_pos hε_pos
      linarith only [h, hpu, heq, hke_pos]
    have hε_v : K_vel * ε < -v₁ := by
      have h := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))
      rw [lt_div_iff₀ (by positivity)] at h
      have hpv : 0 < -v₁ := neg_pos.mpr hv₁_hi
      have heq : ε * (2 * K_vel) = 2 * (K_vel * ε) := by ring
      have hke_pos : 0 < K_vel * ε := mul_pos hK_vel_pos hε_pos
      linarith only [h, hpv, heq, hke_pos]
    let a_box : Fin 4 → ℝ := ![P.u_f - K_vel * ε, -K_vel * ε, y₀ 0 - r_a, y₀ 1 - r_a]
    let b_box : Fin 4 → ℝ := ![P.u_f, 0, y₀ 0 + r_a, y₀ 1 + r_a]
    let Box_z : Set Vec4 := {z : Vec4 | ∀ μ : Fin 4, z μ ∈ Set.Ioo (a_box μ) (b_box μ)}
    have hBox_open : IsOpen Box_z := by
      have heq : Box_z = ⋂ μ : Fin 4,
          (EuclideanSpace.proj (𝕜 := ℝ) μ) ⁻¹' Set.Ioo (a_box μ) (b_box μ) := by
        ext z; simp [Box_z]
      rw [heq]
      exact isOpen_iInter_of_finite fun μ =>
        isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) μ).continuous
    let U_tube : Set Vec4 := chartOverlapUnderGraphOpen4 hc0 B c ∩ (Φ ⁻¹' Box_z)
    have hUtube_open : IsOpen U_tube :=
      hΦ_smooth.continuousOn.isOpen_inter_preimage hU_open hBox_open
    have hUtube_ug : U_tube ⊆ underGraphOpen4 B := fun _ hw => hw.1.1
    have hUtube_e2 : ∀ w ∈ U_tube,
        (pullbackChart4 hc0 B.c B.hc_atlas (underGraphDefaultPoint4 B)).symm w ∈ c.source :=
      fun _ hw => hw.1.2
    have hslice : ∀ x ∈ E, ∀ t ∈ Set.Ioo (B.f x - ε) (B.f x),
        joinTimeSpatial4 t x ∈ U_tube := by
      intro x hx t ht
      rcases hx with ⟨hx_b, hgap, hx_i, hx_le, hx_S, hray_m, hx_ut, hx_vt⟩
      have ht_ico : t ∈ Set.Ico t₁ (B.f x) :=
        ⟨by linarith only [hgap, hε_gap, ht.1], ht.2⟩
      obtain ⟨hw_ov, hu_m, hv_m, hang_m⟩ := hray_m t ht_ico
      obtain ⟨hu_bd, hv_bd⟩ := hray_bound x
        ⟨hx_b, hgap, hx_i, hx_le, hx_S, hray_m, hx_ut, hx_vt⟩ t ht_ico
      refine ⟨hw_ov, ?_⟩
      intro μ
      have hke_lt : K_vel * (B.f x - t) < K_vel * ε :=
        mul_lt_mul_of_pos_left (by linarith only [ht.1]) hK_vel_pos
      fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one,
        show (⟨2, by decide⟩ : Fin 4) = 2 from rfl,
        show (⟨3, by decide⟩ : Fin 4) = 3 from rfl] <;>
        dsimp [a_box, b_box]
      · exact ⟨by linarith only [hu_bd, hke_lt], hu_m.2⟩
      · exact ⟨by linarith only [hv_bd, hke_lt], hv_m.2⟩
      · have hd : |(Φ (joinTimeSpatial4 t x)) 2 - y₀ 0| < r_a := by
          have h1 : |(Φ (joinTimeSpatial4 t x)) 2 - y₀ 0| ≤
              ‖angProj4 (Φ (joinTimeSpatial4 t x)) - y₀‖ := by
            rw [← Real.norm_eq_abs]
            exact PiLp.norm_apply_le (angProj4 (Φ (joinTimeSpatial4 t x)) - y₀) 0
          exact lt_of_le_of_lt h1 (Metric.mem_ball.mp hang_m)
        rw [abs_lt] at hd
        exact ⟨by linarith only [hd.1], by linarith only [hd.2]⟩
      · have hd : |(Φ (joinTimeSpatial4 t x)) 3 - y₀ 1| < r_a := by
          have h1 : |(Φ (joinTimeSpatial4 t x)) 3 - y₀ 1| ≤
              ‖angProj4 (Φ (joinTimeSpatial4 t x)) - y₀‖ := by
            rw [← Real.norm_eq_abs]
            exact PiLp.norm_apply_le (angProj4 (Φ (joinTimeSpatial4 t x)) - y₀) 1
          exact lt_of_le_of_lt h1 (Metric.mem_ball.mp hang_m)
        rw [abs_lt] at hd
        exact ⟨by linarith only [hd.1], by linarith only [hd.2]⟩
    have hlb := openTube_verticalSlice_volume_lower_bound4 B hUtube_open hUtube_ug
      (fun w hw => (hbox_coerc w hw).2.2.1) hslice
    have hcmp := openTube_chartVolume_compare4 hc0 B hc_atl hUtube_open hUtube_ug hUtube_e2
    have himg_sub : Φ '' U_tube ⊆ Box_z := by rintro _ ⟨w, hw, rfl⟩; exact hw.2
    have hBox_sub_reg : ∀ z ∈ Box_z,
        z 0 ∈ Set.Ioo u₁ P.u_f ∧ z 1 ∈ Set.Ioo v₁ 0 ∧ angProj4 z ∈ K_ang := by
      intro z hz
      have hz0 := hz 0; have hz1 := hz 1; have hz2 := hz 2; have hz3 := hz 3
      dsimp [a_box, b_box] at hz0 hz1 hz2 hz3
      refine ⟨⟨by linarith only [hz0.1, hε_u], hz0.2⟩,
        ⟨by linarith only [hz1.1, hε_v], hz1.2⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, PiLp.norm_eq_of_L2]
      have hr2_nn : 0 ≤ 2 * r_a := by positivity
      rw [← Real.sqrt_sq hr2_nn]
      apply Real.sqrt_le_sqrt
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h2_abs : |angProj4 z 0 - y₀ 0| ≤ r_a := by
        have ha : angProj4 z 0 = z 2 := rfl
        rw [ha, abs_le]; exact ⟨by linarith only [hz2.1], by linarith only [hz2.2]⟩
      have h3_abs : |angProj4 z 1 - y₀ 1| ≤ r_a := by
        have ha : angProj4 z 1 = z 3 := rfl
        rw [ha, abs_le]; exact ⟨by linarith only [hz3.1], by linarith only [hz3.2]⟩
      have hsq2 : (angProj4 z 0 - y₀ 0) ^ 2 ≤ r_a ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2_abs 2
      have hsq3 : (angProj4 z 1 - y₀ 1) ^ 2 ≤ r_a ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3_abs 2
      have h4 : (2 * r_a) ^ 2 = 4 * r_a ^ 2 := by ring
      have hra2 : 0 ≤ r_a ^ 2 := sq_nonneg r_a
      linarith only [hsq2, hsq3, h4, hra2]
    have hub : (∫⁻ z in Φ '' U_tube,
        ENNReal.ofReal (chartVolumeDensity g.toPseudoRiemannianMetric c z) ∂volume) ≤
        ENNReal.ofReal ((8 * C_H ^ 2 * K_vel ^ 2 * r_a ^ 2) * ε ^ 2) := by
      calc (∫⁻ z in Φ '' U_tube,
            ENNReal.ofReal (chartVolumeDensity g.toPseudoRiemannianMetric c z) ∂volume)
          ≤ ∫⁻ z in Box_z,
              ENNReal.ofReal (chartVolumeDensity g.toPseudoRiemannianMetric c z) ∂volume :=
            MeasureTheory.lintegral_mono_set himg_sub
        _ ≤ ∫⁻ _ in Box_z, ENNReal.ofReal (2 * C_H ^ 2) ∂volume := by
            refine setLIntegral_mono' hBox_open.measurableSet fun z hz => ?_
            obtain ⟨hz0, hz1, hzy⟩ := hBox_sub_reg z hz
            exact ENNReal.ofReal_le_ofReal (hdens_ub z hz0 hz1 hzy)
        _ = ENNReal.ofReal (2 * C_H ^ 2) * volume Box_z := by
            rw [setLIntegral_const, mul_comm]
        _ = ENNReal.ofReal ((8 * C_H ^ 2 * K_vel ^ 2 * r_a ^ 2) * ε ^ 2) := by
            rw [volume_vec4_box_eq4 a_box b_box, Fin.prod_univ_four]
            dsimp [a_box, b_box]
            have hke_nn : 0 ≤ K_vel * ε := by positivity
            have hra_nn : 0 ≤ 2 * r_a := by positivity
            have he0 : P.u_f - (P.u_f - K_vel * ε) = K_vel * ε := by ring
            have he1 : 0 - -K_vel * ε = K_vel * ε := by ring
            have he2 : y₀ 0 + r_a - (y₀ 0 - r_a) = 2 * r_a := by ring
            have he3 : y₀ 1 + r_a - (y₀ 1 - r_a) = 2 * r_a := by ring
            rw [he0, he1, he2, he3,
              ← ENNReal.ofReal_mul hke_nn,
              ← ENNReal.ofReal_mul (mul_nonneg hke_nn hke_nn),
              ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hke_nn hke_nn) hra_nn),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hall : ENNReal.ofReal (Real.sqrt c_gdet) * (ENNReal.ofReal ε * volume E) ≤
        ENNReal.ofReal ((8 * C_H ^ 2 * K_vel ^ 2 * r_a ^ 2) * ε ^ 2) :=
      hlb.trans (hcmp.le.trans hub)
    have hlhs_eq : ENNReal.ofReal (Real.sqrt c_gdet) * (ENNReal.ofReal ε * volume E) =
        ENNReal.ofReal (Real.sqrt c_gdet * ε * (volume E).toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hE_fin.ne]
      rw [← ENNReal.ofReal_mul hε_pos.le,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg c_gdet), ← mul_assoc]
    rw [hlhs_eq] at hall
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hall
    have hdiv : Real.sqrt c_gdet * (volume E).toReal * ε ≤
        ((8 * C_H ^ 2 * K_vel ^ 2 * r_a ^ 2) * ε) * ε := by
      have he1 : Real.sqrt c_gdet * (volume E).toReal * ε =
          Real.sqrt c_gdet * ε * (volume E).toReal := by ring
      have he2 : ((8 * C_H ^ 2 * K_vel ^ 2 * r_a ^ 2) * ε) * ε =
          (8 * C_H ^ 2 * K_vel ^ 2 * r_a ^ 2) * ε ^ 2 := by ring
      linarith only [hreal, he1, he2]
    exact le_of_mul_le_mul_right hdiv hε_pos
  -- Send `ε → 0⁺` to conclude `volume E = 0`
  have htoReal_zero : (volume E).toReal = 0 := by
    by_contra hne
    have hpos : 0 < (volume E).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    have hlhs_pos : 0 < Real.sqrt c_gdet * (volume E).toReal :=
      mul_pos (Real.sqrt_pos.mpr hc_gdet) hpos
    let M_coeff : ℝ := 8 * C_H ^ 2 * K_vel ^ 2 * r_a ^ 2 + 1
    have hM_pos : 0 < M_coeff := by positivity
    let ε_pick : ℝ := min (ε_max / 2) ((Real.sqrt c_gdet * (volume E).toReal) / (2 * M_coeff))
    have hε_pick_pos : 0 < ε_pick :=
      lt_min (half_pos hε_max_pos) (div_pos hlhs_pos (by positivity))
    have hε_pick_lt : ε_pick < ε_max :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_max_pos)
    have hbd := hvol_eps ε_pick hε_pick_pos hε_pick_lt
    have hbd2 : (8 * C_H ^ 2 * K_vel ^ 2 * r_a ^ 2) * ε_pick <
        M_coeff * ε_pick :=
      mul_lt_mul_of_pos_right (lt_add_one (8 * C_H ^ 2 * K_vel ^ 2 * r_a ^ 2)) hε_pick_pos
    have hbd3 : M_coeff * ε_pick ≤ (Real.sqrt c_gdet * (volume E).toReal) / 2 := by
      have hle : ε_pick ≤ (Real.sqrt c_gdet * (volume E).toReal) / (2 * M_coeff) :=
        min_le_right _ _
      calc M_coeff * ε_pick
          ≤ M_coeff * ((Real.sqrt c_gdet * (volume E).toReal) / (2 * M_coeff)) :=
            mul_le_mul_of_nonneg_left hle hM_pos.le
        _ = (Real.sqrt c_gdet * (volume E).toReal) / 2 := by field_simp
    linarith only [hbd, hbd2, hbd3, hlhs_pos]
  exact (ENNReal.toReal_eq_zero_iff (volume E)).mp htoReal_zero |>.resolve_right hE_fin.ne

open scoped Classical in
/-- **Part 2 — Two-Sided `L¹`-Singular Symmetry-Free `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`)
Positive-Area Double-Null Corner Obstruction**:
For every `(1 : ℝ≥0∞) ≤ s` (including the critical endpoint `s = 1`), every compact connected
smooth 2-manifold `S2`, every `P : PositiveAreaDoubleNullCorner4 g T S2`, every proper
`C⁰ ∩ W^{1,s}_loc` extension `(M_ext, g_ext, ι)`, and every adapted Lipschitz under-graph future
boundary chart `B : UnderGraphBoundaryChart4 g T g_ext ι`,
`volume (positiveAreaCornerExitSet4 B P) = 0`. -/
public theorem volume_positiveAreaCornerExitSet4_eq_zero
    {s : ℝ≥0∞} (hs : (1 : ℝ≥0∞) ≤ s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0W1pLocExtension4 s g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (P : PositiveAreaDoubleNullCorner4 g T S2) :
    volume (positiveAreaCornerExitSet4 B P) = 0 := by
  have hc0 : IsProperC0Extension4 g g_ext ι := h_ext.toProperC0
  have hae := ae_spatial_ray_extMetricDerivSum_integrable_of_one_le hs h_ext B
  let BadRays : Set Vec3 :=
    {x : Vec3 | ¬ (x ∈ Metric.ball (0 : Vec3) B.r →
      IntegrableOn (fun t : ℝ => extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 t x))
        (Set.Ioo (-B.ε₀) (B.f x)) (volume : Measure ℝ))}
  have hbad_zero : volume BadRays = 0 := ae_iff.mp hae
  let Idx := Fin P.k_charts × ℚ × ℚ × ℚ × ℚ × ℕ
  let pieceIdx : Idx → Set Vec3 := fun ⟨i, qt₁, q0, q1, qr, k⟩ =>
    if -B.ε₀ < (qt₁ : ℝ) ∧ 0 < (qr : ℝ) ∧
        Metric.closedBall (ratVec2 q0 q1) (2 * (qr : ℝ)) ⊆ (P.e_chart i).target then
      cornerPiece4 hc0 B P i (qt₁ : ℝ) (ratVec2 q0 q1) (qr : ℝ) k
    else ∅
  have hpiece_zero : ∀ idx : Idx, volume (pieceIdx idx) = 0 := by
    rintro ⟨i, qt₁, q0, q1, qr, k⟩
    dsimp only [pieceIdx]
    split_ifs with h
    · exact volume_cornerPiece_eq_zero4 hc0 B P i h.1 (ratVec2 q0 q1) h.2.1 h.2.2 k
    · exact measure_empty
  have hunion_zero : volume (⋃ idx : Idx, pieceIdx idx) = 0 :=
    measure_iUnion_null hpiece_zero
  have hsub : positiveAreaCornerExitSet4 B P ⊆ BadRays ∪ (⋃ idx : Idx, pieceIdx idx) := by
    intro x hx
    by_cases hbad : x ∈ BadRays
    · exact Or.inl hbad
    · right
      have hx_int : IntegrableOn
          (fun τ : ℝ => extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 τ x))
          (Set.Ioo (-B.ε₀) (B.f x)) volume :=
        (not_not.mp hbad) hx.1
      rcases hx with ⟨hx_ball, t₀, ϑ_lim, γ_exit, ht₀_lo, ht₀_hi, hγ_mem, hv_lim, hu_lim, hϑ_lim⟩
      let q_def := underGraphDefaultPoint4 B
      let cp := pullbackChart4 hc0 B.c B.hc_atlas q_def
      have hγ_eq_cp : ∀ s ∈ Set.Ico t₀ (B.f x),
          joinTimeSpatial4 s x ∈ underGraphOpen4 B ∧
          γ_exit s = cp.symm (joinTimeSpatial4 s x) := by
        intro s hs
        have hw_ug : joinTimeSpatial4 s x ∈ underGraphOpen4 B := by
          have hs_eq : spatialProj4 (joinTimeSpatial4 s x) = x := by ext j; fin_cases j <;> rfl
          have h0_eq : (joinTimeSpatial4 s x) 0 = s := rfl
          exact ⟨hs_eq.symm ▸ hx_ball, h0_eq.symm ▸ lt_of_lt_of_le ht₀_lo hs.1,
            by rw [h0_eq, hs_eq]; exact hs.2⟩
        have hw_cp : joinTimeSpatial4 s x ∈ cp.target := by
          have hw_eta : joinTimeSpatial4 ((joinTimeSpatial4 s x) 0)
              (spatialProj4 (joinTimeSpatial4 s x)) = joinTimeSpatial4 s x :=
            joinTimeSpatial4_eta_local _
          refine ⟨underGraphBox4_subset_target B (underGraphOpen4_subset_box B hw_ug), ?_⟩
          rw [Set.mem_preimage, ← hw_eta]
          exact B.hunder_range _ hw_ug.1 _ ⟨hw_ug.2.1, hw_ug.2.2⟩
        have hι_cp : ι (cp.symm (joinTimeSpatial4 s x)) = B.c.symm (joinTimeSpatial4 s x) :=
          pullbackChart4_symm_ι hc0 B.c B.hc_atlas q_def hw_cp
        exact ⟨hw_ug, hc0.injective ((hγ_mem s hs).2.trans hι_cp.symm)⟩
      -- Pick sphere chart `i` and rational ball around `y_lim = P.e_chart i ϑ_lim`
      have hϑ_univ : ϑ_lim ∈ (⋃ j : Fin P.k_charts, (P.e_chart j).source) := by
        rw [P.he_cover]; trivial
      obtain ⟨i, hϑ_src⟩ := Set.mem_iUnion.mp hϑ_univ
      let y_lim : Vec2 := P.e_chart i ϑ_lim
      have hy_lim_t : y_lim ∈ (P.e_chart i).target := (P.e_chart i).map_source hϑ_src
      obtain ⟨R, hR_pos, hR_sub⟩ :=
        Metric.nhds_basis_closedBall.mem_iff.mp ((P.e_chart i).open_target.mem_nhds hy_lim_t)
      obtain ⟨qr, hqr_pos_rat, hqr_lt⟩ :=
        exists_rat_btwn (show (0 : ℝ) < R / 3 by positivity)
      have hqr_pos : (0 : ℝ) < (qr : ℝ) := by exact_mod_cast hqr_pos_rat
      obtain ⟨q0, hq0_lo, hq0_hi⟩ := exists_rat_btwn
        (show y_lim 0 - (qr : ℝ) / 2 < y_lim 0 + (qr : ℝ) / 2 by linarith only [hqr_pos])
      obtain ⟨q1, hq1_lo, hq1_hi⟩ := exists_rat_btwn
        (show y_lim 1 - (qr : ℝ) / 2 < y_lim 1 + (qr : ℝ) / 2 by linarith only [hqr_pos])
      have hy_in_ball : y_lim ∈ Metric.ball (ratVec2 q0 q1) (qr : ℝ) := by
        rw [Metric.mem_ball]
        have hsq : dist y_lim (ratVec2 q0 q1) ^ 2 < (qr : ℝ) ^ 2 := by
          rw [dist_eq_norm, PiLp.norm_eq_of_L2,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
            ratVec2_apply_zero, ratVec2_apply_one]
          have hd0 : |y_lim 0 - (q0 : ℝ)| < (qr : ℝ) / 2 :=
            abs_lt.mpr ⟨by linarith only [hq0_hi], by linarith only [hq0_lo]⟩
          have hd1 : |y_lim 1 - (q1 : ℝ)| < (qr : ℝ) / 2 :=
            abs_lt.mpr ⟨by linarith only [hq1_hi], by linarith only [hq1_lo]⟩
          have hs0 : (y_lim 0 - (q0 : ℝ)) ^ 2 < ((qr : ℝ) / 2) ^ 2 := by
            rw [← sq_abs]; exact pow_lt_pow_left₀ hd0 (abs_nonneg _) two_ne_zero
          have hs1 : (y_lim 1 - (q1 : ℝ)) ^ 2 < ((qr : ℝ) / 2) ^ 2 := by
            rw [← sq_abs]; exact pow_lt_pow_left₀ hd1 (abs_nonneg _) two_ne_zero
          have hhalf : ((qr : ℝ) / 2) ^ 2 + ((qr : ℝ) / 2) ^ 2 < (qr : ℝ) ^ 2 := by
            have hq2 : 0 < (qr : ℝ) ^ 2 := sq_pos_of_pos hqr_pos
            have heq : ((qr : ℝ) / 2) ^ 2 + ((qr : ℝ) / 2) ^ 2 = (qr : ℝ) ^ 2 / 2 := by ring
            linarith only [hq2, heq]
          linarith only [hs0, hs1, hhalf]
        exact lt_of_pow_lt_pow_left₀ 2 hqr_pos.le hsq
      have hK_sub : Metric.closedBall (ratVec2 q0 q1) (2 * (qr : ℝ)) ⊆ (P.e_chart i).target := by
        refine Set.Subset.trans (fun y hy => ?_) hR_sub
        rw [Metric.mem_closedBall] at hy ⊢
        have hd_lim : dist (ratVec2 q0 q1) y_lim < (qr : ℝ) := by
          rw [dist_comm]; exact Metric.mem_ball.mp hy_in_ball
        have htri := dist_triangle y (ratVec2 q0 q1) y_lim
        linarith only [htri, hy, hd_lim, hqr_lt]
      -- Extract uniform tail interval `[qt₁, B.f x)`
      let u₁ : ℝ := (P.u_min + P.u_f) / 2
      let v₁ : ℝ := -(P.δ₀ / 2)
      have hu₁_hi : u₁ < P.u_f := by dsimp [u₁]; linarith [P.hu_lt]
      have hv₁_hi : v₁ < 0 := by dsimp [v₁]; linarith [P.hδ₀_pos]
      have hev_u : ∀ᶠ s in nhdsWithin (B.f x) (Set.Iio (B.f x)),
          u₁ < P.u_coord (γ_exit s) := hu_lim.eventually (Ioi_mem_nhds hu₁_hi)
      have hev_v : ∀ᶠ s in nhdsWithin (B.f x) (Set.Iio (B.f x)),
          v₁ < P.v_coord (γ_exit s) := hv_lim.eventually (Ioi_mem_nhds hv₁_hi)
      have hev_ϑ : ∀ᶠ s in nhdsWithin (B.f x) (Set.Iio (B.f x)),
          P.ϑ_coord (γ_exit s) ∈ (P.e_chart i).source :=
        hϑ_lim.eventually ((P.e_chart i).open_source.mem_nhds hϑ_src)
      have hy_tend : Tendsto (fun s => P.e_chart i (P.ϑ_coord (γ_exit s)))
          (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds y_lim) :=
        (((P.e_chart i).continuousOn.continuousAt
          ((P.e_chart i).open_source.mem_nhds hϑ_src)).tendsto).comp hϑ_lim
      have hev_y : ∀ᶠ s in nhdsWithin (B.f x) (Set.Iio (B.f x)),
          P.e_chart i (P.ϑ_coord (γ_exit s)) ∈ Metric.ball (ratVec2 q0 q1) (qr : ℝ) :=
        hy_tend.eventually (Metric.isOpen_ball.mem_nhds hy_in_ball)
      obtain ⟨δ, hδ_pos, hδ_tail⟩ := Metric.mem_nhdsWithin_iff.mp
        (hev_u.and (hev_v.and (hev_ϑ.and hev_y)))
      obtain ⟨qt₁, hqt₁_lo, hqt₁_hi⟩ := exists_rat_btwn
        (show max t₀ (B.f x - δ) < B.f x from max_lt ht₀_hi (by linarith only [hδ_pos]))
      have ht₁_gt_t0 : t₀ < (qt₁ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hqt₁_lo
      have ht₁_gt_δ : B.f x - δ < (qt₁ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hqt₁_lo
      have ht₁_gt_ε : -B.ε₀ < (qt₁ : ℝ) := lt_trans ht₀_lo ht₁_gt_t0
      let c := cornerCollarChart4 P i
      let Φ := chartOverlapPhi4 hc0 B c
      let S_fn := cornerMomentumSum4 hc0 B P i
      have hray_tail : ∀ s ∈ Set.Ico (qt₁ : ℝ) (B.f x),
          joinTimeSpatial4 s x ∈ chartOverlapUnderGraphOpen4 hc0 B c ∧
          (Φ (joinTimeSpatial4 s x)) 0 = P.u_coord (γ_exit s) ∧
          (Φ (joinTimeSpatial4 s x)) 1 = P.v_coord (γ_exit s) ∧
          (Φ (joinTimeSpatial4 s x)) 0 ∈ Set.Ioo u₁ P.u_f ∧
          (Φ (joinTimeSpatial4 s x)) 1 ∈ Set.Ioo v₁ 0 ∧
          angProj4 (Φ (joinTimeSpatial4 s x)) ∈ Metric.ball (ratVec2 q0 q1) (qr : ℝ) := by
        intro s hs
        have hs_t0 : s ∈ Set.Ico t₀ (B.f x) := ⟨(lt_of_lt_of_le ht₁_gt_t0 hs.1).le, hs.2⟩
        obtain ⟨hw_ug, hγ_cp⟩ := hγ_eq_cp s hs_t0
        have hcol : γ_exit s ∈ P.collarSet := (hγ_mem s hs_t0).1
        have hdist : dist s (B.f x) < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
          linarith only [hs.1, ht₁_gt_δ]
        obtain ⟨hu_gt, hv_gt, hϑ_in, hy_in⟩ := hδ_tail ⟨hdist, hs.2⟩
        have hcp_src : cp.symm (joinTimeSpatial4 s x) ∈ c.source := by
          rw [← hγ_cp]; exact ⟨hcol, hϑ_in⟩
        have hΦ_eq : Φ (joinTimeSpatial4 s x) = c (γ_exit s) := by
          dsimp [Φ, chartOverlapPhi4]; rw [← hγ_cp]
        have hΦ0 : (Φ (joinTimeSpatial4 s x)) 0 = P.u_coord (γ_exit s) := by
          rw [hΦ_eq]; rfl
        have hΦ1 : (Φ (joinTimeSpatial4 s x)) 1 = P.v_coord (γ_exit s) := by
          rw [hΦ_eq]; rfl
        have hang_eq : angProj4 (Φ (joinTimeSpatial4 s x)) =
            P.e_chart i (P.ϑ_coord (γ_exit s)) := by
          rw [hΦ_eq]; exact angProj4_mkCollarVec4 _ _ _
        obtain ⟨hu_col, hv_col, _⟩ := P.hΦ_right_inv (γ_exit s) hcol
        exact ⟨⟨hw_ug, hcp_src⟩, hΦ0, hΦ1, ⟨hΦ0 ▸ hu_gt, hΦ0 ▸ hu_col.2⟩,
          ⟨hΦ1 ▸ hv_gt, hΦ1 ▸ hv_col.2⟩, hang_eq ▸ hy_in⟩
      -- Choose `k : ℕ` bounding gap, integral, and initial `S_fn`
      let I_sig : ℝ :=
        ∫ τ in Set.Ioo (-B.ε₀) (B.f x), extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 τ x)
      obtain ⟨k, hk_gt⟩ := exists_nat_gt
        (max (B.f x - (qt₁ : ℝ))⁻¹ (max I_sig (S_fn (joinTimeSpatial4 (qt₁ : ℝ) x))))
      let M_k : ℝ := (k : ℝ) + 1
      have hk_lt_Mk : (k : ℝ) < M_k := by dsimp [M_k]; linarith
      have hmax_lt : max (B.f x - (qt₁ : ℝ))⁻¹
          (max I_sig (S_fn (joinTimeSpatial4 (qt₁ : ℝ) x))) < M_k := lt_trans hk_gt hk_lt_Mk
      have hgap_k : M_k⁻¹ ≤ B.f x - (qt₁ : ℝ) := by
        have hpos_diff : 0 < B.f x - (qt₁ : ℝ) := sub_pos.mpr hqt₁_hi
        have hinv_lt : (B.f x - (qt₁ : ℝ))⁻¹ < M_k :=
          lt_of_le_of_lt (le_max_left _ _) hmax_lt
        exact (inv_le_comm₀ (lt_trans (inv_pos.mpr hpos_diff) hinv_lt) hpos_diff).mpr hinv_lt.le
      have hIsig_le : I_sig ≤ M_k :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hmax_lt.le
      have hS_init_le : S_fn (joinTimeSpatial4 (qt₁ : ℝ) x) ≤ M_k :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hmax_lt.le
      have hev_t1 : ∀ᶠ s in nhdsWithin (B.f x) (Set.Iio (B.f x)),
          s ∈ Set.Ico (qt₁ : ℝ) (B.f x) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hqt₁_hi), self_mem_nhdsWithin]
          with s hs1 hs2
        exact ⟨hs1.le, hs2⟩
      have hu_tend_Φ : Tendsto (fun s => (Φ (joinTimeSpatial4 s x)) 0)
          (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds P.u_f) :=
        hu_lim.congr' (by filter_upwards [hev_t1] with s hs; exact (hray_tail s hs).2.1.symm)
      have hv_tend_Φ : Tendsto (fun s => (Φ (joinTimeSpatial4 s x)) 1)
          (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds 0) :=
        hv_lim.congr' (by filter_upwards [hev_t1] with s hs; exact (hray_tail s hs).2.2.1.symm)
      refine Set.mem_iUnion.mpr ⟨(i, qt₁, q0, q1, qr, k), ?_⟩
      have hcond : -B.ε₀ < (qt₁ : ℝ) ∧ 0 < (qr : ℝ) ∧
          Metric.closedBall (ratVec2 q0 q1) (2 * (qr : ℝ)) ⊆ (P.e_chart i).target :=
        ⟨ht₁_gt_ε, hqr_pos, hK_sub⟩
      dsimp only [pieceIdx]
      simp only [hcond]
      exact ⟨hx_ball, hgap_k, hx_int, hIsig_le, hS_init_le,
        fun s hs => ⟨(hray_tail s hs).1, (hray_tail s hs).2.2.2.1,
          (hray_tail s hs).2.2.2.2.1, (hray_tail s hs).2.2.2.2.2⟩,
        hu_tend_Φ, hv_tend_Φ⟩
  exact measure_mono_null hsub (measure_union_null hbad_zero hunion_zero)

end CornerExitMeasureZero

end TruthMines.Results.MultiSectorBlackHoleInextendibility
