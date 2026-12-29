module

public import TruthMines.Results.VacuumCumulativeContinuation.BackwardKato
public import TruthMines.Results.VacuumCumulativeContinuation.FourthNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Uniform spatial estimates for backward averaging on a truncated cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {t : ℝ} {U : Set Vec3} {f G : Vec3 → ℝ}

abbrev diskVol := unitClosedBallVol3
def averageCost := 1 + diskVol
def sampleBall (s : ℝ) (f : Vec3 → ℝ) (x : Vec3) := ∫ y in disk, f (x + s • y)

theorem disk_pos : 0 < diskVol := unitClosedBallVol3_pos

theorem cost_pos : 0 < averageCost := add_pos one_pos disk_pos

theorem disk_const (a : ℝ) : (∫ _y in disk, a) = diskVol * a := by
  rw [setIntegral_const,smul_eq_mul]; rfl

theorem swap_balls {a b : ℝ} {F : Vec3 → Vec3 → ℝ}
    (hf : ContinuousOn (Function.uncurry F)
      (Metric.closedBall (0 : Vec3) a ×ˢ Metric.closedBall 0 b)) :
    (∫ x in Metric.closedBall (0 : Vec3) a, ∫ y in Metric.closedBall 0 b, F x y) =
      ∫ y in Metric.closedBall 0 b, ∫ x in Metric.closedBall (0 : Vec3) a, F x y := by
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hf.integrableOn_compact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem swap_time {a r : ℝ} (hr : 0 ≤ r) {F : Vec3 → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry F) (Metric.closedBall (0 : Vec3) a ×ˢ Icc 0 r)) :
    (∫ x in Metric.closedBall (0 : Vec3) a, ∫ s in (0:ℝ)..r, F x s) =
      ∫ s in (0:ℝ)..r, ∫ x in Metric.closedBall (0 : Vec3) a, F x s := by
  simp_rw [intervalIntegral.integral_of_le hr,← integral_Icc_eq_integral_Ioc]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hf.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)

variable {s a : ℝ}

theorem affine_square {c b u : ℝ} {x : Vec3} (hb : 0 < b)
    (hf : ContinuousOn f (ballAt u)) (ha : (body u).ltwo f ≤ a)
    (hm : MapsTo (fun y => x+b • y) (Metric.closedBall (0 : Vec3) c) (ballAt u)) :
    b ^ 3 * (∫ y in Metric.closedBall (0 : Vec3) c, f (x+b • y) ^ 2) ≤ a ^ 2 := by
  let T (y : Vec3) := x+b • y
  let D := Metric.closedBall (0 : Vec3) c
  have hi : InjOn T D := fun y _ z _ he =>
    smul_right_injective _ hb.ne' (add_left_cancel he)
  have hd (y : Vec3) (_ : y ∈ D) :
      HasFDerivWithinAt T (b • ContinuousLinearMap.id ℝ Vec3) D y :=
    ((b • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt.const_add x).hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall
    hd hi (fun z => f z ^ 2)
  have hdet : |(b • ContinuousLinearMap.id ℝ Vec3).det| = b ^ 3 := by
    change |LinearMap.det (b • LinearMap.id : Vec3 →ₗ[ℝ] Vec3)| = _
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,abs_of_pos (by positivity)]
    simp [Vec3]
  simp only [hdet,smul_eq_mul] at he
  rw [integral_const_mul] at he
  have h := (CompactIntegral.Upper.square hf ha).bound
  rw [body_eq] at h
  exact he.symm.trans_le ((setIntegral_mono_set
    ((hf.pow 2).integrableOn_compact (isCompact_closedBall _ _))
    (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall (image_subset_iff.mpr hm))).trans h)

theorem sample_cont (hs : 0 ≤ s) (hf : ContinuousOn f (ballAt (t-s))) :
    ContinuousOn (sampleBall s f) (ballAt t) :=
  continuousOn_setIntegral_closedBall (F := fun z => f (z.1+s • z.2))
    (isCompact_closedBall _ _) 0 1 (hf.comp (by fun_prop)
      (fun _ h => in_segment hs h.1 h.2))

theorem sample_bound (hs : 0 < s) (hf : ContinuousOn f (ballAt (t-s)))
    (ha : (body (t-s)).ltwo f ≤ a) {x : Vec3} (hx : x ∈ ballAt t) :
    sampleBall s f x ≤ averageCost * a * s ^ (-3/2:ℝ) := by
  have hv := disk_pos
  have hn := ((body _).ltwo_nn _).trans ha
  have hm : MapsTo (fun y => x+s • y) disk (ballAt (t-s)) :=
    fun _ hy => in_segment hs.le hx hy
  have h₁ := closedBall_l1_le_sqrt_vol_mul_l2 0 zero_le_one (hf.comp (by fun_prop) hm)
  have h₂ := affine_square hs hf ha hm
  have hc : Real.sqrt diskVol ≤ averageCost := by
    unfold averageCost
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg diskVol]⟩
  rw [mul_assoc]
  refine h₁.trans (mul_le_mul hc ?_ (Real.sqrt_nonneg _) cost_pos.le)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,← Real.rpow_mul_natCast hs.le,show (-3/2:ℝ)*(↑(2:ℕ)) = -(↑(3:ℕ)) by norm_num,
    Real.rpow_neg hs.le,Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact h₂

end TruthMines.Results.VacuumCumulativeContinuation
