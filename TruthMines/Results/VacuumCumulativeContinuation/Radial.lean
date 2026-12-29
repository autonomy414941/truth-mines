module

public import TruthMines.Results.VacuumCumulativeContinuation.SideCost
public import TruthMines.Results.VacuumCumulativeContinuation.Kato
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Radial divergence and the boundary integral on a ball -/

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

theorem vec_sq (x : Vec3) : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2]

theorem vec_coord (x : Vec3) (i : J) : |x i| ≤ ‖x‖ := by
  have h := Finset.single_le_sum (f := fun k => x k ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [vec_sq] at h
  exact le_of_sq_le_sq ((sq_abs _).trans_le h) (norm_nonneg _)

def radial (t : ℝ) (f : Vec3 → ℝ) (i : J) (x : Vec3) := x i / (-t) * f x
def spatialDiv (F : J → Vec3 → ℝ) (x : Vec3) := ∑ i, pderiv3 i (F i) x

theorem spatial_cont (hu : IsOpen U) {F : J → Vec3 → ℝ} (hf : ∀ i, ContDiffOn ℝ 1 (F i) U) :
    ContinuousOn (spatialDiv F) U := by
  unfold spatialDiv
  exact continuousOn_finsetSum _ fun i _ =>
    ((hf i).continuousOn_fderiv_of_isOpen hu le_rfl).clm_apply continuousOn_const

theorem radial_reg (t : ℝ) (hf : ContDiffOn ℝ 1 f U) (i : J) :
    ContDiffOn ℝ 1 (radial t f i) U :=
  (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.contDiffOn).div_const (-t)).mul hf

theorem spatial_integral (hu : IsOpen U) (ht : t < 0) (hs : ballAt t ⊆ U)
    {F : J → Vec3 → ℝ} (hf : ∀ i, ContDiffOn ℝ 1 (F i) U) :
    (body t).total (spatialDiv F) =
      (skin t).total (fun om => ∑ i, (om : Vec3) i * restrictSide t (F i) om) := by
  rw [body_eq,skin_eq]
  exact integral_closedBall_div3_eq_toSphere hu (neg_pos.mpr ht) hs hf

theorem radial_integral (hu : IsOpen U) (ht : t < 0) (hs : ballAt t ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) :
    (body t).total (spatialDiv (radial t f)) =
      (skin t).total (restrictSide t f) := by
  rw [spatial_integral hu ht hs (radial_reg t hf)]
  refine (skin t).congr fun om _ => ?_
  have hh (i : J) : ((-t) • (om : Vec3)) i / (-t) = (om : Vec3) i :=
    mul_div_cancel_left₀ _ (neg_ne_zero.mpr ht.ne)
  simp only [restrictSide,radial,hh,← mul_assoc,← sq,← Finset.sum_mul,vec_sq]
  simp

theorem radial_derivative (t : ℝ) {x : Vec3} (hd : DifferentiableAt ℝ f x) (i : J) :
    pderiv3 i (radial t f i) x = (-t)⁻¹ * f x + x i / (-t) * pderiv3 i f x := by
  have hr : HasFDerivAt (fun y : Vec3 => y i / (-t))
      (((-t)⁻¹) • (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)) x := by
    convert (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt
      (x := x)).const_smul ((-t)⁻¹)) using 1
    ext y; simp [div_eq_inv_mul]
  have hf := hr.mul hd.hasFDerivAt
  unfold pderiv3
  change fderiv ℝ ((fun y : Vec3 => y i / (-t)) * f) x (basisVec3 i) = _
  rw [hf.fderiv]
  change x i / (-t) * (fderiv ℝ f x (basisVec3 i)) +
    f x * ((-t)⁻¹ * (basisVec3 i i)) = _
  simp [basisVec3,EuclideanSpace.single]
  ring

theorem radial_bound (ht : t < 0) {x : Vec3} (hx : x ∈ ballAt t)
    (hd : DifferentiableAt ℝ f x) {A : ℝ} (he : ∀ i, |pderiv3 i f x| ≤ A) :
    spatialDiv (radial t f) x ≤ (3*(-t)⁻¹) * f x + 3*A := by
  have hn : ‖x‖ ≤ -t := by simpa [ballAt] using hx
  have h (i : J) : pderiv3 i (radial t f i) x ≤ (-t)⁻¹ * f x + A := by
    rw [radial_derivative t hd]
    refine add_le_add le_rfl ((le_abs_self _).trans ?_)
    have hm : |x i / (-t)| ≤ 1 := by
      rw [abs_div,abs_of_pos (neg_pos.mpr ht),div_le_one (neg_pos.mpr ht)]
      exact (vec_coord _ _).trans hn
    exact (bound_mul hm (he i)).trans_eq (one_mul _)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq ?_
  simp
  ring

end TruthMines.Results.VacuumCumulativeContinuation
