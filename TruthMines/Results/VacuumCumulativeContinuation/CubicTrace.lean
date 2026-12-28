module

public import TruthMines.Results.VacuumCumulativeContinuation.Radial
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Interior control of the trace of a cube without differentiating the norm at zero -/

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

private theorem cube_derivative {S : Vec3 → ℝ} {x : Vec3} (hd : DifferentiableAt ℝ S x)
    (hx : S x = f x ^ 2) (hf : 0 ≤ f x) (i : J)
    (he : |pderiv3 i S x| ≤ 2 * f x * G x) :
    |pderiv3 i (fun y => S y ^ (3/2:ℝ)) x| ≤ 3 * (f x ^ 2 * G x) := by
  have hr := hd.hasFDerivAt.rpow_const (p := 3/2) (Or.inr (by norm_num))
  unfold pderiv3 at *
  rw [hr.fderiv]
  change |((3/2:ℝ) * S x ^ ((3/2:ℝ)-1)) * fderiv ℝ S x (basisVec3 i)| ≤ _
  rw [show (3/2:ℝ)-1 = 1/2 by norm_num,← Real.sqrt_eq_rpow,hx,
    Real.sqrt_sq hf,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (3/2:ℝ)*f x)]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

private theorem cube_eq {a x : ℝ} (hx : 0 ≤ x) (ha : a = x ^ 2) :
    a ^ (3/2:ℝ) = x ^ 3 := by
  rw [ha,← Real.rpow_natCast_mul hx]
  norm_num

theorem SquareGradient.cubic_trace (h : SquareGradient U t f G) (ht : t < 0)
    {a d : ℝ} (ha : (body t).ltwo f ≤ a) (hd : (body t).ltwo G ≤ d) :
    areaPower t f 3 ≤ 3 * (-t)⁻¹ * (a * fourth t f) + 9 * (fourth t f * d) := by
  obtain ⟨S,hs,he⟩ := h.equation
  let F (x : Vec3) := S x ^ (3/2:ℝ)
  have hr : ContDiffOn ℝ 1 F U :=
    hs.rpow_const_of_le (m := 1) (by norm_num)
  have eq (x : Vec3) (hx : x ∈ ballAt t) : F x = f x ^ 3 :=
    cube_eq (h.nonneg x hx) (he x hx).1
  have ht' := neg_pos.mpr ht
  have hi : areaPower t f 3 = (body t).total (spatialDiv (radial t F)) := by
    rw [radial_integral h.domain ht h.inside hr]
    exact (skin t).congr fun om _ => (eq _ (restrict_mem ht om)).symm
  rw [hi]
  have h1 := (cube_bound h.cont ha le_rfl).scale_by (by positivity : 0 ≤ 3*(-t)⁻¹)
  have h2 := (CompactIntegral.Upper.product
    (show ContinuousOn (fun x => f x ^ 2) (ballAt t) from h.cont.pow 2) h.major
      (le_refl (fourth t f)) hd).scale_by (by norm_num : (0:ℝ) ≤ 9)
  refine ((h1.add h2).compare ((spatial_cont h.domain (radial_reg t hr)).mono h.inside)
    (fun x hx => ?_)).bound
  have hp := h.domain.mem_nhds (h.inside hx)
  have hdS := (hs.contDiffAt hp).differentiableAt one_ne_zero
  have hdF := (hr.contDiffAt hp).differentiableAt one_ne_zero
  refine (radial_bound ht hx hdF
    (fun i => cube_derivative hdS (he x hx).1 (h.nonneg x hx) i ((he x hx).2 i))).trans_eq ?_
  rw [eq x hx]
  ring

end TruthMines.Results.VacuumCumulativeContinuation
