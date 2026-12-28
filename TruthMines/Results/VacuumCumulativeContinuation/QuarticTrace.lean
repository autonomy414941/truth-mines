module

public import TruthMines.Results.VacuumCumulativeContinuation.BallSobolev
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The critical fourth-power trace estimate with explicit radius dependence -/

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

theorem op_spatial {x : Vec3} {a : ℝ} (h : ∀ i, |pderiv3 i f x| ≤ a) :
    ‖fderiv ℝ f x‖ ≤ 3*a := by
  have ha := (abs_nonneg _).trans (h 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)
  rw [Real.norm_eq_abs,eval_spatial]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : J, ‖y‖ * a :=
      Finset.sum_le_sum fun i _ => bound_mul (vec_coord y i) (h i)
    _ = _ := by simp;ring

theorem fourth_derivative {S : Vec3 → ℝ} {x : Vec3} (hd : DifferentiableAt ℝ S x)
    (hx : S x = f x ^ 2) (he : ∀ i, |pderiv3 i S x| ≤ 2*f x*G x) :
    ‖fderiv ℝ (fun y => S y ^ 2) x‖ ≤ 12*(f x ^ 3*G x) := by
  have h i : |pderiv3 i (fun y => S y ^ 2) x| ≤ 4*(f x ^ 3*G x) := by
    have hr := hd.hasFDerivAt.mul hd.hasFDerivAt
    unfold pderiv3
    simp only [sq]
    change |fderiv ℝ (S * S) x (basisVec3 i)| ≤ _
    rw [hr.fderiv,← two_smul ℝ,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,hx,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*f x^2)]
    exact (mul_le_mul_of_nonneg_left (he i) (by positivity)).trans_eq (by ring)
  exact (op_spatial h).trans_eq (by ring)

private theorem critical_root {L z C : ℝ} (hl : 0 ≤ L) (hz : 0 ≤ z)
    (h : L ^ 2 ≤ C * (L * z) ^ (3/2:ℝ)) : L ≤ C^2 * z^3 := by
  rcases hl.eq_or_lt with hh | hh
  · rw [← hh]; positivity
  have hi := pow_le_pow_left₀ (sq_nonneg _) h 2
  rw [mul_pow,← Real.rpow_mul_natCast (mul_nonneg hl hz),
    show (3/2:ℝ)*(↑(2:ℕ)) = ↑(3:ℕ) by norm_num,Real.rpow_natCast] at hi
  apply le_of_mul_le_mul_left _ (pow_pos hh 3)
  linarith only [hi]

def traceScale (t a d : ℝ) := 36*d + 3*(-t)⁻¹*a

theorem SquareGradient.trace (h : SquareGradient U t f G) (ht : t < 0)
    {a d : ℝ} (ha : (body t).ltwo f ≤ a) (hd : (body t).ltwo G ≤ d) :
    areaFourth t f ≤ euclideanConstant * traceScale t a d ^ 2 := by
  obtain ⟨S,hs,he⟩ := h.equation
  let F (x : Vec3) := S x ^ 2
  let L := (body t).ltwo (fun x => f x ^ 3)
  let Z := traceScale t a d
  have hf : ContDiffOn ℝ 1 F U := hs.pow 2
  have eq (x : Vec3) (hx : x ∈ ballAt t) : F x = f x ^ 4 := by
    unfold F;rw [(he x hx).1];ring
  have hr := neg_pos.mpr ht
  have hn := ((body t).ltwo_nn _).trans ha
  have hm := ((body t).ltwo_nn _).trans hd
  have hz : 0 ≤ Z := by unfold Z traceScale;positivity
  have hl : 0 ≤ L := (body t).ltwo_nn _
  have h₁ := (CompactIntegral.Upper.product (h.cont.pow 3) h.major
    (le_refl L) hd).scale_by (by norm_num : (0:ℝ) ≤ 36)
  have h₂ := (CompactIntegral.Upper.product (h.cont.pow 3) h.cont
    (le_refl L) ha).scale_by (by positivity : 0 ≤ 3*(-t)⁻¹)
  have hi : (body t).Upper (layerCost (-t) F) (L * Z) := by
    rw [show L * Z = 36 * (L*d) + 3*(-t)⁻¹ * (L*a) by unfold Z traceScale;ring]
    refine (h₁.add h₂).compare ((layer_cont _ h.domain hf).mono h.inside) (fun x hx => ?_)
    have hdS := (hs.contDiffAt (h.domain.mem_nhds (h.inside hx))).differentiableAt one_ne_zero
    have hdF : ‖fderiv ℝ F x‖ ≤ 12*(f x ^ 3*G x) :=
      fourth_derivative hdS (he x hx).1 (he x hx).2
    unfold layerCost
    rw [eq x hx]
    linarith only [hdF]
  have hlo : 0 ≤ (body t).total (layerCost (-t) F) :=
    (body t).pos fun x _ => by unfold layerCost F;positivity
  have hsob := ball_sobolev ht h.domain h.inside h.cont h.nonneg hf eq (fun _ => sq_nonneg _)
  have hL : L ≤ euclideanConstant^2 * Z^3 := by
    refine critical_root hl hz ?_
    unfold L
    rw [(body t).ltwo_sq]
    exact hsob.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hlo hi.bound (by norm_num)) euclidean_nonneg)
  have hc := euclidean_nonneg
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have heq : areaPower t f 4 = (body t).total (spatialDiv (radial t F)) := by
    rw [radial_integral h.domain ht h.inside hf]
    exact (skin t).congr fun om _ => (eq _ (restrict_mem ht om)).symm
  rw [heq]
  have hb := (hi.compare ((spatial_cont h.domain (radial_reg t hf)).mono h.inside)
    (fun x hx => by
      have hdF := (hf.contDiffAt (h.domain.mem_nhds (h.inside hx))).differentiableAt one_ne_zero
      have hb (i : J) : |pderiv3 i F x| ≤ ‖fderiv ℝ F x‖ := by
        simpa [pderiv3,basisVec3] using (fderiv ℝ F x).le_opNorm (basisVec3 i)
      exact (radial_bound ht hx hdF hb).trans_eq (by unfold layerCost;ring))).bound
  exact hb.trans ((mul_le_mul_of_nonneg_right hL hz).trans_eq (by change _ = (_*Z^2)^2;ring))

end TruthMines.Results.VacuumCumulativeContinuation
