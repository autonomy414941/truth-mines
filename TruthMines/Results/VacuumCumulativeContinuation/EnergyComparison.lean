module

public import TruthMines.Results.VacuumCumulativeContinuation.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The lower-order cost of the signed correction -/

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
variable {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
  {R Λ t : ℝ} {Φ : V → M} {g : Sym2Field4} {p : V}

def fourth (t : ℝ) (f : Vec3 → ℝ) := (body t).ltwo (fun x => f x ^ 2)
def quartic (g : Sym2Field4) (t : ℝ) := fourth t (curv g 0 t)
def quarticB (g : Sym2Field4) (t : ℝ) := fourth t (fieldB g t)

theorem fourth_nn (t : ℝ) (f : Vec3 → ℝ) : 0 ≤ fourth t f := Real.sqrt_nonneg _

theorem weighted_energy (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) (j : ℕ) :
    let g := dev.pullbackMetric Φ
    (body t).total (fun x => curv g j t x ^ 2 * weight g t x) = energy g j t ^ 2 := by
  intro g
  rw [energy_sq W ht,body_eq]
  refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
  unfold curv g
  rw [curv_sq W (cone_pt ht hx)]
  rfl

theorem unweighted (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) (j : ℕ) :
    let g := dev.pullbackMetric Φ
    (body t).ltwo (curv g j t) ≤ Λ * energy g j t := by
  intro g
  have hl : 0 < Λ := by linarith
  have hc := curv_cont W ht j
  refine le_of_sq_le_sq ?_ (mul_nonneg hl.le (energy_nn _ _ _))
  rw [(body t).ltwo_sq,mul_pow,← weighted_energy W ht j,← (body t).mul]
  refine (body t).mono (hc.pow 2) (((hc.pow 2).mul (weight_cont W ht)).const_mul _) ?_
  intro x hx
  have hw : 1 ≤ Λ^2 * weight g t x := (inv_le_iff_one_le_mul₀' (by positivity)).mp
    (mass_bounds hΛ W (cone_pt ht hx)).1
  exact (le_mul_of_one_le_left (sq_nonneg (curv g j t x)) hw).trans_eq (by ring)

theorem cube_bound {f : Vec3 → ℝ} {a b : ℝ} (hf : ContinuousOn f (ballAt t))
    (ha : (body t).ltwo f ≤ a) (hb : fourth t f ≤ b) :
    (body t).Upper (fun x => f x ^ 3) (a*b) := by
  have hc := CompactIntegral.Upper.product hf (hf.pow 2) ha hb
  exact hc.compare (hf.pow 3) (fun _ _ => le_of_eq (by ring))

theorem low_eq (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    let g := dev.pullbackMetric Φ
    low g t = (1/16) * energy g 0 t ^ 2 := by
  intro g
  rw [← weighted_energy W ht 0,← (body t).mul]
  refine (body t).congr fun x hx => ?_
  rw [normal_density W (slice_sub W ht hx)]
  unfold curv
  rw [curv_sq W (cone_pt ht hx), (window_region dev W).base_size (slice_sub W ht hx)]
  unfold weight
  ring

theorem correction_le (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) {a : ℝ}
    (ha : (body t).ltwo (curv (dev.pullbackMetric Φ) 0 t) ≤ a) :
    let g := dev.pullbackMetric Φ
    |improved g t - (1/16) * energy g 1 t ^ 2| ≤ 216*Λ^2 * (a * quartic g t) := by
  intro g
  let f (x : Vec3) := densitize g (corrected g) 0 (point t x)
  let k (x : Vec3) := (1/16) * (curv g 1 t x ^ 2 * weight g t x)
  have h := window_region dev W
  have hf : ContinuousOn f (ballAt t) := on_slice W ht
    (densitized_regular W (fun _ hp => h.corrected_regular hp) 0).continuousOn
  have hk : ContinuousOn k (ballAt t) :=
    (((curv_cont W ht 1).pow 2).mul (weight_cont W ht)).const_mul _
  have he : (body t).total (fun x => f x + -k x) =
      improved g t - (1/16)*energy g 1 t ^ 2 := by
    rw [(body t).add hf (show ContinuousOn (fun x => -k x) _ from hk.neg),(body t).neg]
    unfold k
    rw [(body t).mul,weighted_energy W ht,sub_eq_add_neg]
    rfl
  rw [← he]
  have hh := (cube_bound (curv_cont W ht 0) ha le_rfl).scale_by
    (by positivity : 0 ≤ 216*Λ^2)
  apply hh.compare_abs (f := fun x => f x + -k x) (hf.add hk.neg)
  intro x hx
  have hp := slice_sub W ht hx
  let q := point t x
  have eq : f x + -k x = mass g q * 2 * cubic (modes g q) := by
    unfold f k curv weight
    rw [normal_density W hp,curv_sq W (cone_pt ht hx),h.first_size hp]
    simp only [corrected,correction,ite_true]
    unfold q
    ring
  rw [eq,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ mass g q from Real.sqrt_nonneg _)]
  have hw := (mass_bounds hΛ W (cone_pt ht hx)).2
  have hm := mul_le_mul hw (h.cap_X hp).cubic_le (abs_nonneg _) (sq_nonneg Λ)
  norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold curv g q
  linarith only [hm]

end TruthMines.Results.VacuumCumulativeContinuation
