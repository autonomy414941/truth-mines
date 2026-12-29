module
public import TruthMines.Results.MyersPerryRigidity.ConnectionDifferential
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Metric differentiation and Lie derivatives on pairs of smooth fields. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace LC
variable {m : Sym2Field5} {U : Set Vec5} {X Y Z : VecField5} {x : Vec5}

def bracket (X Y : VecField5) (x : Vec5) :=
  fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)

def inner (m : Sym2Field5) (X Y : VecField5) (x : Vec5) :=
  bilinForm5 (m x) (X x) (Y x)

def lie (m : Sym2Field5) (Z : VecField5) : Sym2Field5 :=
  fun x => of (lieDerivMetric5 Z m x)

theorem lie_apply (m : Sym2Field5) (Z : VecField5) (x u v : Vec5) :
    bilinForm5 (lie m Z x) u v = ∑ i, ∑ j, u i * v j * lieDerivMetric5 Z m x i j := by
  unfold bilinForm5 lie
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [of_apply]
  ring

theorem lie_metric (h : Patch m U) (hx : x ∈ U) (hz : DifferentiableAt ℝ Z x) (u v : Vec5) :
    bilinForm5 (lie m Z x) u v =
      bilinForm5 (m x) (nabla m Z x u) v + bilinForm5 (m x) (nabla m Z x v) u :=
  (lie_apply m Z x u v).trans (deformation h hx hz u v)

theorem smooth_inner (hm : ∀ i j, ContDiffOn ℝ ∞ (fun y => m y i j) U)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) :
    ContDiffOn ℝ ∞ (inner m X Y) U := by
  unfold inner bilinForm5
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((hm i j).mul (smoothComponent5 hX i)).mul (smoothComponent5 hY j)

theorem regular {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {F : Vec5 → B}
    (ho : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ F U) :
    DifferentiableAt ℝ F x := (hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)

theorem smooth_bracket (ho : IsOpen U) (hX : ContDiffOn ℝ ∞ X U)
    (hY : ContDiffOn ℝ ∞ Y U) : ContDiffOn ℝ ∞ (bracket X Y) U :=
  ((hY.fderiv_of_isOpen ho (by simp)).clm_apply hX).sub
    ((hX.fderiv_of_isOpen ho (by simp)).clm_apply hY)

theorem inner_deriv (ho : IsOpen U) (hx : x ∈ U)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun y => m y i j) U)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) (w : Vec5) :
    fderiv ℝ (inner m X Y) x w =
      (∑ i, ∑ j, fderiv ℝ (fun y => m y i j) x w * X x i * Y x j) +
      bilinForm5 (m x) (fderiv ℝ X x w) (Y x) + bilinForm5 (m x) (X x) (fderiv ℝ Y x w) := by
  let c := fun s : ℝ => x + s • w
  have h₀ : c 0 = x := by simp [c]
  have hc : HasDerivAt c w 0 := by
    simpa only [c,one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x)
  have hy : c 0 ∈ U := h₀.symm ▸ hx
  have hd := (regular ho hy (smooth_inner hm hX hY)).hasFDerivAt.comp_hasDerivAt 0 hc
  have he : HasDerivAt (inner m X Y ∘ c)
      (∑ i, ∑ j, ((fderiv ℝ (fun y => m y i j) (c 0) w * X (c 0) i +
        m (c 0) i j * fderiv ℝ X (c 0) w i) * Y (c 0) j +
        m (c 0) i j * X (c 0) i * fderiv ℝ Y (c 0) w j)) 0 := by
    simp only [Function.comp_def,inner,bilinForm5]
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have hg := (regular ho hy (hm i j)).hasFDerivAt.comp_hasDerivAt 0 hc
    have hi := (proj5CLM i).hasFDerivAt.comp_hasDerivAt 0
      ((regular ho hy hX).hasFDerivAt.comp_hasDerivAt 0 hc)
    have hj := (proj5CLM j).hasFDerivAt.comp_hasDerivAt 0
      ((regular ho hy hY).hasFDerivAt.comp_hasDerivAt 0 hc)
    exact (hg.mul hi).mul hj
  simpa only [h₀,add_mul,Finset.sum_add_distrib,bilinForm5] using hd.unique he

theorem metric_deriv (h : Patch m U) (hx : x ∈ U)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) (w : Vec5) :
    fderiv ℝ (inner m X Y) x w =
      bilinForm5 (m x) (nabla m X x w) (Y x) + bilinForm5 (m x) (X x) (nabla m Y x w) := by
  rw [inner_deriv h.ho hx h.hg hX hY,compat h hx,value,value,bilinForm5_add_left,
    bilinForm5_add_right]
  ring

theorem sub_left (M : Matrix I I ℝ) (u v w : Vec5) :
    bilinForm5 M (u-v) w = bilinForm5 M u w - bilinForm5 M v w := by
  simp only [bilinForm5,PiLp.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem sub_right (M : Matrix I I ℝ) (u v w : Vec5) :
    bilinForm5 M u (v-w) = bilinForm5 M u v - bilinForm5 M u w := by
  simp only [bilinForm5,PiLp.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem zero_left (M : Matrix I I ℝ) (u : Vec5) : bilinForm5 M 0 u = 0 := by simp [bilinForm5]

theorem zero_right (M : Matrix I I ℝ) (u : Vec5) : bilinForm5 M u 0 = 0 := by simp [bilinForm5]

theorem lie_formula (ho : IsOpen U) (hx : x ∈ U)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun y => m y i j) U)
    (hZ : ContDiffOn ℝ ∞ Z U) (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) :
    inner (lie m Z) X Y x = fderiv ℝ (inner m X Y) x (Z x) -
      inner m (bracket Z X) Y x - inner m X (bracket Z Y) x := by
  rw [inner_deriv ho hx hm hX hY]
  unfold inner bracket
  rw [lie_apply,Flow.contract m (regular ho hx hZ),sub_left,sub_right]
  simp only [add_mul,Finset.sum_add_distrib,bilinForm5]
  ring

theorem torsion (h : Patch m U) (hx : x ∈ U) :
    bracket X Y x = nabla m Y x (X x) - nabla m X x (Y x) := by
  rw [bracket,value,value,symmetry h hx,add_sub_add_right_eq_sub]

theorem self (X : VecField5) (x : Vec5) : bracket X X x = 0 := sub_self _

end LC

end TruthMines.Results.MyersPerryRigidity
