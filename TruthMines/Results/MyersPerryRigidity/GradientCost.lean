module
public import TruthMines.Results.MyersPerryRigidity.SystemEnergy
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lower the conjugated gradient using the actual metric, and bound
the sum of all first-order slots with one compact-set constant. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open UnadaptedReslicing MeasureTheory
namespace Multiplier

variable {m : Sym2Field5} {V K : Set Vec5} {R w u σ a b d : Scalar}
  {F : Components} {x : Vec5} {k : ℝ}

namespace Components

/-- The first two coefficients bound the wave gradient and value.
The extra bound on σ² pays for differentiating the weight. -/
structure Coercive (k σ a b d : ℝ) : Prop where
  pos : 0 < k
  gradient : k ≤ a
  value : k ≤ b
  correction : k * σ^2 ≤ b
  transport : k ≤ d

def rowCost (m : Sym2Field5) (R : Scalar) (i : I) (x : Vec5) : ℝ :=
  (∑ j, |m x i j|) + |pderiv5 i R x|

def cost (m : Sym2Field5) (R : Scalar) (x : Vec5) : ℝ :=
  (∑ _ : WaveSlot, (1:ℝ)) + (∑ i : I, ∑ _ : WaveSlot, rowCost m R i x) +
    ∑ _ : TransportSlot, (1:ℝ)

theorem continuous_cost (h : Patch m V) (hr : ContDiffOn ℝ ∞ R V) :
    ContinuousOn (cost m R) V := by
  have hc (i : I) : ContinuousOn (rowCost m R i) V :=
    (continuousOn_finsetSum _ fun j _ => (h.hg i j).continuousOn.abs).add
      (cd_deriv h hr i).continuousOn.abs
  exact (continuousOn_const.add (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun _ _ => hc i)).add continuousOn_const

theorem lower_gradient (h : Patch m V) (hx : x ∈ V)
    (hw : ContDiffOn ℝ ∞ w V) (hu : ContDiffOn ℝ ∞ u V)
    (he : weightLaw V w σ R) (i : I) :
    let v := fun y => w y * u y
    w x * pderiv5 i u x = (∑ j, m x i j * vector m v x j) + σ x * v x * pderiv5 i R x := by
  intro v
  have hd : (∑ j, m x i j * vector m v x j) = pderiv5 i v x := lower h hx v i
  rw [hd]
  unfold v
  rw [pd_prod (diff h hx hw) (diff h hx hu),he x hx i]
  ring

theorem gradient_bound (h : Patch m V) (hx : x ∈ V)
    (hw : ContDiffOn ℝ ∞ w V) (hu : ContDiffOn ℝ ∞ u V)
    (he : weightLaw V w σ R) (i : I) {r : ℝ}
    (hg : ‖vector m (fun y => w y * u y) x‖ ≤ r) (hv : |σ x * (w x * u x)| ≤ r) :
    |w x * pderiv5 i u x| ≤ rowCost m R i x * r := by
  rw [lower_gradient h hx hw hu he i,rowCost,add_mul,Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans hg
  · rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)

private theorem root_bound {v k E : ℝ} (hk : 0 < k) (hv : k * v^2 ≤ E)
    : |v| ≤ Real.sqrt (E/k) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((le_div_iff₀ hk).mpr (by rwa [mul_comm]))

theorem energy_nonneg (F : Components) (m : Sym2Field5) (w : Scalar)
    (hc : Coercive k (σ x) (a x) (b x) (d x)) : 0 ≤ F.energy m w a b d x := by
  have ha := hc.pos.trans_le hc.gradient
  have hb := hc.pos.trans_le hc.value
  have hd := hc.pos.trans_le hc.transport
  unfold energy waveEnergy transportEnergy
  positivity

theorem energy_controls (F : Components) (m : Sym2Field5) (w : Scalar)
    (hc : Coercive k (σ x) (a x) (b x) (d x)) :
    let r := Real.sqrt (F.energy m w a b d x / k)
    (∀ i, |w x * F.wave i x| ≤ r ∧ |σ x * (w x * F.wave i x)| ≤ r ∧
      ‖vector m (fun y => w y * F.wave i y) x‖ ≤ r) ∧
    (∀ i, |w x * F.drift i x| ≤ r) := by
  let p := fun i => waveEnergy m a b (fun y => w y * F.wave i y) x
  let q := fun i => transportEnergy d (fun y => w y * F.drift i y) x
  have ha := hc.pos.trans_le hc.gradient
  have hb := hc.pos.trans_le hc.value
  have hd := hc.pos.trans_le hc.transport
  have hp (i : WaveSlot) : 0 ≤ p i := by unfold p waveEnergy; positivity
  have hq (i : TransportSlot) : 0 ≤ q i := by unfold q transportEnergy; positivity
  intro r
  constructor
  · intro i
    let v := fun y => w y * F.wave i y
    have hE : p i ≤ F.energy m w a b d x :=
      (Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hq j))
    have hB : b x * v x ^ 2 ≤ F.energy m w a b d x :=
      le_trans (le_add_of_nonneg_left (mul_nonneg ha.le (sq_nonneg _))) hE
    refine ⟨root_bound hc.pos ((mul_le_mul_of_nonneg_right hc.value (sq_nonneg _)).trans hB),
      root_bound hc.pos ?_,?_⟩
    · rw [mul_pow,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hc.correction (sq_nonneg _)).trans hB
    · rw [← abs_of_nonneg (norm_nonneg _)]
      apply root_bound hc.pos
      exact (mul_le_mul_of_nonneg_right hc.gradient (sq_nonneg _)).trans
        ((le_add_of_nonneg_right (mul_nonneg hb.le (sq_nonneg _))).trans hE)
  · intro i
    have hE : q i ≤ F.energy m w a b d x :=
      (Finset.single_le_sum (f := q) (fun j _ => hq j) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hp j))
    exact root_bound hc.pos ((mul_le_mul_of_nonneg_right hc.transport (sq_nonneg _)).trans hE)

theorem weighted_size (h : Patch m V) (hx : x ∈ V) (hs : Smooth F V)
    (hw : ContDiffOn ℝ ∞ w V) (he : weightLaw V w σ R)
    (hc : Coercive k (σ x) (a x) (b x) (d x)) :
    |w x| * F.size x ≤ cost m R x * Real.sqrt (F.energy m w a b d x / k) := by
  obtain ⟨hp,hq⟩ := F.energy_controls m w hc
  simp only [size,cost,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,one_mul,← abs_mul]
  exact add_le_add (add_le_add (Finset.sum_le_sum fun i _ => (hp i).1)
    (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
      gradient_bound h hx hw (hs.wave i) he j (hp i).2.2 (hp i).2.1))
    (Finset.sum_le_sum fun i _ => hq i)

theorem size_square (h : Patch m V) (hx : x ∈ V) (hs : Smooth F V)
    (hw : ContDiffOn ℝ ∞ w V) (he : weightLaw V w σ R)
    (hc : Coercive k (σ x) (a x) (b x) (d x)) :
    k * (w x ^ 2 * F.size x ^ 2) ≤ cost m R x ^ 2 * F.energy m w a b d x := by
  have hb := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (F.size_nonneg x))
    (weighted_size h hx hs hw he hc) 2
  rw [mul_pow,sq_abs,mul_pow,Real.sq_sqrt (div_nonneg (F.energy_nonneg m w hc) hc.pos.le),
    ← mul_div_assoc,le_div_iff₀ hc.pos,mul_comm] at hb
  exact hb

end Components

end Multiplier

end TruthMines.Results.MyersPerryRigidity
