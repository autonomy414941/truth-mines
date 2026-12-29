module
public import TruthMines.Results.MyersPerryRigidity.DiscountedInverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Exp

/-! From the fixed point for one time step to the infinitesimal equation by uniqueness. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
namespace Discount

namespace Data
variable {U : Set Vec5} {m : Sym2Field5} {X : VecField5} {Φ : ℝ → VecField5}
  {a b f : Scalar} {x : Vec5} (d : Data U m X Φ a b)

include d

theorem unique (hf : ContinuousOn f U) (he : EqOn (step Φ a b 1 f) f U) :
    EqOn f (inverse Φ a b) U := by
  intro z hz
  obtain ⟨K,hk,hz',hi,hm⟩ := d.compact _ hz
  have hx := interior_subset hz'
  obtain ⟨y,hy,hmax⟩ :=
    hk.exists_isMaxOn ⟨_,hx⟩ ((hf.sub d.smooth.continuousOn).abs.mono hi)
  have hc := Real.exp_lt_one_iff.mpr (exp_neg d.flow d.smooth_a d.neg (hi hy))
  let g := inverse Φ a b
  have ht : |f y - g y| = Real.exp (exponent Φ a 1 y) * |f (Φ 1 y) - g (Φ 1 y)| := by
    have hv : f y - g y = step Φ a b 1 f y - step Φ a b 1 g y :=
      congrArg₂ (· - ·) (he (hi hy)).symm (d.fixed (hi hy)).symm
    rw [hv,step,step,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
  have hb : |f (Φ 1 y) - g (Φ 1 y)| ≤ |f y - g y| := hmax (hm 1 hy)
  have hp : |f z - g z| ≤ |f y - g y| := hmax hx
  by_contra hn
  have h₁ : 0 < |f y - g y| := (abs_pos.mpr (sub_ne_zero.mpr hn)).trans_le hp
  exact lt_irrefl _ (ht.trans_lt ((mul_le_mul_of_nonneg_left hb
    (Real.exp_pos _).le).trans_lt (mul_lt_of_lt_one_left h₁ hc)))

theorem fixed_all (s : ℝ) : EqOn (step Φ a b s (inverse Φ a b)) (inverse Φ a b) U := by
  apply d.unique (step_smooth d.flow d.smooth_a d.smooth_b d.smooth s).continuousOn
  intro y hy
  rw [← step_add d.flow d.smooth_a d.smooth_b hy,add_comm,
    step_add d.flow d.smooth_a d.smooth_b hy]
  exact congrArg (fun r => offset Φ a b s y + Real.exp (exponent Φ a s y) * r)
    (d.fixed (d.flow.maps s hy))

theorem equation (hx : x ∈ U) :
    b x + a x * inverse Φ a b x + fderiv ℝ (inverse Φ a b) x (X x) = 0 :=
  step_equation d.flow d.smooth_a d.smooth_b d.smooth hx (fun s => d.fixed_all s hx)

theorem natural {G : VecField5} (ha : ∀ y ∈ U, a (G y) = a y)
    (hb : ∀ y ∈ U, b (G y) = b y)
    (hg : ∀ s, ∀ y ∈ U, Φ s (G y) = G (Φ s y)) (hx : x ∈ U) :
    inverse Φ a b (G x) = inverse Φ a b x := by
  have he (y) (hy : y ∈ U) (s) : exponent Φ a s (G y) = exponent Φ a s y := by
    have hh : (fun t => a (Φ t (G y))) = (fun t => a (Φ t y)) :=
      funext fun t => (congrArg a (hg t y hy)).trans (ha _ (d.flow.maps t hy))
    unfold exponent primitive
    rw [hh]
  have h₁ (y) (hy : y ∈ U) :
      offset Φ a b 1 (G y) = offset Φ a b 1 y := by
    have hh : (fun t => Real.exp (exponent Φ a t (G y)) * b (Φ t (G y))) =
        (fun t => Real.exp (exponent Φ a t y) * b (Φ t y)) := by
      funext t
      rw [he y hy,hg t y hy,hb _ (d.flow.maps t hy)]
    unfold offset primitive
    rw [hh]
  exact tsum_congr fun n => by
    unfold term
    rw [he _ hx,hg _ _ hx,h₁ _ (d.flow.maps _ hx)]

end Data

end Discount

end TruthMines.Results.MyersPerryRigidity
