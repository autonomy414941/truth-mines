module

public import TruthMines.Results.RingSpinMoments.Statement.Symbol
import Mathlib.Tactic.Ring

/-! Homogeneity and continuity of the symbol contractions. -/
@[expose] public noncomputable section
open Matrix Filter
open scoped Topology
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


variable {d : ℕ}

lemma monomial_smul (s : ℂ) (n : Vec) (w : Word d) :
    monomial (s • n) w = s ^ d * monomial n w := by
  simp [monomial,Finset.prod_mul_distrib]

lemma component_scale (L : Operator d) (n z u v : Vec) (p q : Slot) (s t r c : ℂ) :
    component L (s • n) (t • z) (r • u) (c • v) p q =
      s^d*t*r*c * component L n z u v p q := by
  simp only [component, monomial_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma symbol_scale (L : Operator d) (n z u v : Vec) (a b : Lifted) (s t r c : ℂ) :
    symbol L (s • n) (t • z) (r • u) (c • v) a b =
      s^d*t*r*c * symbol L n z u v a b := by
  simp only [symbol,component_scale,Finset.mul_sum]
  iterate 2 refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma symbol_smul (L : Operator d) (n z u v : Vec) (a b : Lifted) (s t : ℂ) :
    symbol L n z u v (s • a) (t • b) = s*t * symbol L n z u v a b := by
  simp only [symbol,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  iterate 2 refine Finset.sum_congr rfl fun _ _ => ?_
  ring

def slot (p : Slot) : Lifted := Pi.single p 1

lemma spatial_slot (p : Slot) (x : Vec) : spatial (slot p) ⬝ᵥ x = embed x p := by
  cases p <;> simp [slot,spatial,dotProduct,Pi.single_apply,embed]

lemma symbol_slot (L : Operator d) (n z u v : Vec) (p q : Slot) :
    symbol L n z u v (slot p) (slot q) = component L n z u v p q := by
  simp [symbol,slot,Pi.single_apply]

lemma symbol_continuous (L : Operator d) (n z u v : Vec)
    {a b : ℂ → Lifted} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun r => symbol L n z u v (a r) (b r)) := by
  unfold symbol
  refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
  exact (((continuous_apply p).comp ha).mul ((continuous_apply q).comp hb)).mul
    continuous_const

end Kelvin

end TruthMines.Results.RingSpinMoments
