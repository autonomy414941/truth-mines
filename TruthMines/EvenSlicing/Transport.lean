module

public import TruthMines.EvenSlicing.ProjectedTest
public import TruthMines.Core.TransportDual

/-!
# Wasserstein powers and Haar-averaged projected distances
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.OrthogonalHaar TruthMines.Core.TransportDual

variable {d m : ℕ} (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def power (p : ℕ) : Charge where
  fee r := r^p
  continuous := by fun_prop
  nonneg _ h := pow_nonneg h _
  bound := 2^p
  le _ h h' := pow_le_pow_left₀ h h' _

/-- Full transport cost, in the continuous Kantorovich dual formulation. -/
def full (p : ℕ) := cost μ ν id (power p)

/-- W₁ between the two images on a fixed rotated projection. -/
def projected (V : Submodule ℝ (Space d)) (g : Orth d) := cost μ ν (proj V g) (power 1)

/-- The average uses Haar probability, with no rescaling of the projections. -/
def sliced (V : Submodule ℝ (Space d)) := ∫ g, projected μ ν V g ∂orthHaar d

lemma projected_nonneg (V : Submodule ℝ (Space d)) (g : Orth d) :
    0 ≤ projected μ ν V g :=
  cost_nonneg μ ν (by fun_prop) (fun _ _ => disk_diam ..)

lemma projected_int (V : Submodule ℝ (Space d)) :
    Integrable (projected μ ν V) (orthHaar d) := by
  have he : Measurable (projected μ ν V) :=
    measurable_cost μ ν (power 1) (X := proj V) (by unfold Function.uncurry; fun_prop)
      (fun _ _ _ => disk_diam ..)
  apply Integrable.of_bound he.aestronglyMeasurable (power 1).bound
  refine ae_of_all _ fun g => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (projected_nonneg ..)]
  exact cost_le μ ν (by fun_prop) (fun _ _ => disk_diam ..)

lemma normalize (p : Potentials (Disk d) (power (m+1))) :
    ∃ E : Envelope d m,
      payoff μ ν id p = (∫ x, E.u x ∂μ) - ∫ x, E.v x ∂ν := by
  obtain ⟨b,_,h⟩ := isCompact_univ.exists_isMaxOn (disk_nonempty d)
    p.right.continuous.continuousOn
  have hf (x y : Disk d) : p.left x + p.right y ≤ dist x y ^ (m+1) := p.feasible x y
  let E : Envelope d m := {
    u := ⟨fun x => p.left x + p.right b, by fun_prop⟩
    v := ⟨fun y => p.right b - p.right y, by fun_prop⟩
    feasible := fun x y => by simp only [ContinuousMap.coe_mk]; linarith [hf x y]
    top := fun x => (hf x b).trans (pow_le_pow_left₀ dist_nonneg (disk_diam ..) _)
    bot := fun y => sub_nonneg.mpr (h (mem_univ y)) }
  refine ⟨E,?_⟩
  simp only [payoff, id_eq, E, ContinuousMap.coe_mk]
  rw [integral_add (compact_int p.left.continuous) (integrable_const _),
    integral_sub (integrable_const _) (compact_int p.right.continuous)]
  simp only [integral_const,probReal_univ,one_smul]
  ring

lemma projected_test (V : Submodule ℝ (Space d)) (g : Orth d)
    {f : Disk d → ℝ} (hf : Continuous f) {K : ℝ} (hK : 0 < K)
    (hl : ∀ x y, |f x - f y| ≤ K * dist x y) :
    (∫ x, f (proj V g x) ∂μ) - (∫ x, f (proj V g x) ∂ν) ≤ K * projected μ ν V g := by
  let p : Potentials (Disk d) (power 1) := {
    left := ⟨fun x => f x / K, by fun_prop⟩
    right := ⟨fun x => -(f x / K), by fun_prop⟩
    feasible := fun x y => by
      change f x / K + -(f y / K) ≤ dist x y ^ 1
      rw [← sub_eq_add_neg, ← sub_div, pow_one, div_le_iff₀ hK, mul_comm]
      exact (le_abs_self _).trans (hl x y) }
  have e : payoff μ ν (proj V g) p ≤ projected μ ν V g :=
    le_ciSup (payoff_bdd μ ν (by fun_prop) (fun _ _ => disk_diam ..)) p
  simp only [payoff, p, ContinuousMap.coe_mk, integral_div, integral_neg,
    ← sub_eq_add_neg, ← sub_div] at e
  exact ((div_le_iff₀ hK).mp e).trans_eq (mul_comm ..)

end TruthMines.EvenSlicing
