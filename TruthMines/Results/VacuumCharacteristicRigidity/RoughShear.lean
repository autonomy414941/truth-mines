module
public import TruthMines.Results.VacuumCharacteristicRigidity.ShearCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A preliminary integrable bound all the way up to the face -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
variable {A : Marking M} {S : Set M} {d ε : ℝ} {p : M}
  (H : Band A S d ε) {γ : ℝ → M} (G : Generator A S d γ)

def rayBudget (A : Marking M) (γ : ℝ → M) (d t : ℝ) :=
  A.f (γ t) + (d*(1-t))^4 * A.a (γ t)

namespace Generator
include G

theorem ray_budget {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    rayBudget A γ d t = A.budget (γ t) := by
  rw [rayBudget,Marking.budget,G.location t ht]

include H

theorem intensity_le0 : A.intensity (γ 0) ≤ 2*ε^2 := by
  have h := G.stays start
  exact mul_le_mul (H.mass h).2.1 (H.cut _ h G.start_cut).2.2.1
    (H.laws _ h).some.normH zero_le_two

theorem rough_shear {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    (1-t)*A.Y (γ t) ≤ 600*ε^2 := by
  let j (s : ℝ) := (1-s)*(A.intensity (γ s)+72*rayBudget A γ d s)
  have hd : j t - j 0 ≤ ε^4*(t-0) := by
    refine one_sided ht.1 fun s hs => ?_
    have xs : s ∈ Ico (0:ℝ) 1 := ⟨hs.1,hs.2.trans_lt ht.2⟩
    obtain ⟨E⟩ := H.laws _ (G.stays xs)
    have hE : HasDerivAt (rayBudget A γ d)
        (-speedR d s*A.z (γ s)^4*A.X (γ s)) s := G.budget_rate xs E
    have hj := ((hasDerivAt_id' s).const_sub 1).mul
      ((G.intensity_rate xs E).add (hE.const_mul 72))
    refine ⟨_,hj,?_⟩
    simp only [Pi.add_apply,Function.comp_apply,G.ray_budget xs]
    have pos : 0 ≤ A.intensity (γ s) := mul_nonneg (A.m_pos _).le E.normH
    linarith only [(G.intensity_cost H xs E).1,pos,G.budget_nonneg H xs]
  dsimp only [j] at hd
  rw [G.ray_budget ht,G.ray_budget start] at hd
  have hu : (1-t)*A.intensity (γ t) ≤ 300*ε^2 := by
    linarith only [hd,G.intensity_le0 H,G.budget_le H start,
      mul_nonneg (sub_pos.mpr ht.2).le (G.budget_nonneg H ht),
      mul_le_of_le_one_right (show 0 ≤ ε^4 by positivity) ht.2.le,H.four,sq_nonneg ε]
  have h := G.stays ht
  have hh := mul_le_mul_of_nonneg_right (H.mass h).1
    (mul_nonneg (sub_pos.mpr ht.2).le (H.laws _ h).some.normH)
  unfold Marking.intensity at hu
  linarith only [hu,hh]

theorem rough_unit {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : (1-t)*A.Y (γ t) ≤ 1 :=
  (G.rough_shear H ht).trans (by linarith only [H.sq,H.at_most,sq_nonneg ε])

end Generator

end TruthMines.Results.VacuumCharacteristicRigidity
