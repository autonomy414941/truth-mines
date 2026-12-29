module
public import TruthMines.Results.VacuumCharacteristicRigidity.AreaDeficit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First bounds on area, energy and the other expansion -/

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

namespace Generator
include G H

theorem log_bound {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : A.f (γ t) ≤ 3*ε^2 := by
  linarith only [G.log_step H start ht ht.1,H.cut_log (G.stays start) G.start_cut,
    H.four,sq_nonneg ε]

theorem budget_le {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : A.budget (γ t) ≤ 4*ε^2 := by
  have h := G.expansion_le H ht
  have h1 : (1-t)^4 ≤ 1 := by
    simpa using pow_le_pow_left₀ (sub_pos.mpr ht.2).le (show 1-t ≤ 1 by linarith [ht.1]) 4
  unfold Marking.budget
  linarith only [G.log_bound H ht,h,H.four,sq_nonneg ε,
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ ε^4 by positivity)]

end Generator

namespace Band
include H

theorem mass (hp : p ∈ S) : 1/2 ≤ A.m p ∧ A.m p ≤ 2 ∧ |A.m p-1| ≤ 6*ε^2 := by
  obtain ⟨γ,hγ,t,ht,rfl⟩ := H.flow.outgoing p hp
  have h1 := hγ.log_bound H ht
  have h2 := hγ.trace_floor H ht
  have h3 := Real.add_one_le_exp (A.f (γ t))
  change _ ≤ A.m (γ t) at h3
  have hu : A.m (γ t) ≤ 2 :=
    exp_small (by linarith only [h1,H.sq,H.at_most])
  refine ⟨by linarith only [h2,h3,H.four,H.sq,H.at_most],hu,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [h2,h3,H.four,sq_nonneg ε]
  have h4 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-A.f (γ t))) (A.m_pos (γ t)).le
  have h5 := mul_le_mul_of_nonneg_right h1 (A.m_pos (γ t)).le
  have h6 := mul_le_mul_of_nonneg_right hu (sq_nonneg ε)
  change _ ≤ A.n (γ t) * A.m (γ t) at h4
  rw [A.nm] at h4
  linarith only [h4,h5,h6]

theorem expansion (hp : p ∈ S) : |A.l p+2| ≤ 6*ε := by
  obtain ⟨γ,G,t,ht,rfl⟩ := H.flow.outgoing p hp
  have h0 := G.stays start
  have hm := H.mass h0
  have hn := H.mass (G.stays ht)
  have cl := (H.cut _ h0 G.start_cut).2.1
  have st := G.flux_step H start ht ht.1
  unfold Marking.flux at st
  have b := mul_le_mul_of_nonneg_right hm.2.1 H.pos.le
  have c := mul_le_mul_of_nonneg_right hm.2.1 (show 0 ≤ 128*ε^4 by positivity)
  have hs : |A.m (γ t)*(A.l (γ t)+2)| ≤ 3*ε := by
    have h := abs_le.mp st
    have hma := abs_le.mp hm.2.2
    have hna := abs_le.mp hn.2.2
    have h0' := abs_le.mp cl
    have a₁ := mul_le_mul_of_nonneg_left h0'.1 (A.m_pos (γ 0)).le
    have a₂ := mul_le_mul_of_nonneg_left h0'.2 (A.m_pos (γ 0)).le
    rw [abs_le]
    constructor <;> linarith only [a₁,a₂,b,c,h,hma,hna,H.sq,H.four,H.pos]
  rw [abs_mul,abs_of_pos (A.m_pos _)] at hs
  linarith only [hs,mul_le_mul_of_nonneg_right hn.1 (abs_nonneg (A.l (γ t)+2))]

theorem l_bounds (hp : p ∈ S) : -3 ≤ A.l p ∧ A.l p ≤ -7/4 := by
  have b := abs_le.mp (H.expansion hp)
  constructor <;> linarith only [b,H.size]

end Band

end TruthMines.Results.VacuumCharacteristicRigidity
