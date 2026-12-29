module
public import TruthMines.Results.VacuumCharacteristicRigidity.AreaDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Closing the unweighted incoming shear and lapse bounds -/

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

private theorem intensity_step {i b e v ε t : ℝ} (ht : t ∈ Ico (0:ℝ) 1)
    (he : ε^4 ≤ ε^2) (hi : 0 ≤ i) (hb : 0 ≤ b) (h1 : b ≤ 3*ε^2*(1-t)^2)
    (h2 : (1-t)*v ≤ (1-t)*i/2 + 72*e + (1-t)*ε^4) :
    -1*(i+72*(b/(1-t)))+(2-t)*(v+72*((-e*(1-t)-b*(-1))/(1-t)^2)) ≤ 434*ε^2 := by
  have ht' := sub_pos.mpr ht.2
  have h : v+72*((-e*(1-t)-b*(-1))/(1-t)^2) ≤ i/2 + 217*ε^2 := by
    field_simp
    linarith only [h1,mul_le_mul_of_nonneg_left h2 ht'.le,
      mul_le_mul_of_nonneg_left he (sq_nonneg (1-t))]
  have hv := mul_le_mul h (show 2-t ≤ 2 by linarith [ht.1])
    (show 0 ≤ 2-t by linarith [ht.2]) (by positivity)
  linarith only [hv,div_nonneg hb ht'.le]

namespace Generator
include G H

/-- A second pass now uses the charge divided by the distance to
the face. The good power in the primitive makes this affordable. -/
theorem sharp_shear {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : A.Y (γ t) ≤ 2048*ε^2 := by
  let j (s : ℝ) := (2-s)*(A.intensity (γ s)+72*(rayBudget A γ d s / (1-s)))
  have hd : j t - j 0 ≤ 434*ε^2*(t-0) := by
    refine one_sided ht.1 fun s hs => ?_
    have xs : s ∈ Ico (0:ℝ) 1 := ⟨hs.1,hs.2.trans_lt ht.2⟩
    obtain ⟨E⟩ := H.laws _ (G.stays xs)
    have hE : HasDerivAt (rayBudget A γ d)
        (-(speedR d s*A.z (γ s)^4*A.X (γ s))) s := by
      simpa only [neg_mul] using! G.budget_rate xs E
    have hy := sub_pos.mpr xs.2
    have hq := hE.div ((hasDerivAt_id' s).const_sub 1) hy.ne'
    have hj := ((hasDerivAt_id' s).const_sub 2).mul
      ((G.intensity_rate xs E).add (hq.const_mul 72))
    refine ⟨_,hj,?_⟩
    simp only [Function.comp_apply,Pi.add_apply,Pi.div_apply,G.ray_budget xs]
    exact intensity_step xs (by linarith only [H.four,sq_nonneg ε])
      (mul_nonneg (A.m_pos _).le E.normH) (G.budget_nonneg H xs) (G.budget_decay H xs)
      (G.intensity_cost H xs E).2
  dsimp only [j] at hd
  rw [G.ray_budget ht,G.ray_budget start,sub_zero,sub_zero,div_one,sub_zero] at hd
  have h := G.stays ht
  have hi : 0 ≤ A.intensity (γ t) := mul_nonneg (A.m_pos _).le (H.laws _ h).some.normH
  have hu : A.intensity (γ t) ≤ 1024*ε^2 := by
    have hb := div_nonneg (G.budget_nonneg H ht) (sub_pos.mpr ht.2).le
    have h2 := le_mul_of_one_le_left (show 0 ≤ A.intensity (γ t) +
        72*(A.budget (γ t)/(1-t)) by positivity) (show 1 ≤ 2-t by linarith [ht.2])
    linarith only [h2,hb,hd,G.intensity_le0 H,G.budget_le H start,
      mul_le_of_le_one_right (show 0 ≤ 434*ε^2 by positivity) ht.2.le,sq_nonneg ε]
  have hh := mul_le_mul_of_nonneg_right (H.mass h).1 (H.laws _ h).some.normH
  unfold Marking.intensity at hu
  linarith only [hu,hh]

end Generator

namespace Band
include H

theorem sharp_shear (hp : p ∈ S) : A.Y p ≤ 2048*ε^2 := by
  obtain ⟨γ,G,t,ht,rfl⟩ := H.flow.outgoing p hp
  exact G.sharp_shear H ht

theorem sharp_lapse (hp : p ∈ S) : |A.κ p| ≤ 8*ε := by
  have h := (abs_le.mp (H.renorm_bound hp)).1
  unfold Marking.renorm at h
  rw [abs_le]
  constructor
  · linarith only [h,(H.shear_ratio hp).1,H.sharp_shear hp,H.sq,
      (abs_le.mp (H.expansion hp)).2,H.pos]
  · linarith only [H.lapse_upper hp,H.pos]

theorem sharp_F (hp : p ∈ S) : |A.F p| ≤ 8*ε*A.z p^4 := by
  have h := H.one_sided_lapse 1 (8*ε)
    (fun _ hx => by linarith only [(abs_le.mp (H.sharp_lapse hx)).2]) hp
  have k := H.one_sided_lapse (-1) (8*ε)
    (fun _ hx => by linarith only [(abs_le.mp (H.sharp_lapse hx)).1]) hp
  rw [abs_le]
  constructor <;> linarith only [h,k]

theorem fast_exit (hp : p ∈ S) :
    A.z p/5 ≤ (A.z p^4 - A.F p)/(4*A.z p^3) := by
  have hz := (H.scales _ hp).1
  rw [le_div_iff₀ (by positivity)]
  linarith only [(abs_le.mp (H.sharp_F hp)).2,mul_le_mul_of_nonneg_right
    (show 8*ε ≤ 1/5 by linarith only [H.size]) (show 0 ≤ A.z p^4 by positivity)]

end Band

end TruthMines.Results.VacuumCharacteristicRigidity
