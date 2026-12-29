module

public import TruthMines.Results.VacuumCurvatureContinuation.TimeDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One step of descent with a primitive majorant -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Energy
namespace Estimates

open Time

variable {g : Tensor} {E : Tetrad} {R Λ r d : ℝ} {j : ℕ}

theorem vertical_cost (h : Data g E R Λ) (hr : 0 < r) (hs : r ≤ R)
    {B : ℝ} (hb : 0 < B)
    (he : ∀ p ∈ cone r, amplitude g E (j+1) p ≤ B * power d (p 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ cone r, amplitude g E j p ≤
      C + scale Λ * B * Time.total r (power d) (p 0) := by
  obtain ⟨C,hC,hc⟩ := first_slice hr ((soft_cont h j).mono (cone_subset hs))
  refine ⟨C,hC,fun p hp => ?_⟩
  have ht : p 0 ∈ Time.span r := ⟨hp.1,hp.2.1⟩
  have hk := scale_pos h.positive
  let q (s : ℝ) := softened g E j (event s (space p))
  have hq : ContinuousOn q (Icc (-r) (p 0)) := by
    have hd : Continuous (fun s => event s (space p)) :=
      continuous_iff_continuousAt.mpr fun s => (time_deriv _ s).continuousAt
    exact (soft_cont h j).comp hd.continuousOn (fun _ hu => cone_subset hs (below hp hu))
  have hq' : ∀ s ∈ Ioo (-r) (p 0), ∃ a, HasDerivAt q a s ∧
      a ≤ (0:ℝ)*q s + scale Λ*B*power d s := by
    intro s hu
    have hx := below hp (Ioo_subset_Icc_self hu)
    obtain ⟨a,ha,ha'⟩ := soft_deriv h j (cone_subset hs hx)
    rw [zero_mul,zero_add,mul_assoc]
    exact ⟨a,ha,ha'.trans (mul_le_mul_of_nonneg_left (he _ hx) hk.le)⟩
  have hi := integrate (Time.constant hr (le_refl 0)) ((power_cont r d).const_mul (scale Λ*B))
    (fun _ hu => mul_nonneg (mul_pos hk hb).le (power_pos hu.2 _).le) ht hq hq'
  have h0 : Time.total r (fun _ => 0) (p 0) = 0 := by simp [Time.total]
  rw [h0,Real.exp_zero,one_mul,total_scale] at hi
  have hq0 : q (-r) ≤ C := (le_abs_self _).trans
    (hc _ (below hp (left_mem_Icc.mpr ht.1)) rfl)
  have hqp : q (p 0) = softened g E j p := by simp [q]
  rw [hqp] at hi
  exact (soft_lower h (cone_subset hs hp) j).trans
    (hi.trans (add_le_add hq0 le_rfl))

theorem descend (h : Data g E R Λ) (hd : 0 < d) (he : Point R (amplitude g E (j+1)) (d+1)) :
    Point R (amplitude g E j) d := by
  obtain ⟨s,hs,hs',B,hB,hb⟩ := he
  obtain ⟨C,hC,hc⟩ := vertical_cost h hs hs' hB hb
  have hk := scale_pos h.positive
  refine ⟨min s 1,lt_min hs zero_lt_one,(min_le_left _ _).trans hs',
    C+scale Λ*B*d⁻¹,by positivity,?_⟩
  intro p hp
  have hu := cone_subset (min_le_left s 1) hp
  have ht : p 0 ∈ Time.span s := ⟨hu.1,hu.2.1⟩
  have hl : -(p 0) ≤ 1 := by linarith [hp.1,min_le_right s 1]
  have hf := le_mul_of_one_le_right hC.le (power_ge ht.2 hl hd.le)
  refine (hc p hu).trans ?_
  rw [add_mul,mul_assoc (scale Λ*B)]
  exact add_le_add hf (mul_le_mul_of_nonneg_left (power_bound ht hd) (mul_pos hk hB).le)

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation
