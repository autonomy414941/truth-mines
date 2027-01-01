module

public import TruthMines.Results.EvenSlicing.Transport

/-!
# A universal comparison for the integral of each dual test
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.Analysis.SlicedTransport

open TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

variable {d j : ℕ} (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def observe (V : Submodule ℝ (Space d)) (f : Test d) (g : Orth d) (x : Disk d) :=
  plane V f g (proj V g x)

lemma observe_cont (V : Submodule ℝ (Space d)) (f : Test d) :
    Continuous (Function.uncurry (observe V f)) := by
  unfold Function.uncurry observe
  fun_prop

lemma observe_int (V : Submodule ℝ (Space d)) (f : Test d) :
    Integrable (fun g => ∫ x, observe V f g x ∂μ) (orthHaar d) :=
  compact_int (average_cont (observe_cont ..))

lemma observed_cost (V : Submodule ℝ (Space d)) {f : Test d} {K : ℝ} (hK : 0 < K)
    (h : ∀ g x y, |plane V f g x - plane V f g y| ≤ K * dist x y) :
    (∫ x, ∫ g, observe V f g x ∂orthHaar d ∂μ) -
      (∫ x, ∫ g, observe V f g x ∂orthHaar d ∂ν) ≤ K * sliced μ ν V := by
  have e (ρ : Measure (Disk d)) [IsProbabilityMeasure ρ] :
      (∫ x, ∫ g, observe V f g x ∂orthHaar d ∂ρ) =
        ∫ g, ∫ x, observe V f g x ∂ρ ∂orthHaar d :=
    (integral_integral_swap (f := observe V f) (compact_int (observe_cont ..))).symm
  rw [e μ, e ν, ← integral_sub (observe_int μ V f) (observe_int ν V f), sliced,
    ← integral_const_mul]
  exact integral_mono ((observe_int μ V f).sub (observe_int ν V f))
    ((projected_int μ ν V).const_mul _) fun g =>
      projected_test μ ν V g (by fun_prop) hK (h g)

lemma integrated_bound (u v : C(Disk d, ℝ)) {F : Disk d → ℝ} (hc : Continuous F)
    {r B : ℝ} (h : (∫ x, F x ∂μ) - (∫ x, F x ∂ν) ≤ B)
    (hl : ∀ x, u x - r ≤ F x) (hu : ∀ x, F x ≤ v x + r) :
    (∫ x, u x ∂μ) - (∫ x, v x ∂ν) ≤ B + 2 * r := by
  have a : (∫ x, u x - r ∂μ) ≤ ∫ x, F x ∂μ :=
    integral_mono (compact_int (by fun_prop)) (compact_int hc) hl
  have b : (∫ x, F x ∂ν) ≤ ∫ x, v x + r ∂ν :=
    integral_mono (compact_int hc) (compact_int (by fun_prop)) hu
  rw [integral_sub (compact_int u.continuous) (integrable_const _)] at a
  rw [integral_add (compact_int v.continuous) (integrable_const _)] at b
  simp only [integral_const,probReal_univ,one_smul] at a b
  linarith

lemma recovery_cont (V : Submodule ℝ (Space d)) (f : Test d) :
    Continuous (fun x => ∫ g, observe V f g x ∂orthHaar d) := by
  apply average_cont
  unfold Function.uncurry observe
  fun_prop

namespace Slice

variable [NeZero d] (A : Slice d j) (E : Envelope d (2*j))

lemma finite_comparison (N : ℕ) :
    (∫ x, E.u x ∂μ) - (∫ x, E.v x ∂ν) ≤
      comparisonConstant^(2*j+1) * sliced μ ν A.V + 2 * residual (2*j) N := by
  have h := observed_cost μ ν A.V (f := A.synthesis E N)
    (pow_pos comparisonConstant_pos (2*j+1)) (A.plane_lip E N)
  refine integrated_bound μ ν E.u E.v (recovery_cont _ _) h ?_ ?_ <;> intro x
  · rw [show (∫ g, observe A.V (A.synthesis E N) g x ∂orthHaar d) =
        fiber A.V (A.synthesis E N) x.val from plane_average _ (A.synthesis_vanishes E N) x]
    exact (A.fiber_sandwich E N x).1
  · rw [show (∫ g, observe A.V (A.synthesis E N) g x ∂orthHaar d) =
        fiber A.V (A.synthesis E N) x.val from plane_average _ (A.synthesis_vanishes E N) x]
    exact (A.fiber_sandwich E N x).2

theorem comparison :
    full μ ν (2*j+1) ≤ comparisonConstant^(2*j+1) * sliced μ ν A.V := by
  apply ciSup_le
  intro p
  obtain ⟨E,he⟩ := normalize μ ν (m := 2*j) p
  rw [he]
  have h := le_of_tendsto_of_tendsto
    tendsto_const_nhds (tendsto_const_nhds.add ((residual_limit (2*j)).const_mul 2))
      (Eventually.of_forall (A.finite_comparison μ ν E))
  simpa only [mul_zero,add_zero] using h

end Slice

end TruthMines.EvenSlicing
