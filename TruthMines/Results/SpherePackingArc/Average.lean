module

public import TruthMines.Results.SpherePackingArc.Boxes
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Averaging a kernel over pairs of period cells

First group the finite sum by displacement. Then bounded averages of a
nonnegative kernel imply its summability. This also provides the majorant
for passage to the limit with complex kernels.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Pointwise
namespace SpherePackingArc

variable {d : ℕ} {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]

def boxAverage (k : ℕ) (f : Indices d → R) : R :=
  ((cube d k).card : ℝ)⁻¹ • ∑ i : ↥(cube d k), ∑ j : ↥(cube d k), f (i.val - j.val)

lemma fraction_sum (k : ℕ) (f : Indices d → R) :
    HasSum (fun g => fraction k g • f g) (boxAverage k f) := by
  have hzero (g : Indices d) (hg : g ∉ cube d k - cube d k) :
      fraction k g • f g = 0 := by
    have h : displacementPairs k g = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp ha
      exact hg (Finset.mem_sub.mpr
        ⟨a.1,(mem_product.mp h₁).1,a.2,(mem_product.mp h₁).2,h₂⟩)
    simp [fraction, h]
  suffices (∑ g ∈ cube d k - cube d k, fraction k g • f g) = boxAverage k f by
    rw [← this]
    exact hasSum_sum_of_ne_finset_zero hzero
  let p (a : Indices d × Indices d) := a.1 - a.2
  have hp (a : Indices d × Indices d) (ha : a ∈ cube d k ×ˢ cube d k) :
      p a ∈ cube d k - cube d k :=
    Finset.sub_mem_sub (mem_product.mp ha).1 (mem_product.mp ha).2
  have hg (g : Indices d) : fraction k g • f g =
      ((cube d k).card : ℝ)⁻¹ • ∑ a ∈ displacementPairs k g, f (p a) := by
    have he : (∑ a ∈ displacementPairs k g, f (p a)) = ∑ _a ∈ displacementPairs k g, f g :=
      Finset.sum_congr rfl fun _ ha => congrArg f (mem_filter.mp ha).2
    rw [he, Finset.sum_const, fraction, div_eq_inv_mul, mul_smul, Nat.cast_smul_eq_nsmul]
  simp_rw [hg, ← Finset.smul_sum]
  unfold displacementPairs
  rw [Finset.sum_fiberwise_of_maps_to hp (fun a => f (p a)), Finset.sum_product, boxAverage]
  simp only [p]
  rw [Finset.sum_subtype (cube d k) (p := fun i => i ∈ cube d k) (fun _ => Iff.rfl)]
  exact congrArg _ (Finset.sum_congr rfl fun i _ =>
    Finset.sum_subtype (cube d k) (p := fun j => j ∈ cube d k)
      (fun _ => Iff.rfl) (fun j => f (i.val - j)))

lemma summable_of_averages (f : Indices d → ℝ) (hf : ∀ g, 0 ≤ f g)
    {B : ℝ} (hB : ∀ k, boxAverage k f ≤ B) : Summable f := by
  apply summable_of_sum_le hf (c := B)
  intro S
  have hlim : Tendsto (fun k => ∑ g ∈ S, fraction k g • f g) atTop (𝓝 (∑ g ∈ S, f g)) := by
    refine tendsto_finsetSum _ fun g _ => ?_
    simpa using (fraction_tendsto g).smul_const (f g)
  apply le_of_tendsto hlim
  refine Eventually.of_forall fun k => ?_
  have hk := fraction_sum k f
  refine (hk.summable.sum_le_tsum S (fun g _ =>
    mul_nonneg (fraction_nonneg k g) (hf g))).trans ?_
  exact hk.tsum_eq.trans_le (hB k)

lemma boxAverage_tendsto [CompleteSpace R] {f : Indices d → R} (hf : Summable (fun g => ‖f g‖)) :
    Tendsto (fun k => boxAverage k f) atTop (𝓝 (∑' g, f g)) := by
  simp_rw [← fun k => (fraction_sum k f).tsum_eq]
  apply tendsto_tsum_of_dominated_convergence hf
  · intro g
    simpa using (fraction_tendsto g).smul_const (f g)
  · refine Eventually.of_forall fun k g => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (fraction_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (fraction_le _ _)

end SpherePackingArc
