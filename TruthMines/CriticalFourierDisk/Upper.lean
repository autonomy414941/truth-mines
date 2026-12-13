module

public import TruthMines.FourierTail.Upper

/-!
# The critical Lorentz coupling and its logarithmic moment estimate
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding band level noise
open TruthMines.WeightedFourier
open Finset

open TruthMines.FourierCritical

/-- At every Fourier radius we only need the root-mean-square bound in angle.
One coupling pays the square sum for every lacunary family of thresholds. -/
theorem upper (d : ℕ) [NeZero d] {h : ℝ} (hh : 0 < h) (hp : 1 < h + loss d) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
    ∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (D : ℝ),
      Inside μ 1 → Inside ν 1 → Angular μ ν h D →
      ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
        TailSquare γ (h + loss d) (K*D) ∧ Integrable (fun z => dist z.1 z.2 ^ (h + loss d)) γ ∧
        (0 < D → 1 ≤ depth D →
          (∫ z, dist z.1 z.2 ^ (h + loss d) ∂γ) ≤ C * D * √(depth D)) := by
  obtain ⟨K,hK,hs⟩ := FourierTail.disk d hh le_rfl hp
  refine ⟨K,strongFactor (h+loss d) K,hK,by unfold strongFactor; positivity,?_⟩
  intro μ ν _ _ D hμ hν hA
  obtain ⟨α,hα,rfl⟩ := restrict_disk hμ
  obtain ⟨β,hβ,rfl⟩ := restrict_disk hν
  let M := FourierTail.Budget.power hh
  obtain ⟨γ,hγ,hl,hr,he⟩ := hs M α β D ⟨hA.nn,hA.bound⟩
  refine ambient hp hK (congrArg realize hl) (congrArg realize hr) ?_
  intro t ht hg N
  have hw (j : ℕ) : M.weight d (t j) = t j ^ (h+loss d) := by
    change t j ^ loss d / ((t j)⁻¹)^h = _
    rw [Real.inv_rpow (ht j).le,div_inv_eq_mul,Real.rpow_add (ht j),mul_comm]
  simpa only [weightedTail,hw,tail] using he t ht hg N

end TruthMines.CriticalFourierDisk
