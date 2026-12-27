module

public import DirectSCC.Blueshift.Luzin
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Infinite variation must be detected on a set of positive measure -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift

open TruthMines.Results.StrongCosmicCensorship.Direct.Flow
open MeasureTheory
open scoped ENNReal

variable {A : Set ℝ} {f : ℝ → ℝ}

lemma regular_ae (ha : IsOpen A) (hf : MonotoneOn f A) :
    ∀ᵐ t ∂volume.restrict A, DifferentiableAt ℝ f t := by
  filter_upwards [ae_restrict_mem ha.measurableSet,
    hf.ae_differentiableWithinAt ha.measurableSet] with t ht h
  exact h.differentiableAt (ha.mem_nhds ht)

theorem infinite_derivative_mass {B C : ℝ} (ha : IsOpen A) (hf : MonotoneOn f A)
    (hb : ∀ x ∈ A, C ≤ f x) (h : ∀ t ∈ A, finiteFromLeft f t)
    (hi : Ioi B ⊆ f '' A) : (∫⁻ t in A, ENNReal.ofReal (deriv f t)) = ⊤ := by
  let D := A ∩ {x | DifferentiableAt ℝ f x}
  let Z := A \ D
  have hd : MeasurableSet D := ha.measurableSet.inter (measurableSet_of_differentiableAt _ _)
  have hz : volume Z = 0 := by
    apply measure_mono_null _ (ae_iff.mp ((ae_restrict_iff' ha.measurableSet).mp (regular_ae ha hf)))
    exact fun _ ht he => ht.2 ⟨ht.1,he ht.1⟩
  have h0 : volume (f '' Z) = 0 := nonsingular hf hb h sdiff_subset hz
  have hu : Ioi B \ (f '' Z) ⊆ f '' D := by
    rintro y ⟨hy,hn⟩
    obtain ⟨x,hx,rfl⟩ := hi hy
    exact ⟨x,Classical.byContradiction fun h' => hn ⟨x,⟨hx,h'⟩,rfl⟩,rfl⟩
  have hj := lintegral_deriv_eq_volume_image_of_monotoneOn (f' := deriv f) hd
    (fun _ ht => (show DifferentiableAt ℝ f _ from ht.2).hasDerivAt.hasDerivWithinAt)
    (hf.mono (show D ⊆ A from inter_subset_left))
  apply top_unique
  calc
    ⊤ = volume (Ioi B \ f '' Z) := by rw [measure_sdiff_null h0, Real.volume_Ioi]
    _ ≤ volume (f '' D) := measure_mono hu
    _ = _ := hj.symm
    _ ≤ _ := lintegral_mono_set inter_subset_left

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
