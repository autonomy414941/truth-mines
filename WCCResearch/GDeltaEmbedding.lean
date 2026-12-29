module
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Separation.PerfectlyNormal
public import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Complete metrizability of an embedded Gδ

The ambient space need not be separable. Attach reciprocals of the continuous
functions defining the excluded closed sets to realize a closed embedding.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Topology TopologicalSpace

namespace TruthMines.Results.WeakCosmicCensorship.Weighted

theorem complete_of_embedding_gdelta {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IsCompletelyMetrizableSpace Y] {f : X → Y} (hf : IsEmbedding f) (hg : IsGδ (range f)) :
    IsCompletelyMetrizableSpace X := by
  obtain ⟨U,ho,hu⟩ := isGδ_iff_eq_iInter_nat.mp hg
  choose φ hφ _ using fun n =>
    perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp
      (inferInstance : PerfectlyNormalSpace Y) (U n)ᶜ (ho n).isClosed_compl
  have mem (y : Y) (n : ℕ) : y ∈ U n ↔ φ n y ≠ 0 := by
    rw [← not_iff_not, ← mem_compl_iff, hφ]
    simp
  have nz (x : X) (n : ℕ) : φ n (f x) ≠ 0 :=
    (mem _ n).mp (mem_iInter.mp (hu ▸ (mem_range_self x : f x ∈ range f)) n)
  let F (x : X) : Y × (ℕ → ℝ) := (f x, fun n => (φ n (f x))⁻¹)
  have hc : Continuous F := hf.continuous.prodMk (continuous_pi fun n =>
    ((φ n).continuous.comp hf.continuous).inv₀ (fun x => nz x n))
  have he : IsEmbedding F := IsEmbedding.of_comp hc continuous_fst hf
  have eq : range F = ⋂ n : ℕ, {p : Y × (ℕ → ℝ) | φ n p.1 * p.2 n = 1} := by
    ext p
    rw [mem_iInter]
    constructor
    · rintro ⟨x,rfl⟩ n
      exact mul_inv_cancel₀ (nz x n)
    · intro h
      rcases p with ⟨y,t⟩
      have h' (n : ℕ) : φ n y * t n = 1 := h n
      have hy : y ∈ range f := by
        rw [hu,mem_iInter]
        intro n
        apply (mem y n).mpr
        exact left_ne_zero_of_mul_eq_one (h' n)
      obtain ⟨x,rfl⟩ := hy
      refine ⟨x,Prod.ext rfl (funext fun n => ?_)⟩
      exact inv_eq_of_mul_eq_one_right (h' n)
  have closed : IsClosed (range F) := by
    rw [eq]
    exact isClosed_iInter fun n => isClosed_eq (((φ n).continuous.comp continuous_fst).mul
      ((continuous_apply n).comp continuous_snd)) continuous_const
  exact (show IsClosedEmbedding F from ⟨he,closed⟩).IsCompletelyMetrizableSpace

end TruthMines.Results.WeakCosmicCensorship.Weighted
