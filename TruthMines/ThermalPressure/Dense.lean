module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Density of the image on invariant spaces of test functions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On an invariant subspace of test functions, strict positivity makes
the image dense for the original Hilbert norm. No completeness of the
test space or inverse norm bound is required. -/
theorem approx_invariant (S : Submodule ℂ H) (K : H →L[ℂ] H)
    (hp : ∀ v : H, v ≠ 0 → 0 < (⟪v, K v⟫_ℂ).re) (hs : ∀ v ∈ S, K v ∈ S)
    {f : H} (hf : f ∈ S) {δ : ℝ} (hd : 0 < δ) :
    ∃ v ∈ S, ‖f - K v‖ < δ := by
  let A := S.map K.toLinearMap
  let M := A.topologicalClosure
  let : CompleteSpace M := A.isClosed_topologicalClosure.completeSpace_coe
  have hA : A ≤ S := by
    rintro _ ⟨v, hv, rfl⟩
    exact hs v hv
  have hM : M ≤ S.topologicalClosure := Submodule.topologicalClosure_mono hA
  have hk : Set.MapsTo K S A := fun v hv => ⟨v, hv, rfl⟩
  let g := M.starProjection f
  have hg : g ∈ M := M.starProjection_apply_mem f
  have hr : f - g ∈ Mᗮ := M.sub_starProjection_mem_orthogonal f
  have hK : K (f-g) ∈ M := hk.closure K.continuous
    (S.topologicalClosure.sub_mem (subset_closure (s := (S : Set H)) hf) (hM hg))
  have he : f = g := by
    by_contra h
    have hu := hp (f-g) (sub_ne_zero.mpr h)
    have hv : ⟪f-g, K (f-g)⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ _).mp hr _ hK
    rw [hv, Complex.zero_re] at hu
    exact lt_irrefl _ hu
  have hm : f ∈ closure (A : Set H) := he ▸ hg
  obtain ⟨v, ⟨w, hw, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp hm δ hd
  exact ⟨w, hw, by rw [dist_eq_norm] at hv; exact hv⟩

end TruthMines.ThermalPressure
