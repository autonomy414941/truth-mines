module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Riesz representation on a test image and the closed residual graph.
-/

@[expose] public section
set_option autoImplicit false

open Filter Function
open scoped RealInnerProductSpace

namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
noncomputable section

/-- Riesz representation of a functional controlled by the norm of an adjoint test
image. No closed range or pre-existing solution operator is assumed. -/
theorem represent_on_test_image {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [AddCommGroup X] [Module ℝ X]
    (A : X →ₗ[ℝ] H) (ℓ : X →ₗ[ℝ] ℝ) (C : ℝ) (hC : 0 ≤ C)
    (bound : ∀ x, ‖ℓ x‖ ≤ C * ‖A x‖) :
    ∃ u : H, ‖u‖ ≤ C ∧ ∀ x : X, inner ℝ u (A x) = ℓ x := by
  let q := A.rangeRestrict
  have hq : Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x, Subtype.ext hx⟩
  have hk : LinearMap.ker q ≤ LinearMap.ker ℓ := by
    intro x hx
    have hz : A x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp (by simpa [hz] using bound x))
  let F := (q.liftOfSurjective hq) ⟨ℓ, hk⟩
  have hF (x : X) : F (q x) = ℓ x := LinearMap.equivOfSurjective_apply hq hk
  have hbound (y : LinearMap.range A) : ‖F y‖ ≤ C * ‖y‖ := by
    obtain ⟨x, rfl⟩ := hq y
    rw [hF]
    exact bound x
  let L := F.mkContinuous C hbound
  obtain ⟨E, hext, hn⟩ := exists_extension_norm_eq (LinearMap.range A) L
  let u := (InnerProductSpace.toDual ℝ H).symm E
  have hu : InnerProductSpace.toDual ℝ H u = E := (InnerProductSpace.toDual ℝ H).apply_symm_apply _
  refine ⟨u, ?_, ?_⟩
  · calc
      ‖u‖ = ‖E‖ := (InnerProductSpace.toDual ℝ H).symm.norm_map _
      _ = ‖L‖ := hn
      _ ≤ C := L.opNorm_le_bound hC hbound
  · intro x
    calc
      inner ℝ u (A x) = InnerProductSpace.toDual ℝ H u (A x) := rfl
      _ = E (A x) := by rw [hu]
      _ = L (q x) := hext (q x)
      _ = ℓ x := hF x

end
end TruthMines.Core.Analysis.HyperbolicPDE.Variational

noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

variable {D X ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A closed graph of actual bounded test residuals yields a bounded solution map as
soon as the two PDE-specific existence and homogeneous uniqueness arguments are proved.
There is no finite- or countable-dimensional assumption on the test class. -/
theorem solutionMap_of_test_residuals (R : ι → (D × X) →L[ℝ] ℝ)
    (hex : ∀ d, ∃ x, ∀ i, R i (d,x) = 0)
    (hker : ∀ x, (∀ i, R i (0,x) = 0) → x = 0) :
    ∃ S : D →L[ℝ] X, ∀ d x, (∀ i, R i (d,x) = 0) ↔ x = S d := by
  let Γ : Submodule ℝ (D × X) := ⨅ i, (R i).ker
  have hΓ (y : D × X) : y ∈ Γ ↔ ∀ i, R i y = 0 := by
    simp [Γ, LinearMap.mem_ker]
  have hc : IsClosed (Γ : Set (D × X)) := by
    have hset : (Γ : Set (D × X)) = ⋂ i, ((R i).ker : Set (D × X)) := by
      ext y; simp [Γ]
    rw [hset]
    exact isClosed_iInter (fun i => (R i).isClosed_ker)
  letI : CompleteSpace Γ := hc.completeSpace_coe
  let P := (ContinuousLinearMap.fst ℝ D X).comp Γ.subtypeL
  let Q := (ContinuousLinearMap.snd ℝ D X).comp Γ.subtypeL
  have hi : Function.Injective P := by
    apply (injective_iff_map_eq_zero P).mpr
    rintro ⟨⟨d,x⟩,hx⟩ hd
    change d = 0 at hd
    subst d
    have hz := hker x ((hΓ (0,x)).mp hx)
    subst x
    rfl
  have hs : Function.Surjective P := by
    intro d
    obtain ⟨x,hx⟩ := hex d
    exact ⟨⟨(d,x), (hΓ _).mpr hx⟩,rfl⟩
  let E := ContinuousLinearEquiv.ofBijective P (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  refine ⟨Q.comp E.symm.toContinuousLinearMap, ?_⟩
  intro d x
  constructor
  · intro h
    let z : Γ := ⟨(d,x),(hΓ _).mpr h⟩
    change Q z = Q (E.symm d)
    exact congrArg Q ((E.symm_apply_apply z).symm)
  · intro h
    change x = Q (E.symm d) at h
    have hz := (E.symm d).property
    have hd := E.apply_symm_apply d
    change (E.symm d).val.1 = d at hd
    have eq : (E.symm d).val = (d,x) := Prod.ext hd h.symm
    exact (hΓ _).mp (eq ▸ hz)

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
