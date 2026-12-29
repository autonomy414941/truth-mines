module

public import TruthMines.Core.Geometry.Hodge.Pure.Projection

/-!
# Morphisms of arbitrary Tate degree

For pure rational Hodge structures of possibly different weights, a
morphism of degree d takes type (p,q) into type (p+d,q+d). This extends
the same-weight operations to composition of graded morphisms and
makes the sum-of-images form of strictness convenient to apply.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open LinearMap

namespace TruthMines.Core.Geometry.Hodge

namespace PureHodge


variable {V U T : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
variable [AddCommGroup T] [Module ℚ T]
variable [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] [FiniteDimensional ℚ T]
variable {v w t a b : ℤ} {H : PureHodge V v} {K : PureHodge U w} {L : PureHodge T t}

/-- A map preserving bidegrees after shifting the source by (d,d). -/
def IsTateMap (H : PureHodge V v) (K : PureHodge U w) (d : ℤ) (f : V →ₗ[ℚ] U) : Prop :=
  w = v + 2 * d ∧ ∀ p z, f.baseChange ℂ (H.proj (p-d) z) = K.proj p (f.baseChange ℂ z)

theorem isTateMap_id (H : PureHodge V v) : H.IsTateMap H 0 LinearMap.id := by
  refine ⟨by simp, ?_⟩
  intro p z
  rw [sub_zero]
  exact H.isMorphism_id p z

namespace IsTateMap

variable {f : V →ₗ[ℚ] U} {g : U →ₗ[ℚ] T}

theorem comp (hg : K.IsTateMap L b g) (hf : H.IsTateMap K a f) :
    H.IsTateMap L (a+b) (g ∘ₗ f) := by
  refine ⟨by rw [hg.1, hf.1]; omega, ?_⟩
  intro p z
  rw [baseChange_comp, comp_apply, comp_apply, show p-(a+b) = p-b-a by omega, hf.2, hg.2]

theorem range (hf : H.IsTateMap K a f) : K.IsSub f.range := by
  obtain ⟨rfl, h⟩ := hf
  exact IsMorphism.range (H := H.shift a) h

theorem map_coniveau (hf : H.IsTateMap K a f) (hH : H.Polarizable) (c : ℤ) :
    (H.coniveau (c-a)).map f = f.range ⊓ K.coniveau c := by
  obtain ⟨rfl, h⟩ := hf
  exact map_coniveau_shift (H := H) (d := a) h hH c

theorem range_le (hf : H.IsTateMap K a f) (hH : H.Polarizable) (he : H.InBand 0 ⊤)
    {c : ℤ} (hc : c ≤ a) : f.range ≤ K.coniveau c := by
  have ht : H.coniveau (c-a) = ⊤ := (H.coniveau_eq_top_iff _).mpr (he.lower (by omega))
  have h := hf.map_coniveau hH c
  rw [ht, Submodule.map_top] at h
  exact inf_eq_left.mp h.symm

end IsTateMap

end PureHodge

end TruthMines.Core.Geometry.Hodge
