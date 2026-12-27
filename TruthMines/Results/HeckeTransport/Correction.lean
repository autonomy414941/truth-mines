module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A correction from an invariant subspace for the triangular action -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.HeckeTransport


variable {K V Y Z : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]

/-- A subspace containing the horizontal kernel of a probe admits a
linear section on its projected domain that factors through the probe.
When the probe reads finitely many dual evaluations, so does this section. -/
theorem sectionThroughProbe (W : Submodule K (V × Y)) (a : Y →ₗ[K] Z)
    (ha : ∀ y, a y = 0 → ((0 : V),y) ∈ W) :
    ∃ F : Z →ₗ[K] V, ∀ v y, (v,y) ∈ W → (F (a y), y) ∈ W := by
  let b : W →ₗ[K] Z := a ∘ₗ (LinearMap.snd K V Y) ∘ₗ W.subtype
  have hsur : LinearMap.range b.rangeRestrict = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨z,w,hw⟩
    exact ⟨w, Subtype.ext hw⟩
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective b.rangeRestrict hsur
  let f := (LinearMap.fst K V Y) ∘ₗ W.subtype ∘ₗ s
  obtain ⟨F, hF⟩ := LinearMap.exists_extend f
  refine ⟨F, fun v y h ↦ ?_⟩
  let z : LinearMap.range b := ⟨a y, ⟨⟨(v,y), h⟩, rfl⟩⟩
  have he : F (a y) = (s z).val.1 := LinearMap.congr_fun hF z
  have hs' : a (s z).val.2 = a y := congrArg Subtype.val (LinearMap.congr_fun hs z)
  have hz : ((0:V), y - (s z).val.2) ∈ W :=
    ha _ (by rw [map_sub, hs', sub_self])
  have hw := W.add_mem (s z).property hz
  rw [he]
  have eq : (s z).val + ((0:V), y - (s z).val.2) = ((s z).val.1,y) := by
    ext <;> simp
  rwa [eq] at hw

/-- The two translations in the mixed difference fix respectively
the vertical part of W and the quotient by its horizontal projection.
The correction is chosen once, before any of the translations. -/
theorem mixedCorrection {ι : Type*} (W : Submodule K (V × Y)) (a : Y →ₗ[K] Z)
    (ha : ∀ y, a y = 0 → ((0 : V),y) ∈ W)
    (P : ι → V →ₗ[K] V) (Q : ι → Y →ₗ[K] Y) (D : ι → Y →ₗ[K] V)
    (hW : ∀ t v y, (v,y) ∈ W → (P t v + D t (Q t y), Q t y) ∈ W) :
    ∃ F : Z →ₗ[K] V, ∀ t u w : ι,
      (∀ v, (v,(0:Y)) ∈ W → P u v = v) →
      (∀ y, ∃ v, (v, Q w y - y) ∈ W) →
      ∀ y, let z := Q w y - y
           let e := P t (F (a z)) + D t (Q t z) - F (a (Q t z))
           P u e - e = 0 := by
  obtain ⟨F, hF⟩ := sectionThroughProbe W a ha
  refine ⟨F, fun t u w hu hw y ↦ ?_⟩
  obtain ⟨v,hv⟩ := hw y
  have h := hW t _ _ (hF _ _ hv)
  have hh := W.sub_mem h (hF _ _ h)
  rw [Prod.mk_sub_mk, sub_self] at hh
  exact sub_eq_zero.mpr (hu _ hh)

end TruthMines.Results.HeckeTransport
