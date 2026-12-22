module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Hereditarily indecomposable spaces

A complex Banach space is *hereditarily indecomposable* (Gowers–Maurey) if it is
infinite-dimensional and none of its closed subspaces is the topological direct sum of two
infinite-dimensional closed subspaces. The property is used through
`finiteDimensional_or_of_norm_le`: two subspaces at positive distance from each other cannot both be
infinite-dimensional. It passes to infinite-dimensional closed subspaces and to quotients by
finite-dimensional subspaces.
-/

@[expose] public section

open Module Set

namespace TruthMines.HereditarilyIndecomposableIsometries

/-- A complex Banach space is hereditarily indecomposable if it is infinite-dimensional and no
closed subspace is the topological direct sum of two infinite-dimensional closed subspaces. In a
Banach space the sum of two closed subspaces `Y`, `Z` with `Y ⊓ Z = ⊥` is topologically direct
exactly when `Y ⊔ Z` is closed. -/
structure IsHereditarilyIndecomposable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Prop where
  infinite : ¬ FiniteDimensional ℂ X
  indecomposable : ∀ Y Z : Submodule ℂ X, IsClosed (Y : Set X) → IsClosed (Z : Set X) →
    Disjoint Y Z → IsClosed ((Y ⊔ Z : Submodule ℂ X) : Set X) →
    FiniteDimensional ℂ Y ∨ FiniteDimensional ℂ Z

namespace IsHereditarilyIndecomposable

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Two subspaces at positive distance from each other cannot both be infinite-dimensional. -/
theorem finiteDimensional_or_of_norm_le [CompleteSpace X] (hX : IsHereditarilyIndecomposable X)
    (Y Z : Submodule ℂ X) (C : ℝ) (h : ∀ y ∈ Y, ∀ z ∈ Z, ‖y‖ ≤ C * ‖y + z‖) :
    FiniteDimensional ℂ Y ∨ FiniteDimensional ℂ Z := by
  have hcl : ∀ y ∈ Y.topologicalClosure, ∀ z ∈ Z.topologicalClosure, ‖y‖ ≤ C * ‖y + z‖ := by
    intro y hy z hz
    have h1 : IsClosed {p : X × X | ‖p.1‖ ≤ C * ‖p.1 + p.2‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have h2 : (Y : Set X) ×ˢ (Z : Set X) ⊆ {p : X × X | ‖p.1‖ ≤ C * ‖p.1 + p.2‖} :=
      fun p hp => h p.1 hp.1 p.2 hp.2
    have h3 : (y, z) ∈ closure ((Y : Set X) ×ˢ (Z : Set X)) := by
      rw [closure_prod_eq]; exact ⟨hy, hz⟩
    exact closure_minimal h2 h1 h3
  have hdisj : Disjoint Y.topologicalClosure Z.topologicalClosure := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have := hcl x hx (-x) (Submodule.neg_mem _ hx')
    simpa using this
  have hsum : IsClosed ((Y.topologicalClosure ⊔ Z.topologicalClosure : Submodule ℂ X) : Set X) := by
    let f : Y.topologicalClosure × Z.topologicalClosure →L[ℂ] X :=
      Y.topologicalClosure.subtypeL.coprod Z.topologicalClosure.subtypeL
    have hf : ∀ p, f p = (p.1 : X) + p.2 := fun p => rfl
    have hanti : AntilipschitzWith (Real.toNNReal (|C| + 1)) f := by
      refine AddMonoidHomClass.antilipschitz_of_bound f fun p => ?_
      have h1 : ‖(p.1 : X)‖ ≤ |C| * ‖f p‖ := by
        refine (hcl _ p.1.2 _ p.2.2).trans ?_
        rw [hf]
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
      have h2 : ‖(p.2 : X)‖ ≤ ‖f p‖ + ‖(p.1 : X)‖ := by
        have : (p.2 : X) = f p - p.1 := by rw [hf]; abel
        rw [this]; exact norm_sub_le _ _
      rw [Real.coe_toNNReal _ (by positivity), Prod.norm_def]
      refine max_le ?_ ?_
      · calc ‖p.1‖ = ‖(p.1 : X)‖ := rfl
          _ ≤ |C| * ‖f p‖ := h1
          _ ≤ (|C| + 1) * ‖f p‖ := by nlinarith [norm_nonneg (f p)]
      · calc ‖p.2‖ = ‖(p.2 : X)‖ := rfl
          _ ≤ (|C| + 1) * ‖f p‖ := by linarith
    have hr := hanti.isClosed_range f.uniformContinuous
    convert hr using 1
    ext x
    simp only [SetLike.mem_coe, Submodule.mem_sup, mem_range, hf]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, p.1.2, _, p.2.2, rfl⟩
  rcases hX.indecomposable _ _ Y.isClosed_topologicalClosure Z.isClosed_topologicalClosure hdisj
    hsum with h' | h'
  · exact Or.inl (Submodule.finiteDimensional_of_le Y.le_topologicalClosure)
  · exact Or.inr (Submodule.finiteDimensional_of_le Z.le_topologicalClosure)

/-- An infinite-dimensional closed subspace of a hereditarily indecomposable space is hereditarily
indecomposable. -/
theorem subspace (hX : IsHereditarilyIndecomposable X) (M : Submodule ℂ X)
    (hM : IsClosed (M : Set X)) (hinf : ¬ FiniteDimensional ℂ M) :
    IsHereditarilyIndecomposable M := by
  refine ⟨hinf, fun Y Z hY hZ hd hs => ?_⟩
  have hemb : Topology.IsClosedEmbedding (M.subtype : M → X) := hM.isClosedEmbedding_subtypeVal
  have hinj : Function.Injective M.subtype := M.injective_subtype
  have hcl : ∀ W : Submodule ℂ M, IsClosed (W : Set M) →
      IsClosed ((W.map M.subtype : Submodule ℂ X) : Set X) :=
    fun W hW => by
      rw [Submodule.map_coe]
      exact hemb.isClosedMap _ hW
  have hfin : ∀ W : Submodule ℂ M, FiniteDimensional ℂ (W.map M.subtype) → FiniteDimensional ℂ W :=
    fun W hW => (Submodule.equivMapOfInjective M.subtype hinj W).symm.finiteDimensional
  have h := hX.indecomposable (Y.map M.subtype) (Z.map M.subtype) (hcl _ hY) (hcl _ hZ)
    ((Submodule.disjoint_map hinj hd)) (by rw [← Submodule.map_sup]; exact hcl _ hs)
  exact h.imp (hfin _) (hfin _)

/-- The quotient of a hereditarily indecomposable space by a finite-dimensional subspace is
hereditarily indecomposable. -/
theorem quotient (hX : IsHereditarilyIndecomposable X) (U : Submodule ℂ X)
    [FiniteDimensional ℂ U] [hU : IsClosed (U : Set X)] :
    IsHereditarilyIndecomposable (X ⧸ U) := by
  refine ⟨fun h => hX.infinite (Module.Finite.of_submodule_quotient U), fun Y Z hY hZ hd hs => ?_⟩
  have hq : Continuous (U.mkQ : X → X ⧸ U) := U.mkQL.continuous
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional U
  have hU0 : ∀ u ∈ U, U.mkQ u = 0 := fun u hu => (Submodule.Quotient.mk_eq_zero U).mpr hu
  let Y' : Submodule ℂ X := Y.comap U.mkQ ⊓ π.ker
  let Z' : Submodule ℂ X := Z.comap U.mkQ
  have hUZ : U ≤ Z' := fun u hu => by
    change U.mkQ u ∈ Z
    rw [hU0 u hu]; exact Z.zero_mem
  have hUY : Y.comap U.mkQ ≤ Y' ⊔ U := fun y hy => by
    have h1 : y - π y ∈ Y' := by
      refine ⟨?_, ?_⟩
      · change U.mkQ (y - π y) ∈ Y
        rw [map_sub, hU0 _ (π y).2, sub_zero]; exact hy
      · change π (y - π y) = 0
        rw [map_sub, hπ, sub_self]
    have := Submodule.add_mem_sup h1 (π y).2
    simpa using this
  have hYcl : IsClosed (Y' : Set X) :=
    (hY.preimage hq).inter π.isClosed_ker
  have hZcl : IsClosed (Z' : Set X) := hZ.preimage hq
  have hdisj : Disjoint Y' Z' := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have h1 : U.mkQ x = 0 := (Submodule.disjoint_def.mp hd) _ hx.1 hx'
    have h2 : x ∈ U := (Submodule.Quotient.mk_eq_zero U).mp h1
    have h3 : π x = 0 := hx.2
    have h4 := hπ ⟨x, h2⟩
    rw [h3] at h4
    exact (congrArg Subtype.val h4).symm
  have hsup : Y' ⊔ Z' = (Y ⊔ Z).comap U.mkQ := by
    refine le_antisymm (sup_le (inf_le_left.trans (Submodule.comap_mono le_sup_left))
      (Submodule.comap_mono le_sup_right)) fun x hx => ?_
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (show U.mkQ x ∈ Y ⊔ Z from hx)
    obtain ⟨y, rfl⟩ := U.mkQ_surjective y
    have h1 : x - y ∈ Z' := by
      change U.mkQ (x - y) ∈ Z
      rw [map_sub, ← hyz, add_sub_cancel_left]; exact hz
    have h2 : y ∈ Y' ⊔ Z' := (sup_le_sup_left hUZ Y') (hUY hy)
    have := Submodule.add_mem _ h2 ((le_sup_right : Z' ≤ Y' ⊔ Z') h1)
    simpa using this
  have hscl : IsClosed ((Y' ⊔ Z' : Submodule ℂ X) : Set X) := by
    rw [hsup]; exact hs.preimage hq
  have himg : ∀ W : Submodule ℂ (X ⧸ U), FiniteDimensional ℂ (W.comap U.mkQ) →
      FiniteDimensional ℂ W := fun W hW => by
    have : W = (W.comap U.mkQ).map U.mkQ :=
      (Submodule.map_comap_eq_of_surjective U.mkQ_surjective W).symm
    rw [this]; infer_instance
  rcases hX.indecomposable Y' Z' hYcl hZcl hdisj hscl with h | h
  · refine Or.inl (himg Y ?_)
    exact Submodule.finiteDimensional_of_le hUY
  · exact Or.inr (himg Z h)

end IsHereditarilyIndecomposable

end TruthMines.HereditarilyIndecomposableIsometries
