module

public import TruthMines.Core.NumberTheory.Transcendence.Fields.Disjoint
public import TruthMines.MahlerPeriods.ActionAlgebra

/-!
# Disjointness by transfer from a smaller field

The product inequality used for a field of coefficients may hold over
a smaller field with the same algebraic closure. This permits arithmetic
hypotheses on the generators before algebraic extension.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence

/-- An algebraic extension of a subfield of the algebraic closure of
a field with the product estimate suffices. -/
def ProductField (K : IntermediateField qbar ℂ) : Prop :=
  ∃ E : IntermediateField ℚ ℂ, (∀ [Sampling], ProductBound E) ∧ K.restrictScalars ℚ ≤ E.acl

variable {K : IntermediateField qbar ℂ}

theorem ProductField.actions_disjoint (hK : ProductField K) {M : IntermediateField qbar ℂ}
    (hm : ∀ (I : Type) [Fintype I] (x : I → ℂ), (∀ i, x i ∈ M) →
      ∃ _ : Sampling, ∀ i, x i ∈ actionField) :
    M.acl.LinearDisjoint K.acl := by
  obtain ⟨E,hE,he⟩ := hK
  suffices M.AlgebraicDisjoint K from this.acl.linearDisjoint
  intro I x hx hy
  have h : AlgebraicIndependent E x := by
    refine algebraicIndependent_of_finite_type fun t ht => ?_
    let : Fintype t := ht.fintype
    obtain ⟨σ, hs⟩ := hm t (fun i => x i) fun i => hy i
    exact action_algebraicIndependent hE hs (hx.comp _ Subtype.val_injective)
  exact (IntermediateField.ai_acl_iff.mpr h).mono_base he

theorem ProductField.closures_disjoint (hK : ProductField K) {M : IntermediateField qbar ℂ}
    (hm : ∀ (I : Type) [Fintype I] (x : I → ℂ), (∀ i, x i ∈ M) →
      ∃ _ : Sampling, ∀ i, x i ∈ finiteApproximationField) :
    M.acl.LinearDisjoint K.acl := by
  apply hK.actions_disjoint
  intro I _ x hx
  obtain ⟨σ,hs⟩ := hm I x hx
  exact ⟨σ,fun i => finiteApproximationField_le_actionField (hs i)⟩

theorem ProductField.algebraic_of_action (hK : ProductField K) [Sampling] {z : ℂ}
    (ha : IsAlgebraic K z) (h : z ∈ actionField) : z ∈ qbar := by
  have hd := hK.actions_disjoint (M := actionField)
    (fun _ _ _ h => ⟨inferInstance, h⟩)
  have hz : z ∈ actionField.acl ⊓ K.acl :=
    ⟨(IntermediateField.le_acl _) h, IntermediateField.mem_acl.mpr ha⟩
  rw [hd.inf_eq_bot] at hz
  obtain ⟨z, rfl⟩ := IntermediateField.mem_bot.mp hz
  exact z.property

theorem ProductField.algebraic_of_approximation (hK : ProductField K) [Sampling] {z : ℂ}
    (ha : IsAlgebraic K z) (h : z ∈ finiteApproximationField) : z ∈ qbar := by
  exact hK.algebraic_of_action ha (finiteApproximationField_le_actionField h)

end TruthMines.MahlerPeriods
