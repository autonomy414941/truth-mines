module

public import TruthMines.ExponentialDigits.Monomials
public import TruthMines.MahlerPeriods.FiniteCoefficients

/-!
# Disjoint algebraic closures

A sampling need only work for one finite list of values at a time.
Moving to the algebraic closures allows arbitrary algebraic coefficients
on the exponential side after the application of the product estimate.
-/

public section
noncomputable section

namespace TruthMines.ExponentialDigits

open Core.NumberTheory.Transcendence MahlerPeriods ExponentialSubspace

private theorem product_bound [Sampling] : ProductBound exponentialField :=
  productBound_of_integer integerProduct (fun z => z.property)

theorem exp_mem (a : qbar) : Complex.exp a ∈ exponentialExtension :=
  IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩

/-- Linear disjointness over the algebraic numbers, even after taking
both relative algebraic closures inside the complex numbers. -/
theorem closures_disjoint {M : IntermediateField qbar ℂ}
    (hm : ∀ (I : Type) [Fintype I] (x : I → ℂ), (∀ i, x i ∈ M) →
      ∃ _ : Sampling, ∀ i, x i ∈ finiteApproximationField) :
    M.acl.LinearDisjoint exponentialExtension.acl := by
  suffices M.AlgebraicDisjoint exponentialExtension from this.acl.linearDisjoint
  intro I x hx hy
  have h : AlgebraicIndependent exponentialField x := by
    refine algebraicIndependent_of_finite_type fun t ht => ?_
    let : Fintype t := ht.fintype
    obtain ⟨σ, hs⟩ := hm t (fun i => x i) fun i => hy i
    exact finite_algebraicIndependent product_bound hs (hx.comp _ Subtype.val_injective)
  exact (IntermediateField.ai_acl_iff.mpr h).mono_base extension_le

end TruthMines.ExponentialDigits
