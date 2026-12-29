module

public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Localization.Integral

/-! # Choosing the independent parameters among the input coordinates -/

@[expose] public section

open Algebra
noncomputable section
namespace UniformSquarefree

variable {L ι : Type} [Field L] [CharZero L]

lemma parameters [Fintype ι] (z : ι → L) :
    let E := Algebra.adjoin ℤ (Set.range z)
    ∃ (τ : Type) (_ : Fintype τ) (u : τ → E) (j : τ → ι),
      IsTranscendenceBasis ℤ u ∧ AlgebraicIndependent ℚ (z ∘ j) ∧ E.val ∘ u = z ∘ j := by
  classical
  let E := Algebra.adjoin ℤ (Set.range z)
  let w : ι → E := fun i =>
    ⟨z i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let B := Algebra.adjoin ℤ (Set.range w)
  have he : B.map E.val = E := by
    unfold B
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have ha : Algebra.IsAlgebraic B E := by
    constructor
    intro x
    have hm : E.val x ∈ B.map E.val := he.symm ▸ x.property
    obtain ⟨y,hy,hyx⟩ := hm
    have hx : algebraMap B E ⟨y,hy⟩ = x := Subtype.ext hyx
    rw [← hx]
    exact isAlgebraic_algebraMap _
  obtain ⟨t,ht,hb⟩ := exists_isTranscendenceBasis_subset (R := ℤ) (Set.range w)
  let u : t → E := Subtype.val
  have hf : t.Finite := (Set.finite_range w).subset ht
  choose j hj using fun i : t => ht i.property
  have hm : E.val ∘ u = z ∘ j := funext fun i => congrArg E.val (hj i).symm
  refine ⟨t,hf.fintype,u,j,hb,?_,hm⟩
  rw [← hm]
  have : Algebra.IsAlgebraic ℤ ℚ :=
    (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).mpr inferInstance
  exact (hb.1.map (f := E.val) Subtype.val_injective.injOn).extendScalars ℚ

end UniformSquarefree
