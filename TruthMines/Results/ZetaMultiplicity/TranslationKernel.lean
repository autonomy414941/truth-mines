module

public import TruthMines.Results.ZetaMultiplicity.EvenFrobenius
public import TruthMines.Results.ZetaMultiplicity.Transvections
public import TruthMines.Results.ZetaMultiplicity.FrobeniusConstituent
import all TruthMines.Results.ZetaMultiplicity.StronglyReal
import all TruthMines.Results.ZetaMultiplicity.SplitTorus

/-! # Translation invariance forces a trivial action -/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]

private theorem translations_kernel (K : Subgroup SL(2,F)) [K.Normal]
    (h : Odd.translations F ≤ K) : K = ⊤ := by
  have ht (x : F) : upper 1 x ∈ K := h (show upper 1 x ∈ Odd.translations F from ⟨x,rfl⟩)
  have he : anti (1 : Fˣ) ≠ 1 := by
    intro he
    have hu := congrArg (fun g : SL(2,F) => g.val 0 0) he
    simp [anti] at hu
  obtain ⟨g, hg⟩ := isConj_iff.mp (single he ((involution_iff _).mpr rfl))
  have hm : anti (1 : Fˣ) ∈ K := by
    rw [← hg]
    exact Subgroup.Normal.conj_mem inferInstance _ (ht 1) _
  exact Odd.generated_by_translations ht hm (by simp [anti])

variable [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]

theorem top_mult (i : Irr ℂ SL(2,F))
    (h : (cosetRep (Odd.translations F)).mult i = (cosetRep (⊥ : Subgroup SL(2,F))).mult i) :
    (cosetRep (⊤ : Subgroup SL(2,F))).mult i = (cosetRep (⊥ : Subgroup SL(2,F))).mult i := by
  rw [mult, mult, pair_comm, pair_comm i.rep, cosetRep, cosetRep, pair_perm,
    pair_perm_of_le_ker _ _ bot_le] at h
  have he : (i.rep.restrict (Odd.translations F)).ρ.invariants = ⊤ :=
    Submodule.eq_top_of_finrank_eq h
  have hk : Odd.translations F ≤ i.rep.ρ.ker := by
    intro g hg
    apply LinearMap.ext
    intro x
    have hx : x ∈ (i.rep.restrict (Odd.translations F)).ρ.invariants := by rw [he]; trivial
    exact hx ⟨g,hg⟩
  rw [mult, mult, pair_comm, pair_comm i.rep, cosetRep, cosetRep,
    pair_perm_of_le_ker _ _ (translations_kernel _ hk).symm.le,
    pair_perm_of_le_ker _ _ bot_le]

end TruthMines.ZetaMultiplicity.Split
