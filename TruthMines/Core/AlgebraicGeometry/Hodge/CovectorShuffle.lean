module

public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.Order.Hom.PowersetCard
import Mathlib.GroupTheory.Perm.Finite

/-!
# Exterior shuffle indices

The canonical indexing of the quotient of slot permutations by internal
block permutations, shared by the de Rham and flat Hodge pairings.
-/

public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann

open Set Equiv Function

noncomputable section

variable {k l : ℕ}

private def leftOfPerm (σ : Perm (Fin k ⊕ Fin l)) : powersetCard (Fin (k+l)) k :=
  ⟨Finset.univ.image (fun i : Fin k => finSumFinEquiv (σ (Sum.inl i))), by
    change (Finset.univ.image (finSumFinEquiv ∘ σ ∘ fun i : Fin k => Sum.inl i)).card=k
    rw [Finset.card_image_of_injective _ (finSumFinEquiv.injective.comp
      (σ.injective.comp Sum.inl_injective)), Finset.card_univ, Fintype.card_fin]⟩

private theorem mem_leftOfPerm (σ : Perm (Fin k ⊕ Fin l)) (i : Fin (k+l)) :
    i ∈ (leftOfPerm σ).val ↔ ∃ j : Fin k, finSumFinEquiv (σ (Sum.inl j)) = i := by
  simp [leftOfPerm]

private theorem leftImage_same_of_related (σ τ : Perm (Fin k ⊕ Fin l))
    (h : QuotientGroup.leftRel ((Perm.sumCongrHom (Fin k) (Fin l)).range) σ τ) :
    leftOfPerm σ = leftOfPerm τ := by
  rw [QuotientGroup.leftRel_apply] at h
  obtain ⟨⟨p,q⟩,hpq⟩ := h
  have he : τ = σ * (Perm.sumCongrHom (Fin k) (Fin l)) (p,q) := by
    rw [hpq, mul_inv_cancel_left]
  apply Subtype.ext
  ext i
  rw [mem_leftOfPerm, mem_leftOfPerm, he]
  simp only [Perm.coe_mul, Function.comp_apply, Perm.sumCongrHom_apply, Equiv.sumCongr_apply,
    Sum.map_inl]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨p.symm j, by simpa using hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨p j,hj⟩

private theorem related_of_leftImage_same (σ τ : Perm (Fin k ⊕ Fin l))
    (h : leftOfPerm σ = leftOfPerm τ) :
    QuotientGroup.leftRel ((Perm.sumCongrHom (Fin k) (Fin l)).range) σ τ := by
  rw [QuotientGroup.leftRel_apply]
  apply Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
  rintro _ ⟨j,rfl⟩
  have hmem : finSumFinEquiv (τ (Sum.inl j)) ∈ (leftOfPerm σ).val := by
    rw [h, mem_leftOfPerm]
    exact ⟨j,rfl⟩
  obtain ⟨i,hi⟩ := (mem_leftOfPerm σ _).mp hmem
  refine ⟨i,?_⟩
  change Sum.inl i = σ.symm (τ (Sum.inl j))
  rw [← finSumFinEquiv.injective hi, σ.symm_apply_apply]

private def collapseShuffle (q : Perm.ModSumCongr (Fin k) (Fin l)) :
    powersetCard (Fin (k+l)) k :=
  Quotient.liftOn' q leftOfPerm leftImage_same_of_related

private theorem collapseShuffle_injective : Injective (collapseShuffle (k:=k) (l:=l)) := by
  intro a b
  refine Quotient.inductionOn₂' a b (fun σ τ h => ?_)
  exact Quotient.sound' (related_of_leftImage_same σ τ h)

/-- The increasing enumeration of the selected slots. -/
@[expose] def orderedLeft (s : powersetCard (Fin (k+l)) k) :
    Fin k ≃ {i : Fin (k+l) // i ∈ (s.val : Set (Fin (k+l)))} :=
  (s.val.orderIsoOfFin s.property).toEquiv

/-- The increasing enumeration of the complementary slots. -/
@[expose] def orderedRight (s : powersetCard (Fin (k+l)) k) :
    Fin l ≃ {i : Fin (k+l) // i ∈ ((s.val : Set (Fin (k+l)))ᶜ : Set (Fin (k+l)))} :=
  let hc : s.valᶜ.card = l := by rw [Finset.card_compl, Fintype.card_fin, s.property]; omega
  (s.valᶜ.orderIsoOfFin hc).toEquiv.trans
    (Equiv.subtypeEquivRight (fun i => by
      change i ∈ s.valᶜ ↔ i ∉ s.val
      exact Finset.mem_compl))

/-- The unique order-preserving shuffle for the selected slots. -/
@[expose] def sortedShuffle (s : powersetCard (Fin (k+l)) k) : Perm (Fin k ⊕ Fin l) :=
  ((orderedLeft s).sumCongr (orderedRight s)).trans
    ((s.val : Set (Fin (k+l))).sumCompl.trans finSumFinEquiv.symm)

private theorem collapse_sorted (s : powersetCard (Fin (k+l)) k) :
    leftOfPerm (sortedShuffle s) = s := by
  apply Subtype.ext
  ext i
  rw [mem_leftOfPerm]
  simp only [sortedShuffle, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Set.sumCompl_apply_inl, Equiv.apply_symm_apply]
  constructor
  · rintro ⟨j,rfl⟩
    exact ((orderedLeft s) j).property
  · intro hi
    exact ⟨(orderedLeft s).symm ⟨i,hi⟩,
      congrArg Subtype.val ((orderedLeft s).apply_symm_apply ⟨i,hi⟩)⟩

/-- Shuffle cosets are classified by the subset occupied by the left inputs. -/
def shuffleEquiv : Perm.ModSumCongr (Fin k) (Fin l) ≃ powersetCard (Fin (k+l)) k :=
  Equiv.ofBijective collapseShuffle ⟨collapseShuffle_injective, fun s => ⟨
    Quotient.mk'' (sortedShuffle s), collapse_sorted s⟩⟩

/-- The increasing shuffle represents the coset of a selected subset. -/
theorem shuffleEquiv_symm_apply (s : powersetCard (Fin (k+l)) k) :
    shuffleEquiv.symm s = Quotient.mk'' (sortedShuffle s) :=
  (Equiv.symm_apply_eq _).2 (collapse_sorted s).symm

/-- A slot lies in the subset of a shuffle precisely when it is attained from
the left block of any representative. -/
theorem mem_shuffleEquiv_mk (σ : Perm (Fin k ⊕ Fin l)) (i : Fin (k + l)) :
    i ∈ (shuffleEquiv (Quotient.mk'' σ)).val ↔
      ∃ j : Fin k, finSumFinEquiv (σ (Sum.inl j)) = i :=
  mem_leftOfPerm σ i

end

end TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann

end
