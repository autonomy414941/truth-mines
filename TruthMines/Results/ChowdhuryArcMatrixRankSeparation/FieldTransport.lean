module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Projective
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Field9
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Transporting eight-point ranks and coordinate units between models of the field -/

@[expose] public section

open Matrix TruthMines.Core.LinearAlgebra.ArcMatrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

private theorem map_range_iff {F E I J : Type*} [Field F] [Field E] [Fintype J]
    (φ : F ≃+* E) (M : Matrix I J F) (x : I → F) :
    x ∈ Set.range M.mulVec ↔ φ ∘ x ∈ Set.range (M.map φ.toRingHom).mulVec := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨φ ∘ a, funext fun i => (RingHom.map_mulVec φ.toRingHom M a i).symm⟩
  · rintro ⟨a,ha⟩
    refine ⟨φ.symm ∘ a, ?_⟩
    ext i
    apply φ.toRingHom.injective
    rw [RingHom.map_mulVec]
    have hc : φ.toRingHom ∘ (φ.symm ∘ a) = a := funext fun _ => φ.apply_symm_apply _
    rw [hc, ha]
    rfl

private theorem rank_map_equiv {F E I J : Type*} [Field F] [Field E] [Finite F] [Finite E]
    [Fintype I] [Fintype J] (hF : 2 ≤ Nat.card F) (φ : F ≃+* E) (M : Matrix I J F) :
    M.rank = (M.map φ.toRingHom).rank := by
  classical
  let f : (I → F) ≃ (I → E) := Equiv.piCongrRight fun _ => φ.toEquiv
  let e : LinearMap.range M.mulVecLin ≃ LinearMap.range (M.map φ.toRingHom).mulVecLin :=
    f.subtypeEquiv fun x => map_range_iff φ M x
  have h := Nat.card_congr e
  rw [Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.range M.mulVecLin),
    Module.natCard_eq_pow_finrank (K := E) (V := LinearMap.range (M.map φ.toRingHom).mulVecLin),
    ← Nat.card_congr φ.toEquiv] at h
  exact Nat.pow_right_injective hF h

private noncomputable def field9Equiv (F : Type*) [Field F] [Finite F]
    (hq : Nat.card F = 9) : F ≃+* K9 := by
  let := Fintype.ofFinite F
  exact FiniteField.ringEquivOfCardEq (by
    rw [card_K9, ← Nat.card_eq_fintype_card, hq])

private theorem map_arc_signature {F E : Type*} [Field F] [Field E] [Finite F] [Finite E]
    (hF : 2 ≤ Nat.card F) (φ : F ≃+* E)
    (v : Matrix (Fin 8) (Fin 5) F) (hv : IsArc v) :
    ∃ w : Matrix (Fin 8) (Fin 5) E, IsArc w ∧
      (chowdhury v 1).rank = (chowdhury w 1).rank ∧
      ∀ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec ↔
        Pi.single C 1 ∈ Set.range (chowdhury w 1).mulVec := by
  classical
  refine ⟨v.map φ.toRingHom, ⟨hv.1, fun i => ?_⟩, ?_, fun C => ?_⟩
  · rw [show ((v.map φ.toRingHom).submatrix i id).det =
      φ.toRingHom ((v.submatrix i id).det) from (φ.toRingHom.map_det _).symm]
    exact (map_ne_zero φ).mpr (hv.2 i)
  · rw [chowdhury_map]
    exact rank_map_equiv hF φ _
  · rw [chowdhury_map]
    have h : φ ∘ (Pi.single C (1 : F)) = Pi.single C 1 := by
      funext D
      by_cases hd : D = C
      · subst D
        simp
      · simp [Pi.single_eq_of_ne hd]
    rw [← h]
    exact map_range_iff φ _ _

/-- Every arc over any field of order nine has a counterpart in the concrete
quadratic model with the same rank and the same set of coordinate units. -/
theorem field9_signature_transport {F : Type*} [Field F] [Finite F] (hq : Nat.card F = 9)
    (v : Matrix (Fin 8) (Fin 5) F) (hv : IsArc v) :
    ∃ w : Matrix (Fin 8) (Fin 5) K9, IsArc w ∧
      (chowdhury v 1).rank = (chowdhury w 1).rank ∧
      ∀ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec ↔
        Pi.single C 1 ∈ Set.range (chowdhury w 1).mulVec :=
  map_arc_signature (by omega) (field9Equiv F hq) v hv

/-- Every concrete nine-field arc is realized in any field of order nine,
with its rank and every individual coordinate-unit test preserved. -/
theorem exists_arc_of_K9_model {F : Type*} [Field F] [Finite F] (hq : Nat.card F = 9)
    (w : Matrix (Fin 8) (Fin 5) K9) (hw : IsArc w) :
    ∃ v : Matrix (Fin 8) (Fin 5) F, IsArc v ∧
      (chowdhury v 1).rank = (chowdhury w 1).rank ∧
      ∀ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec ↔
        Pi.single C 1 ∈ Set.range (chowdhury w 1).mulVec := by
  have hcard : 2 ≤ Nat.card K9 := by rw [Nat.card_eq_fintype_card, card_K9]; decide
  obtain ⟨v,hv,hr,hu⟩ := map_arc_signature hcard (field9Equiv F hq).symm w hw
  exact ⟨v,hv,hr.symm,fun C => (hu C).symm⟩

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
