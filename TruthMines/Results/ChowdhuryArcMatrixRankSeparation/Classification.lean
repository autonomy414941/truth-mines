module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Grid8Points
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Inclusion8Points
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.FieldTransport
import Mathlib.FieldTheory.Finite.GaloisField

/-! # The two universal tests for eight-point arcs over odd finite fields -/

@[expose] public section

open Matrix TruthMines.Core.LinearAlgebra.ArcMatrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

private theorem lift_field9_weight_one
    (h9 : ∀ v : Matrix (Fin 8) (Fin 5) K9, IsArc v →
      ∃ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec)
    {F : Type*} [Field F] [Finite F] (hq : Nat.card F = 9)
    (v : Matrix (Fin 8) (Fin 5) F) (hv : IsArc v) :
    ∃ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec := by
  obtain ⟨w,hw,_,hu⟩ := field9_signature_transport hq v hv
  obtain ⟨C,hC⟩ := h9 w hw
  exact ⟨C,(hu C).mpr hC⟩

/-- A characteristic-three field with eight distinct elements already contains
a normal-rational-curve arc whose Chowdhury matrix fails full row rank. -/
theorem arc8_deficient_of_char_3 (F : Type*) [Field F] [Finite F] [CharP F 3]
    (hq : 8 ≤ Nat.card F) :
    ∃ v : Matrix (Fin 8) (Fin 5) F, IsArc v ∧
      (chowdhury v 1).rank < Fintype.card (Row 8 4) := by
  classical
  let := Fintype.ofFinite F
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 8) (β := F)
    (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hq)
  have hd : DistinctParameters (t : Fin 8 → F) 1 := fun _ _ hij => by
    simpa using sub_ne_zero.mpr (t.injective.ne hij.symm)
  exact ⟨rectVandermonde t 1 5, normalRationalCurve_isArc (by decide) hd,
    homogeneous_rank_deficient (p := 3) (b := 4) (e := 1) t 1 hd (by decide) (by decide)⟩

private theorem card_ge_9_of_char_3 (F : Type*) [Field F] [Finite F] [CharP F 3]
    (hq : 7 ≤ Nat.card F) : 9 ≤ Nat.card F := by
  let := Fintype.ofFinite F
  obtain ⟨n, _, hn⟩ := FiniteField.card F 3
  have hd : 3 ∣ Nat.card F := by
    rw [Nat.card_eq_fintype_card, hn]
    exact dvd_pow_self 3 n.ne_zero
  omega

private theorem cast_12_ne_zero (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (hp : 5 ≤ p) : (12 : F) ≠ 0 := by
  intro h
  have hd : p ∣ 4 * 3 := (CharP.cast_eq_zero_iff F p 12).mp h
  rcases (Fact.out : p.Prime).dvd_mul.mp hd with hd | hd
  · have := Nat.le_of_dvd (by decide : 0 < 4) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega

/-- The exhaustive order-nine result transports to every model of that field,
and the rational normal curve supplies the deficient arc in the same field. -/
theorem fixed_field_separation_of_card_9
    (h9 : ∀ v : Matrix (Fin 8) (Fin 5) K9, IsArc v →
      ∃ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec)
    (F : Type*) [Field F] [Finite F] (hq : Nat.card F = 9) :
    (∀ v : Matrix (Fin 8) (Fin 5) F, IsArc v →
      ∃ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec) ∧
    (∃ v : Matrix (Fin 8) (Fin 5) F, IsArc v ∧
      (chowdhury v 1).rank < Fintype.card (Row 8 4)) := by
  classical
  let := Fintype.ofFinite F
  let φ : F ≃+* K9 := FiniteField.ringEquivOfCardEq (by
    rw [card_K9, ← Nat.card_eq_fintype_card, hq])
  have : CharP K9 3 := (Algebra.charP_iff (ZMod 3) K9 3).mp inferInstance
  have : CharP F 3 := φ.toRingHom.charP φ.injective 3
  exact ⟨lift_field9_weight_one h9 hq, arc8_deficient_of_char_3 F (by omega)⟩

/-- Classification of the two universal tests at eight points given the
finite order-nine census. All quantifiers over arcs use one fixed field. -/
theorem arc8_classification_of_field9_weight_one
    (h9 : ∀ v : Matrix (Fin 8) (Fin 5) K9, IsArc v →
      ∃ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec)
    (F : Type*) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (hodd : Odd p) (hq : 7 ≤ Nat.card F) :
    ((∀ v : Matrix (Fin 8) (Fin 5) F, IsArc v →
      (chowdhury v 1).rank = Fintype.card (Row 8 4)) ↔ 5 ≤ p) ∧
    ((∀ v : Matrix (Fin 8) (Fin 5) F, IsArc v →
      ∃ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec) ↔
        5 ≤ p ∨ Nat.card F = 9) := by
  classical
  by_cases hp : 5 ≤ p
  · have hfull := fun (v : Matrix (Fin 8) (Fin 5) F) (hv : IsArc v) =>
      arc8_full_row_rank v hv (cast_12_ne_zero F p hp)
    refine ⟨⟨fun _ => hp, fun _ => hfull⟩, ⟨fun _ => Or.inl hp, fun _ v hv => ?_⟩⟩
    let C : Row 8 4 := ⟨{0, 1, 2, 3}, by decide⟩
    exact ⟨C, Matrix.mulVec_surjective_iff_rank_eq_card.mpr (hfull v hv) _⟩
  · have hp2 := (Fact.out : p.Prime).two_le
    obtain ⟨k, hk⟩ := hodd
    have hp3 : p = 3 := by omega
    subst hp3
    have hcard := card_ge_9_of_char_3 F hq
    obtain ⟨v, hv, hr⟩ := arc8_deficient_of_char_3 F (by omega)
    refine ⟨⟨fun hall => (hr.ne (hall v hv)).elim, fun hf => (hp hf).elim⟩, ⟨?_, ?_⟩⟩
    · intro hall
      by_cases he : Nat.card F = 9
      · exact Or.inr he
      · obtain ⟨w, hw, hevery⟩ := arc8_no_unit_of_large_field_char_3 F (by omega)
        obtain ⟨C, hC⟩ := hall w hw
        exact (hevery C hC).elim
    · rintro (hf | hq9)
      · exact (hp hf).elim
      · exact lift_field9_weight_one h9 hq9

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
