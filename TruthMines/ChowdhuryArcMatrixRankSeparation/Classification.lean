module

public import TruthMines.ChowdhuryArcMatrixRankSeparation.EightPointGrid
public import TruthMines.ChowdhuryArcMatrixRankSeparation.EightPointInclusion
public import TruthMines.ChowdhuryArcMatrixRankSeparation.FieldTransport
import Mathlib.FieldTheory.Finite.GaloisField

/-! # The two universal tests for eight-point arcs over odd finite fields -/

@[expose] public section

open Matrix TruthMines.ArcMatrix

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

private theorem lift_nine_field_weight_one
    (h9 : ∀ v : Matrix (Fin 8) (Fin 5) K9, IsArc v →
      ∃ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec)
    {F : Type*} [Field F] [Finite F] (hq : Nat.card F = 9)
    (v : Matrix (Fin 8) (Fin 5) F) (hv : IsArc v) :
    ∃ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec := by
  obtain ⟨w,hw,_,hu⟩ := nine_field_signature_transport hq v hv
  obtain ⟨C,hC⟩ := h9 w hw
  exact ⟨C,(hu C).mpr hC⟩

/-- A characteristic-three field with eight distinct elements already contains
a normal-rational-curve arc whose Chowdhury matrix fails full row rank. -/
theorem eight_point_deficient_of_char_three (F : Type*) [Field F] [Finite F] [CharP F 3]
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

private theorem nine_le_card_of_char_three (F : Type*) [Field F] [Finite F] [CharP F 3]
    (hq : 7 ≤ Nat.card F) : 9 ≤ Nat.card F := by
  let := Fintype.ofFinite F
  obtain ⟨n, _, hn⟩ := FiniteField.card F 3
  have hd : 3 ∣ Nat.card F := by
    rw [Nat.card_eq_fintype_card, hn]
    exact dvd_pow_self 3 n.ne_zero
  omega

private theorem twelve_ne_zero (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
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
theorem fixed_field_separation_of_nine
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
    rw [card_nineField, ← Nat.card_eq_fintype_card, hq])
  have : CharP K9 3 := (Algebra.charP_iff (ZMod 3) K9 3).mp inferInstance
  have : CharP F 3 := φ.toRingHom.charP φ.injective 3
  exact ⟨lift_nine_field_weight_one h9 hq, eight_point_deficient_of_char_three F (by omega)⟩

/-- Classification of the two universal tests at eight points given the
finite order-nine census. All quantifiers over arcs use one fixed field. -/
theorem eight_point_classification_of_nine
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
      eight_point_full_row_rank v hv (twelve_ne_zero F p hp)
    refine ⟨⟨fun _ => hp, fun _ => hfull⟩, ⟨fun _ => Or.inl hp, fun _ v hv => ?_⟩⟩
    let C : Row 8 4 := ⟨{0, 1, 2, 3}, by decide⟩
    exact ⟨C, Matrix.mulVec_surjective_iff_rank_eq_card.mpr (hfull v hv) _⟩
  · have hp2 := (Fact.out : p.Prime).two_le
    obtain ⟨k, hk⟩ := hodd
    have hp3 : p = 3 := by omega
    subst hp3
    have hcard := nine_le_card_of_char_three F hq
    obtain ⟨v, hv, hr⟩ := eight_point_deficient_of_char_three F (by omega)
    refine ⟨⟨fun hall => (hr.ne (hall v hv)).elim, fun hf => (hp hf).elim⟩, ⟨?_, ?_⟩⟩
    · intro hall
      by_cases he : Nat.card F = 9
      · exact Or.inr he
      · obtain ⟨w, hw, hevery⟩ := eight_point_no_unit_of_large_char_three F (by omega)
        obtain ⟨C, hC⟩ := hall w hw
        exact (hevery C hC).elim
    · rintro (hf | hq9)
      · exact (hp hf).elim
      · exact lift_nine_field_weight_one h9 hq9

end TruthMines.ChowdhuryArcMatrixRankSeparation
