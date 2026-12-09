import TruthMines.FanSubfieldObstruction.GlynnIncidenceData
import TruthMines.FanSubfieldObstruction.GlynnPencilCertificate

/-!
# Exact coordinates for the Glynn height pencil

Rows and faces use the lexicographic order of five- and four-subsets of the
ten projected labels. Each inclusion column has five entries and each row
has six. The witnesses use two bit planes for the coefficients 1 and -1.
-/

namespace TruthMines.FanSubfieldObstruction
namespace GlynnBoundary

open Finset Matrix GlynnIncidenceData

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def labels (mask : Nat) : Finset (Fin 11) :=
  univ.filter fun i => mask.testBit i.val

private abbrev Layer (k : Nat) := {s : Finset (Fin 11) // s.card = k ∧ 0 ∉ s}

private theorem card_layer (k : Nat) : Fintype.card (Layer k) = Nat.choose 10 k := by
  let T := ((univ : Finset (Fin 11)).erase 0).powersetCard k
  have h (s : Finset (Fin 11)) : s ∈ T ↔ s.card = k ∧ 0 ∉ s := by
    simp [T, mem_powersetCard, subset_erase, and_comm]
  let e : Layer k ≃ ↥T := Equiv.subtypeEquivRight fun s => (h s).symm
  rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard]
  congr 1

private noncomputable def enumeration {n k : Nat} (mask indexOf : Nat → Nat)
    (valid : ∀ i : Fin n, (labels (mask i.val)).card = k ∧ 0 ∉ labels (mask i.val))
    (index : ∀ i : Fin n, indexOf
      (∑ x ∈ labels (mask i.val), 2 ^ x.val) = i.val)
    (size : n = Nat.choose 10 k) : Fin n ≃ Layer k :=
  Equiv.ofBijective (fun i => ⟨_, valid i⟩) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro i j hij
    have he := congrArg (fun s : Layer k => indexOf (∑ x ∈ s.val, 2 ^ x.val)) hij
    exact Fin.ext ((index i).symm.trans (he.trans (index j))), by
    rw [Fintype.card_fin, card_layer, size]⟩)

noncomputable def row : Fin 252 ≃ GlynnRow :=
  enumeration rowMask rowIndex (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def face : Fin 210 ≃ GlynnFace :=
  enumeration faceMask faceIndex (by decide +kernel) (by decide +kernel) (by decide +kernel)

def del (d : Fin 252) (j : Fin 5) : Fin 210 :=
  Fin.ofNat 210 (deletions (5*d.val+j.val))

def extn (s : Fin 210) (j : Fin 6) : Fin 252 :=
  Fin.ofNat 252 (extensions (6*s.val+j.val))

theorem del_inj : ∀ d, Function.Injective (del d) := by decide +kernel
theorem extn_inj : ∀ s, Function.Injective (extn s) := by decide +kernel

private theorem del_sub : ∀ d j, (face (del d j)).val ⊆ (row d).val := by decide +kernel
private theorem extn_sub : ∀ s j, (face s).val ⊆ (row (extn s j)).val := by decide +kernel

theorem incidence_eq (S : GlynnFace) (C : GlynnRow) :
    glynnIncidence S C = if S.val ⊆ C.val then 1 else 0 := by
  unfold glynnIncidence
  split_ifs with h
  · obtain ⟨i, hi, he⟩ := exists_eq_insert_iff.mpr
      ⟨h, by rw [S.property.1, C.property.1]⟩
    have hiC : i ∈ C.val := he ▸ mem_insert_self i S.val
    have hi0 : i ≠ 0 := fun hz => C.property.2 (hz ▸ hiC)
    rw [sum_eq_single i]
    · simp [he]
    · intro j hj hji
      have hjS := (mem_sdiff.mp (mem_erase.mp hj).2).2
      have hn : insert j S.val ≠ C.val := by
        intro hjC
        have hm := mem_insert_self j S.val
        rw [hjC, ← he] at hm
        exact hji ((mem_insert.mp hm).resolve_right hjS)
      simp [hn]
    · simp [glynnExtensions, hi, hi0]
  · apply sum_eq_zero
    intro i _
    have hn : insert i S.val ≠ C.val := fun he => h (he ▸ subset_insert i S.val)
    simp [hn]

theorem delete_cover (d : Fin 252) (S : GlynnFace) :
    S.val ⊆ (row d).val ↔ ∃ j, face (del d j) = S := by
  let f := fun j => (face (del d j)).val
  have hf : Function.Injective f := Subtype.val_injective.comp (face.injective.comp (del_inj d))
  have he : univ.image f = (row d).val.powersetCard 4 := by
    apply eq_of_subset_of_card_le
    · intro T hT
      obtain ⟨j, _, rfl⟩ := mem_image.mp hT
      exact mem_powersetCard.mpr ⟨del_sub d j, (face _).property.1⟩
    · rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin,
        card_powersetCard, (row d).property.1]
      decide
  constructor
  · intro h
    have hm : S.val ∈ univ.image f := he ▸ mem_powersetCard.mpr ⟨h, S.property.1⟩
    obtain ⟨j, _, hj⟩ := mem_image.mp hm
    exact ⟨j, Subtype.ext hj⟩
  · rintro ⟨j, rfl⟩
    exact del_sub _ _

theorem extension_cover (s : Fin 210) (C : GlynnRow) :
    (face s).val ⊆ C.val ↔ ∃ j, row (extn s j) = C := by
  let S := face s
  let f := fun j => (row (extn s j)).val
  let candidates := (glynnExtensions S).image fun i => insert i S.val
  have member {R : GlynnRow} (h : S.val ⊆ R.val) : R.val ∈ candidates := by
    obtain ⟨i, hi, he⟩ := exists_eq_insert_iff.mpr ⟨h, by rw [S.property.1, R.property.1]⟩
    have hiR : i ∈ R.val := he ▸ mem_insert_self i _
    have hn : i ≠ 0 := fun hz => R.property.2 (hz ▸ hiR)
    exact mem_image.mpr ⟨i, by simp [glynnExtensions, hn, hi], he⟩
  have hf : Function.Injective f := Subtype.val_injective.comp (row.injective.comp (extn_inj s))
  have he : univ.image f = candidates := by
    apply eq_of_subset_of_card_le
    · intro R hR
      obtain ⟨j, _, rfl⟩ := mem_image.mp hR
      exact member (extn_sub _ _)
    · rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
      apply le_trans card_image_le
      have hzero : (0 : Fin 11) ∈ univ \ S.val := mem_sdiff.mpr ⟨mem_univ _, S.property.2⟩
      simp [glynnExtensions, card_erase_of_mem hzero, card_sdiff_of_subset, S.property.1]
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := mem_image.mp (he.symm ▸ member h)
    exact ⟨j, Subtype.ext hj⟩
  · rintro ⟨j,rfl⟩
    exact extn_sub _ _

theorem sum_supported {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (hf : Function.Injective f) (g : κ → F9) (z : ι → F9)
    (hin : ∀ i, g (f i) = z i) (hout : ∀ x, (∀ i, f i ≠ x) → g x = 0) :
    (∑ k, g k) = ∑ i, z i := by
  rw [← sum_subset (subset_univ (univ.image f)) (fun x _ hx =>
    hout x (fun i he => hx (mem_image.mpr ⟨i, mem_univ _, he⟩)))]
  rw [sum_image hf.injOn]
  exact sum_congr rfl fun i _ => hin i

end GlynnBoundary
end TruthMines.FanSubfieldObstruction
