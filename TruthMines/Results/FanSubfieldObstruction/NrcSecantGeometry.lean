module

public import TruthMines.Results.FanSubfieldObstruction.NrcSecantChart

/-!
# Arc condition along the full subfield NRC secant

For each six-point minor, at least one of its two subfield coefficients
is nonzero. Thus every nonrational parameter gives an 11-arc.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity GlynnBoundary
open TruthMines.Core.Combinatorics.VanDerWaerden (allBelow allBelow_spec)

variable {K : Type*} [Field K]

private def checkSlopesNonzero : Bool :=
  allRange 0 252 fun d => allBelow (fun p =>
    (GlynnIncidenceData.rowMask d).testBit (p + 1) ||
    (Data.slopes (20 * d + 2 * p) % 9 != 0) ||
    (Data.slopes (20 * d + 2 * p + 1) % 9 != 0)) 10

private theorem checkSlopesNonzero_ok : checkSlopesNonzero = true := rfl

private theorem slopes_nonzero : ∀ (d : Fin 252) (p : Fin 10), p.succ ∉ (row d).val →
    slope d p false ≠ 0 ∨ slope d p true ≠ 0 := by
  intro d p hp
  have hbit : (GlynnIncidenceData.rowMask d.val).testBit (p.val + 1) = false := by
    have hmem := mem_row_iff d p.succ
    cases hb : (GlynnIncidenceData.rowMask d.val).testBit (p.val + 1)
    · rfl
    · exact absurd (hmem.mpr hb) hp
  have hd := allRange_sound checkSlopesNonzero_ok d.val d.isLt
  rw [Nat.zero_add] at hd
  have hchk := allBelow_spec hd p.isLt
  simp only [hbit, Bool.false_or, Bool.or_eq_true, bne_iff_ne] at hchk
  rcases hchk with hf | ht
  · left
    have hs : slope d p false = f9OfNat (Data.slopes (20 * d.val + 2 * p.val) % 9) := by
      simpa using slope_eq_f9OfNat d p false
    rw [hs, ← f9OfNat_zero, ne_eq, f9OfNat_eq_iff, Nat.mod_mod]
    exact hf
  · right
    have hs : slope d p true = f9OfNat (Data.slopes (20 * d.val + 2 * p.val + 1) % 9) := by
      simpa using slope_eq_f9OfNat d p true
    rw [hs, ← f9OfNat_zero, ne_eq, f9OfNat_eq_iff, Nat.mod_mod]
    exact ht

private theorem separate (φ : F9 →+* K) {t : K} (ht : ∀ s, t ≠ φ s)
    {a b : F9} (h : a ≠ 0 ∨ b ≠ 0) : φ a + t * φ b ≠ 0 := by
  by_cases hb : b = 0
  · simpa [hb] using (map_ne_zero φ).mpr (h.resolve_right (not_not.mpr hb))
  intro e
  apply ht (-a/b)
  rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero φ).mpr hb)]
  linear_combination e

private theorem reorder {f g : Fin 6 → Fin 11} (hf : Function.Injective f)
    (he : univ.image f = univ.image g) (v : Fin 11 → Fin 6 → K)
    (hg : (Matrix.of (fun i => v (g i))).det ≠ 0) : (Matrix.of (fun i => v (f i))).det ≠ 0 := by
  classical
  have hh (i) : ∃ j, g j = f i := by
    have hm : f i ∈ univ.image g := he ▸ mem_image_of_mem f (mem_univ i)
    simpa using hm
  choose σ hσ using hh
  have hi : Function.Injective σ := fun i j eq => hf ((hσ i).symm.trans ((congrArg g eq).trans (hσ j)))
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi)
  have hm : Matrix.of (fun i => v (f i)) = (Matrix.of (fun i => v (g i))).submatrix e id := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun k => v k j) (hσ i).symm
  rw [hm, Matrix.det_permute]
  exact mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign e) with he | he <;> rw [he] <;> simp) hg

private theorem labels_cover (a : Fin 11) (d : Fin 252) :
    univ.image (minorLabels a d) = insert a (row d).val := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    cases j using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ j =>
      refine mem_insert_of_mem ?_
      change (label d j).succ ∈ (row d).val
      rw [← ordered_label]
      exact (row d).val.orderEmbOfFin_mem _ _
  · intro hx
    rcases mem_insert.mp hx with rfl | h
    · exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
    have hr : x ∈ Set.range ((row d).val.orderEmbOfFin (row d).property.1) := by
      simpa [Finset.range_orderEmbOfFin] using h
    obtain ⟨j,rfl⟩ := hr
    exact mem_image.mpr ⟨j.succ, mem_univ _, (ordered_label d j).symm⟩

/-- Every nonrational point of this line is an admissible arc height. -/
theorem isArc (φ : F9 →+* K) (t : K) (ht : ∀ s, t ≠ φ s) : IsArc (lift φ t) := by
  classical
  intro f hf
  let S := univ.image f
  have hc : S.card = 6 := by simp [S,card_image_of_injective _ hf]
  let a : Fin 11 := if 0 ∈ S then 0 else f 0
  have ha : a ∈ S := by by_cases h : 0 ∈ S <;> simp [a,h,S,mem_image]
  have hz : 0 ∉ S.erase a := by by_cases h : 0 ∈ S <;> simp [a,h]
  let R : GlynnRow := ⟨S.erase a, by simp [card_erase_of_mem ha,hc], hz⟩
  obtain ⟨d,hd⟩ := row.surjective R
  have he : S = univ.image (minorLabels a d) := by
    rw [labels_cover,hd]
    exact (insert_erase ha).symm
  apply reorder hf he _
  rw [sampled_det]
  cases h : a using Fin.cases with
  | zero => exact center_det_ne _ _ _
  | succ p =>
    have hout : p.succ ∉ (row d).val := by rw [hd]; exact h ▸ notMem_erase a S
    have hn := separate φ ht (slopes_nonzero d p hout)
    rw [← slope_eq φ t d p] at hn
    exact fun z => hn (by rw [z,zero_div])

/-- GF(81) contains admissible parameters outside the two roots of the pole quadratic. -/
theorem exists_nonpole_gf81 (φ : F9 →+* GaloisField 3 4) :
    ∃ t : GaloisField 3 4, (∀ s, t ≠ φ s) ∧ t^2 ≠ φ delta := by
  classical
  let K := GaloisField 3 4
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 81 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 4 (by decide)]
    decide
  have hn : ¬ Function.Surjective φ := by
    intro h
    have hh := Fintype.card_le_of_surjective _ h
    change Fintype.card K ≤ Fintype.card F9 at hh
    rw [hc,F9.card_F9] at hh
    omega
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨t,ht⟩ := hn
  have ht' : ∀ s, t ≠ φ s := fun s e => ht s e.symm
  by_cases h : t^2 = φ delta
  · refine ⟨t+1, fun s eq => ht' (s-1) (by rw [map_sub,map_one]; linear_combination eq), ?_⟩
    intro e
    apply ht' (-1/2)
    rw [map_div₀,map_neg,map_one,map_ofNat,eq_div_iff]
    · linear_combination e - h
    · have hn2 : (2 : F9) ≠ 0 := by decide
      simpa only [map_ofNat] using (map_ne_zero φ).mpr hn2
  · exact ⟨t,ht',h⟩

end TruthMines.FanSubfieldObstruction.NrcSecant
