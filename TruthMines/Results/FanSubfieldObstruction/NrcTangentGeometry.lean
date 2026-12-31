module

public import TruthMines.Results.FanSubfieldObstruction.NrcTangentChart
public import TruthMines.Results.FanSubfieldObstruction.NrcSubfieldExclusion
public import TruthMines.Results.FanSubfieldObstruction.NrcHeightClassification

/-!
# Arc criterion and Hankel rank on the rational-tangent model line

Along `tangentLift φ t`, every six-point minor has a nonzero subfield
coefficient, while every base-field specialization violates the arc condition.
Thus `tangentLift φ t` is an 11-arc if and only if `t` lies outside the
9-element subfield. Its `3 × 3` Hankel syndrome matrix has rank two at
every parameter, so no lift on this line lies in a reciprocal class or on a
normal rational curve.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity GlynnBoundary
open TruthMines.Core.Combinatorics.VanDerWaerden (allBelow allBelow_spec)

variable {K : Type*} [Field K]

private def checkTangentSlopesNonzero : Bool :=
  allRange 0 252 fun d => allBelow (fun p =>
    (GlynnIncidenceData.rowMask d).testBit (p + 1) ||
    (TangentData.slopes (20 * d + 2 * p) % 9 != 0) ||
    (TangentData.slopes (20 * d + 2 * p + 1) % 9 != 0)) 10

private theorem checkTangentSlopesNonzero_ok : checkTangentSlopesNonzero = true := rfl

private theorem tangent_slopes_nonzero : ∀ (d : Fin 252) (p : Fin 10), p.succ ∉ (row d).val →
    tangentSlope d p false ≠ 0 ∨ tangentSlope d p true ≠ 0 := by
  intro d p hp
  have hbit : (GlynnIncidenceData.rowMask d.val).testBit (p.val + 1) = false := by
    have hmem := mem_row_iff d p.succ
    cases hb : (GlynnIncidenceData.rowMask d.val).testBit (p.val + 1)
    · rfl
    · exact absurd (hmem.mpr hb) hp
  have hd := allRange_sound checkTangentSlopesNonzero_ok d.val d.isLt
  rw [Nat.zero_add] at hd
  have hchk := allBelow_spec hd p.isLt
  simp only [hbit, Bool.false_or, Bool.or_eq_true, bne_iff_ne] at hchk
  rcases hchk with hf | ht
  · left
    have hs : tangentSlope d p false = f9OfNat (TangentData.slopes (20 * d.val + 2 * p.val) % 9) := by
      simp only [tangentSlope, fin9ToF9_eq_f9OfNat]; rfl
    rw [hs, ← f9OfNat_zero, ne_eq, f9OfNat_eq_iff, Nat.mod_mod]
    exact hf
  · right
    have hs : tangentSlope d p true = f9OfNat (TangentData.slopes (20 * d.val + 2 * p.val + 1) % 9) := by
      simp only [tangentSlope, fin9ToF9_eq_f9OfNat]; rfl
    rw [hs, ← f9OfNat_zero, ne_eq, f9OfNat_eq_iff, Nat.mod_mod]
    exact ht

private theorem separate (φ : F9 →+* K) {t : K} (ht : ∀ s, t ≠ φ s)
    {a b : F9} (h : a ≠ 0 ∨ b ≠ 0) : φ a + t * φ b ≠ 0 := by
  by_cases hb : b = 0
  · simpa [hb] using (map_ne_zero φ).mpr (h.resolve_right (not_not.mpr hb))
  intro e
  apply ht (-a / b)
  rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero φ).mpr hb)]
  linear_combination e

private theorem reorder {f g : Fin 6 → Fin 11} (hf : Function.Injective f)
    (he : univ.image f = univ.image g) (v : Fin 11 → Fin 6 → K)
    (hg : (Matrix.of (fun i => v (g i))).det ≠ 0) :
    (Matrix.of (fun i => v (f i))).det ≠ 0 := by
  classical
  have hh (i) : ∃ j, g j = f i := by
    have hm : f i ∈ univ.image g := he ▸ mem_image_of_mem f (mem_univ i)
    simpa using hm
  choose σ hσ using hh
  have hi : Function.Injective σ :=
    fun i j eq => hf ((hσ i).symm.trans ((congrArg g eq).trans (hσ j)))
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi)
  have hm : Matrix.of (fun i => v (f i)) = (Matrix.of (fun i => v (g i))).submatrix e id := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun k => v k j) (hσ i).symm
  rw [hm, Matrix.det_permute]
  exact mul_ne_zero
    (by rcases Int.units_eq_one_or (Equiv.Perm.sign e) with he' | he' <;> rw [he'] <;> simp) hg

private theorem labels_cover (a : Fin 11) (d : Fin 252) :
    univ.image (minorLabels a d) = insert a (row d).val := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    cases j using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ j =>
      refine mem_insert_of_mem ?_
      change (label d j).succ ∈ (row d).val
      rw [← ordered_label]
      exact (row d).val.orderEmbOfFin_mem _ _
  · intro hx
    rcases mem_insert.mp hx with rfl | h
    · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
    have hr : x ∈ Set.range ((row d).val.orderEmbOfFin (row d).property.1) := by
      simpa [Finset.range_orderEmbOfFin] using h
    obtain ⟨j, rfl⟩ := hr
    exact mem_image.mpr ⟨j.succ, mem_univ _, (ordered_label d j).symm⟩

/-- Exact arc criterion on the model rational-tangent line at infinity. -/
theorem tangent_isArc_iff (φ : F9 →+* K) (t : K) :
    IsArc (tangentLift φ t) ↔ ∀ s : F9, t ≠ φ s := by
  constructor
  · intro ha s hs
    subst hs
    let g : Fin 10 → F9 := fun u => tangentDirection false u + s * tangentDirection true u
    have hmap : tangentHeight φ (φ s) = fun u => φ (g u) := by
      funext u
      simp [tangentHeight, g]
    exact no_subfield_normalLift_arc φ g (hmap ▸ ha)
  · intro ht
    classical
    intro f hf
    let S := univ.image f
    have hc : S.card = 6 := by simp [S, card_image_of_injective _ hf]
    let a : Fin 11 := if 0 ∈ S then 0 else f 0
    have ha : a ∈ S := by by_cases h : 0 ∈ S <;> simp [a, h, S, mem_image]
    have hz : 0 ∉ S.erase a := by by_cases h : 0 ∈ S <;> simp [a, h]
    let R : GlynnRow := ⟨S.erase a, by simp [card_erase_of_mem ha, hc], hz⟩
    obtain ⟨d, hd⟩ := row.surjective R
    have he : S = univ.image (minorLabels a d) := by
      rw [labels_cover, hd]
      exact (insert_erase ha).symm
    apply reorder hf he _
    rw [sampled_det]
    cases h : a using Fin.cases with
    | zero => exact tangent_center_det_ne _ _ _
    | succ p =>
      have hout : p.succ ∉ (row d).val := by
        rw [hd]
        exact h ▸ notMem_erase a S
      have hn := separate φ ht (tangent_slopes_nonzero d p hout)
      rw [← tangent_slope_eq φ t d p] at hn
      exact fun z => hn (by rw [z, zero_div])

private theorem base_syndrome_const : ∀ j : Fin 5,
    (∑ u : Fin 10, base u j * tangentDirection false u) =
      (![0, 0, 0, -1, 0] : Fin 5 → F9) j := by
  intro j; fin_cases j <;> decide

private theorem base_syndrome_lin : ∀ j : Fin 5,
    (∑ u : Fin 10, base u j * tangentDirection true u) =
      (![0, 0, 0, 0, 1] : Fin 5 → F9) j := by
  intro j; fin_cases j <;> decide

/-- Explicit five-tuple of parity-check syndromes along the model rational-tangent line. -/
theorem tangent_syndrome (φ : F9 →+* K) (t : K) :
    syndrome φ (tangentHeight φ t) = ![(0 : K), 0, 0, -1, t] := by
  funext j
  change (∑ u : Fin 10, φ (base u j) * tangentHeight φ t u) = _
  have hexp :
      (∑ u : Fin 10, φ (base u j) * tangentHeight φ t u) =
        φ (∑ u : Fin 10, base u j * tangentDirection false u) +
          t * φ (∑ u : Fin 10, base u j * tangentDirection true u) := by
    simp only [tangentHeight, map_sum, map_mul, mul_add, sum_add_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun u _ => by ring
  rw [hexp, base_syndrome_const j, base_syndrome_lin j]
  fin_cases j <;> simp

/-- The Hankel syndrome matrix on the infinity tangent line has constant rank two. -/
theorem tangent_hankel_rank (φ : F9 →+* K) (t : K) :
    (hankel φ (tangentHeight φ t)).rank = 2 := by
  let M : Matrix (Fin 3) (Fin 3) K := hankel φ (tangentHeight φ t)
  let p : Fin 2 → Fin 3 := ![1, 2]
  let S : Matrix (Fin 3) (Fin 2) K := M.submatrix id p
  let R : Matrix (Fin 2) (Fin 3) K := Matrix.of ![![(0 : K), 1, 0], ![(0 : K), 0, 1]]
  have hcol : M = S * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, S, R, p, hankel, tangent_syndrome, Matrix.mul_apply, Fin.sum_univ_two]
  apply le_antisymm
  · calc
      M.rank ≤ S.rank := by
        rw [hcol]
        exact Matrix.rank_mul_le_left S R
      _ ≤ 2 := by
        simpa using S.rank_le_card_width
  · have hdet : (M.submatrix p p).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      have h11 : M 1 1 = 0 := by simp [M, hankel, tangent_syndrome]
      have h12 : M 1 2 = -1 := by simp [M, hankel, tangent_syndrome]
      have h21 : M 2 1 = -1 := by simp [M, hankel, tangent_syndrome]
      simp [p, h11, h12, h21]
    have hr := Matrix.rank_of_det_ne_zero hdet
    exact calc
      2 = (M.submatrix p p).rank := hr.symm
      _ ≤ M.rank := M.rank_submatrix_le p p

theorem tangent_not_reciprocal (φ : F9 →+* K) (t : K) (ht : ∀ s : F9, t ≠ φ s) :
    ¬ ReciprocalClass φ (tangentHeight φ t) := by
  rw [reciprocalClass_iff_hankel_rank_one φ _ ((tangent_isArc_iff φ t).mpr ht),
    tangent_hankel_rank]
  decide

theorem tangent_not_nrc (φ : F9 →+* K) (t : K) (ht : ∀ s : F9, t ≠ φ s) :
    ¬ LiesOnNRC (tangentLift φ t) := by
  change ¬ LiesOnNRC (normalLift φ (tangentHeight φ t))
  rw [normalLift_nrc_iff_reciprocal φ _ ((tangent_isArc_iff φ t).mpr ht)]
  exact tangent_not_reciprocal φ t ht

end TruthMines.FanSubfieldObstruction.NrcSecant
