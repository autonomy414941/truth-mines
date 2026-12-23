module

public import Mathlib.Algebra.MvPolynomial.Variables
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.Pieri

/-!
# The triangular Schur polynomial without specialized denominators
-/

@[expose] public section

open scoped BigOperators
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

variable {n : ℕ}

def rows (shape : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 < shape i

def peel (shape : Fin n → ℕ) (i : Fin n) : ℕ := shape i - 1

def addStrip (shape : Fin n → ℕ) (J : Finset (Fin n)) (i : Fin n) : ℕ :=
  shape i + if i ∈ J then 1 else 0

def cellRank (i : Fin n) : ℕ := n - i.val

def shapeRank (shape : Fin n → ℕ) : ℕ := ∑ i, cellRank i * shape i

theorem addStrip_peel_self (shape : Fin n → ℕ) : addStrip (peel shape) (rows shape) = shape := by
  funext i
  by_cases h : 0 < shape i
  · simp [addStrip,peel,rows,h,Nat.sub_add_cancel (show 1 ≤ shape i from h)]
  · have h0 : shape i = 0 := by omega
    simp [addStrip,peel,rows,h0]

private theorem cellRank_lt_of_lt {i j : Fin n} (h : i < j) : cellRank j < cellRank i := by
  change i.val < j.val at h
  have hj := j.isLt
  simp only [cellRank]
  omega

private theorem rows_prefix (shape : Fin n → ℕ) (hshape : Antitone shape) {i j : Fin n}
    (hi : i ∈ rows shape) (hj : j ∉ rows shape) : i < j := by
  by_contra h
  have hi0 : 0 < shape i := (Finset.mem_filter.mp hi).2
  exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi0.trans_le (hshape (le_of_not_gt h))⟩)

private theorem rank_addStrip (shape : Fin n → ℕ) (I : Finset (Fin n)) :
    shapeRank (addStrip shape I) = shapeRank shape + ∑ i ∈ I, cellRank i := by
  simp only [shapeRank,addStrip,Nat.mul_add,Finset.sum_add_distrib]
  congr 1
  have he (i : Fin n) : cellRank i * (if i∈I then 1 else 0) =
      if i∈I then cellRank i else 0 := by by_cases hi : i∈I <;> simp [hi]
  simp only [he,← Finset.sum_filter]
  simp

private theorem prefix_rank_max (shape : Fin n → ℕ) (hshape : Antitone shape)
    (I : Finset (Fin n)) (hI : I.card = (rows shape).card) (hne : I ≠ rows shape) :
    (∑ i ∈ I, cellRank i) < ∑ i ∈ rows shape, cellRank i := by
  let J := rows shape
  change I.card = J.card at hI
  change I ≠ J at hne
  have hN : (I\J).Nonempty := by
    by_contra h
    apply hne
    apply Finset.eq_of_subset_of_card_le _ hI.ge
    intro i hi
    by_contra hj
    exact h ⟨i,Finset.mem_sdiff.mpr ⟨hi,hj⟩⟩
  have hJ : J.Nonempty := by
    have hi : 0 < I.card := Finset.card_pos.mpr (hN.mono Finset.sdiff_subset)
    exact Finset.card_pos.mp (hI ▸ hi)
  let a := J.max' hJ
  have ha : a ∈ J := Finset.max'_mem J hJ
  have hcard : (I\J).card = (J\I).card := by
    have h₁ := Finset.card_sdiff_add_card_inter I J
    have h₂ := Finset.card_sdiff_add_card_inter J I
    rw [Finset.inter_comm J I] at h₂
    omega
  have hs₁ : (∑ i ∈ I\J, cellRank i) < ∑ i ∈ I\J, cellRank a := by
    have hlt (i : Fin n) (hi : i∈I\J) : cellRank i < cellRank a :=
      cellRank_lt_of_lt (rows_prefix shape hshape ha (Finset.mem_sdiff.mp hi).2)
    obtain ⟨i,hi⟩ := hN
    exact Finset.sum_lt_sum (fun j hj => (hlt j hj).le) ⟨i,hi,hlt i hi⟩
  have hs₂ : (∑ i ∈ J\I, cellRank a) ≤ ∑ i ∈ J\I, cellRank i := by
    apply Finset.sum_le_sum
    intro i hi
    have hh := Finset.le_max' J i (Finset.mem_sdiff.mp hi).1
    change i.val ≤ a.val at hh
    unfold cellRank
    omega
  have hs : (∑ i ∈ I\J, cellRank i) < ∑ i ∈ J\I, cellRank i := by
    have he : (∑ i ∈ I\J, cellRank a) = ∑ i ∈ J\I, cellRank a := by simp [hcard]
    exact (hs₁.trans_eq he).trans_le hs₂
  have h₁ := Finset.sum_inter_add_sum_sdiff I J cellRank
  have h₂ := Finset.sum_inter_add_sum_sdiff J I cellRank
  rw [Finset.inter_comm J I] at h₂
  change (∑ i ∈ I, cellRank i) < ∑ i ∈ J, cellRank i
  omega

theorem rank_addStrip_peel_lt (shape : Fin n → ℕ) (hshape : Antitone shape)
    (I : Finset (Fin n)) (hI : I.card = (rows shape).card) (hne : I ≠ rows shape) :
    shapeRank (addStrip (peel shape) I) < shapeRank shape := by
  rw [← addStrip_peel_self shape,rank_addStrip,rank_addStrip,addStrip_peel_self shape]
  exact Nat.add_lt_add_left (prefix_rank_max shape hshape I hI hne) _

theorem rank_peel_lt (shape : Fin n → ℕ) (hshape : shape ≠ 0) : shapeRank (peel shape) < shapeRank shape := by
  classical
  have hx : ∃ i, shape i ≠ 0 := by
    by_contra h
    apply hshape
    funext i
    by_contra hi
    exact h ⟨i,hi⟩
  obtain ⟨i,hi⟩ := hx
  unfold shapeRank
  apply Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_left _ (Nat.sub_le (shape j) 1))
  refine ⟨i,Finset.mem_univ i,?_⟩
  have hw : 0 < cellRank i := Nat.sub_pos_of_lt i.isLt
  exact Nat.mul_lt_mul_of_pos_left (show shape i - 1 < shape i by omega) hw

theorem antitone_peel {shape : Fin n → ℕ} (hshape : Antitone shape) : Antitone (peel shape) :=
  fun _ _ h => Nat.sub_le_sub_right (hshape h) _

abbrev Partition (n : ℕ) := {shape : Fin n → ℕ // Antitone shape}

def elemPoly (r : ℕ) : MvPolynomial (Fin n) ℂ :=
  ∑ I : {I : Finset (Fin n) // I.card = r}, ∏ i ∈ I.val, MvPolynomial.X i

/-- Construct the Schur polynomial without dividing by a specialized
Vandermonde. The triangular Pieri equation decreases the weighted shape rank. -/
noncomputable def schurTriangular (shape : Partition n) : MvPolynomial (Fin n) ℂ :=
  if h0 : shape.val = 0 then 1 else
  let p : Partition n := ⟨peel shape.val,antitone_peel shape.property⟩
  let J := rows shape.val
  elemPoly J.card * schurTriangular p -
    ∑ I : {I : Finset (Fin n) // I.card = J.card},
      if hI : I.val ≠ J ∧ Antitone (addStrip p.val I.val)
      then schurTriangular ⟨addStrip p.val I.val,hI.2⟩ else 0
termination_by shapeRank shape.val
decreasing_by
  · exact rank_peel_lt shape.val h0
  · exact rank_addStrip_peel_lt shape.val shape.property I.val I.property hI.1

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
