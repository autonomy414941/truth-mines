module

public import TruthMines.ChowdhuryArcMatrixRankSeparation.Relabel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! # Projective frames for eight arcs in dimension five -/

@[expose] public section

open Matrix Finset TruthMines.ArcMatrix

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

variable {F : Type*} [Field F]

/-- The systematic array with the first five rows standard, followed by the
all-ones row and the rows of free parameters. -/
def systematicArc (a b : Fin 5 → F) : Matrix (Fin 8) (Fin 5) F :=
  .of fun i j => if h : i.val < 5 then (1 : Matrix (Fin 5) (Fin 5) F) ⟨i.val,h⟩ j
    else if i = 5 then 1 else if i = 6 then a j else b j

private abbrev front : Fin 5 ↪ Fin 8 := Fin.castLEEmb (by decide)

private theorem isArc_change {m k : ℕ} (v : Matrix (Fin m) (Fin k) F) (hv : IsArc v)
    (T : Matrix (Fin k) (Fin k) F) (a : Fin m → F) (hT : T.det ≠ 0) (ha : ∀ i, a i ≠ 0) :
    IsArc (changeRepresentatives v T a) := by
  classical
  refine ⟨hv.1, fun f => ?_⟩
  change (.of (fun i j => a (f i) * (v.submatrix f id * T) i j) : Matrix _ _ F).det ≠ 0
  rw [Matrix.det_mul_column, Matrix.det_mul]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => ha _) (mul_ne_zero (hv.2 f) hT)

private theorem tail_ne_zero (v : Matrix (Fin 8) (Fin 5) F) (hv : IsArc v)
    (hf : ∀ i j, v (front i) j = (1 : Matrix (Fin 5) (Fin 5) F) i j)
    (u : Fin 8) (hu : 5 ≤ u.val) (i : Fin 5) : v u i ≠ 0 := by
  classical
  let f := front.trans (Equiv.swap (front i) u).toEmbedding
  have hfi (q : Fin 5) : front q ≠ u := fun he => by
    have := congrArg Fin.val he
    exact (Nat.not_lt_of_ge hu) (this ▸ q.isLt)
  intro hzero
  apply hv.2 f
  apply Matrix.det_eq_zero_of_column_eq_zero i
  intro q
  change v ((Equiv.swap (front i) u) (front q)) i = 0
  by_cases hq : q = i
  · subst q
    simpa only [Equiv.swap_apply_left] using hzero
  · rw [Equiv.swap_apply_of_ne_of_ne (front.injective.ne hq) (hfi q), hf, Matrix.one_apply_ne hq]

private theorem systematic_tail_injective (a b : Fin 5 → F) (h : IsArc (systematicArc a b))
    (u : Fin 8) (hu : u = 6 ∨ u = 7) : Function.Injective (systematicArc a b u) := by
  classical
  intro i j hij
  by_contra hne
  let f := front.trans ((Equiv.swap (front i) 5).trans (Equiv.swap (front j) u)).toEmbedding
  have h5 (q : Fin 5) : front q ≠ 5 := fun hq => by
    have := congrArg Fin.val hq
    change q.val = 5 at this
    omega
  have ht (q : Fin 5) : front q ≠ u := by
    rcases hu with rfl | rfl <;> intro hq <;> have h := congrArg Fin.val hq <;> change q.val = _ at h <;> omega
  have h5u : (5 : Fin 8) ≠ u := by rcases hu with rfl | rfl <;> decide
  apply h.2 f
  apply Matrix.det_zero_of_column_eq hne
  intro q
  let u' := (Equiv.swap (front j) u) ((Equiv.swap (front i) 5) (front q))
  change systematicArc a b u' i = systematicArc a b u' j
  dsimp only [u']
  by_cases hqi : q = i
  · subst q
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (h5 j).symm h5u]
    rfl
  rw [Equiv.swap_apply_of_ne_of_ne (front.injective.ne hqi) (h5 q)]
  by_cases hqj : q = j
  · subst q
    rwa [Equiv.swap_apply_left]
  · rw [Equiv.swap_apply_of_ne_of_ne (front.injective.ne hqj) (ht q)]
    change (if h : q.val < 5 then (1 : Matrix (Fin 5) (Fin 5) F) ⟨q.val,h⟩ i else _) = _
    rw [dite_eq_left q.isLt]
    change (1 : Matrix (Fin 5) (Fin 5) F) q i =
      (if h : q.val < 5 then (1 : Matrix (Fin 5) (Fin 5) F) ⟨q.val,h⟩ j else _)
    rw [dite_eq_left q.isLt, Matrix.one_apply_ne hqi, Matrix.one_apply_ne hqj]

/-- Every eight-arc in dimension five admits a normalized systematic frame.
Normalization preserves the coordinate-unit test at each original row label. -/
theorem exists_systematic_frame (v : Matrix (Fin 8) (Fin 5) F) (hv : IsArc v) :
    ∃ a b : Fin 5 → F, a 0 = 1 ∧ b 0 = 1 ∧ Function.Injective a ∧ Function.Injective b ∧
      (∀ j, a j ≠ 0) ∧ (∀ j, b j ≠ 0) ∧ IsArc (systematicArc a b) ∧
      (∀ C : Row 8 4, Pi.single C 1 ∈ Set.range (chowdhury (systematicArc a b) 1).mulVec ↔
        Pi.single C 1 ∈ Set.range (chowdhury v 1).mulVec) ∧
      (chowdhury (systematicArc a b) 1).rank = (chowdhury v 1).rank := by
  classical
  let B := v.submatrix front id
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr (hv.2 front)
  have hT : B⁻¹.det ≠ 0 := (B.isUnit_nonsing_inv_det hB).ne_zero
  let w := changeRepresentatives v B⁻¹ (fun _ => 1)
  have hw := isArc_change v hv B⁻¹ (fun _ => 1) hT (fun _ => one_ne_zero)
  change IsArc w at hw
  have hf (i j : Fin 5) : w (front i) j = (1 : Matrix (Fin 5) (Fin 5) F) i j := by
    change 1 * (B * B⁻¹) i j = _
    rw [B.mul_nonsing_inv hB, one_mul]
  have ht := tail_ne_zero w hw hf
  have hn (j : Fin 5) : w 5 j ≠ 0 := ht 5 (by decide) j
  let D := Matrix.diagonal fun j => (w 5 j)⁻¹
  have hD : D.det ≠ 0 := by
    rw [show D.det = _ from Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hn j)
  let a₀ (u : Fin 8) := if h : u.val < 5 then w 5 ⟨u.val,h⟩
    else if u = 5 then 1 else (w u 0 / w 5 0)⁻¹
  have hn₀ (u : Fin 8) : a₀ u ≠ 0 := by
    dsimp only [a₀]
    split
    · exact hn _
    · rename_i h
      split
      · exact one_ne_zero
      · exact inv_ne_zero (div_ne_zero (ht u (by omega) _) (hn _))
  let P := changeRepresentatives w D a₀
  have hP : IsArc P := isArc_change _ hw D a₀ hD hn₀
  have hPval (i j) : P i j = a₀ i * (w i j * (w 5 j)⁻¹) := by
    change a₀ i * (w * D) i j = _
    rw [Matrix.mul_diagonal]
  have hfront (i j : Fin 5) : P (front i) j = (1 : Matrix (Fin 5) (Fin 5) F) i j := by
    rw [hPval, hf]
    change (if h : i.val < 5 then w 5 ⟨i.val, h⟩ else _) * _ = _
    rw [dite_eq_left i.isLt]
    by_cases hj : i = j
    · subst j
      simp [hn]
    · simp [Matrix.one_apply_ne hj]
  have h5 (j) : P 5 j = 1 := by simp [hPval, a₀, hn]
  have hnormal (u : Fin 8) (hu : 5 < u.val) : P u 0 = 1 := by
    have hu₁ : ¬ u.val < 5 := by omega
    have hu₂ : u ≠ 5 := fun he => by subst u; exact (lt_irrefl 5 hu)
    rw [hPval]
    simp only [a₀, dite_eq_right hu₁, ite_eq_right hu₂, div_eq_mul_inv]
    exact inv_mul_cancel₀ (mul_ne_zero (ht u hu.le 0) (inv_ne_zero (hn 0)))
  have he : P = systematicArc (P 6) (P 7) := by
    ext i j
    by_cases hi : i.val < 5
    · let q : Fin 5 := ⟨i.val,hi⟩
      change P i j = (if h : i.val < 5 then (1 : Matrix (Fin 5) (Fin 5) F) ⟨i.val,h⟩ j else _)
      rw [dite_eq_left hi]
      exact hfront q j
    · have hv' : i = 5 ∨ i = 6 ∨ i = 7 := by
        have := i.isLt
        rcases (show i.val = 5 ∨ i.val = 6 ∨ i.val = 7 by omega) with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (.inl (Fin.ext h))
        · exact Or.inr (.inr (Fin.ext h))
      rcases hv' with rfl | rfl | rfl
      · simpa [systematicArc] using h5 j
      · rfl
      · rfl
  have hsys := he ▸ hP
  have ha := systematic_tail_injective (P 6) (P 7) hsys 6 (.inl rfl)
  have hb := systematic_tail_injective (P 6) (P 7) hsys 7 (.inr rfl)
  refine ⟨P 6, P 7, hnormal 6 (by decide), hnormal 7 (by decide),
    ha, hb, tail_ne_zero _ hP hfront 6 (by decide), tail_ne_zero _ hP hfront 7 (by decide), hsys, ?_, ?_⟩
  · intro C
    rw [← he]
    exact (coordinateUnit_change_iff w D a₀ hD hn₀ C).trans
      (coordinateUnit_change_iff v B⁻¹ (fun _ => 1) hT (fun _ => one_ne_zero) C)
  · rw [← he]
    exact (rank_changeRepresentatives w D a₀ hD hn₀).trans
      (rank_changeRepresentatives v B⁻¹ (fun _ => 1) hT (fun _ => one_ne_zero))

end TruthMines.ChowdhuryArcMatrixRankSeparation
