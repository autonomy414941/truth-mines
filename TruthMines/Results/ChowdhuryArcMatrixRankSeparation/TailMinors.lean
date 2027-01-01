module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Frame
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Ring

/-! # Two- and three-column minors of a systematic eight-arc -/

@[expose] public section

open Matrix Finset TruthMines.Core.LinearAlgebra.ArcMatrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

variable {F : Type*} [Field F]

private theorem kernel_supported (a b : Fin 5 → F) (h : IsArc (systematicArc a b))
    (s : Finset (Fin 5)) (u : Finset (Fin 8)) (hc : s.card = u.card)
    (hu : ∀ x ∈ u, 5 ≤ x.val) (w : Fin 5 → F) (hw : ∀ j ∉ s, w j = 0)
    (hz : ∀ x ∈ u, (systematicArc a b x) ⬝ᵥ w = 0) : w = 0 := by
  classical
  let e : Fin 5 ↪ Fin 8 := Fin.castLEEmb (by decide)
  let T := sᶜ.map e ∪ u
  have hd : Disjoint (sᶜ.map e) u := by
    refine disjoint_left.mpr fun x hx hxu => ?_
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (Nat.not_lt_of_ge (hu _ hxu)) i.isLt
  have hcard : T.card = 5 := by
    have hs := s.card_le_univ
    simp only [Fintype.card_fin] at hs
    simp only [T, card_union_of_disjoint hd, card_map, card_compl, Fintype.card_fin]
    omega
  let f := (T.orderEmbOfFin hcard).toEmbedding
  apply Matrix.mulVec_injective_of_det_ne_zero (h.2 f)
  rw [Matrix.mulVec_zero]
  funext j
  change systematicArc a b (f j) ⬝ᵥ w = 0
  have hj := T.orderEmbOfFin_mem hcard j
  rcases mem_union.mp hj with hj | hj
  · change f j ∈ sᶜ.map e at hj
    obtain ⟨i, hi, hfi⟩ := mem_map.mp hj
    rw [← hfi]
    have hr : systematicArc a b (e i) = (1 : Matrix (Fin 5) (Fin 5) F) i := by
      funext k
      simp [systematicArc, e, i.isLt]
      rfl
    rw [hr]
    exact (congrFun (Matrix.one_mulVec w) i).trans (hw i (mem_compl.mp hi))
  · exact hz _ hj

/-- All two-column minors of the final two rows are nonzero. -/
theorem systematicArc_cross (a b : Fin 5 → F) (h : IsArc (systematicArc a b))
    (ha : ∀ i, a i ≠ 0) {i j : Fin 5} (hij : i ≠ j) : a i * b j ≠ a j * b i := by
  classical
  intro he
  let w : Fin 5 → F := Pi.single i (a j) - Pi.single j (a i)
  have hw := kernel_supported a b h {i,j} {6,7} (by simp [hij])
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> decide) w (by
      intro k hk
      simp only [mem_insert, mem_singleton, not_or] at hk
      simp [w, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]) (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp only [w, dotProduct_sub, dotProduct_single]
      · change a i * a j - a j * a i = 0
        ring
      · change b i * a j - b j * a i = 0
        linear_combination -he)
  apply ha j
  simpa [w, Pi.single_eq_of_ne hij] using congrFun hw i

/-- Three points in the affine plane of tail coordinates are never collinear. -/
theorem systematicArc_nonlinear (a b : Fin 5 → F) (h : IsArc (systematicArc a b))
    (ha : Function.Injective a) {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (a j - a i) * (b k - b i) ≠ (a k - a i) * (b j - b i) := by
  classical
  intro he
  let w : Fin 5 → F := Pi.single i (a j - a k) + Pi.single j (a k - a i) + Pi.single k (a i - a j)
  have hw := kernel_supported a b h {i,j,k} {5,6,7} (by simp [hij,hik,hjk])
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> decide) w (by
      intro l hl
      simp only [mem_insert, mem_singleton, not_or] at hl
      simp [w, Pi.single_eq_of_ne hl.1, Pi.single_eq_of_ne hl.2.1, Pi.single_eq_of_ne hl.2.2]) (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp only [w, dotProduct_add, dotProduct_single]
      · change 1 * _ + 1 * _ + 1 * _ = 0
        ring
      · change a i * _ + a j * _ + a k * _ = 0
        ring
      · change b i * _ + b j * _ + b k * _ = 0
        linear_combination -he)
  apply ha.ne hij
  apply sub_eq_zero.mp
  simpa [w, Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk.symm] using congrFun hw k

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
