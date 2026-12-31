module

public import TruthMines.Results.FanSubfieldObstruction.PuncturedColumnBoundary

/-!
# A single diagonal operator for the mixed pencil

A transverse virtual pivot gives one determinant ratio per row, independent
of the face. The mixed kernel is exactly the intersection of the unsigned
boundary kernel with its inverse image under this diagonal operator.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction

open Finset Matrix TruthMines.ArcMatrixKernelRigidity
variable {K : Type*} [Field K] {m r : ℕ}

/-- The new vector completes the center and each punctured face to a basis. -/
def TransverseAt (v : Fin m → Fin (r+2) → K) (a : Fin m) (w : Fin (r+2) → K) : Prop :=
  ∀ (S : Finset (Fin m)) (hs : S.card = r), a ∉ S →
    (Matrix.of (Fin.cons (v a) (Fin.cons w (fun j : Fin r => v (S.orderEmbOfFin hs j))))).det ≠ 0

noncomputable def heightDiagonal (v : Fin m → Fin (r+2) → K) (a : Fin m)
    (w : Fin (r+2) → K) (C : Finset (Fin m)) : K :=
  detRow (Function.update v a w) a C / detRow v a C

private theorem diagonal_affine {v : Fin m → Fin (r+2) → K} (hv : IsArc v) {a : Fin m}
    {w : Fin (r+2) → K} (hw : TransverseAt v a w) {S : Finset (Fin m)} (hs : S.card = r)
    (ha : a ∉ S) {p : Fin m} (hp : p ∉ insert a S) :
    ∃ A B : K, B ≠ 0 ∧ ∀ i ∈ away a S,
      heightDiagonal v a w (insert i S) = A + B *
        (detRow v p (insert i S) / detRow v a (insert i S)) := by
  let W := fun j : Fin r => v (S.orderEmbOfFin hs j)
  let d (u z : Fin (r+2) → K) := (Matrix.of (Fin.cons u (Fin.cons z W))).det
  have hpS : p ∉ S := fun h => hp (mem_insert_of_mem h)
  have hpa : p ≠ a := fun he => hp (he ▸ mem_insert_self a S)
  have det_ne := detRow_ne_zero_of_isArc hv (u := a) (C := insert p S)
    (by rw [card_insert_of_notMem hpS,hs]) (by simp [hpa.symm,ha])
  rw [detRow_insert v _ hs hpS] at det_ne
  have hd : d (v a) (v p) ≠ 0 := right_ne_zero_of_mul det_ne
  refine ⟨-d (v p) w / d (v a) (v p), d (v a) w / d (v a) (v p),
    div_ne_zero (hw S hs ha) hd,?_⟩
  intro i hi
  obtain ⟨hia,hi'⟩ := mem_erase.mp hi
  have hiS := (mem_sdiff.mp hi').2
  have hz : a ∉ insert i S := by simp [hia.symm,ha]
  have hc := detRow_ne_zero_of_isArc hv (u := a) (C := insert i S)
    (by rw [card_insert_of_notMem hiS,hs]) hz
  have heW : (fun j : Fin r => Function.update v a w (S.orderEmbOfFin hs j)) = W := by
    funext j
    apply Function.update_of_ne
    intro e
    exact ha (e ▸ S.orderEmbOfFin_mem hs j)
  have gr := grassmann_det_identity (v a) (v p) W hd w (v i)
  change d (v a) (v p) * d w (v i) =
    d (v a) w * d (v p) (v i) - d (v p) w * d (v a) (v i) at gr
  unfold heightDiagonal
  rw [div_eq_iff hc]
  field_simp [hd,hc]
  simp only [detRow_insert _ _ hs hiS, Function.update_self,Function.update_of_ne hia,heW]
  linear_combination ((-1 : K) ^ (S.filter (· < i)).card) * gr

/-- A common diagonal replaces every face-dependent pivot. -/
theorem heightPencil_iff_diagonal {v : Fin m → Fin (r+2) → K} (hv : IsArc v) (a : Fin m)
    (p : Finset (Fin m) → Fin m) (hp : ∀ S, S.card = r → a ∉ S → p S ∉ insert a S)
    {w : Fin (r+2) → K} (hw : TransverseAt v a w) (x : Finset (Fin m) → K) :
    InHeightPencil v a p x ↔ ∀ S, S.card = r → a ∉ S →
      outsideBoundary a x S = 0 ∧
        outsideBoundary a (fun C => x C * heightDiagonal v a w C) S = 0 := by
  unfold InHeightPencil outsideBoundary
  constructor <;> intro h S hs ha
  all_goals
    obtain ⟨h0,h1⟩ := h S hs ha
    obtain ⟨A,B,hB,he⟩ := diagonal_affine hv hw hs ha (hp S hs ha)
    have eq : (∑ i ∈ away a S, x (insert i S) * heightDiagonal v a w (insert i S)) =
        A * (∑ i ∈ away a S, x (insert i S)) +
        B * (∑ i ∈ away a S, x (insert i S) *
          (detRow v (p S) (insert i S) / detRow v a (insert i S))) := by
      simp only [mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun i hi => by rw [he i hi]; ring
    change (∑ i ∈ away a S, x (insert i S)) = 0 at h0
    rw [h0,mul_zero,zero_add] at eq
    refine ⟨h0,?_⟩
  · exact eq.trans ((congrArg (fun z : K => B*z) h1).trans (mul_zero B))
  · exact (mul_eq_zero.mp (eq.symm.trans h1)).resolve_left hB

end TruthMines.FanSubfieldObstruction
