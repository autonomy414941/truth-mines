module

public import TruthMines.Results.SquarefreeBoxes.Rectangles

/-! # The discarded hypersurface in a rectangle -/

@[expose] public section

open Finset MvPolynomial
open scoped Classical NNRat
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α] {S : ℕ} {A : α → ℕ}

lemma rect_pos (hs : 0 < S) (hl : ∀ i, S ≤ A i) : 0 < #(rect A) := by
  rw [card_rect]
  exact prod_pos fun i _ => hs.trans_le (hl i)

theorem rect_zeros {P : MvPolynomial α ℚ} (hp : P ≠ 0) (hs : 0 < S) (hl : ∀ i, S ≤ A i) :
    #((rect A).filter (fun x => aeval (point x) P = 0)) * S ≤
      (Fintype.card α * P.totalDegree) * #(rect A) := by
  let n := Fintype.card α
  let e := Fintype.equivFin α
  let q := rename e P
  let U := fun i : Fin n => (range (A (e.symm i))).image (fun j : ℕ => (j : ℚ))
  have hU (i) : #(U i) = A (e.symm i) := by
    unfold U
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
  have hv : ∏ i, #(U i) = #(rect A) := by
    rw [card_rect]
    exact prod_equiv e.symm (fun _ => by simp) (fun i _ => hU i)
  have hq : q ≠ 0 := (rename_injective _ e.injective).ne hp |>.trans_eq (map_zero _)
  let r := (Fintype.piFinset U).filter fun y => eval y q = 0
  have hr : #r * S ≤ (n * P.totalDegree) * #(rect A) := by
    have hz : (#r : ℚ≥0) / #(rect A) ≤ (n : ℚ≥0) * P.totalDegree / S := by
      rw [← hv, Nat.cast_prod]
      apply (schwartz_zippel_sum_degreeOf hq U).trans
      calc
        _ ≤ ∑ _i : Fin n, (P.totalDegree : ℚ≥0) / S := by
          apply sum_le_sum
          intro i _
          rw [hU]
          have hd : q.degreeOf i ≤ P.totalDegree :=
            (degreeOf_le_totalDegree _ _).trans (totalDegree_rename_le _ _)
          have hA := hl (e.symm i)
          gcongr
        _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc]
    have hpos := rect_pos hs hl
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hz
    exact_mod_cast hz
  have hle : #((rect A).filter (fun x => aeval (point x) P = 0)) ≤ #r := by
    apply card_le_card_of_injOn (fun x : α → ℕ => point x ∘ e.symm)
    · intro x hx
      obtain ⟨hb,he⟩ := mem_filter.mp hx
      change point x ∘ e.symm ∈ r
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · exact mem_image.mpr ⟨_,mem_range.mpr (mem_rect.mp hb (e.symm i)),rfl⟩
      · rw [aeval_eq_eval] at he
        simpa [q,eval_rename,Function.comp_def] using he
    · intro x _ y _ he
      funext i
      simpa [Function.comp_def, point] using congrFun he (e i)
  exact (Nat.mul_le_mul_right _ hle).trans hr

lemma mask_rect (F : MvPolynomial α ℤ) {P : MvPolynomial α ℚ} (hp : P ≠ 0)
    (hs : 0 < S) (hl : ∀ i, S ≤ A i) {ε : ℝ} (he : 0 < ε) :
    |avg (mask F P) A - avg (test F) A| ≤
      (Fintype.card α * (P.totalDegree : ℝ)) * (S : ℝ)^(ε-1/2) := by
  have hpos := rect_pos hs hl
  have hz : (#((rect A).filter (fun x => aeval (point x) P = 0)) : ℝ) * S ≤
      (Fintype.card α * (P.totalDegree : ℝ)) * #(rect A) := by
    exact_mod_cast rect_zeros hp hs hl
  rw [avg,avg,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) #(rect A)),
    div_le_iff₀ (by positivity)]
  apply (mask_error F P (rect A) id).trans
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < S by positivity)
  apply hz.trans
  calc
    _ ≤ (Fintype.card α * (P.totalDegree : ℝ)) * #(rect A) *
        ((S : ℝ) * (S : ℝ)^(ε-1/2)) := le_mul_of_one_le_right (by positivity) (one_le_scale hs he)
    _ = _ := by ring

end SquarefreeBoxes
