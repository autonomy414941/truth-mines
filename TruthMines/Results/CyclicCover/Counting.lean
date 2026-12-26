module

public import TruthMines.Results.CyclicCover.Tensor

/-! Counting inputs with a prescribed set of vanishing coordinates. -/

@[expose] public section

namespace TruthMines.Results.CyclicCover
open Finset
open scoped Classical
noncomputable section

variable {E : Type} [Field E] [Fintype E] {s L : ℕ}

def fixedZero (A : Fin s → Fin L → Finset (Fin L)) (x : Fin s → Input L → E) : Prop :=
  ∀ i v, ∀ j ∈ A i v, x i (v,j) = 0

def cost (A : Fin s → Fin L → Finset (Fin L)) := ∑ i, ∑ v, #(A i v)

abbrev Free (A : Fin s → Fin L → Finset (Fin L)) :=
  Σ i, Σ v, {j // j ∉ A i v}

def restrictFree (A : Fin s → Fin L → Finset (Fin L)) :
    {x : Fin s → Input L → E // fixedZero A x} ≃ (Free A → E) where
  toFun x f := x.val f.1 (f.2.1,f.2.2.val)
  invFun u := ⟨fun i j => if h : j.2 ∈ A i j.1 then 0 else u ⟨i,j.1,j.2,h⟩,
    fun i v j hj => by simp [hj]⟩
  left_inv x := by
    apply Subtype.ext
    funext i ⟨v,j⟩
    by_cases h : j ∈ A i v
    · simp [h, x.property i v j h]
    · simp [h]
  right_inv u := by
    funext ⟨i,v,j,hj⟩
    simp [hj]

theorem free_cost (A : Fin s → Fin L → Finset (Fin L)) :
    Fintype.card (Free A) + cost A = s*L^2 := by
  simp only [Free, Fintype.card_sigma, cost, ← sum_add_distrib]
  have hc (i : Fin s) (v : Fin L) :
      Fintype.card {j // j ∉ A i v} + #(A i v) = L := by
    rw [Fintype.card_subtype_compl (· ∈ A i v), Fintype.card_coe, Nat.sub_add_cancel
      (card_le_univ (A i v)), Fintype.card_fin]
  simp only [hc]
  simp [sq]

theorem count_fixed (E : Type) [Field E] [Fintype E] (A : Fin s → Fin L → Finset (Fin L)) :
    Fintype.card {x : Fin s → Input L → E // fixedZero A x} =
      Fintype.card E ^ (s*L^2 - cost A) := by
  rw [Fintype.card_congr (restrictFree A), Fintype.card_fun,
    ← free_cost A, Nat.add_sub_cancel]

theorem count_input (E : Type) [Fintype E] (s L : ℕ) :
    Fintype.card (Fin s → Input L → E) = Fintype.card E ^ (s*L^2) := by
  simp [Input,← pow_mul,sq,Nat.mul_comm]

end
end TruthMines.Results.CyclicCover
