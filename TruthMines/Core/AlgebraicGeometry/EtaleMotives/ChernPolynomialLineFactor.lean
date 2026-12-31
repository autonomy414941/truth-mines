/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveColumnDescent

/-! # Multiplication by a monic linear factor in the projective Chern relation

The operations act on Chow groups, not on a ring of cycle representatives.
The source and the two projective targets can be different abelian groups. -/
@[expose] public noncomputable section
open Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.ChernPolynomial
universe u v w
variable {A : Type u} {B : Type v} {D : Type w} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
  (T : B →+ B) (F : A →+ B)

/-- Homogeneous evaluation in the quotient-line (alternating-sign) convention. -/
def evaluate (r : ℕ) (b : ℕ → A) : B :=
  ∑ i : Fin (r+1), ((-1:ℤ)^i.val) • Columns.rep T (r-i.val) (F (b i.val))

/-- Coefficients of multiplication by the total Chern polynomial of a line. -/
def lineStep (L : A →+ A) (b : ℕ → A) : ℕ → A
  | 0 => b 0
  | i+1 => b (i+1) + L (b i)

private theorem repeat_move (j : ℕ) (x : B) : Columns.rep T j (T x) = T (Columns.rep T j x) := by
  simp only [Columns.rep_apply]
  exact ((Function.Commute.refl (T : B → B)).iterate_right j x).symm

private theorem leading_step (r : ℕ) (b : ℕ → A) (hn : b (r+1)=0) :
    evaluate T F (r+1) b = T (evaluate T F r b) := by
  unfold evaluate
  rw [Fin.sum_univ_castSucc,map_sum]
  have hlast : ((-1:ℤ)^((Fin.last (r+1)).val)) • Columns.rep T ((r+1)-(Fin.last (r+1)).val) (F (b (Fin.last (r+1)).val)) = 0 := by
    simp [hn]
  rw [hlast,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_castSucc,map_zsmul]
  have e : r+1-i.val = r-i.val+1 := by omega
  rw [e]
  exact congrArg (((-1:ℤ)^i.val) • ·) (repeat_move T (r-i.val) (F (b i.val)))

private theorem shifted_step (L : A →+ A) (r : ℕ) (b : ℕ → A) :
    evaluate T F (r+1) (fun i ↦ Nat.casesOn i 0 (fun j ↦ L (b j))) =
      -evaluate T F r (fun j ↦ L (b j)) := by
  unfold evaluate
  rw [Fin.sum_univ_succ]
  change ((-1 : ℤ)^0) • Columns.rep T ((r+1)-0) (F 0) +
    (∑ j : Fin (r+1), ((-1:ℤ)^(j.val+1)) • Columns.rep T ((r+1)-(j.val+1)) (F (L (b j.val)))) = _
  simp only [map_zero,smul_zero,zero_add,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_sub_add_right,pow_succ,mul_neg_one,neg_smul]

/-- The ordinary monic-polynomial multiplication rule, with the input
coefficients acted on by the kernel-line operation. -/
theorem evaluate_lineStep (L : A →+ A) (r : ℕ) (b : ℕ → A) (hn : b (r+1)=0) :
    evaluate T F (r+1) (lineStep L b) =
      T (evaluate T F r b) - evaluate T F r (fun i ↦ L (b i)) := by
  let d (i : ℕ) : A := Nat.casesOn i 0 (fun j ↦ L (b j))
  have e (i : ℕ) : lineStep L b i = b i + d i := by cases i <;> simp [lineStep,d]
  calc
    _ = evaluate T F (r+1) b + evaluate T F (r+1) d := by
      simp only [evaluate,e,map_add,smul_add,Finset.sum_add_distrib]
    _ = _ := by rw [leading_step T F r b hn,shifted_step T F L r b,sub_eq_add_neg]

/-- Proper push sends a relation on the smaller projectivization to the
new monic relation on the ambient one. -/
theorem transport (U : D →+ D) (G : A →+ D) (J : D →+ B) (L : A →+ A)
    (hu : Function.Semiconj J U T) (hF : ∀ a, J (G a) = T (F a) - F (L a))
    (r : ℕ) (b : ℕ → A) (hz : b (r+1)=0) (h : evaluate U G r b = 0) :
    evaluate T F (r+1) (lineStep L b) = 0 := by
  rw [evaluate_lineStep T F L r b hz,← map_zero J,← h]
  unfold evaluate
  rw [map_sum,map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul,map_zsmul,← repeat_move T,← smul_sub]
  apply congrArg (((-1:ℤ)^j.val) • ·)
  rw [← map_sub,← hF,Columns.rep_apply,Columns.rep_apply]
  exact ((hu.iterate_right (r-j.val)) (G (b j.val))).symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.ChernPolynomial
