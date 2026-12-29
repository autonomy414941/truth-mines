module

public import TruthMines.Results.SquarefreeBoxes.Statement
public import TruthMines.Results.SquarefreeBoxes.Uniform
public import TruthMines.Results.SquarefreeBoxes.Choices

/-! # The size of an integral polynomial on a box -/

@[expose] public section

open Real Finset MvPolynomial
noncomputable section
namespace SquarefreeBoxes

variable {α τ : Type}

def liftTuple {R : Type} (t : τ → R) (n : R) (i : Option τ) : R := i.elim n t

lemma output_fibre (F : MvPolynomial (Option τ) ℤ) (t : τ → ℕ) (n : ℕ) :
    output F (liftTuple t n) = (fibre (optionEquivLeft ℤ τ F) t).eval (n : ℤ) := by
  have he : (fun i => ((liftTuple t n i : ℕ) : ℤ)) =
      (fun i : Option τ => i.elim (n : ℤ) (fun j => (t j : ℤ))) := by
    funext i
    cases i <;> rfl
  rw [output, he, optionEquivLeft_elim_eval]
  rfl

lemma abs_cast (m : ℤ) : (m.natAbs : ℝ) = |(m : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

lemma output_size (F : MvPolynomial α ℤ) :
    ∃ (A : ℝ) (d : ℕ), 0 < A ∧ ∀ H : ℝ, 1 ≤ H → ∀ x : α → ℕ,
      (∀ i, (x i : ℝ) ≤ H) → |(output F x : ℝ)| ≤ A * H^d := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    exact ⟨|(a : ℝ)| + 1, 0, by positivity, fun H _ x _ => by simp [output]⟩
  | add p q hp hq =>
    obtain ⟨A,d,hA,hp⟩ := hp
    obtain ⟨B,e,hB,hq⟩ := hq
    refine ⟨A+B,max d e,by positivity,?_⟩
    intro H hH x hx
    rw [show output (p + q) x = output p x + output q x by simp [output], Int.cast_add, add_mul]
    exact (abs_add_le ..).trans (add_le_add
      ((hp _ hH x hx).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hH (le_max_left _ _)) hA.le))
      ((hq _ hH x hx).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hH (le_max_right _ _)) hB.le)))
  | mul_X p i hp =>
    obtain ⟨A,d,hA,hp⟩ := hp
    refine ⟨A,d+1,hA,?_⟩
    intro H hH x hx
    rw [show output (p * X i) x = output p x * (x i : ℤ) by simp [output], Int.cast_mul,
      Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (x i)), pow_succ, ← mul_assoc]
    exact mul_le_mul (hp _ hH x hx) (hx _) (Nat.cast_nonneg _)
      (mul_nonneg hA.le (pow_nonneg (zero_le_one.trans hH) _))

theorem output_choices (F : MvPolynomial α ℤ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H → ∀ x : α → ℕ,
    (∀ i, (x i : ℝ) ≤ H) → output F x ≠ 0 →
    ∀ s : Finset ℕ, (∀ b ∈ s, b ∣ (output F x).natAbs ∧ Squarefree b) →
      ∑ b ∈ s, B ^ #b.primeFactors ≤ C * H^ε := by
  obtain ⟨A,d,hA,h⟩ := output_size F
  let δ : ℝ := ε / (d+1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC,hc⟩ := choice_growth (B := 1+B) (by linarith) hδ
  refine ⟨C * A^δ,by positivity,?_⟩
  intro H hH x hx hn s hs
  have hz := Int.natAbs_pos.mpr hn
  refine ((divisor_choices hz hB s hs).trans (hc _ hz)).trans ?_
  rw [mul_assoc, abs_cast]
  refine mul_le_mul_of_nonneg_left ((rpow_le_rpow (abs_nonneg _) (h H hH x hx) hδ.le).trans ?_) hC.le
  have hHp := zero_le_one.trans hH
  rw [mul_rpow hA.le (pow_nonneg hHp _), ← rpow_natCast_mul hHp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply rpow_le_rpow_of_exponent_le hH
  calc
    _ ≤ ((d : ℝ) + 1) * δ := by gcongr; linarith
    _ = ε := by unfold δ; field_simp

end SquarefreeBoxes
