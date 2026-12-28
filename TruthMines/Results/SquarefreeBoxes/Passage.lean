module

public import TruthMines.Results.SquarefreeBoxes.Statement
public import TruthMines.Results.SquarefreeBoxes.Dyadic
public import TruthMines.Results.SquarefreeBoxes.RectZeros
public import TruthMines.Results.SquarefreeBoxes.Sieve

/-! # From equal boxes to independently varying sides -/

@[expose] public section

open Real Finset MvPolynomial
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α] {F : MvPolynomial α ℤ}

lemma avg_test (F : MvPolynomial α ℤ) (A : α → ℕ) :
    avg (test F) A = (rectCount F A : ℝ) / #(rect A) := by
  simp only [avg,test,rectCount,sum_boole]

lemma avg_cube {S : ℕ} (hs : 0 < S) {ε C : ℝ}
    (h : |(count F S : ℝ) - (S : ℝ)^Fintype.card α * density F| ≤
      C * (S : ℝ)^((Fintype.card α : ℝ) - 1/2 + ε)) :
    |avg (test F) (fun _ => S) - density F| ≤ C * (S : ℝ)^(ε-1/2) := by
  have hp : (0 : ℝ) < S := by positivity
  have h₀ : (0 : ℝ) < (S : ℝ)^Fintype.card α := by positivity
  rw [avg_test, show rectCount F (fun _ => S) = count F S from rfl, card_rect,
    prod_const,card_univ,Nat.cast_pow]
  rw [show (count F S : ℝ) / (S : ℝ)^Fintype.card α - density F =
    ((count F S : ℝ) - (S : ℝ)^Fintype.card α * density F) / (S : ℝ)^Fintype.card α by
      field_simp, abs_div, abs_of_pos h₀, div_le_iff₀ h₀]
  apply h.trans
  rw [show (Fintype.card α : ℝ) - 1/2 + ε = (ε-1/2) + Fintype.card α by ring,
    rpow_add hp,rpow_natCast,mul_assoc]

lemma pass_to_box [Nonempty α] (hF : Squarefree (map (Int.castRingHom ℚ) F))
    {ε : ℝ} (he : 0 < ε) (hε : ε < 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ S : ℕ, 0 < S → ∀ A : α → ℕ, (∀ i, S ≤ A i) →
      |avg (test F) A - avg (test F) (fun _ => S)| ≤ B * (S : ℝ)^(ε-1/2) := by
  obtain ⟨P,C,hp,hC,h⟩ := all_directions hF he
  obtain ⟨B,hB,hb⟩ := aspect h hC hε
  refine ⟨B + 2 * (Fintype.card α * (P.totalDegree : ℝ)),by positivity,?_⟩
  intro S hs A hl
  have h₁ := mask_rect F hp hs hl he
  have h₂ := mask_rect F hp hs (A := fun _ => S) (fun _ => le_rfl) he
  have h₃ := hb S hs A hl
  have h₄ := abs_sub_le (avg (test F) A) (avg (mask F P) A) (avg (test F) (fun _ => S))
  have h₅ := abs_sub_le (avg (mask F P) A) (avg (mask F P) (fun _ => S))
    (avg (test F) (fun _ => S))
  rw [abs_sub_comm] at h₁
  linarith only [h₁,h₂,h₃,h₄,h₅]

end SquarefreeBoxes
