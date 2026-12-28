module

public import TruthMines.Results.SquarefreeBoxes.CRT
public import TruthMines.Core.NumberTheory.PowerFree.EulerSieve
public import TruthMines.Results.SquarefreeBoxes.Slice

/-! # Stability of the squarefree proportion in a single coordinate -/

@[expose] public section

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

def test {α : Type} (F : MvPolynomial α ℤ) (x : α → ℕ) : ℝ :=
  if Squarefree (output F x) then 1 else 0

def mean (f : ℕ → ℝ) (N : ℕ) : ℝ := (∑ i ∈ range N, f i) / N

variable {τ : Type}

lemma mean_test (F : MvPolynomial (Option τ) ℤ) (t : τ → ℕ) (N : ℕ) :
    mean (test F ∘ liftTuple t) N =
      (TruthMines.Core.NumberTheory.PowerFree.count (fibre (optionEquivLeft ℤ τ F) t) 2 N : ℝ) / N := by
  simp only [mean, Function.comp_apply, test, output_fibre, TruthMines.Core.NumberTheory.PowerFree.count,
    TruthMines.Core.NumberTheory.PowerFree.free_two, TruthMines.Core.NumberTheory.PowerFree.value, Int.squarefree_natAbs, sum_boole]

lemma bad_content {F : MvPolynomial (Option τ) ℤ} {t : τ → ℕ}
    (h : ¬Squarefree (fibre (optionEquivLeft ℤ τ F) t).content) (N : ℕ) :
    mean (test F ∘ liftTuple t) N = 0 := by
  rw [mean, sum_eq_zero, zero_div]
  intro n _
  rw [Function.comp_apply, test, output_fibre, ite_eq_right]
  intro hs
  apply h
  let f := fibre (optionEquivLeft ℤ τ F) t
  refine hs.squarefree_of_dvd ⟨f.primPart.eval (n : ℤ),?_⟩
  change f.eval (n : ℤ) = f.content * f.primPart.eval (n : ℤ)
  conv_lhs => rw [f.eq_C_content_mul_primPart]
  rw [Polynomial.eval_mul, Polynomial.eval_C]

variable [Fintype τ]

theorem axis_stability {F : MvPolynomial (Option τ) ℤ}
    (hF : Squarefree (map (Int.castRingHom ℚ) F)) {ε : ℝ} (he : 0 < ε) :
    ∃ (q : MvPolynomial τ ℚ) (C : ℝ), q ≠ 0 ∧ 0 < C ∧
    ∀ H : ℕ, 0 < H → ∀ t ∈ cube τ H, aeval (point t) q ≠ 0 →
    ∀ N : ℕ, N ≤ H → H ≤ 2*N →
      |mean (test F ∘ liftTuple t) N - mean (test F ∘ liftTuple t) H| ≤ C * (H : ℝ)^(ε-1/2) := by
  obtain ⟨q,A,hq,hA,h⟩ := axis_moment hF he
  let p := optionEquivLeft ℤ τ F
  refine ⟨q,8*A + 12*p.natDegree,hq,by positivity,?_⟩
  intro H hh t ht hqt N hn hl
  let f := fibre p t
  by_cases hu : Squarefree f.content
  · rw [mean_test, mean_test]
    have hf : f ≠ 0 := mt Polynomial.content_eq_zero_iff.mpr hu.ne_zero
    apply (TruthMines.Core.NumberTheory.PowerFree.prefix_means hf hn hl hh hA he (h H hh t ht hqt hu)).trans
    have hd : f.natDegree ≤ p.natDegree := Polynomial.natDegree_map_le
    gcongr
  · rw [bad_content hu, bad_content hu, sub_self, abs_zero]
    positivity

end SquarefreeBoxes
